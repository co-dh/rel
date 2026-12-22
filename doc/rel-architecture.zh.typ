#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

// palette: one colour per layer, reused in diagrams, tables and headings
#let c-syn = rgb("#2f5d9e")   // syntax
#let c-sem = rgb("#7a3e9d")   // semantics
#let c-run = rgb("#2e7d4f")   // run-time / compiler
#let c-rs  = rgb("#b5541c")   // Rust
#let ink   = rgb("#222831")

#set document(title: "Rel 架构")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); Rel 架构 #h(1fr) master e9deec6 · 2026-12-21 ],
  footer: context align(center, text(8pt, fill: gray)[#counter(page).display()]))
#set text(font: ("Libertinus Serif", "Noto Serif CJK SC", "Noto Sans CJK SC"), size: 10pt, fill: ink, lang: "zh", region: "cn")
#set par(justify: false, leading: 0.75em)
#show raw: set text(font: ("JuliaMono", "Noto Sans CJK SC"), size: 8.6pt)
#show raw.where(block: false): it => box(fill: luma(240), inset: (x: 2.5pt), outset: (y: 2.5pt), radius: 2pt, it)
#show raw.where(block: true): it => block(width: 100%, fill: rgb("#f3f1ea"), inset: 9pt, radius: 4pt,
  stroke: (left: 2.5pt + c-run), it)
#set heading(numbering: "1.1")
#show heading: set text(font: ("Noto Sans CJK SC"), weight: "bold")
#show heading.where(level: 1): it => block(above: 1.4em, below: 0.8em)[
  #text(15pt, fill: c-syn, it) #v(-0.5em) #line(length: 100%, stroke: 0.8pt + c-syn.lighten(50%))]
#show heading.where(level: 2): set text(12pt, fill: c-sem)
#set list(marker: text(fill: c-syn)[▸])

#import "tbl.typ": tbl, soft
#let card(color, title, body) = block(width: 100%, fill: soft(color), stroke: (left: 3pt + color),
  inset: 9pt, radius: (right: 4pt))[#text(weight: "bold", fill: color, font: "Noto Sans CJK SC", title) \ #body]

#align(center)[
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[Rel 架构] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[从 allegory 语法，到语义映射，到最小 kernel] \
  #v(2pt) #text(9pt, fill: gray)[只写现行设计；决定的经过、commit、证明细节与测量在 `rel-architecture-notes.zh.typ`]
]
#v(6pt)

#let bx(c, body) = (fill: soft(c), stroke: 1pt + c, corner-radius: 4pt, inset: 8pt)
#figure(
  diagram(spacing: (18mm, 14mm), node-stroke: 1pt, edge-stroke: 0.9pt, label-size: 8.5pt,
    node((0, 0), [`rel_module` 源码], fill: luma(235), stroke: gray, corner-radius: 4pt),
    edge("-|>", [`#rel_compile`]),
    node((1, 0), [*`Tm A B`* \ #text(8pt)[程序（语法树）]], ..bx(c-syn, none)),
    edge("-|>", [`Tm.gen`], label-side: left),
    node((3, 0), [*`Rel A B`* \ #text(8pt)[`tab` ┃ `lazy` ┃ `bits`]], ..bx(c-run, none)),
    edge((1, 0), (2, 1), "-|>", [`⟦−⟧ρ`], label-side: right),
    edge((3, 0), (2, 1), "-|>", [`rep`], label-side: left),
    node((2, 1), [*`Core.Rel A.El B.El`* \ #text(8pt)[语义：谓词]], ..bx(c-sem, none)),
    node((4, 0), [*Rust `relk`* \ #text(8pt)[5 个 kernel]], ..bx(c-rs, none)),
    edge((3, 0), (4, 0), "<|-|>", stroke: c-rs, [`@[extern]`], label-side: left),
  ),
  caption: [三角形交换：`rep ∘ Tm.gen = ⟦−⟧`，定理 `Tm.gen_sound`。`Tm.gen` 是唯一的执行路径。],
)

#tbl(c-syn, (auto, auto, 1fr), ([名字], [全称], [是什么]),
  [`Tm A B`], [term], [程序本身：一个 allegory 表达式（语法树），类型是 arrow `A ⟶ B`],
  [`⟦t⟧ρ`], [`Tm.den`（denotation）], [把项 `t` 映到它的关系，即 `A.El × B.El` 上的谓词],
  [`ρ`], [environment], [给自由变量 `var k` 指定关系；闭项从 `Val.empty` 开始。`μ` `ν` `hylo` 绑定变量时扩展它],
  [`η`], [code environment], [代码侧的 `ρ`：每个变量的可执行值；前提 `Sound η ρ` 说二者一致，`rep (η k) = ρ k`],
)

= 类型与运行时关系：`Obj`、`Rel A B`、`Tm.gen`

```
inductive Obj                      -- 类型的代码；A、B 都是 Obj
  | atom (t)                       -- 原子，§4.3
  | prod (a b)                     -- 积：多列
  | sum  (a b)                     -- 和：tag 列 + 两个可空的列；1+atom 只有一列，null 在带内（§4.2）
  | arr  (b)                       -- [b]：数组，次序与重数是值的一部分；lo、hi 指向共享的 payload
  | nonEmpty (b)                   -- b.L⁺：非空数组，列同 arr
  | vec  (n) (b)                   -- b.N n：n 元组，列同 arr
  | fix  (F)                       -- μ(F)：多项式函子的初始代数，§8
  | one                            -- 终对象 1：一个值，不存列
  | set  (b)                       -- 𝒫b：有限集合（Finset），存为升序去重的数组，列同 arr
  | bag  (b)                       -- b.Bag：有限多重集（Multiset），存为按 key 升序的数组，列同 arr

structure Known (A B)              -- 上下文交给一个关系的边界
  dom, ran : Option (列)           -- 已知的定义域 K、值域 L
  pairs    : Option (Tab A B)      -- 结果要与之求交的表 P：只需在 P 的对上正确

inductive Rel (A B)
  | tab  (t : Except String (Tab A B))   -- 有限表 {n, key, val}；error = 失败的消息
  | lazy (f : Known A B → Rel A B)       -- 无限关系：边界够了返回 tab，不够返回 lazy
  | bits (…)                             -- 位矩阵：交给下一个读位矩阵的运算，不展开成行
```

- *列是唯一的存储。* 表的含义是集合（谓词：行的次序与重复不算）；数组值的含义是 `List`；集合与树是数组上的不变量；图是键关系（`Tab`）。
- *`Obj` 是数据，`.El` 是它的 Lean 类型。* 编译器按 `Obj` 分派，数学用 `.El`。
- *`lazy` 给无限关系。* `succ` `≤` `⊤` 不是特例：`tab ≫ lazy` 把左表的值域作为 `dom` 交给右边。
  `succ` 只要 `dom`；`≤` 要 `dom` 与 `ran`；`T ∩ ≤`、`T − ≤` 把 `T` 作为 `pairs`，只比较 `T` 的 n 对。
- *右边是函数或 coreflexive 时逐行求值*，保留左表的行，不去重、不排序。
- *闭项只算一次*，存为共享常量（需要边界的闭项仍是 `lazy`）；开项每次绑定算一次。
- 没有表可求交的比较（`P ≤ P`）要做全部的对；超过上限时报错，不中止进程。
- *新的组合子加 `Known` 的字段，不加 `Rel` 的构造子。*
- *canonical 是证明，不是字段*：`Tab.Canonical r` 说 `r` 的行按 `(key, val)` 严格升序，在编译时决定。
- *区间列*：payload 是 `0 … m−1` 时，格 `[lo, hi)` 只按 `(lo, hi)` 比较，拼接只接 `lo` `hi`，空格记作 `(0, 0)`。

#card(c-sem, [`rep` 与 `Tm.gen_sound`])[
  `rep (tab t)` = 表读成的谓词；`rep (lazy f) = R` ⇔ 对任意 `K` `L`，`rep (f ⟨K, L⟩) = K ≫ R ≫ L`（缺的一侧取 `𝟙`）。\
  `Tm.gen_sound`：在 `Tm.GenHyp`、`Sound η ρ`、`K.WF` 下，`(t.gen η).Reps K (⟦t⟧ρ)`；每个节点一条 `GenK.*_sound`。]

#card(c-rs, [Lean 证明不到的边界])[
  证明到 Lean 定义为止，以下只有测试：Rust 实现是否等于它的 Lean body（`decide` 与 `#guard` 成对检查）；
  文件读入与写出（`own_map` `csv_read` 等，含 `Enc.WF` 的检查是否查全）；内存分配失败。Lean 编译器是信任基。]

== run-only：运行路径只调用 `@[extern]` kernel

`Rel/Kernel/RunOnly.lean` 的 linter 在 elaboration 时检查每个 `Rel.Run*` 模块，违反即不能编译。

#tbl(c-run, (auto, 1fr), ([规则], [内容]),
  [可以调用], [`Rel/Kernel` 的 `@[extern]` def：§4.4 的 kernel、`Coc.encode` `Coc.decode`、IO 导出（§4.8）。不加新的 Rust kernel],
  [拒绝], [可执行 def 到达 `Enc.foR`、`Enc` 的 `casesOn` 一类、`unsafeCast`，或 `Rel/Kernel` 里读写列的非 extern def],
  [不检查], [theorem 与 `noncomputable` def（规范）],
  [永久放行], [不碰列格式的打包函数，与只读元数据的 `Enc.isPos` `Kernel.foROk`；名单在 linter 模块里],
  [读一个元素], [`Arr.read x i` = `kgather` 一行 + `Coc.decode`；规范是 `Arr.get`，由 `Arr.read_sound` 相连],
  [造一列], [只经 `Coc.encode`],
  [入口校验], [用 kernel 算出违规行的掩码；个数为 0 通过，否则读第一个违规行写报错],
  [列相等], [`kscan .eq` 逐行比较再 `.and` 折叠，null 标记另比一次；不比字节],
  [整列 decode], [只有两处例外（owner 认可）：树列在读入文件时的树形检查；结果交给 Lean 的出口],
)

= 语法：allegory 的项 `Tm : Obj → Obj → Type`

程序是 `rel_module` 里的 Lean 定义，`#rel_compile` 把每个定义读成 `Tm`、产出代码并证明它的 den。

#tbl(c-syn, (auto, 1fr), ([组], [构造子]),
  [allegory], [`id` `comp` `conv` `meet` `join` `zero` `top`],
  [division allegory], [`ldiv` `rdiv`；symmetric division `R ÷ S` 是定义 `R/S ∩ (S/R)°`],
  [Boolean（有补）], [`diff`],
  [product / sum], [`outl` `outr` `pair` `inl` `inr` `π(k)`（取第 k 列，不读写数据）；`[R, S] ≜ inl° R ∪ inr° S`],
  [power], [`lam`（`Λ(R) : A ⟶ 𝒫B`）、`mem`（`∋ : [B] ⟶ B`）。`elems : 𝒫B ⟶ [B]` 取升序数组；集合的成员是 `elems ≫ ∋`；
    `E(R) ≜ Λ(elems ≫ ∋ ≫ R)` 与 `setify ≜ Λ(∋) : [B] ⟶ 𝒫B` 是定义],
  [数据], [`val R`、`uni U`],
  [递归], [`mu` `nu`；`fold` `⦇e,S⦈`（左折叠，步骤读 `(acc, x)`）；`foldr` `⦇e,S⦈ʳ`（步骤读 `(x, acc)`，含义需要时才用）；
    `hylo(c, h) = μX. c ≫ G(X) ≫ h`；`alpha`（`μ(F)` 的 `α`）],
  [绑定], [`var` `arg`；`call c os` 以键指名一个定义，体在程序的表里只存、只编译、只证明一份，所以项是 DAG（有向无环图）],
  [库原语], [`prim r`：`prims` 表的一行，参数由 `arg` 给出],
)

一个运算属于三层之一：

#tbl(c-syn, (auto, 1fr, 1fr), ([层], [判据], [例]),
  [构造子], [没有其余构造子组成的项与它同 den；或是 AOP（Algebra of Programming）的标准递归组合子], [上表],
  [prelude 定义，可带 fused 行], [能用其余运算写出；行是它的快速实现，由定理 `行.den = 定义.den` 绑定], [`dom` `sum` `est`（全表在 §7）],
  [native 行], [写不出来], [`cons` `zip` `at` 算术 `$` 浮点运算],
)

- *程序是普通的 Lean。* 对象是 `abbrev`，关系是 `def`，复合写 `≫`；完整写法见 `rel-lean-subset.zh.typ`。

```lean
abbrev N : Obj := Obj.long                               -- 对象
def N.U : N ⟶ N := range 0 40                            -- 它的 universe（取值范围），一个 coreflexive
abbrev Trade : Obj := (K × D) × N                        -- 一行的各列 sym、day、size：左嵌套的积
def day : Trade ⟶ D := π₁ ≫ π₂                           -- 取一列
def size : Trade ⟶ N := π₂
def perDay (trades : N ⟶ Trade) : D ⟶ N :=               -- 输入是定义的参数；每天的 size 之和
  agg (trades ≫ day)° (L (trades ≫ size) ≫ sum)
#rel_compile prog                                        -- 编译本模块在它之前的定义
```

- *读写在 `main : IO Unit` 里*：`Table.readCsvDict` `Table.readCols` 读出表，`prog.perDay.run trades` 运行，`Table.writeCsv` 写出。
  key 的 schema 是 `[]` 时，key 就是位置，不落盘。
- *字面量*是一组对 `{(0, 5), (1, 7)}`，每一侧的对象由类型给出：数组写 `[1, 2]`，字符写 `'T'`，日期写天数（`2024.01.15` 是 `19737`）。
- *universe 在源码里显式写*：`leq N.U`、`«<» N.U`、`succ N.U`、`length N.U`；无界时写 `𝟙`。
- *数组默认用 `snoc` 在末尾追加、用左折叠 `fold`*；`cons` 与 `foldr` 在含义需要时用。
- *调用的含义是定义在调用处对象上的展开*；代码不复制实参，每个实参算一次。
- *改写只凭 den*：把 `t₁` 换成 `t₂` 需要 `⟦t₁⟧ρ = ⟦t₂⟧ρ`，由 `Rel/Core` 的定律证明。

== fused 行的定义文本在 prelude

行的定义是 prelude（`Rel/Programs/Prelude/Lean.lean`）里的一条 `def`。例，`[5, 7]` 经 `length` 的定义走一遍：

```lean
def length [OfNat B.El 0] (N : B ⟶ B) : A.L ⟶ B := ⦇{((), 0)}, π₁ ≫ succ N⦈
-- () {((), 0)} 0      (0, 5) {π₁ ≫ succ N} 1      (1, 7) {π₁ ≫ succ N} 2      所以 [5, 7] {length N} 2
-- 行 length 直接读 hi − lo = 2
```

#tbl(c-syn, (auto, 1fr), ([问题], [规则]),
  [fold 的初值], [是关系 `1 ⟶ V`，数写成 `{((), 0)}`；元素类型要有 `0`（`OfNat B.El 0`），没有就不能 elaborate],
  [数对象变量], [普通对象变量；读 universe 的行把它作为参数，由调用处给出],
  [行在哪些对象上运行], [`num` 中的 atom：行。`native` 中的 atom（浮点）：行本身，定义文本不是它的定义。其它对象：运行定义文本],
  [绑定定理说的是什么], [prelude 的 `def` 本身，不是另抄的手写项],
  [浮点 `sum`], [`sumDen`：在 f64 上累加，末尾舍入一次。f32 `[2^24, 1, 1]` 得 `2^24+2`；逐步舍入会得 `2^24`],
  [`<` `≤` 在各对象上], [整数存储的 atom：行；浮点：IEEE 比较；`sym`：经 `rank`（§4.3）；积、和、数组：字典序，用 `asc` 的同一个比较。
    两侧既不受上下文限制、又没有有限的 universe 时报错],
)

```lean
def nil : A ⟶ B.L := Λ ⊥ ≫ elems
def front (Q : B ⟶ B) : B.L ⟶ B.L := Λ (∋ - ∋ ≫ (Q - Q°)) ≫ elems
def est (Q : B ⟶ B) : B.P ⟶ B := (elems ≫ ∋) ⊓ ((Q ⊔ 𝟙) / (elems ≫ ∋))°
def sum [OfNat B.El 0] : B.L ⟶ B := catMaybes ≫ ⦇{((), 0)}, plus⦈
def iasc (c : I ⟶ A) : Obj.long ⟶ I := Row.asc (ran ⟨c, 𝟙⟩) ≫ π₂
def asc (c : I ⟶ A) : Obj.long ⟶ A := iasc c ≫ c                    -- 7 3 7 ↦ 3 7 7
def cor (S : A ⟶ B) : A × B ⟶ A × B := dom (π₁ ≫ S ⊓ π₂)
def flat (R : I ⟶ A × B) : I × A ⟶ B := ⟨π₁ ≫ R, π₂⟩ ≫ cor π₁ ≫ π₁ ≫ π₂
def foldI (e : I ⟶ B × B) (S : (I × B) × A ⟶ I × B) : I × A.L ⟶ B :=
  (π₁ ≫ π₁° ⊓ π₂ ≫ ⦇⊤ ≫ ran ⟨𝟙, e ≫ π₂⟩, S ⊓ π₁ ≫ π₁ ≫ π₁°⦈) ≫ π₂
```

`dom(R) = 𝟙 ∩ R ≫ R°`、`ran(R) = 𝟙 ∩ R° ≫ R`。`iasc(c)` 给 (值, 位置) 对排序，再取位置，所以并列的值按位置排。`Row.asc(S)` 是 kernel 行，给 coreflexive `S` 的元素按升序编号。

= 语义映射 `⟦−⟧`：`Tm.den ρ : Core.Rel A.El B.El`

- 按结构递归、全函数、point-free：每个节点是若干关系的复合，例 `⟦nu k S b⟧ρ = νX. ⟦S⟧ρ ∩ ⟦b⟧(ρ[k ↦ X])`。
- 定义的第 `k` 个参数是 `ρ` 的变量 `k`，所以 den 对每个输入都成立。`call` 经 `ρ` 带的表读它指名的体。
- `Rel.Core` 只用公理 `propext` `Quot.sound` `Classical.choice`：它实现集合上的关系（Mathlib 的 `SetRel`），不是每个 allegory。
- 记号：本文的公式写 `⊑ ∩ ∪ 𝟘 °`，并排的 `R S` 就是 `R ≫ S`；Lean 里是 Mathlib 的 `≤ ⊓ ⊔ ⊥ flip`，复合必须写 `≫`（`Relation.Comp`），`𝟙 α` 是 `@Eq α`。Mathlib 的引理直接可用。

= 最小 kernel

*一种编码*，*5 个 kernel*；allegory 的每个运算、每个不动点都是它们的复合。kernel 在编码块上计算，不解码整列。

== 移出 rel 的 q 语义

boxed 列、`til` `cycle` `widen`、`find` `bin` `member`（Rel 中是 `≫` 的特例）、`md5` 一类，都在 qlean 自己的副本里。

`cast` 留下，写作 `x $ F`：把每个值换成 `F` 的 atom 上的同一个数。只允许不丢值的方向，另加整数 → 浮点；后者不能精确表示时没有像，
从不舍入（`i64 → f64` 在 `2^53 + 1` 处无像）。有损方向在 elaboration 时报错。

== 唯一的编码：foR（分块 frame of reference）

#figure(
  diagram(spacing: (2mm, 8mm), edge-stroke: 0.8pt, label-size: 8pt,
    node((0, 0), [列：$n$ 个 code], ..bx(c-run, none)),
    edge((0, 0), (0, 1), "-|>", [每 $2^"lg"$ 个一块，`lg` 每列自选], label-side: left),
    node((0, 1), grid(columns: 3, gutter: 0pt,
      box(fill: c-sem.lighten(70%), inset: 5pt, stroke: 0.6pt + c-sem)[frame $b$],
      box(fill: c-syn.lighten(75%), inset: 5pt, stroke: 0.6pt + c-syn)[宽度 $w ∈ 0..64$],
      box(fill: c-run.lighten(80%), inset: 5pt, stroke: 0.6pt + c-run)[$2^"lg"$ 个 $w$ 位偏移，紧密打包])),
  ),
  caption: [第 $i$ 个元素 $= b + "offset"_w [i]$，每块 $b = min$，$w = "bitwidth"(max − min)$。没有 patch。],
)

- 位图是 $w = 1$，常量列是 $w = 0$，稠密列是 $w = 8k$：都是 foR 的情形，不是另外的编码。离群值只加宽它自己那一块。
- 缓存 `maxv` `bsum` `sumnul` `sumn` `off` 只服务速度，语义从不读。
- 规约是 Lean 的 `Coc.planBlock`，Rust 写出同样的字节，由测试逐字节核对。

#card(c-run, [`1+atom`：null 在带内])[
  例：一块 min $= 100$、有 null：$b = 99$，$w = 6$，残差 `000110` 是 $105$，残差 `000000` 是 null。\
  宽度字节的第 7 位是 null 标志；带标志的块基是 min − 1，残差 0 是 null；不带标志的块没有代价。
  - 可空列不含非 null 的字 $2^63$（`Enc.NoMin`）：写出端遇到它返回错误并指出行，不静默变成 null。
  - 次序：null 小于每个值，即 `inl < inr`。null 与 null 相等，join 时相配。
  - 逐点运算传播 null（`1+0N = 0N`）；`max(0N,5) = 5`，`min(0N,5) = 0N`。
  - 聚合跳过 null（同 q）：全 null 时 `sum` 是 0，`avg` `min` `max` 是 null；`count` 计入 null；`sums` 把 null 当 0。
  - 只有 `1+atom` 在带内；`1+(1+V)` 与一般的 `A+B` 用 tag 列。]

== 原子类型：都是 foR 的 code

#tbl(c-syn, (auto, 1fr, 1fr), ([原子], [存成什么 code], [比较与运算]),
  [`u1`], [宽度 1 的 code；真假值就是它，没有 `bool`], [`and` `or` `not` 直接在 code 上],
  [`u8` `char`], [8 位无符号，保序；字符串是 `arr char`], [按字节序；字符串按字典序],
  [`i8` `i16` `i32` `i64`], [翻转符号位，保序], [整数算术不回绕：溢出没有像，运行报错并指出行],
  [`date` `datetime`], [1970-01-01 起的天数（同 `i32`）、纳秒数（同 `i64`），没有时区], [同整数],
  [`f32` `f64`], [保序位映射], [code 的序是浮点的全序；运算先还原。产生浮点字处把 NaN 写成 null、−0 写成 +0],
  [`sym`], [数据库字典 `D : ℕ ⟶ [C]` 里的 id；`D` 无重复、只追加], [相等只看 id；序经 `rank ≜ iasc(D)°`：`<` 在 sym 上是 `rank ≫ < ≫ rank°`],
)

- 声明的宽度只限定值域，块的宽度按数据选。`general` 只是类型变量的占位，没有列。
- data frame 是一张 `tab`，`B` 是若干原子列的积：每列一个 foR。
- 追加字符串：新串接在 `D` 后面，已存的 id 不变、数据列不重写，只重算 `rank`。

== 5 个 kernel：2 个原语 + 3 个优化

#tbl(c-rs, (auto, auto, 1fr), ([kernel], [层], [做什么]),
  [`scan`], [原语], [分段前缀折叠。map 是不读累加值的 scan，fold 是它的最后一个值。每个输入字先过 `pre` 链、输出字再过 `post` 链，一趟完成],
  [`scatter`], [原语], [`out[ix[i]] = e[i]`；同一位置用 `add` `max` `or` `last` 合并],
  [`gather`], [优化], [`out[i] = e[ix[i]]`],
  [`asc`], [优化], [按若干列字典序稳定排序，返回排好的列与排列。键是 atom 列，或 `cells`（数组的格，按元素比较，真前缀在前）],
  [`seen`], [优化], [读已按 `asc` 序的行，否则报错。返回组数 `k`、每行组号 `g`、每组首行 `first`：键 `A B B` 得 `k = 2`，`g = 0 1 1`，`first = 0 1`],
  [`bitrows`], [融合], [位矩阵上的 `≫` 与 `\`。两侧矩阵都 $≤ 2^27$ 位、且小于展开成行的大小时选用],
  [`join1`], [融合], [右侧中间列无重复时的 `≫`；有重复就回到 `≫` 的原路径],
  [`nomin`], [检查], [只读块的元数据，判断一列里有没有非 null 的字 $2^63$（`Enc.NoMin`）；答“未知”时才用 `scan` 看各行],
)

- 每个优化配一条定理「= 原语的复合」（`seen` 的这一条还没有写）；融合 kernel 配一条「= 上层运算的复合」。
  新的融合 kernel 等第二个真实需要与测量，并要 owner 批准。
- `Op` 是有限的运算集，不是 Lean 闭包：Rust 执行它，Lean body 用 `Op.eval` 解释它。
- `scan` 的 `op` 不读累加值或结合时分块并行，其余顺序扫。
- 没有 hash 引擎：键域过宽又无序时 `seen` 报错，由调用处先 `asc`。
- *为什么是 `lo` `hi`，不是 q 的 `starts`*：格可以重叠、共享同一份 payload，所以 `cons°` `snoc°` `cat°` 只写新的 `lo` `hi`，
  长 `n` 的数组的全部前缀是 `n` 个区间，不是 `n²/2` 个元素的副本。

== allegory 运算 → kernel

#tbl(c-sem, (auto, 1fr), ([运算], [由哪些 kernel 复合]),
  [`R°`], [交换 key 与 val 两列，无 kernel],
  [`R ∪ S`], [拼接 → `asc` → `seen`，取每组首行],
  [`R ∩ S`、`R − S`], [拼接并带来源标记 → `asc` → `seen` → 每组对标记做 `and`、`or` 的 `scan` → 留下两侧都有、或只在左侧的组],
  [`R ≫ S`], [右侧中间列无重复：键域窄的 atom 按地址 `scatter` `gather`，否则 `join1`。有重复：两侧按中间列 `asc`、`seen` 取组，组内展开（EXPAND），`gather` 取行，再 `asc` + `seen`；位矩阵更小时用 `bitrows`，行数过大时分块],
  [`dom` `ran`], [取一列 → `asc` → `seen`],
  [`R\S` `R/S` `R÷S`], [不取补：按组比较「`R` 的 `b` 的个数」与「其中满足 `S` 的个数」],
  [算术 `plus` `minus` `times` `div` `mod` `max` `min`], [一次 `scan` 链；整数带溢出与 null 测试。浮点先加宽到 f64，末步写回规范字],
  [`<` `≤`], [两侧的对 → `scan` 比较 → 选行],
  [`Λ(R)`], [`asc` → `seen`，由组号与首行得 `lo` `hi`],
  [`μ` `ν`], [Lean 中的循环，每轮调用上面的运算，行数不变即停；`μ` 到轮数上限时报错],
)

== allegory 运算 → kernel：power 与 list

*规则：去重与排序不隐式插入*，只在程序写了 `asc` `distinct` 处发生，程序的结果也不去重（同 q）。

- 折叠、聚合、`=`、`Λ`、读有序输入的 kernel 与 `μ` 的步骤需要 `Tab.Canonical` 的证明；拿不出时拒绝程序，提示 `distinct`。*这条是规则，代码里没有找到这个检查。*
- 现在的代码：`°`、算术、`cat` `snoc` `zip` `at` 保留原来的行；`∪` `∩` `−` `≫` `dom` `ran` `∋` `Λ` 的定义里含有 `canon`，结果已去重。
- 输入已有 `Tab.Canonical` 的证明时，`Λ` 与除法不再排序（`lamOf`、`ldivOf`）。

常用的几段：

#tbl(c-sem, (auto, 1fr), ([段], [做什么]),
  [`canon`], [`asc → seen → gather`：去重、升序],
  [格界], [把 `lo` `hi` 夹到 payload 内，宽不为负],
  [EXPAND(`w`)], [`scan` 前缀和 → `scatter` → `scan(max)` 向后填：每个输出行得到它的组与组内偏移],
  [where(`b`)], [`scan` 前缀和 → `scatter` → `gather`：`b = 1` 的位置，不排序],
)

#tbl(c-sem, (auto, 1fr), ([运算], [由哪些运算复合]),
  [`∋`], [格界 → EXPAND → `gather`],
  [`E(R)`、`setify`、`τ`], [`∋ ≫ R` 再 `Λ`；`Λ(∋)`；`Λ(𝟙)`],
  [`length`、`at(k)`], [宽 `hi − lo`；测 `k` 在格内再 `gather`],
  [`est(Q)`], [`G = ∋`，`Y` = 同一集合里按 `Q` 比输的对，结果 `G − ⟨G, G⟩ ≫ Y ≫ π₁`。比较集合内的全部对，代价是格宽的平方],
  [`front(Q)`], [同 `est`，只去掉严格输的，结果是 `Λ`],
  [`cat`、`snoc`、`cons`、`zip`], [EXPAND 后 `gather` 两侧的 payload，造新 payload],
  [`cons°` `snoc°` `cat°` `split(n)` `rsplit(n)`], [只算新的 `lo` `hi`，共享原 payload；`n` 超过长度时没有结果],
  [`sum`、`sums`], [分段 `scan(add)`，加坏步的测试；溢出报错并指出行],
  [`fold` `foldr`], [每轮拆下一个元素、跑一次步骤；轮数是最长格的长度],
  [`concat` `filter` `takewhile` `loop` `merge` `thinL`], [prelude 定义，各有一行，按 `fold` `foldr` 的轮次运行],
  [`distinct` `lastBy` `sumBy` `groups`], [键已成段时直接读段界（`sumBy` 再加分段 `scan`）；否则按定义：`Λ` 分组，组按首次出现编号],
  [`positions(p)`], [逐元素测试 → where → 每格的偏移],
  [`inits` `tails`], [`Λ(prefix)`；`Λ(cat°)` 取第二列],
  [`L(R)`（对每个元素）], [`R` 在这些元素上是函数时对 payload 一遍完成；否则按左折叠],
  [`x $ F`、浮点动词、`mix`], [`scan` map → 去掉没有像的行（`mix` 每个值都有像）；NaN 没有行],
  [`hylo(c, h)`], [先求可达节点 `μ`，再自底向上 `μ`；有环则报错],
  [`μX. F(X)`，`F` 对 `X` 线性], [semi-naive：每轮只读上一轮新增的行 `Δ`],
)

位置与宽度按有符号 `i64` 读，超过 $2^63$ 时报错，不截断。

== 已排序表上的 `rank` 与归并

`X = 10 30 50`，`T = 30 40 60`，跟踪 `T` 的 `40`：

```
40 {rank(X)} 2        // X 中小于 40 的行有 2 个；X[2] = 50 ≠ 40，所以 40 是新行，插在位置 2
```

- `rank(X) ≜ Λ(> X) length`，运行时是二分，不加 kernel。由它得到 `T ∩ X`、`T − X`，以及 `X ∪ T` 中每行的位置，`X` 不再排序。
- 用在 semi-naive 的 `μ` 与 `star` 的每一轮：$(m + 1024) · (⌈log_2 n⌉ + 2) ≤ n$ 时用归并（$n = |X|$，$m = |T|$），否则整体排序。两条路的结果相同，有定理。
- 已定、未做：两侧已 canonical 时 `∪` `−` 也走归并；`≫` 的一侧有序时用二分。
- 每轮仍写出整个 `X ∪ T`，所以一轮与 `n` 成正比。

== Rust 侧

#tbl(c-rs, (auto, 1fr), ([IO 导出（不是 kernel）], [做什么]),
  [`own_map` `own_head`], [mmap 一个列文件并检查 `Enc.WF`：块不越界、类型码、`u1` 的值、null 标志、布局；后者只读文件头],
  [`own_write` `own_write_one`], [写临时文件再 rename；后者写 `1` 的一侧，只有行数],
  [`csv_read` `csv_write`], [按声明的 schema 直接读成 foR 列；分块格式化写出],
)

`crate/` 恰好定义 `RELK.txt`（kernel、`stop`、`coc_encode`、`coc_decode`）与 `RELIO.txt`（IO）列出的 `qlean_*`，由 gate `syms` 检查。

= 分层（目录 = Lake library）

#tbl(c-syn, (auto, auto, auto, 1fr), ([层], [目录], [lib], [内容]),
  text(fill: c-sem)[core], [`Rel/Core/`], [RelCore], [`Core.Rel α β` 与它的定律：category、allegory、division、power],
  text(fill: c-run)[kernel], [`Rel/Kernel/` `Rel/KernelSpec/`], [RelKernel], [`Enc`（foR）、`@[extern]` kernel 与它们的 Lean body、kernel 引理、run-only linter],
  text(fill: c-run)[run-time], [`Rel/Run/`], [RelRun], [`Obj` `Tab` `Rel` `Known` `Tm` `Tm.gen`；只调用 `@[extern]` kernel],
  text(fill: c-syn)[证明与语言], [`Rel/` `Rel/Lang/`], [Rel], [`rep` 的定律、`Tm.den`、`Tm.gen_sound`、elaborator、prelude],
  text(fill: c-rs)[Rust], [`crate/`], [`relk`], [kernel 与 IO 导出],
)

= Gate

`make check` 是合并前的检查，目标列在 `Makefile` 的 `GATES_LIST`。run-only linter（§1.1）不是单独的 gate：`build` 绿即通过。

= 每个运算的归属

#tbl(c-syn, (auto, 1fr), ([归属], [运算]),
  [构造子], [§2 的表],
  [纯定义], [`×` `÷` `[R, S]` `E` `any` `all`（§9）],
  [定义 + fused 行], [`dom` `ran` `nil` `τ` `pull` `star` `setify` `est` `front` `foldI` `length` `sum` `flat` `cat` `snoc` `prefix` `suffix`
    `positions` `loop` `thinL` `merge` `iasc` `asc` `inits` `tails` `concat` `filter` `takewhile`；`distinct` `lastBy` `sumBy` `groups`（frame 库）；`μ(F)` 上的 `⦇h⦈`],
  [native 行], [`cons` `zip` `at` `splitAt` `rsplitAt` `elems` `bagify` `toList` `L`；`<` `≤` `succ`；`plus` `minus` `times` `div` `mod` `divide` `max` `min`；`sums`；`$` `ymd`；浮点运算；`mix`],
)

- *body 非单调的 `μ` `ν` 在 elaboration 时报错*：迭代可能振荡，没有可证的含义。
- *relator 是 `Core.Relator Obj.El` 的实例*，定律是它的字段，例 `powerRelator`；程序里的 `P(S)` 就是它的 `map`。`#rel_compile` 不另作 relator 检查。
- *定理的证明是 `calc`*，每步用 `rel_step` 引用定义或定律；缺的定律单独写成 point-free 引理，放进它所属结构的 Laws 模块。

= `μ(F)`：多项式函子的初始代数

数据类型是 `F` 的初始代数 `α : F(μ(F)) ⟶ μ(F)`：`F` 的每个 `+` 是一个构造子，`⦇[h₁,…,hₖ]⦈` 把每个构造子 `cᵢ` 换成 `hᵢ`。
例，`F = 1 + X`（自然数），`(+m) = ⦇m, succ⦈`，跟踪 `2`：

```
2 {α°} inr(1) {𝟙 + X} inr(m+1) {[m, succ]} m+2        // α° 拆开构造子，F(X) 在子节点上递归，代数合并
X = α° F(X) h   ⟺   X = ⦇h⦈                           // UP（universal property，泛性质）：⦇h⦈ 是唯一解
```

#tbl(c-syn, (auto, auto, auto, 1fr), ([数据类型], [函子 F], [初始代数 α], [例]),
  [Nat], [`1 + X`], [`[zero, succ]`], [`(+m) = ⦇m, succ⦈`；`⦇zero, succ ∪ 𝟙⦈` 是 `≥`],
  [snoc list], [`1 + X×A`], [`[nil, snoc]`], [`fold`：`⦇e,S⦈`],
  [cons list `[A]`], [`1 + A×X`], [`[nil, cons]`], [`foldr`：`⦇e,S⦈ʳ`],
  [非空 list `[A]⁺`], [`A + A×X`], [`α` 行], [`⦇w,S⦈ = toList fold1(w,S)`],
  [tip tree], [`A + X×X`], [`[tip, bin]`], [`⦇𝟙, plus⦈` 求叶的和],
  [node tree], [`1 + X×A×X`], [`[null, node]`], [],
  [forest], [`1 + A×X×X`], [`[nil, cons]`], [rose tree 是 `A ×` forest],
)

== 规则

#tbl(c-syn, (auto, 1fr), ([项], [规则]),
  [`PF`（polynomial functor）], [`PF ::= 1 | A | X | PF+PF | PF×PF`，没有基例的 `F` 被拒绝。`[ ]` 套着 `X` 不是 `PF`：
    可作 `hylo(c, h)` 的函子，不可取 `μ`],
  [声明], [函子是一个 `PF` 值，例 `tipF N`（`N + X×X`）；对象是它的不动点 `N.tipTree`，构造子是 `tip = inl α`、`bin = inr α`；`⦇h⦈` 是 `(PF.initial (tipF N)).fold h`。
    type functor 是 `T(R) ≜ ⦇G(R, 𝟙) α⦈`],
  [relator], [`Relator` 结构带四条定律：保持 `𝟙`、复合、单调、`°`。list、`×`、`+`、每个 `PF` 与它们的复合是实例；`E` 是 lax，不是],
  [成员 `∋ᶠ : F(X) ⟶ X`], [对 `PF` 归纳；lax natural：`F(R) ∋ᶠ ⊑ ∋ᶠ R`],
  [`⦇h⦈`], [是定义 `hylo(α°, h) = μX. α° F(X) h`],
  [泛性质], [`hyloUP`：`c ∋ᶠ` 良基时 `X = c F(X) h ⟺ X = hylo(c, h)`。`foldUP` `foldrUP` 是特例。`hyloInd` 是不需要良基的归纳],
  [数组], [`arr A` 同时是 cons 与 snoc 两个视图的初始代数，不另设 `μ(1 + A×X)`；`fold` `foldr` 是构造子，由定理等于对应的 `hylo`],
  [自然数], [计数是 `Obj.long`，前提 `0 ≤ n`；`take` `drop` 是 `split(n)` 的投影，不递归],
  [lax natural], [定理 `G₁(R) φ ⊑ φ G₂(R)`；成组的定律写成 Mathlib 的 `OplaxTrans`，例 `bagifyT`],
)

`F(R)` 按 `F` 的结构展开成已有的构造子，没有新的运行路径。例，`G(X) = 1 + X×A`，`R = {(1,7),(1,8)}`：

```
inr(1,a) {G(R)} inr(7,a)   以及   inr(8,a)            // R 有两个像，G(R) 就有两个像
G(R) = inl° inl ∪ inr° ⟨π₁R, π₂⟩ inr
```

== 一列树的布局

`μ(F)` 的一列与数组列同形：第 `i` 格 `[lo, hi)` 是共享节点行里的一段，即一棵树的 preorder。节点行 = 深度 `d` + 形状 `F(1)` 的列。
例，`F(X) = A + X×X`，`t = bin(bin(tip(3), tip(4)), tip(5))`：

```
i  tag  A  d        t {⦇𝟙, plus⦈} 12，自最深层向上：
0  bin  ·  0        层 2  节点 2 3    tip          值 3 4
1  bin  ·  1        层 1  节点 1 4    bin, tip     3 + 4 = 7；5
2  tip  3  2        层 0  节点 0      bin          7 + 5 = 12
3  tip  4  2
4  tip  5  1
```

- *含义就是存储*：`El(μ(F))` 是形状行的 list 加条件 `TreeOK`：欠的子树数从 1 起，每行减 1 再加它的子节点数，恰在末行到 0。
- *相等与次序*就是行表的相等与字典序，不看 `d`；所以树列可以用在 `=` `∪` `asc` `seen` 里，键同数组。
- *`d` 由形状决定*，存它是为了用一次 `asc` 分层；父向量 `p` 不存，只在检查与显示时算。
- *`d` 的正确性由产生者证明*，运行时只在读入文件时检查一次；不合则报错，写出节点与两个深度。
- `α°` 只写新的 `lo` `hi`；`α` 是 `cat` 加一行，要复制子树。

== `⦇h⦈` 的运行

#tbl(c-run, (auto, 1fr), ([步], [做什么]),
  [1 展开与分层], [格 → 节点行，按 `d` 做一次 `asc` + `seen`。一层里各节点的子节点在下一层连续，由前缀和直接得到，不需要 join],
  [2 自最深层向上], [每层用形状列与下一层的值拼出 `F(X)`，按 tag 取行，各自经过 `hᵢ`。轮数 = 最大深度 + 1],
  [3 取根], [层 0 的值按格号给回],
)

- 按层运行（`Tab.cataRounds`）是优化，由 `GenK.cata_sound` 绑定到 `hylo(α°, h)`；它不适用时走 `GenK.hylo` 的节点路径。
- 键上的 `hylo(c, h)`（子节点由关系给出）始终由 `GenK.hylo` 在键上运行，不先造树；有环则报错。
- `T(f)` 在 `f` 是函数时是 payload 列上的一遍 map；否则运行定义本身，结果行数可以是指数的。

== 边界

#tbl(c-run, (auto, 1fr), ([不在其中的值], [Rel 里用什么]),
  [`[ ]` 套着 `X` 的函子], [改写成多项式（rose tree 用 forest），或键上的 `hylo(c, h)`],
  [共享的图（DAG）、一般的图], [键关系 `Tab`],
  [无限或有环的值], [未设计，等有真实的使用],
  [集合、bag], [`𝒫B`：升序去重的数组；bag：升序的数组],
)

== F-代数在 Rel 中的对应

#tbl(c-syn, (auto, 1fr), ([F-代数的概念], [Rel 中]),
  [代数 `h : F(B) → B`], [任意关系，可以多值、可以部分],
  [余代数 `c : K → F(K)`], [代数的 converse，不是另一个概念],
  [同态], [两半：`F(X) h ⊑ α X ⟹ ⦇h⦈ ⊑ X`；`α X ⊑ F(X) h ⟹ X ⊑ ⦇h⦈`],
  [fusion], [`h g = F(g) k ⟹ ⦇h⦈ g = ⦇k⦈`；把 `=` 换成 `⊑` 或 `⊒` 仍成立],
  [自然变换], [lax natural：`F(R) φ ⊑ φ G(R)`；`R` 是函数时取等号],
)

= 沿函数的三个运算：`f*`、`∃_f`、`∀_f`

`f : A ⟶ B`；`P`、`Q` 是 coreflexive（即集合）。例，`f = dept`，`P` = 通过的行：

```
0 {f} a     1 {f} a     2 {f} b     3 {f} b          P = {1, 2, 3}     Q = {b}
2 ∈ f*(Q)        2 的 dept 是 b，在 Q 里
b ∈ ∃_f(P)       b 的某一行（2）通过
b ∈ ∀_f(P)       b 的每一行 2、3 都通过；a 不在：0 没有通过
```

#tbl(c-sem, (auto, auto, 1fr, auto), ([数学], [Core], [prelude 定义], [q]),
  [`f*(Q)`], [`pull`], [`pull(f, Q) ≜ dom(f Q)`], [`where f in Q`],
  [`∃_f(P)`], [`any`], [`any(f, P) ≜ ran(P f)`], [`any P by f`],
  [`∀_f(P)`], [`every`], [`all(f, P) ≜ ran(f) − ran((dom(f) − P) f)`], [`all P by f`],
)

`all = ran(f) ∩ every`：同 q，`all` 不含没有行的组；`every` 在这些组上空真，所以两者用两个名字。

#tbl(c-sem, (auto, 1fr, auto), ([定律], [陈述], [前提]),
  [`f* ⊣ ∀_f`], [`f*(X) ⊑ P ⟺ X ⊑ ∀_f(P)`：对组的断言化为对行的断言], [`f` 任意],
  [`∃_f ⊣ f*`], [`∃_f(P) ⊑ Q ⟺ P ⊑ f*(Q)`], [`f` simple，`P ⊑ dom f`],
  [Frobenius], [`∃_f(P ∩ f*(Q)) = ∃_f(P) ∩ Q`], [`f` simple],
  [复合], [`∃_{f≫g}(P) = ∃_g(∃_f(P))`；`(f≫g)*(Q) = f*(g*(Q))`], [任意],
  [Beck–Chevalley], [`g*(∃_f(P)) = ∃_{f≫g°}(P)`：谓词可以下推过 join，不用物化 join], [任意],
  [`∀` 与除法], [`all(f, P) = ran(f) ∩ (f \ (P f))`], [`P` coreflexive],
)

程序按写的运行，不自动改写：要用哪一边的形状，就写哪一边并引用定律。`all` 比除法的写法快约 1.5 倍（6 行数据上测得）。
