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
    #set text(8pt, fill: gray.darken(20%)); Rel 架构 #h(1fr) master cfbe4db · 2026-12-04 ],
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

// ───────────────────────────── title
*归档，不再维护。* 现行设计是 `rel-architecture.zh.typ`；这里是精简之前的全文（2026-12-21，bcad6ff），
保留决定的经过、commit、未取的选项、证明细节与测量。两份不一致时以现行设计为准。

#align(center)[
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[Rel 架构] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[从 allegory 语法，到语义映射，到最小 kernel] \
  #v(2pt) #text(9pt, fill: gray)[master cfbe4db · 2026-12-04]
]
#v(6pt)

// ───────────────────────────── overview diagram
#let bx(c, body) = (fill: soft(c), stroke: 1pt + c, corner-radius: 4pt, inset: 8pt)
#figure(
  diagram(spacing: (18mm, 14mm), node-stroke: 1pt, edge-stroke: 0.9pt, label-size: 8.5pt,
    node((0, 0), [`.rel` 源码], fill: luma(235), stroke: gray, corner-radius: 4pt),
    edge("-|>", [Parse / Elab]),
    node((1, 0), [*`Tm A B`* \ #text(8pt)[程序（语法树）]], ..bx(c-syn, none)),
    edge("-|>", [`Tm.gen`], label-side: left),
    node((3, 0), [*`Rel A B`* \ #text(8pt)[`tab` 有限表 ┃ `lazy` 等边界]], ..bx(c-run, none)),
    edge((1, 0), (2, 1), "-|>", [`⟦−⟧ρ`], label-side: right),
    edge((3, 0), (2, 1), "-|>", [`rep`], label-side: left),
    node((2, 1), [*`Core.Rel A.El B.El`* \ #text(8pt)[语义：谓词]], ..bx(c-sem, none)),
    node((4, 0), [*Rust `relk`* \ #text(8pt)[5 个 kernel]], ..bx(c-rs, none)),
    edge((3, 0), (4, 0), "<|-|>", stroke: c-rs, [`@[extern]`], label-side: left),
  ),
  caption: [#text(fill: c-syn)[程序] 与 #text(fill: c-run)[值] 映到同一个 #text(fill: c-sem)[关系]，三角形交换：
    `rep ∘ Tm.gen = ⟦−⟧`，由 `Tm.gen_sound` 证明（假设 `Tm.GenHyp`）。`Tm.gen` 是唯一的执行路径（§1.1）。],
)

// ───────────────────────────── glossary
#tbl(c-syn, (auto, auto, 1fr), ([名字], [全称], [是什么]),
  [`Tm A B`], [term], [程序本身：一个 allegory 表达式（语法树），类型是 arrow `A ⟶ B`],
  [`⟦t⟧ρ`], [`Tm.den`], [语义映射：把项 `t` 映到它的关系 `Core.Rel A.El B.El`（`A.El × B.El` 上的谓词）；`ρ` 给自由变量赋值],
  [`ρ`], [environment], [`Val := Nat → (A B : Obj) → Core.Rel A.El B.El`：给自由变量 `var k` 指定关系；编号不带类型，所以 `ρ k A B` 按 `var k : Tm A B` 自己的类型查。`μ` `ν` `hylo` 绑定变量时扩展它：`⟦μ k b⟧ρ = lfp (X ↦ ⟦b⟧(ρ[k ↦ X]))`；闭项从 `Val.empty` 开始],
  [`η`], [code environment], [代码侧的 `ρ`：给同一批变量可执行的值；`Tm.gen_sound` 的前提 `Sound η ρ` = 每个变量 `rep (η k) = ρ k`],
)

// ───────────────────────────── 3
= 类型与运行时关系：`Obj`、`Rel A B`、`Tm.gen`

```
inductive Obj                           -- 类型的代码；A B 都是 Obj
  | atom (t : Atom)                     -- u1 char i8 i16 i32 i64 f32 f64 sym（目标：从 QAtomicType 收窄，见 §4.3）
  | prod (a b : Obj)                    -- 积：多列
  | sum  (a b : Obj)                    -- 和：tag 列 + 两个 n 行可空的 summand 列（不拥有的行为 null）；1+atom 是一列，null 在带内（§4 foR）
  | arr  (b : Obj)                      -- 数组：元素是 b 的数组，阶与重数是值的一部分；lo、hi 指向平坦的 payload
  | nonEmpty   (b : Obj)                      -- 2026-12-02 设计：L⁺(b)，同 arr 的列，El = {l : List b.El // l ≠ []}；写作 `b.L⁺`（owner 2026-12-15 G）
  | vec  (n : ℕ) (b : Obj)              -- owner 2026-12-15 D：B&dM 的 N，n 元组；同 arr 的列，El = {l : List b.El // l.length = n}；写作 `b.N n`（owner 2026-12-15 U）
                                            -- N 上无新 kernel：`N(R)` 是 arr 的 map 行（Relator 实例 `vecRelator`）；`zip′`（`zipN`，`zip` 行）`setify = Λ(∋)`（`setifyN`）`cp = Λ(F(𝟙,∋))` 为 prelude 定义；程序专用的 `up` `down` `moves = Λ(up ∪ 𝟙 ∪ down)` 在 `ListFixCalc`；
                                            -- `trans : (A.N).P ⟶ (A.P).N ≜ elems ≫ ⦇N(τ), zip′ ≫ N(insert)⦈`（L⁺ 上的 fold1，owner 2026-12-15 R）；moves trans zip setify 是 `laxNat` 实例
  | one                                 -- 终对象 1（决定 M）：只有一个值，不存任何列；`obj 1 = {∗}` 这类单元素对象都是它

Obj.El : Obj → Type                     -- 解码：atom ↦ 原子的 Lean 类型，prod ↦ ×，arr ↦ List，sum ↦ ⊕，one ↦ Unit

structure Known (A B : Obj) where
  dom : Option (Σ n, Vals A n)          -- 已知的定义域 K
  ran : Option (Σ n, Vals B n)          -- 已知的值域 L
  pairs : Option (Tab A B) := none      -- 上下文要与结果求交的表 P：结果只需在 P 的对上正确

inductive Rel (A B : Obj)
  | tab  (t : Except String (Tab A B))            -- 两列等长数组；error = 失败及其消息（原 CRel 的 ok = false），一路到 check、print
  | lazy (f : Known A B → Rel A B)                -- 边界够了返回 tab，不够返回 lazy 等更多边界
  | bits (g w o x ra y rc)                        -- ✅ f1d2884（原：草稿，待审）g·w 位的 u1 位矩阵 o，行值 x[ra[a]]、列值 y[rc[c]]；读成行即 Tab.ofBits

Tm.gen η t : Rel A B                              -- 运行路径（Rel/Run/Lang/TmGen.lean）
Tm.gen_sound : t.GenHyp η.sh.Shares → Sound η ρ → K.WF → (t.gen η).Reps K (⟦t⟧ρ)
```

#grid(columns: (1fr, 1fr), gutter: 8pt,
  card(c-run, [为什么是 `lazy`])[`succ`、`arith`、`leq`、`⊤` 是无限关系，只能在边界已知后求值；
    它们和有限表一样是 `Rel` 的值，不是编译器的特例。复合时自动传播：`tab ≫ lazy` 把左表的值域作为 `dom` 交给右边。
    例外（owner 12-17，R、T）：右边是函数或 coreflexive（`arith`、`succ`、`π₁ π₂`、`𝟙`、`Λ`、谓词）时可在与行对齐、含重复的 `dom` 上逐行求值，`r ≫ f` 保留 `r` 的 key、逐行映射 `r` 的值，由定理连到复合；不加 kernel。],
  card(c-run, [闭项只算一次 ✅ 9568571，`GenK.memo_sound`（原：草稿，待审）])[闭项的值不随上下文变：由下面的 `rep (f ⟨K, L⟩) = K ≫ R ≫ L`，取空边界得 `rep (f {}) = R`。
    所以一个不需要边界的闭项（有限：旧记号 `Tm.dem = false`）在共享常量处求值一次，存成 `force` 后的值（`tab` 或 `bits`）（`GenK.memo`）；
    需要边界的闭项（`𝟙`、`≤`、`⊤` 等无限关系）仍是 `lazy`，在每个上下文里按边界求值。否则一个闭的 `lazy` 值在 `fold` 的每一轮重算。
    开项（读变量的部分）不共享，但每次绑定只算一次：定义的实参与 `where` 项经 `call`/`arg` 绑定，体读多少次都不重算；体只读一次的参数不绑定，使用处是展开（规则 L）。],
  card(c-run, [需要几侧边界])[`succ`（函数）：`dom` 已知即返回 `tab`。`leq`：`Λ(leq)(3) = {3,4,…}` 无限，
    `dom` 与 `ran` 都已知才返回 `tab (K ≫ leq ≫ L)`。`⊤`：`K × L`。],
  card(c-run, [对的需求 `pairs`])[`T ∩ R`、`T − R` 把 `T` 自己作为 `pairs` 交给 `R`：`rep (f ⟨K, L, P⟩) ∩ P = (K ≫ R ≫ L) ∩ P`。
    `≤ <`（经 `°` 得 `≥ >`，经 `∪` 往下传）用它：只在 `P` 的 n 对上逐对比较再选行，不做 `K × L` 的 cross。
    `𝟙`、`succ`、`arith`、`π₁ π₂`、`Λ` 是函数或 coreflexive，结果行数已是 `|K|`，不看 `pairs`；`⊤` 可以用（`P` 切到 `V`）✅ 588a4cd（原：尚未用）。
    没有表可求交的比较（`P ≤ P`）仍做 cross，超过 `crossMax` 对时 `Vals.cross` 返回 error 而不是 abort。],
)

- 删除的类型：`CRel`（`ok` 并入 `tab` 的 `Option`）、`Fn`、`Dem`（定义域就是 `Known.dom`）、`Den`（直接写 `Core.Rel`）。
- `Obj` 是可检查的数据，编译器按它分派（`Vals A n` 几列、哪个宽度的 kernel）；Lean 的 `Type` 不能模式匹配，所以程序用 `Obj`、数学用 `.El`。
- `Tab` 是三字段结构 `{n, key, val}`（原来的 `Rel k v`），内容和 `Σ n, Vals A n × Vals B n` 相同，留名字是因为字段名 `.n .key .val` 被两千多处使用。
- 新的组合子加 `Known` 的字段，不加 `Rel` 的构造子。
- 「表已是 canonical」（按 `(key, val)` 升序、无重复）不放进 `Known`（它向下传边界，而这个事实从产生表的一步向上传），
  也不加成 `Tab` 的第四个字段（`⟨n, key, val⟩` 处处要改）：它是证明 `Tab.Canonical r`：`r` 的行按 `(key, val)` 严格升序（即有序且无重复），是行上的谓词，
  不是编码上的等式（2026-12-13 owner 决定 U：原定义 `∃ U, U.canon = .ok r` 要求 `canon` 连 foR 分块都复现，
  保持性定理证不出），在调用处静态决定。一个先 `canon` 输入的运算有 `…Of` 形式，直接取已 canonical 的表。例：`E(R)` 的 `mem X ≫ R`
  是 `≫` 的结果，最后一步已是 `canon`（`comp_canon`），所以 `E` 调 `lamOf` 而不是 `lam`，少一次 `asc → seen → gather`；
  `setify` 的 `mem X` 同理（`mem_canonical`）。
- 例外 `bits` ✅ f1d2884（原：草稿，待审）：中间结果留作位矩阵，交给下一个选位矩阵的运算，不展开成行。`Known` 只向下传边界，
  不能把矩阵交回上层；`tab` 存的是行；`lazy` 是不透明的函数，所以加一个构造子。`rep (bits ..) = rep (tab (Tab.ofBits ..))`；
  任何不认识它的运算先 `runE` 读成 `tab`。

#card(c-sem, [`rep` 与 `Tm.gen`])[
  `rep (tab (some t))` = 表读成的谓词；`rep (lazy f) = R` ⇔ 对任意 `K`、`L`，`rep (f ⟨K, L⟩) = K ≫ R ≫ L`（缺的一侧取 `𝟙`）。\
  `Tm.gen η t : Rel A B` 是运行的代码，`Tm.gen_sound` 是单独的定理：在 `Tm.GenHyp`、`Sound η ρ` 与 `K.WF` 下
  `(t.gen η).Reps K ⟦t⟧ρ`；每个节点的 `GenK.*_sound` 引理是它的一支。设计仍是方案 A（owner 2026-11-25「程序与证明连在一起」）：
  运行路径的返回类型带规格 `{r : Rel A B // rep r = ⟦t⟧ρ}`，证明在编译时擦掉；今天代码里是 `Tm.gen` 加单独的 `Tm.gen_sound`。
  `Tm.gap` 已删 ✅ f30d670（原：前提是 gap 全部清零（见 §7 TODO））；现有的 `Tm.gen` + `Tm.gen_sound`（假设 `Tm.GenHyp`）保留。]

#card(c-rs, [Lean 证明不到的边界])[
  证明连到 Lean 定义为止。`@[extern]` kernel 的 Rust 实现只由 `decide`（kernel 中用 Lean body 算）与 `#guard`
  （运行编译后的 Rust）成对测试；Lean 编译器本身是信任基。kernel 越少，这条只有测试的边界越窄。
  读入侧也在这条边界内：文件字节读成表（`own_map` 的 `own::check`、`csv_read`）没有 Lean 模型能证明「读到的表就是文件的含义」，
  写出的文件能读回（往返律）同样只有测试。
  `ownMap` 的返回类型带 `Enc.WF t n e`（§1.1）：这个证明在 Lean 里由 body 判定，运行时成立与否取决于 Rust `own::check`
  是否查全了 `Enc.WF`（类型码、`u1` 子句、带 null 标志的块里有 null、`coc_std` 布局），所以它也在这条边界内。
  分配失败也在这条边界内：Lean body 没有分配失败，所以类型是 `Except` 的 kernel 在 Rust 侧可以返回
  `"<kernel>: cannot allocate <bytes> bytes for <what>"`，而它的 Lean body 在同一输入上是 `.ok`；`_ = .ok _` 的定理
  说的是 body。类型是纯的 extern（`Coc.encode`）与 Lean 运行时自己的分配（答案数组）失败时带消息停止。]

区间列（owner Z，2026-12-17）：payload 是 `Arr.pos`（`Enc.pos`）的格列是区间列，格 `[lo, hi)` 装 `lo … hi-1`。Run 可对每个
`arr long` payload 测 `Enc.isPos`（O(1)，run-only 放行）；比较的各侧都是 `.pos` 时，`≫`（`comp1`）、`nub`/`canon`/`dom`/`ran` 与
`concat` 按 `(lo, hi)` 比较一格，空格一律记作 `(0, 0)`（`Tab.spanKey_iff`：相等与 `Obj.lt` 序都与按内容的一致），拼接时直接接
`lo`/`hi`，不平移、不复制 payload。产生者：runs 上的 `groups`、`splitAt`/`rsplitAt`、gather；没有 kernel 扫 payload。

== run-only：运行路径只调用 `@[extern]` kernel

设计（owner 2026-12-04，决定 K T Q A 与 K1–K3）；已实现，由 `Rel/Kernel/RunOnly.lean` 的 linter 在 elaboration 时检查。
plan 侧（`Lang/Plan`、`EmitC`、`Abi`、`relc`、`rel-native` 与 plan 的证明）已于 cfbe4db 删除；程序只经 `Tm.gen` →
`Tab.*` `Vals.*` `GenK.*` 运行（K）。

#tbl(c-run, (auto, 1fr), ([规则], [内容]),
  [可调用什么（Q）], [Run 从 `Rel/Kernel` 只调用 `@[extern]` def：§4.4 的 5 个 kernel 与融合 `bitrows`，编解码 `Coc.encode` `Coc.decode`，
    IO 导出（§4.8）。kernel 仍是 5 个加 `bitrows`；`@[extern]` 是可调用的必要条件，不是 kernel 的定义。不加新的 Rust kernel（A）。],
  [linter（T）], [`Rel/Kernel/RunOnly.lean`（只 import `Lean`，属 `RelKernel`），由定义 `Enc` 的 `Rel/Kernel/Value.lean` 以
    `public import` 带入，所以能写出 `Enc` 的模块都已加载它；只检查主模块名以 `Rel.Run` 开头的模块，`logError` 使文件不能 elaborate。],
  [拒绝什么], [一个可执行 decl 的值（读环境里的 `Expr` 常量，证明与类型整棵跳过，`match_n` 等编译器辅助 def 递归走进去、记在用户写的名字上）到达：
    `Enc.foR`；`Enc` 的 `casesOn` `rec` `recOn` `ctorIdx` `ctorElim` `noConfusion` 与 `foR.elim` `pos.elim`；`unsafeCast`；
    `Rel.Kernel*`/`Rel.KernelSpec*` 里一个非 extern 的 def，名字在 `Rel.Column` 之下或类型里有 `Enc`/`ByteArray`（读或写 coc 格式）。
    `Enc.pos` 允许；`Enc.WF`、`hasNul` 作为命题允许。],
  [不检查], [theorem；`noncomputable` def（规范，编译器已拒绝任何可执行 def 调用它）；带 `@[run_legacy]` 的 def。],
  [永久放行], [只打包 Lean 自己的稠密数据、不碰 coc 格式的 `Column.pushBits` `Kernel.packOf` `Column.packIds` `Column.bitsAt`
    `Column.bitAt` `Column.bitsOf` `Column.ones`；只读 tag 的 `Enc.isPos`（O(1)，下面的区间列）与只查字面量入口 foR 布局元数据、不解码的
    `Kernel.foROk`（owner 2026-12-17）；表在 linter 模块里，`Rel/RepChecks` 的 `#guard` 查每个名字都在环境中。],
  [临时 allowlist], [`@[run_legacy]`（`registerTagAttribute`）。用 attribute 而非文本文件：删掉它，该模块必然重建并重新受检。
    最后一步删掉注册，残留的 `@[run_legacy]` 即编译错误。],
)

报错文本（指向本节）：

````
run-only: `Rel.Opt.concat` runs `Rel.Kernel.foROk` (through [Rel.Opt.concat.match_1]): a non-extern def of
Rel.Kernel.Scatter that reads or builds a column. A Run module calls only the @[extern] kernels: read a column with
kgather/kscan, build one with Coc.encode, or state the def `noncomputable` if it is a specification no program
runs. See doc/rel-architecture.zh.typ, section run-only.
````

#tbl(c-run, (auto, 1fr), ([运行路径要做的事], [run-only 下的写法]),
  [读一个元素], [`Arr.get` `Opt.get` `Opt.isNul` 是 `noncomputable` 规范，theorem 引用它们，body 不变。运行时 `Arr.read x i` =
    `kgather` 一个 1 行索引列 + `Coc.decode`，由 `Arr.read_sound : x.read i = .ok v → v = x.get i` 连到规范；`Opt.read` 另用
    `kscan .null` 的折叠结果判 null。每次 3–4 次 kernel 调用，只用在每次调用读一个元素处。],
  [造一列], [`Coc.encode … : Enc`（K1）是 Run 唯一的写出端；字面量 = 稠密 8 字节 word 经 `Coc.encode`。`Kernel.wordsFoR` 改成 `@[reducible]`、body 即 `Coc.encode`，只留在 kernel body 与定理里，Run 调用它会被拒绝。],
  [入口校验], [逐行谓词 `Fin n → Bool` 改成 `Arr .u1 n` 掩码（`colMap`、`kscan .null`、与常数列比较），违规行 = `whereCol n bad`；
    个数为 0 即通过，否则对第一个位置 `Arr.read` 一次写报错。原 def 留作 `noncomputable` 规范，配「kernel 检查通过 ⇒ 规范成立」。],
  [值相等 `encEq`], [元素相等：`kscan .eq` 逐行比较，单段 `kscan .and` 折叠结果为 1，null 标记另比一次 `kscan .null` 掩码；不比字节。],
  [文件], [`ownMap (path) (t) : IO ((n : USize) × {e : Enc // Enc.WF t n e})`、`ownWrite (path) (code) (count) (e : @& Enc)`（K3，§4.8）：
    Run 不拆、不装 `Enc`。],
  [整列 decode（owner 认可的两处例外）], [C：`fix F` 列的树形与深度校验在入口把列整列 `Coc.decode` 一次，在 Lean 数组上逐节点走，因为树小。
    E：出口（`Tab.toList`、`Arr.toList` 经 `@[implemented_by]`；`Expand` 把字面量写回源码）每列 `Coc.decode` 一次，因为那就是把列交给 Lean。],
)


// ───────────────────────────── 1
= 语法：allegory 的项 `Tm : Obj → Obj → Type`

- 前端：`rel_module` 里的 Lean 定义；`#rel_compile` 把每个定义读成 `Tm`（`Elab`）→ `Expand`（elaboration 时编号 `share`、产出代码、证明 den）。`rel_program` 命令与它的文本语法已删除（GEN-G2）。
- 语句 `input x : A ⟶ B from "路径"` / `output x to "路径"`（后接 `csv` 为 CSV，否则为 mmap 表目录；路径就是语句里的字面量）
  不是 `Tm` 的构造子：`input` 声明一个只有类型的名字，是后续语句里程序层的 `var`；`output` 指名一个定义或 `input`。下表「绑定 / 复用」一行不变。
  key 是位置（不落盘）当且仅当 key 对象是存为 `.long` 的数对象；其它 key 对象都是 key 列。CSV 的列按对象结构展开，
  `1+S` 是 `S` 每列一个可空列（`dataframe-design` F6 的落盘一条）；内存里 `1+atom` 是一列，null 是带标志块内的残差 0（块基 = min−1，§4 foR）。
- 字面量 `{(a,b),…}` 里的一个词按它所在对象的 atom 读成存储字（`Elab.wordAt`）：整数 `3` `-3`；浮点 `2.5` `1e-3`
  （按 Lean 的浮点字面量读）；`date` 上也可写 q 的日期 `2024.01.15`，`datetime` 上写 q 的时间
  `2024.01.15D12:30:00.5`（小数 1–9 位）。日期、时间是一个词（中间无空格），值是 1970-01-01 起的天数、纳秒数（公历外推，
  年份 0001–9999），由 CSV 的读法 `Db.Csv.ymd`、`Db.Csv.stamp` 以 `.` 为日期分隔符读出（`Elab.qForm`）。词不在该 atom
  里（不存在的日子如 `2024.02.30`、超出 atom 范围、写在别的 atom 的对象上）时 elaboration 报错，写出这个词、对象和 atom。
- 文本 `"TK, main"` 是 Lean 的字符串字面量（转义按 Lean：`\"` `\\` `\n` `\t` `\xHH` 等），即它的 UTF-8 字节组成的数组：
  每个字节是 `char` 上的一个词（q 的写法 `"a"`、`"\ooo"`，`Tup.ofText`、`Elab.qForm`），所以只在元素对象是 `char` 的
  `[C]` 上成立，不是另一种机制。
- 字面量的对象：唯一持有它的词的已声明对象；多个对象都持有时，取其中每个作用在该位置上的数值运算（行的 `num`、`succ`、
  算术、`≤`、`<`）都接受的那一个（`Elab.settleLit`，`Pre.nums`），检查的两边一起定。`where` 里输入的表按该输入声明的类型读。
  没有任何已声明 object 装得下的整数字面量，落到一个不列名的 number object（读作 `.long`，与 `at(k)` 相同）。
- 签名里的类型变量是大写拉丁字母（`A` `B` `X'`，一个大写字母加撇号或下标数字），与 `obj NE(A, X)` 的参数、书上 `trans : NPA ← PNA` 同一种名字。大写名在 elaborator 的环境里有同名 `obj` 时是对象，否则是类型变量；由环境判定，与名字长度和写法无关。小写希腊字母写在类型位置报错 `type variables are upper-case (A, B, …); α is the initial-algebra constructor`：`α` 只是初始代数构造子 `Op.alpha`（项位置）。 list 的 relator 写作 `L(R)`（书上的 type functor `list`），所以程序自己的基函子可以叫 `F`（`obj F(A, X) = A + (A×X)`）。
- 泛型定义（类型里有对象变量 `A`）的体里可以写它的对象变量（`x $ A`）。数动词（`succ` `arith` `≤` `<`、带 `num`
  约束的 row 如 `sqrt`）与 `$` 的合法性（`numObj`、`castOK`，合起来是 `Elab.numCheck`；它读的数对象表 `Pre.numsAt` 与 `settleLit` 是同一份）在对象变量上不在定义处判定，
  而是记下、在每次使用时判定：
  - 定义处先把每个变量当 `.long` 建一次常量（`Expand.once`）；建不成时，把变量上的这些检查留给使用
    （`ObjInfo.deferred`）再建一次，只作判定、不产出代码：建得成则定义合法、没有常量，否则报原错误。
  - 没有常量的定义、或常量对某变量不泛型（在 `.long` 上建）而调用给了别的对象时，调用就是定义在调用处对象上的展开
    （单态化，`Pre.call` 的 `alt`），`numCheck` 在具体对象上运行；所以 `GenSound` 的 `rowOK` 只面对具体 atom，不变。
  - 使用解出变量的对象后，`mkDef` 在展开上先跑 `numCheck`，报错写出调用、变量和它得到的对象：
    `` `avg` at this call, where φ is N: divide on N: … ``（`Rel/Lang/TestGenericNum.lean`）。
- 定义的体留下的、类型与参数都够不到的开放对象（`length $ F` 里 `length` 的 ℕ），按 let 泛化成该定义的隐式对象变量
  `n#i`（`Elab.generalise`，`mkDef` 的每次使用与无参定义都经过它）：没有使用能确定它，所以每次使用都取常量建变量时的
  对象 `.long`（未声明名字的 `objOf`），数检查照常在它上面跑（`numObj`、`numCheck`）；prelude 文本（`length`、`sum`）里的字面量 `0` 在 `n#i` 上同样按 `.long` 读（`code` 与 `objOf` 同一条规则）。字面量与 `nil` 的开放对象仍归
  `settleOpen`；`check` 不是定义，其中仍开放的对象照旧报错。
- 对象 `⟨θ ↦ A⟩`（`OExp.each`）是对象 `A` 在有限对象 `θ` 每个元素处各一份，布局同 `Schema.objAt`；`θ` 可以是对象变量，
  它的元素在每次使用处读（`Elab.eachWords`，经 `ObjInfo.words`），所以体或类型里有对 `vs` 中变量的 `⟨θ ↦ …⟩` 的定义
  没有常量（`Expand.once`），每次使用是它在调用处对象上的展开，与上一条的单态化同一条路；`prims` 的签名里没有它
  （`TmGen` 的 `#guard`），所以没有行在它上面读。库定义 `getDummies(c, x) : ν ⟶ ⟨θ ↦ 1+1⟩` 对 `θ` 泛型。
- 泛型定义体里的数字面量（整数与浮点，`Elab.numParts` 读得出的词）先是开放对象（`Elab.litTy`），上下文可把它定在对象
  变量上（`⟨a, {(∗,0.5)}⟩plus` 里的 φ）；`numCheck` 在每次使用解出的对象上按该对象的 atom 读它的词（`litCol`），读不出
  就在该使用处报错：`` `inc` at this call, where φ is N: '0.5' is not an element of N, an object of i64 ``。
  体里写的字面量、其开放对象没有使用够得到的，在定义可见的已声明对象里定（`mkDef` 调 `settleLit`），不看调用方的对象。
  调用的实参里仍有 `settleOpen` 才定的对象（字面量的、`nil` 的源）时，不在此时选形式（closed、on demand、tested），
  调用的含义就是展开（`Expand.callDef`），但代码不复制实参：定义体只 elaborate 一次、只存一份，存在程序的表里（共享表的推广：表项是体及其参数，闭部分是无参数的表项），
  每个参数是它自己的变量；`call` 以键 `(c, os)` 指名表项、不带体，所以项是 DAG（owner 决定 R，2026-12-21：带体时
  TestFrameQuery `a1` 的 plan 路径有 28,393 个 `call` 节点、build 上 12 个，`prog.a1.den` 在 kernel 里 36 s）；调用处得到 `call`，实参经 `arg` 各算一次、由 `Code.args` 绑定（`Elab.callOf`、`Pre.callE`）；`where x ≜ e` 同样是一个参数的
  `call`，`e` 为其实参（体里其它在作用域内的名字也作为参数传入，因为 `call` 的体只读自己的参数）。`build` 先建这个
  `call`，建不成（体要整读某参数、实参只能按对测试）时退回展开；分析（`numCheck`、`settleOpen`、极性）读展开。
  规则 L：体把每个参数至多读一次（`Tm.uses`，位于 `fold` `foldr` `μ` `ν` `hylo` 之下的读记 2）时，使用处就是展开，不建 `call`，
  因为复制实参不重算任何东西（`doc/finished/def-call-cite.zh.typ`）；零元定义的 `call` 是共享槽，不受影响。

#tbl(c-syn, (auto, 1fr), ([组], [构造子]),
  [allegory], [`id` `comp` `conv` `meet` `join` `zero` `top`；`dom` `ran` 是定义（`Tm.dom` `Tm.ran`，造 `.arg (.prim r) R`，含义 `Tm.dom_den` `Tm.ran_den`），行 `dom` `ran`（`domRow` `ranRow`，互为 `conv`）是它们的 fused 行],
  [division allegory], [`ldiv` `rdiv`；symmetric division 不是构造子，是定义 `R/S ∩ (S/R)°`（`Pre.symDiv`，含义 `Tm.symDiv_den`），表层写作中缀 `R ÷ S`（`Bin.table`，与 `/` 同一优先级、左结合）],
  [Boolean（有补）], [`diff`：需要补，不属于一般 allegory],
  [product / sum], [`outl` `outr` `pair` `inl` `inr`；n 元积对象 `A₁×…×Aₙ`（schema 的对象）与构造子 `π(k)`（表层按列名写 `.sym`；`col S "sym"` 即 `π(k)`）：取第 k 列是一个节点，不是 `outl`/`outr` 链；含义由定理等于该链，二元积的定律照用；运行时 `π(k)` 取第 k 个值列、`⟨π(a), π(b)⟩` 选列，不读不写数据（owner 决定 D，2026-12-13：`outl ≫ outl ≫ outr` 不可读，且逐节点执行使 tick `proj` 1e7 行 9 s，q 0 ms）；`prod` → 定义；`inl` `inr` 由行升为构造子，行 `inl°` `inr°` 删除；`[R,S]` 已是定义 `Pre.junc`（`inl° ≫ R ∪ inr° ≫ S`）],
  [power], [`lam`（`R÷∋` 的内部构造子）与 `mem`（`∋`）；表层原语 `Λ(R) : A ⟶ 𝒫B` 表示幂转置（AOP 的 `Λ`），等于 `(𝟙÷∋)E(R)`，`(𝟙÷∋)` 将一个值映为单元素集合；`𝒫B` 是对象（`A.P`），其含义是商类型（Mathlib `Finset`），存储是升序去重数组，只在 kernel 与 `Den` 中可见；格只在建立时排序一次，此后升序是存储不变量（owner 决定 Z = L3 + M2，2026-12-15；原 L2：任意次序）；`setify ≜ Λ(∋) : [B] ⟶ 𝒫B`，`elems : 𝒫B ⟶ [B]` 取升序数组，是唯一要排序的地方（P7 改定 R，2026-12-12）；`E` 保留为原语，定义为 `E(R) ≜ (∋R)÷∋`；`nil` `est` `front` 是定义（`Tm.nil` `Tm.est` `Tm.front`）+ fused 行（`nilRow` `estRow` `frontRow`）；`at` 是 native 二元行 `[B]×ℕ ⟶ B`（`indexRow`；写作 `at(k)` 的是 `⟨𝟙, ⊤{k}⟩ at`），不再有构造子 `atPos`],
  [数据], [`val R` `uni U`；`succ` `arith` 等 atom 运算是行（`succRow` `arithRow`；`mix` `$`、浮点运算、`at` 同）；`<` `≤`（带 universe `U`）在有序 atom 上是行 `cmpRelRow`（`dem := bounds`，`GenK.cmpRel`），在其它 object 上是 `Tm.cmpDef c U`（`Tm.cmpDef_den`；`c` 是 prelude 的 `lt` `le`，`Pre.lt` 的 `df` 字段，已定 9），测试行 `le` `lt`（`cmpRow`）是它的定义 `Tm.cmpDef` 里的一块（`Tm.cmpDef_lt_den`），也是 prelude 定义 `lt` `le` 的 fused 行：`num` 是有序 atom，`native := floatAtoms`，整数存储的 atom 上由 `Tm.ltDef_den`、`Tm.leDef_den` 绑定，其余 object 上运行文本（已定 8）；`iasc(c)`（q 的 `iasc`）是 prelude 定义 `iasc(c) ≜ asc(ran(⟨c,𝟙⟩))π₂`：给 (值, 位置) 对编号，再取位置，位置按 `(c j, j)` 的字典序稳定排列，没有参数 `N`（owner 决定 G，2026-12-21；同 `doc/dataframe-design.zh.typ` 的编号表）；旧式 `(dom(c) Λ(⟨c,𝟙⟩ <° ⟨c,𝟙⟩°) elems length)°` 是 `c` 为函数（`c° ≫ c ⊑ 𝟙`）时成立的刻画定理；`asc(c) ≜ iasc(c) c` 是 q 的 `asc`（`7 3 7 ↦ 3 7 7`）；`iasc` 由定理 `iasc_asc` 绑定到行 `iasc`（`iascRow`；键是位置时一次 `kasc`，`Tab.iascPos`）。行 `asc`（`ascRow`，`dom P` 的集合编号）不占名字：coreflexive 的 `S`（`S ⊑ 𝟙`，如 `dom` `ran` `pull` 的结果）上 `asc(S)` 编译为它，由定律 `iascCorefl : iasc(S) S = ascRow(S)` 绑定（`Tm.Corefl` 判定，`Tm.ascGen` 一处规则；IASC8/9）],
  [递归], [`mu` `nu` `fold`（`⦇e,S⦈`，代数 `[nil, snoc]` 上的 catamorphism：左折叠，步骤读 `(acc, x)`，从下标 0 向上；尽量从左到右读，程序的含义需要时才用从右到左读的 `foldr`（`⦇e,S⦈ʳ`，步骤读 `(x, acc)`，如 `thinL`）；输出数组只用 `snoc` 在末尾追加构造，从不在前面插入） `fold1`（数组上的非空右折叠；`[A]⁺ = μ(A+A×X)` 上的 `⦇w,S⦈ = ⦇[w,S]⦈` elaborate 为 `toList fold1(w,S)`，`toList` 直接共享数组列，2026-12-02） `hylo`（`μX. c ≫ G(X) ≫ S`；`μ(F)` 上的 `⦇h⦈ ≜ hylo(α°, h)` 按层运行，不适用时走节点路径，§8.7 ✅ 986fbaa、1f3a255）；`foldI` → 定义 + fused 行],
  [绑定 / 复用], [`var` `arg` `call`（带逆常量 `cv : Option Name`，`own` `callCv` 已删；闭部分的共享槽是零元 `call`，`share` 已删）],
  [库原语], [`prim r`：`prims` 表的一行（`inits` `tails` `prefix` `concat` `zip` …；`asc` `seen` 是 kernel，行 `asc` 是 coreflexive 实参上 prelude `asc` 的 fused 行（`iascCorefl`）），在某个类型上实例化，参数由 `arg` 给出],
  [三层], [上面只列 `Tm` 的构造子（今天 28 个 ✅ 66ca7d9 c0f68ea（原：今天 30 个，目标 28 个：再删 `leq` `lt`））。其余运算在另两层：prelude 里的一条 point-free 定义；`prims` 的一行，是某条定义的快速实现并由定理 `行.den = 定义.den` 绑定（fused 行），或不可定义的 native 行。判定规则见 `doc/finished/tm-minimal-design.zh.typ` §1.2],
)

#card(c-syn, [改写引理（原 `Tm.Ax`）])[category 律、`°°`、`(RS)° = S°R°`、分配律、`𝟘`、`μ`/`ν` 展开（`ν = S ∩ b[ν]`）：每条写成 `⟦lhs⟧ρ = ⟦rhs⟧ρ`，由 `Rel/Core/` 中 `Core.Rel` 的定理证明；改写 `t₁` 为 `t₂` 只需 `⟦t₁⟧ρ = ⟦t₂⟧ρ`。Rel 只在 `Rel(Set)` 上运行，所以 `Tm.Le`、`Syn`、`Hom.den` 去掉。]

== fused 行的定义文本在 prelude（B10c 设计）

一条规则：行的定义是 prelude 里的一条 `≜`，用语言已有的形式写出，行以 `Prim.prelude` 指名它；不为它加语法、不加类型标注、不加构造子。
先例后式，`[5 7]` 经 `length` 的定义走一遍：

```
length : [A] ⟶ B ≜ ⦇{(∗,0)}, π₁ succ⦈
∗ {{(∗,0)}} 0      (0,5) {π₁ succ} 1      (1,7) {π₁ succ} 2      所以 [5 7] {length} 2     // 行 length 读 hi − lo = 2
```

#tbl(c-syn, (auto, 1.2fr, 1.2fr, 1fr), ([决定], [规则], [理由], [例]),
  [1 fold 的初值], [初值是关系 `1 ⟶ V`；数就是已有的关系字面量 `{(∗,0)}`。不加语法。它在泛型定义体里先是开放对象、由上下文定在对象变量上，
    每次使用按该对象的 atom 读词（上文「泛型定义体里的数字面量」，`Elab.litTy`、`litCol`）],
    [一切皆关系：`⦇a, S⦈` 的 `a` 本来就是 `1 ⟶ V`（`concat` 的 `nil`）。读数词的只有 `relLit` 一处（DRY）；`0`、`{0}` 这类新形式是第二个读者],
    [`sum : [β] ⟶ β ≜ ⦇{(∗,0)}, plus⦈`：在 `N`、`0…5`、`−3…3`、f64 上与行 `sum` 同值（已用 probe 验证）],
  [2 数对象变量], [类型里不写 `num`：`B` 是普通对象变量，体里的数动词（`succ`、`plus`、字面量）作用在它上面，它就是数变量，检查留给每次使用
    （上文 `ObjInfo.deferred`、`numCheck`）。universe 只有一条规则：对象变量的 universe 是常量的实参（`uniVar`），由调用处按调用的对象给出。
    行能跑的 atom 仍写在行上（`Prim.num`），由 `useDef` 换上的 `.prim` 节点检查。`build` 只有一条 `.prim` 规则（B10cd 已做）：无 `q` → 行；无 universe（无界）→ 行；初始段或 `r.native` atom → `Prim.cut`；其余（非 atom 的 object、其它 atom）→ 文本 `build δ q`（`Pre.textAt`）；universe 只用来选这三者，不再用来造定义项],
    [文本定义与用户的泛型定义是同一种东西，不能有第二套 universe 读法；旧的 `DfnCut` 每次调用读 `uniPart`、`numU` 造项，就是那第二套，已随 `dfns` 一起删除],
    [`z : N ⟶ [P]`，`P = 0…5`：`z length` 的 `β` 解为 `P`，常量得到 `𝟙(P)` 为实参；`P` 是初始段，`build` 选 cut `length 𝟙(P)`],
  [3 float atom 上的 `sum`], [行按 atom 限定它的定义：`sumRow` 的定义文本只在 `t ∉ floatAtoms` 上是它的定义（定理 `Tm.sumDef_den` 的前提）；
    在 float atom 上 `sum` 是 native 行，含义 `sumDen`，有界对象上按 atom 运算的统一写法切到 universe：`F(u) sum u`。
    限定写在行上（`Prim.native : List QAtomicType`，`dfns` 已删，float 分支由它承接：`r.native` atom → `Prim.cut`），定理的前提读同一个字段],
    [§4「power 与 list」的 `sum` 行已定：float 上 `⦇0, plus⦈` 每步舍入、`sumDen` 只舍入一次，二者不等。不用两行：q 只有一个 `sum`，
    `sumDen` 是 `sumAtoms` 上的一个含义。不进 `unproved`：名单只能变短，而这条定理在 f32 上为假],
    [f32 `[2^24, 1, 1]`：`sumDen` 得 `2^24+2`，fold 得 `2^24`；所以 f32 上运行的是行，不是文本],
  [4 `dom` `ran` `nil` `est` `front` `foldI`], [六个都不是 `Tm` 的构造子，都是「定义 + fused 行」：文本进 prelude，行指名它；表层 `Op` 的
    `dom` `ran` `nil` `est` `front` 五个构造子与 `Op.table` 里它们的项删除，名字解析到 prelude 常量。elaborator 内部继续造行项
    （`Tm.dom` 等，已是 `.arg (.prim r) R`）。`flat` `foldI` 随之成为可写的名字],
    [`tm-minimal-design` §1.2：构造子须「没有其余构造子组成的项与它同 `den`」，六个都有（下方文本）；「elaborator 内部到处用它」不是留作构造子的理由。
    §7 的归属表已把它们列在「定义 + fused 行」；同文 §6：用户写的永远是定义名],
    [`dom(R : A ⟶ B) : A ⟶ A ≜ ⟨𝟙,R⟩π₁`：`{(1,7),(1,8)}` 上 `1 {⟨𝟙,R⟩} (1,7) {π₁} 1`，即 `dom(R) = {(1,1)}`],
)

移入 prelude 的文本（都已在 master 上 elaborate 通过；`dom` `ran` `nil` 写在用到它们的定义之前）：

```
dom(R : A ⟶ B) : A ⟶ A ≜ ⟨𝟙,R⟩π₁
ran(R : A ⟶ B) : B ⟶ B ≜ dom(R°)
nil : A ⟶ [B] ≜ Λ(𝟘) elems
front(Q : B ⟶ B) : [B] ⟶ [B] ≜ Λ(∋ − (∋ (Q − Q°))) elems
flat(R : I ⟶ A×B) : I×A ⟶ B ≜ ⟨π₁R,π₂⟩dom(π₁π₁ ∩ π₂)π₁π₂
foldI(e : I ⟶ B×B, S : (I×B)×A ⟶ I×B) : I×[A] ⟶ B ≜ (π₁π₁° ∩ (π₂⦇⊤ ran(⟨𝟙,e π₂⟩), S ∩ (π₁π₁π₁°)⦈))π₂
length : [A] ⟶ B ≜ ⦇{(∗,0)}, π₁ succ⦈
sum : [B?] ⟶ B ≜ catMaybes ⦇{(∗,0)}, plus⦈
lt : A×A ⟶ A×A ≜ dom(Λ(π₁ ∪ π₂) at(0) ∩ π₁) − dom(π₁ ∩ π₂)
asc(P : B ⟶ B) : N ⟶ B ≜ (dom(P) Λ(> dom(P)) length)°
```

已定（B10c-q，按原则决定，无需 owner 输入）：

#tbl(c-syn, (auto, 1.2fr, 1.6fr), ([决定], [规则], [理由]),
  [5 不含 `0` 的对象上的初值（Q1 = A）], [字面量只有一条规则：`obj Q = 1…5`、`w : N ⟶ [Q]` 上 `w length`、`w sum` 在该使用处报错
    `` `length` at this call, where A is Q, B is Q: 0 is not in Q = 1…5 ``，不再是 `𝟘`。`zeroTm` 已随 `dfns` 删除。
    `length` 的签名不变（`[A] ⟶ B`），不把目标固定为 ℕ],
    [调用的含义是定义在调用处对象上的展开（上文单态化）：展开 `⦇{(∗,0)}, π₁ succ⦈ : [A] ⟶ Q` 由用户直接写出时就报这个错。
    把泛型体里的字面量切到变量的 universe，是同一段文本在泛型体内为 `𝟘`、体外报错：第二条字面量规则，并把错误换成一张看似合理的空表。
    留 `zeroTm` 是只为两行保留的并行机制。目标固定为 ℕ 不能消去这个问题：`sum : [β] ⟶ β` 的初值在元素对象上，不可能是 ℕ，
    规则仍然要有，有了它 `length` 无需另改；`length` 的目标本来就是自己的变量而不是参数的 universe（`asc` 里是 `ν`，
    没有使用确定它时是 `.long`，`Elab.generalise`）],
  [6 绑定定理的主语（Q3 = H）], [B10d 之后 `Tm.<sym>Def_den` 陈述在文本 elaborate 出的项上：行的 `Prim.prelude` 常量在 registry 里的体
    （`Once.res`），即程序表里该表项的体（只存一份，`call` 以键指名它，决定 R）；形状同 `callTm_convOK`。B10d 为此把每个被行指名的定义的体写成一个 Lean 常量
    （`tmE` + `addConst`，与 `n.c.t<k>` 一样由 `Tm.diffAt` 检查）。手写的 `Tm.<sym>Def` 不再是主语：它只在定理
    `⟦call⟧ = ⟦Tm.<sym>Def⟧` 把它接到 `call` 上时留作证明的中间项，没有接上的行进 `unproved`],
    [B10d 之后没有程序构造 `Tm.<sym>Def`，陈述在它上面的定理说的是一个只为定理存在的项；文本是唯一的来源，主语就是文本 elaborate 出的项。
    「手写项 + `#guard`」不成立：两个项今天已经不同，`filter` 在 registry 里的体是 `fold(ran(uni nil), …)`，`Tm.filterDef` 是
    `fold(nil, …)`（步骤相同、初值不同），语法相等的检查在第一行就失败，让它通过等于照 elaborator 的输出改副本，即用 gate 维持副本。
    已核实：`Expand.read` 给出 elaborate 出的项（`Read` 的第五项 `List Once`，`emit` 把它登记进 `relRegistry`），但只在 elaboration
    时可达，没有类型为 `Tm` 的 Lean 常量（`prelude.filter` 是 `Decl`）；`Tm.den` 经 `Val` 带的表读 `call` 指名的表项，得它的体在实参绑定下的 `den`
    （决定 R：每个 pass 与 kernel 检查对每个体只碰一次），所以不需要新的语义],
  [8 带定义的行在哪个 object 上运行（O2，C5）], [`.prim r` 节点带定义调用 `q` 时，按 `num` 变量的 object `o` 选：`o` 是 `r.num` 中、
    不在 `r.native` 中的 atom：行（由定理绑定，再经 universe 规则）；`o` 是 `r.native` 中的 atom：行本身（那里文本不是它的定义）；
    其它（非 atom 的 object、`num` 之外的 atom）：文本 `build D q`，失败处由文本报错；对象变量：在每次使用时判定。
    不带 `q` 的 `.prim`（elaborator 自建，或没有文本的行）在 `num` 之外仍被拒绝。`cmpRow`：`num` 为有序 atom，`native := floatAtoms`，
    fused 集合即整数存储的 atom（`#guard`），`Tm.lt_row_den`、`Tm.le_row_den` 的前提],
    [决定 3（浮点 `sum`）：行按 atom 限定它的定义，限定写在行上（`Prim.native`），定理前提读同一字段；浮点上 IEEE 的 `<` 与 `Obj.lt`
    （位的 totalOrder）不同，所以浮点是 native。决定 F：`lt` 是任意 object 上的序，`num` 之外拒绝就去掉了这个序。Q1 = A：调用的含义是
    定义在调用处对象上的展开，行只在定理或 `native` 允许处代替展开。`length` `sum` 的文本恰在 `num` 之外的 atom 上失败，所以只改错误措辞、
    不改值。`N×N`、`1+N`、`[char]` 上的 `lt` 运行文本（`Test/Orders.lean` 的 `ltObjs`）],
  [9 `<` `≤` 在 object `o` 上是什么（O5，C7）], [`build` 在 `o` 解出之后按 `o` 选：`sym`：`rank(D) < rank(D)°`（`symOrd`，不变）；
    基础 object：行 `cmpRelRow` 给定 `U`（`Tm.lt U`，不变）；其它 object（积、和、数组、`1`）：`Tm.cmpDef c U = ⟨dom U, ⊤(dom U)⟩ c π₂`，
    `c` 是 prelude `lt`（`≤` 为 `le`）在 `o×o` 上的节点，`U` 是 `o` 的 `uniTm`。`c` 由 `cmpTest` 在 `.op` 处取得（名字取自 `cmpOps`，
    `env.def?`，类型合一为 `o×o ⟶ o×o`）；`lt` 之前的 prelude 行里没有它，`df = none`，此时在非 atom 上报错。`o` 里有 `Obj.ascBad` 的 atom 时报错
    （没有序码的 atom 不得进入 `lt` 的文本）。`Pre.numsAt` 只在 `o` 是基础 object 时给出 `<` 的数 object],
    [`lt` 的文本给积的序就是字典序（`Obj.lt_prod`），数组 `Obj.lt_cons`，和 `Obj.lt_inl_inr`，不为每种形状写一个序。定义 `Tm.cmpDef` 的
    `c` 是参数，所以同一个定义覆盖行（`.prim (cmpRow …)`）和文本；`Tm.cmpDef_den` 对任何 coreflexive 的 `c` 成立，`Tm.cmpDef_lt_den`
    `Tm.cmpDef_le_den` 是它在 atom 上的特例。`>` `≥` 是 prelude 里 `<°` `≤°` 的定义，所以 `lt` `le` 写在它们之上，否则它们的 `<` 看不到 `lt`。
    已知缺口：`[char]` 等无界分量没有 universe，`<` 在其上报 `has no universe`，没有绕过的写法（`Test/Orders.lean` 的 `errAt`）],
)

待 owner 决定（选项与推荐在 `/data/tmp/hb10c/brief.md`，决定前相关步骤不发）：
- Q2 `est` 的文本（已决定，REL-EST-AOP 292b5e7）：规约是 AOP 的 min，`est(Q) ≜ ∋ ⊓ ((Q ⊔ 𝟙) / ∋)°`（右除，不要 universe）；类型是 `𝒫B ⟶ B`，同书的 `min R` 作用在集合上，列表先经 `setify`（owner 2026-12-15 X）；
  运行仍走 §4 `est(Q)` 行的复合 `G − ⟨G,G⟩ ≫ Y ≫ π₁`，`Row.est_cor` 证二者相等。

// ───────────────────────────── 2
= 语义映射 `⟦−⟧`：`Tm.den ρ : Core.Rel A.El B.El`

- 按结构递归、全函数、point-free：每个节点是若干关系的复合，与该节点的 `Gen.*_sound` 引理一致。
  例：`⟦nu k S b⟧ρ = Core.Rel.nu (X ↦ ⟦S⟧ρ ∩ ⟦b⟧(ρ[k ↦ X]))`（最大不动点）。
- 有 `input` 时，`⟦d⟧ρ` 在 `ρ` 把每个输入名绑到它的表上读（`Tm.gen_sound` 本来就对环境 `η` `ρ` 量化）；没有 `input` 的闭程序仍从 `Val.empty` 开始。
- 与 `Tm.argDen` 互递归：一行 `arg` 脊的含义（`rowDens`）。
- `Rel.Core` 只用 Lean 的标准公理 `{propext, Quot.sound, Classical.choice}`：它实现的是集合上的关系（Mathlib 的 `SetRel`），不是每个 allegory，所以经典证明可以用（owner，2026-12-06；此前限于 `{propext, Quot.sound}`）。
- 记号：本文与 `.rel` 程序写 `⊑ ∩ ∪ 𝟘 ≫ °`；Lean 的 `Rel.Core` 用 Mathlib 的 `≤ ⊓ ⊔ ⊥ flip`，`≫` 是 Mathlib `Relation.Comp` 的记号（不写 `∘r`，owner 2026-12-13），`𝟙 α` 即 `@Eq α`（MATHLIB-DEDUP，2026-12-06），所以 Mathlib 的引理不经桥接直接可用。

// ───────────────────────────── 4
= 最小 kernel（目标设计）

#card(c-rs, [现状 → 目标])[
  现状：99 个 `qlean_*` 导出，7 种编码，其中大半服务于 q 的语义。它们已冻结在 qlean 自己的副本里（rel tag
  `qlean-base` = `e024297`，`qlean/.lake/packages/rel`）。目标：rel 只保留 *一种编码* 和 *5 个 kernel*；
  allegory 的每个运算、每个不动点都是它们的复合。Rel 要支持 data frame，所以原子有 u1 char i8 i16 i32 i64 f32 f64 sym。]

== 移出 rel 的 q 语义

  [`gen`（boxed）], [已删：不再有 boxed 列（`Enc` 只有 `foR` 与 `pos`）；boxed 值先编成 code 再进 Rel],
  [`gen`（boxed）], [不在 kernel 里处理 boxed 值；boxed 值先编成 code 再进 Rel],
  [`til` `cycle` `floor` `widen`], [q verb，不是 allegory 运算],
  [`find` `bin search` `member` `match`], [q 的查找 verb；Rel 中是 `≫`（join）的特例],
  [`md5` 等], [q 运行时的需要],
)

q 的 `cast` 不移出，而是行 `$`（typed base S6）：`x $ F` 把 `x : A ⟶ N` 的每个值换成 `F` 的 atom 上同一个数，即与
`QAtomicType.embed s t` 的图复合。只允许保值方向：`s → t` 当且仅当 `s` 的每个值在 `t` 上都能精确表示（`castOK`，由两个
atom 的位宽、符号、指数和尾数位读出，不逐对列出），另加整数 → 浮点；后者在不能精确表示处没有像（部分映射，从不舍入，
`i64 → f64` 在 `2^53 + 1` 处无像）。有损方向（浮点 → 整数、宽 → 窄）在 elaboration 时报错并写出两个 atom。

== 剩下的唯一编码：foR（分块 frame of reference）

#figure(
  diagram(spacing: (2mm, 8mm), edge-stroke: 0.8pt, label-size: 8pt,
    node((0, 0), [列：$n$ 个 code], ..bx(c-run, none)),
    edge((0, 0), (0, 1), "-|>", [每 $2^"lg"$ 个一块，`lg` 每列自选], label-side: left),
    node((0, 1), grid(columns: 3, gutter: 0pt,
      box(fill: c-sem.lighten(70%), inset: 5pt, stroke: 0.6pt + c-sem)[frame $b$],
      box(fill: c-syn.lighten(75%), inset: 5pt, stroke: 0.6pt + c-syn)[宽度 $w ∈ 0..64$],
      box(fill: c-run.lighten(80%), inset: 5pt, stroke: 0.6pt + c-run)[$2^"lg"$ 个 $w$ 位偏移，紧密打包])),
  ),
  caption: [第 $i$ 个元素 $= b + "offset"_w [i]$。
    写出端 `Coc.planBlock`（Lean，是规约）对每块取 $b = min$、$w = "bitwidth"(max − min)$，所以块内每个值都在 $w$ 位之内
    （带 null 标志的块见下面 `1+atom`）。
    `lg` 是列的参数（如 0..16）：值域变化快的列用小块（每块 $w$ 更窄），平稳的列用大块（base 和宽度的开销更少）。],
)

#tbl(c-run, (auto, auto, 1fr), ([旧形式], [在 foR 中], [说明]),
  [`bits`（bitmap）], [$b = 0$，$w = 1$], [布尔列、mask；无 null 的 `u1` 块：0 与 1 混合时残差就是 bitmap，全 0 或全 1 时 $w = 0$、$b$ 是该值],
  [`enum` / ids], [$b = 0$，$w = ⌈log_2 "card"⌉$，同样的残差打包], [code 列的常态],
  [`foR`], [一般情形], [不变],
  [常量列], [$w = 0$], [只存 frame],
  [离群值], [所在块取 $w = "bitwidth"(max − min)$], [离群值只加宽它自己那一块],
  [`bytes`（dense）], [不再是一种形式], [只在某块值域确实需要 $w = 8k$ 时出现，是 foR 的退化块，不单独实现],
)

- 结论：*一种编码*，就是现有的 `Ext.Enc.foR`（曾设想的 `packed` 即去掉缓存的 `foR`，已弃用）。`Enc.raw` 只有一个解码，所有 kernel 的模型仍写在 `raw` 上。
- 缓存（只服务速度，语义从不读，证明零成本）：`maxv`（谓词跳过整块）、`bsum`/`sumnul`/`sumn`（O(nblk) 求和）、`off`（块起点）。
- 写出：Lean 的 `Coc.planBlock` 是规约，对每块取上图的 $(b, w)$；Rust 的 `enc::for_meta`（带 null 的块是 `nul_meta`）写出同样的字节，`CocTest` 逐字节核对。
  运行路径唯一的写出端是 extern `Coc.encode … : Enc`（K1）；kernel body 里的 `Kernel.wordsFoR` 是它的 `@[reducible]` 写法，Run 不调用（§1.1）。
- 读：Lean 的 `foRBits`/`foRWords` 读 frame 和残差，只在 kernel 的 body 与规范里出现，Run 不调用（§1.1）；Rust 的每个读者都经过 `coc::view`。

#card(c-run, [`1+atom`：null 在带内（决定 K）])[
  可空原子 `1+V` 存成*一列*，含义仍是 `1+V`（null = `inl ∗`；主人定 2026-11-22：可空类型写 `1+X`，原 `X+1` 废）。宽度字节只用到 64，第 7 位空出来作 null 标志：
  `widthAt` 读低 7 位，`nulAt` 读第 7 位（Rust `NUL_FLAG`、`Meta::w`、`Meta::nul`）。带标志的块里残差 0 是 null，块基恒为 min−1，所以每个值的残差 ≥ 1，宽度是 `widthFor(max − 块基)`；
  不带标志的块没有任何代价。可空列不含非 null 的字 $2^63$（`Int64.minValue`，`Enc.NoMin`）：写出端遇到它返回错误。\
  例：一块 $w = 6$、base $= 99$（min $= 100$）、带标志：残差 `000110` 是 $105$，`000000` 是 null。
  若该块非 null 值的跨度 $max − min$ 恰为 $2^6 − 1 = 63$（最大残差 64），编码器把 $w$ 加宽到 7；全 null 的块是 $w = 0$ 加标志。
  `maxv` 是非 null 值的极大值，带标志块的 base 是 min−1，`bsum` 不计 null（kernel 算 $"base"·k + Σ r$，$k$ 是非 null 行数）。
  - 次序随 q（主人定）：null 小于每个值，`inl ∗ < inr a`，即和的次序 `inl < inr` 本身，无特判。例：q 的 `asc 3 0N 1` 是 `0N 1 3`，`iasc` 是 `1 2 0`
    （q 把 long 的 null 存成最小整数）。kernel：`nulCodes` 先排一列"null 0 / 值 1"，`kasc` 因此把 null 排最前
    （`TestNullband` 的 `#guard`）；`seen` 中所有 null 相等，所以 join 时 null 与 null 相配、与任何值不配。
  - null 码是残差 0（主人定 O）：块内比码即 null 在前；规范只经 `foRNul`/`Opt.isNul`（`noncomputable`）判 null，运行时经 `kscan .null` 的掩码（残差 0 只在 `Column.foRNul`
    与 `Coc.nulBlock`，即 Rust `is_nul`）。
  - 没有 null 字：规格把可空列的元素读成 `Option`（`foROpt`：带标志块的 null 读成 `none`；
    `foROpt_plain`：不带标志的块读成原值）。普通的 `Arr t n` 只在没有带标志的块时成立。
  - 逐点运算传播 null（q 的 `1+0N = 0N`）：列 × 正常数、标量加减不用判；两列运算与 `div` 以 `[r≠0]` 掩码。折叠跳过 null
    （`sum 100 0N 105 = 205`，`sum ≜ inr° ≫ ⦇0,+⦈`，null 是折叠的单位而不是零）。二元 `max` `min` 把 null 排在每个值之下：
    `max(0N,5) = 5`，`min(0N,5) = 0N`。拼接是同一个 `kscan .first` 流，null 留在带内。
  - kernel 不解码，只在编码上判 null（`foRNul`：标志 ∧ 残差 $= 0$）：`inl` 不动存储；`inr°` 留非 null 行
    （不带标志的块整块留下）；`inl°` 留 null 行；`tot(R)` 是 scatter 到全 null 列；`sum` 经 `bsum` 跳过 null。
    gather、scatter、seen 带着标志走（gather 出的块可能变成带标志）。
  - 浮点：ALP 的每块整数也是 foR（`alpBits` 读 `foRBits`），同一标志适用。
  - 范围：只有 `1+atom` 在带内；`1+(1+V)` 与一般 `A+B` 仍是 tag/idx，内层的 `1+V` 作为 payload 存在带内。CSV 的可空列 extern 按 `V+1` 布局（tag 1 = null），`Table.swapTag` 取反 tag 读写成 `1+V`。
  - `1` 是单元对象 `Obj.one`（决定 M）：elaborator 把单元素对象存成它，不再是 `.long` 的 code 0；规则由类型给出。]

== 原子类型：都是 foR 的 code

#tbl(c-syn, (auto, 1.2fr, 1fr), ([原子], [存成什么 code], [比较 / 运算]),
  [`u1`], [宽度 1 的无符号 code（0 或 1），真假值就是 `u1`，不另设 `bool`；sum 的 tag 列也是 `u1` 列], [`asc`、`scan(and/or/not)` 直接在 code 上],
  [`u8` `char`], [8 位无符号 code（字节值，保序）；字符串 = `arr char`], [`asc` 按字节序；`arr char` 按字典序],
  [`i8` `i16` `i32` `i64`], [翻转符号位，得到同宽的无符号数（保序）；再按块 foR], [`asc`、`scan(lt)` 直接在 code 上；整数算术不回绕：溢出处 spec 的一步无像，运行报错并指出行（owner 决定 L，2026-12-21）],
  [`date` `datetime`], [整数 code，没有时区：`date` 是 1970-01-01 起的天数（`Int32`，同 `i32`），`datetime` 是纳秒数（`Int64`，同 `i64`）], [同 `i32` `i64`；日期字面量与 CSV 经 `Db.Csv.ymd` `Db.Csv.stamp` 读成这个词],
  [`f32` `f64`], [保序位映射：正数翻转符号位，负数翻转全部位，得到 `UInt32` / `UInt64`], [code 的序 = 浮点的全序（NaN 也有位置）；`fadd` `fmul` `flt` 等先还原再算],
  [`sym`], [字典 id：整个数据库一个字典 `D : ℕ ⟶ [C]`，无重复、只追加（q 的 sym 文件），列存 id], [`D` 无重复，所以 id 相等 = 字符串相等：`=`、join、`∩`、`group`、`distinct` 只看 id；序经 `rank ≜ iasc(D)°`：`<` 在 sym 上 = `rank ≫ < ≫ rank°`，`asc` = `rank ≫ asc`],
)

- 原子的宽度只决定 code 的值域上限（`i8` ≤ 8 位 …）；块的宽度 $w$ 仍按数据选，常常比声明宽度窄。
- `general` 只是类型变量的占位类型（`varAtoms` 的 0 号）：不是原子，也没有列（没有 boxed 载荷），没有 code、没有 kernel 序（`Obj.key` 给 `[]`），
  所以 `asc` 与 `sym` 一样拒绝它（`Obj.ascBad`）。语言不持有的字：`f32` `f64` 的 NaN 与负零（`QAtomicType.nonCanonical`），
  产生浮点字的地方把零规范成一个。`1+atom` 仍是一列，null 是带标志块里的残差 0（§4.2）。

- data frame = `Rel A B` 的 `tab`，`B` 是若干原子列的 `prod`：struct of arrays，每列一个 foR `Enc`。
- `alp`（浮点小数压缩）不再是一种形式；需要时作为 float 列的 fast path，配一条定理说明 decode 后等于保序位映射。
- intern（追加进字典）：`R : ℕ ⟶ [C]` 是按行的字符串。新串 `N ≜ ran(R) − ran(D)`；每个新串到它的首行
  `F ≜ Λ((R N)°) uncons π₁ : [C] ⟶ ℕ`；新字典 `D'` = `D` 的行接上 `F°` 的串（按首行的序），重新编号；每行的 id = `R D'°`。
  `D` 的行不动，所以已存的 id 不变、数据列从不重写。不是 kernel，也没有 hash。
- `rank ≜ iasc(D)° = D asc(ran D)° : ℕ ⟶ ℕ`，id 到它的串在字符串序中的位置（`ran D` 是 coreflexive，`asc(ran D)` 即集合编号；q 的 `(asc distinct x)?x`，不是 q 的 `rank`）。`D` 增长时只重算 `rank`，代价 = 字典长度，
  与数据无关；`kasc` 在 sym 上只给 id 序，所以 `asc` 拒绝 sym（`Obj.ascBad`），序一律经 `rank`。没有 kernel 解码。

== 5 个 kernel：2 个原语 + 3 个优化

#tbl(c-rs, (auto, 2.2fr, 1.8fr, 1fr), ([kernel], [形状（输入输出都是 foR）], [定律], [现有 driver]),
  [`scan`], [`(op : @& Op) (rev : Bool) (s t) (n) (seg : Option Enc) (es : List Enc) (pre post : List (Op × UInt64)) : Enc × Option UInt64`，分段前缀折叠；含 map（`seg = none`：每行一段）与 fold。每个输入字先过 `pre` 链、每个输出字再过 `post` 链（每步 `op.eval x c`），一趟完成 element-wise 的复合（批准 A）。第二个分量是折叠结果：最后访问的那一行（正向第 `n − 1` 行，`rev` 时第 0 行）按 `t` 的宽度截取的字，`n = 0` 时为 `none`；kernel 写输出时从累加器取得，无需解码输出（`kscan_last`）], [`raw_scan`], [`scan` `map` `fold`],
  [`gather`], [`(ix : Enc) (e : Enc) (fill) : Enc`，`out[i] = e[ix[i]]`], [`raw_permute`], [`permute`],
  [`scatter`], [`(ix : Enc) (e : Enc) (n) (fill) : Enc`，`out[ix[i]] = e[i]`], [`raw_scatter`（新）], [—],
  [`asc` ✅ 76388c2（原：草稿，待审）],[`(m) (es : List (AscKey × Enc)) : List Enc × Enc`，`AscKey = atom t ┃ cells n c lo hi els`；
    按若干列字典序稳定排序：每列排好的值 + 排列], [`asc_sorted` + `asc_perm`（新）], [—],
  [`seen` ✅ 2274a11（原：草稿，待审）],[`(n) (es : List (AscKey × Enc)) : (k, g, first)`，各列按 `asc` 的方式读；行须已按 `asc` 序，否则报错（先跑 `asc`）：`k` 为组数，`g` 为每行的组号（按首次出现编号），`first` 为每组第一行的位置；如键 `A B B`：`k = 2`，`g = 0 1 1`，`first = 0 1`], [`kseen_ok` `kseen_sorted`；`kasc_kseen`（`asc ≫ seen` 不报错）、`kasc_grade`（排好的第 `q` 行的键 = 输入第 `ps[q]` 行的键）、`kseen_runs`（同组的行连续）], [—],
  [`bitrows`（融合 kernel）✅ 5abbf3b（原：草稿，待审）],[`(all : Bool) (w na ni g) (ends idx m : Enc) : Enc`，`m` 是 `na · w` 位的 `u1` 位矩阵（第 `i` 行占 `[i·w, (i+1)·w)` 位）；输出 `g · w` 位：第 `r` 行 = 第 `r` 段 `[ends[r-1], ends[r])` 中各 `idx[k]` 行的 `∨`（`all = false`，即 `≫`，空段为 0）或 `∧`（`all = true`，即 `\`，空段为 1）。只在位矩阵小时选用：`|A|·|B| ≤ 2²⁷`（`sudokupc9` 的 `π₁\(sup(X) X)`：作表 1.9e8 行，作矩阵 4.3e7 位）。选用规则 ✅ 66384ef（原：草稿，待审）：kernel 路径的 `≫`、`\`（`GenK` 经 `Tab.compSel`、`Tab.ldivSel`）先由 `compGroups` 的前缀和得展开行数 `T`，当输入矩阵 `na·w` 与输出矩阵 `g·w` 各 `≤ 2²⁷` 且 `< 2³²`、两者之和小于展开所写的 `64·T` 位（每行至少一个 64 位字）时（`Tab.bitsWin`）用位矩阵，否则用分块展开或计数。
    结果不展开 ✅ f1d2884（原：草稿，待审）：`≫` 选了位矩阵就返回 `Rel.bits`（`Tab.compSelM`），下一个运算若也读位矩阵则直接接上——
    `tab ≫ bits` 以左表值在 `bits` 行值中的序号选行，再 `bitrows`（`Tab.compTabMat`，输出 `≤ 2²⁷` 位时）；
    `bits ∩ tab` 以两侧在行值、列值中的序号取位 `o[a·w+c]` 过滤表（`Tab.keepBits`）；`R \ bits`、`bits ≫ S`、`∪`、`−` 先读成行。
    `rdiv` 经 `Tab.ldivSel`（`R/S = (S° \ R°)°`）同样可选位矩阵],[`Tab.compBits_comp`：`compBits R S = .ok X`、`comp R S = .ok Y` ⟹ `X.Holds = Y.Holds`；`Tab.ldivBits_ldiv`：`ldivBits` 对 `ldiv` 同式（由 `raw_kbitrows`、`csr_spec`、`colCat_raw`、`Tab.compBits_holds`、`Tab.ldivBits_holds` 证，`Rel/RepBits.lean`）。输出为 `Canon`（与 `Tab.comp` 的行序相同）：`Tab.compBits_eq`、`Tab.ldivBits_eq` 证 `X.toList = Y.toList`（`Tab.ofBits_sorted`：位按行主序读出，`Vals.code_lt`：编号按 `Obj.lt` 升序；`Tab.toList_eq_of_lt`：同一关系、都严格升序则行表相同），`Rel/BitsTest.lean` 的 `#guard` 保留 ✅ fecfe1b（原：只证所表的关系相同；输出为 `Canon` 未证：仓库中尚无从 `kasc` 秩序到 `Obj.lt` 的桥，现由 `#guard` 对照）], [`Tab.compBits` `Tab.ldivBits`],
  [`join1`（融合 kernel，owner 2026-12-12 批准）], [`≫` 在右侧中间列无重复时：输入同 `asc`（中间列 `R.val ++ S.key`），输出递增的行号对 `(iR, iS)`；右侧有重复则返回「不适用」标志（不是错误），走 `≫` 原路径。内部用 `asc` 的稠密排序键（解码的工作键，随本次批准）], [`Tab.comp1_eq`：与 `Tab.comp` 行表相同], [`Tab.comp1`],
)
- `AscKey` 的 `cells` ✅ 02baa1b（原：草稿，待审）：一个 `arr` 侧作一个键，列的每个字是格号，格 = `[lo, hi)` 夹到共享 payload
  `[0, c)`；`els` 是 payload 的键列。两格按元素逐个比较序码（字典序），真前缀在前；格长相同且各元素序码相等才相等。
  `arr char` 是它在 `els = [atom char]` 时的特例。
- 为什么 `arr` 侧是 `els` + `lo` + `hi`，不是 q 的 `els` + `starts`（owner 2026-11-20 定：保持 `lo`/`hi`）：
  #table(columns: 4,
    [布局], [数组], [格 `i`], [对 payload 的要求],
    [q], [`els` `starts`], [`els[starts[i], starts[i+1])`], [各格按序铺满 payload，不能重叠],
    [Rel], [`els` `lo` `hi`], [`els[lo[i], hi[i])`], [无：任意区间，可共享、可重叠],
  )
  - `cons°` 的尾是 `[s + 1, e)`，`snoc°` 的头是 `[s, e − 1)`，`cat°` 的两段是 `[s, s + u)`、`[s + u, e)`：都只写新的
    `lo` `hi`，共享原 payload。`fold` 和 `hylo` 每一步都做 `cons°`，所以这是递归程序的主路径。
  - `inits` `tails`：长 `n` 的数组有 `n` 个前缀（后缀），共享时是 `n` 个区间；按 q 的布局要把 payload 复制成
    `n²/2` 个元素。
  - `starts` 是 `hi[i] = lo[i+1]` 的特例；没有为它另设规范形式或快路径。
  - `ix`（每行一个格号）只属于排序键 `AscKey.cells`：多行指向同一格而不复制 payload；它不是 `arr` 侧存储的一部分。

- *map 与 fold 都是 scan*：map = 步骤不读累加值的 scan（`op` 只看当前元素）；fold = scan 的最后一个值
  （分段时取每段最后一个）。`Op` 标明自己是否读累加值、是否结合，Rust 据此并行：不读累加值或结合的 `op` 分块并行，其余顺序扫。
- `asc` 返回排列，因为排一列时要带着同一行的其它列走（`gather`）。
- `seen` 的相等就是 `asc` 的：键 = 每列保序 code 的元组；code 在每个有序类型上是存储位的单射，所以相等 = 存储位相等（`-0.0` 与 `0.0`、两个不同位的 NaN 是不同的键），NaN 与 `-0` 的规范化在产生浮点字的地方做；因此 `asc ≫ seen` 编号的恰是 `asc` 的并列组。
  两个引擎都直接读 foR 块、从不解码整列：直接寻址（每个混合进制 code 一个槽，值域来自块元数据）；输入已按 `asc` 序时用游程检测。
  键域过宽又无序时报错，错误说明需要 hash 而 hash 未实现；没有 hash 引擎，也没有 `part` 引擎（已决定，PLAN D.12）。
- `last` 不属于 `seen`：它是 `scatter`（位置 → `g`，后写覆盖），按组号顺序（计划中，未实现）。
#tbl(c-rs, (auto, auto, 1fr, auto), ([层], [kernel], [由原语写出（定理）], [单独实现的理由]),
  [原语], [`scan`], [—：唯一做计算的], [—],
  [原语], [`scatter`], [—：唯一把数据写到计算出的位置的], [—],
  [优化], [`seen`], [Lean body 的 foR 形式：`Order.firstsBy` 取每组第一行，行的组号 `Order.groupIn` = 其键在其中的下标；未写成 `scan` / `scatter` 的复合], [行须已按 `asc` 序：一遍扫描做游程检测；`∩ ∪ − ≫ dom ran` 都以它结尾],
  [优化], [`hgroup`（不建，M2 实测后撤销，2026-12-15）], [与 `seen` 同一输出 `(k, g, first)`，组号按首次出现编号；相等是键的相等：原子列为存储位相等，集合格为成员相等（格内升序，即逐项相等）], [不建（HGROUP、HGROUP-A 实测：真实调用点上省不到 1.5 倍——格值分组上限 53 ms，占 tick-check 0.4%；原子键 `compGroups` 上 hash 分组 + scatter 在 10 线程只有 `kasc`+`kseen` 的 0.65–0.85 倍，`/data/tmp/set-unsorted/lessons.md`）；分组、去重与 `≫` 的取组仍用 `asc`（集合或数组键为 `lex_ranks`）+ `seen`],
  [优化], [`asc`], [radix sort：每一位 `scan`（直方图、前缀偏移）→ `scatter`；`arr char` 用 MSD], [比较排序常数小],
  [优化], [`gather`], [`(ix[i], i)` 与 `(j, e[j])` 拼接 → `asc` → `scan` 向后填 `e` → `scatter` 回 `i`], [O(n)，不必排序],
)
- Lean body 只需信任两个原语；每个优化 kernel 配一条定理 `k = 上表中的复合`，所以它的 Lean body 可以就是那个复合，
  Rust 实现仍由 `decide`/`#guard` 对它测试。
- `Op` 是有限的运算集（`add` `sub` `mul` `min` `max` `eq` `lt` `and` `or` `not` `first`，及 float 的 `fadd` `fmul` `fdiv` `flt` …），而不是 Lean 闭包：Rust 只能执行固定的运算集，
  Lean body 用 `Op.eval` 解释它，所以 `decide`/`#guard` 的检查方式不变。
- `Op` 不再是枚举：`cast (s t : QAtomicType)` 带两个字段（S6），所以 `kscan`/`kscatter` 以借用对象 `@& Op` 传它，
  不再是一个字节。无字段的 `Op` 是 `lean_box(序号)`，`cast s t` 是 tag 46 的构造子对象，两个 `u8` 标量字段；
  Rust 用 `op_code` 读它。
- 编解码也是 `@[extern]`，但不是关系运算，不计入 5 个：`Coc.encode (width) (x : @& ByteArray) (nul) : Enc`（K1，
  原返回 `ByteArray × ByteArray`，Rust 不改：两者在 Lean ABI 里同形）；`Coc.decode (width) (e : @& Enc) (n) : ByteArray`
  （K2，原收 `metadata pack`；`.pos` 列写成 `0 … n−1`）。

== allegory 运算 → kernel

#tbl(c-sem, (auto, 1fr), ([运算], [由哪些 kernel 复合]),
  [`°`], [交换 key / val 两列，无 kernel],
  [code（相等 ⇔ code 相等）], [`seen`（`g` 即 code，按首次出现编号；行须已按 `asc` 序）],
  [`∪`], [两表拼接 → `asc`（key, val 两列）→ `seen`（`first` 取代表行）],
  [`∩` `−`], [两表拼接、带来源标记 → `asc` → 每组相等行数 `scan` → 保留出现在两侧（`∩`）或只在左侧（`−`）的组],
  [`≫`], [两侧按中间列 `asc`、取组（`seen`）、组内展开（`scan` 偏移、`scatter` 组头、`scan(max)` 填充）、`gather` 取行、`asc` + `seen`。✅ 1ec7283（原：草稿，待审）展开总行数超过 `blockRows` 时分块：在组的边界切开，每块至多约 `blockRows` 行（单个大组自成一块），每块先 `asc` + `seen` 去重，再与前面的结果做 `∪`；块只切 `R` 的行，`S` 每块整体参与（`Tab.compWith`，`Rel/Run/Comp.lean`）],
  [`dom` `ran`], [取一列 → `asc` → `seen`（`first` 取代表行）],
  [`R\S` `R/S` 对称除 `R ÷ S`], [不求补：按组比较「R 的 b 的个数」与「其中满足 S 的个数」，即分段 `scan`],
  [值动词 `plus` `minus` `times` `divide`（`%`，只在浮点 atom 上）`div` `mod` `max` `min`（`Tm.arith t`）], [两个操作数各与 `dom U` 复合（`≫`）→ 一次 `scan` 链：`i64` 上是整数 `Op` 加溢出/null 测试（`stepCols`；溢出处 spec 无像，运行报错并指出行，不回绕成 null（owner 决定 L，2026-12-21））；浮点 atom 上先 `f32to64` 宽化，再 `fadd` `fsub` `fmul` `fdiv` `fmax` `fmin`，`div` 为 `ffloor(fdiv)`、`mod` 为 `x − y·ffloor(x/y)`（q 的定义），最后 `fto t` 写回 `t` 的规范字（`f32` 舍入、`−0` 写成 `+0`、NaN 写成 null）→ 非 null 的行 `keep` → `≫ U`；无新 kernel],
  [`<` `≤`（行 `cmpRelRow` 给定 `U`：`Tm.lt U`、`Tm.leq U`；定义 `Tm.cmpDef`）], [两侧（`K` 的 `pairs`，或 `dom U` 的 CROSS）→ `scan` 一次比较：`i64` 用有符号 `lt` `le`，浮点 atom 宽化到 `f64` 后用 IEEE 的 `flt` `fle`（`Tab.ordOp`）→ `keep`；非 atom 的 object 上是 `Tm.cmpDef c U`，`c` 是 prelude `lt` `le` 的文本，各步按文本里的 kernel 运行（已定 9）],
  [`Λ(R)`、`R÷∋`（`arr` 侧，内部 `lam`）], [`asc ≫ seen` 的组号 `g` 与 `first` 给出 `lo`/`hi`],
  [`μ` `ν` `fold` `hylo`], [Lean 中的循环（`fixOn`），每轮调用上面的运算，行数不变即停：整体迭代（`Tab.fixOn`）；线性递归走行 `star`（semi-naive）],
  [单元素读 `Arr.read`（§1.1）], [`kgather` 一个 1 行索引列 → `Coc.decode` 1 行；`Opt.read` 另加 `kscan .null` 的折叠结果],
  [入口校验（§1.1）], [掩码 kernel（`colMap`、`kscan .null`、比较）→ `whereCol`：个数为 0 即通过，否则读第一个位置写报错],
  [值相等 `encEq`], [`kscan .eq` → 单段 `kscan .and` 折叠；null 标记另比一次 `kscan .null` 掩码],
)

== allegory 运算 → kernel：power 与 list（✅ 各行已在代码中，逐行见下；原：草稿，待审）

幂转置的结果用升序去重数组表示（Z，2026-12-15；L2 曾改为任意次序，实测逐项相等 0.7–10.5 ms 对无序互相包含 52–1939 ms，故回到升序存储）。复合 `(𝟙÷∋)E(R)` 先取单元素数组，再取它在 `R` 下的存在像。
若 `S` 在每个源点都有数组像，`(S÷∋)E(R)` 按吸收律 `lamDen_absorb` 融合为 `(SR)÷∋`，可直接运行一个 `lam`。

以下各行照 `Rel/Run/Div.lean`（`∋` `E`）、`Rel/Run/Power.lean`、`Rel/Run/List.lean` 现有代码写出。行中的复用部分：
- `canon` = `asc → seen → gather`：去重、升序（`∪` 行的后半）。从不隐式插入（2026-12-13 owner 决定 J 与 P）：语义仍是集合，一张 `Tab` 有无重复、
  是否有序都表示同一个关系；去重与排序只在程序明写 `asc`/`distinct`/`canon` 处发生，程序的结果也不 canon（同 q）。
  需要无重复或有序输入之处——折叠与聚合（`sum` `count` `avg`）、`=`、`Λ` 的格、读有序输入的 kernel（`seen`、二分）、
  `μ` 的步骤结果（`mergeDiff` 读它；步骤自己证明或明写 `distinct`）——调用处必须持有 `Tab.Canonical` 证明（上文 `…Of`
  形式）：来自明写的 `asc`/`distinct`/`canon`，或来自保持它的定理；没有则 `#rel_compile` 拒绝该程序，报错指出位置并
  提示 `distinct`。保持它的行：保序单射与子序列（`where`、`inl`、`cons`）；只改 val 的行（投影、逐点运算、`outl`）只在 key 严格升序时保持（反例：`(1,12),(1,15)` 经 `div 10` 成两行 `(1,1)`），TmGen 同时跟踪"key 严格升序"，不满足处报错提示 `distinct`（owner 决定 N，2026-12-13）；`cat`、`conv` 不保持
  （`([1],[2,0]) < ([1,2],[])` 得 `[1,2,0] > [1,2]`，`([1],[2])` 与 `([1,2],[])` 都得 `[1,2]`）。理由：十亿行的 tick 表上
  一次恒等的 `canon` 是秒级；q 除 `asc`/`distinct`/`group` 从不排序，q 的 `u#` 是运行时检查，这里是编译期证明。
- 格界 `[s, e)`：`scan`（逐行 `max`/`min`）把 `lo` `hi` 夹到 payload `[0, m)`，宽 `e − s` 不为负。
- EXPAND(`w`)：`scan`（前缀和定各组起点）→ `scatter(max)` 组号到起点 → `scan(max)` 向后填 → `gather`；
  得每个输出行的组 `G` 与组内偏移 `u`（`≫` 行的「组内展开」）。
- where(`b`)：`scan(add)` 得前缀和 `s`，其折叠结果即个数 `K`（`m = 0` 时为 `none`，空 where 的个数按定义为 0）→ `scan(sub)` 得 `d = s − b`（每行之前保留的行数）→ `scatter(last)` 把 `pos` 写到 `d`，共 `K + 1` 格（被丢弃的行写到下一保留行的格、由后者覆盖，或写到多出的第 `K` 格）→ `gather` 取前 `K` 格：`b = 1` 的位置，升序；O(m)，不排序。
- 「`2^63` 拒绝」：位置、宽度按有符号 `i64` 读，所以超过时报错，不截断。

#tbl(c-sem, (auto, 1fr), ([运算（✅ 照现有代码写出；原：草稿，待审）], [由哪些运算与 kernel 复合]),
  [`∋`（on `X`）], [格界 → EXPAND(`e − s`) → `gather`（key 取格 `X[G]`，val 取 payload 第 `s[G] + u` 个）；
    `n·m + n + m ≥ 2^63` 拒绝],
  [`E(R)`], [`(∋R)÷∋`：`∋` 行 → `≫` 行 → `lam` 行],
  [`τ` = `Λ(𝟙)`], [`𝟙` on `X` = `dom ⟨X, X⟩`（`asc → seen → gather`）→ `lam` 行；其中 `X` 与表共 `N` 行，`N ≥ 2^63` 拒绝。`τ ≜ Λ(𝟙)` 是 prelude 定义，`Tm.τDef_den`（9fee149）],
  [`setify` = `Λ(∋)`], [`∋` 行 → `lam` 行],
  [`length`], [格界 → `scan(sub)` 得宽 `e − s`；payload `m ≥ 2^63` 拒绝；计数在 `2^63` 处无像（owner 决定 D′），行的 den 在 |xs| ≥ 2^63 时无像，运行报错。是 `fold` 定义（§1、§7「`prims` 行改为
    `fold`」）的融合形式，定理 `⟦length 行⟧ = ⟦fold 定义⟧` 即 `Tm.lengthDef_den`（已证）],
  [`at(k)`], [格界 → `scan` 测 `k < e − s` → where → `gather`（格，及 payload 第 `s + k` 个）；`m + k ≥ 2^63` 拒绝],
  [`est(Q)`], [`G = ∋`、`D = ran ⟨G, G⟩`、`V = ran G`；`Y = (D − Q(D)) − ran ⟨V, V⟩`（失败的对，去掉对角）；
    结果 `G − ⟨G, G⟩ ≫ Y ≫ π₁`；规约 `est(Q) ≜ ∋ ⊓ ((Q ⊔ 𝟙) / ∋)°`，`Row.est_cor` 证此复合等于它。只用 `∋` `⟨,⟩` `ran` `−` `≫` `π₁` 各行，`Q` 只在一个数组内的对 `D` 上跑；
    `D` 是 coreflexive，`D − Q(D)` 只看 `Q p p`，即 `Q` 按对角读（`D − Q(D) = D − (Q(D) ∩ D)`）],
  [`front(Q)`], [`G` `D` 同上；`Q` 按对角读（同 `est`）：`Δ = Q(D) ∩ D`（`D` 中 `Q p p` 的对 `p`）；
    `w = D ≫ ⟨π₂, π₁⟩`，`S = dom (w ≫ Δ)`（交换后也在 `Δ` 中的对；`D` 含每对的交换），`Y = Δ − S`
    （严格胜出的对）；结果 `Λ(G − ⟨G, G⟩ ≫ Y ≫ π₂)` on `X`。`Q` 只跑一次],
  [`cat`（`(xs, ys) ↦ xs ++ ys`）], [两 payload 拼接（`scatter` + `scan(add)`）→ 两侧格界 → `scan` 宽 `w₁ + w₂` →
    EXPAND → `gather` `s₁[G]` `s₂[G]` `w₁[G]` → `scan` 选下标（`u < w₁` 取第一段 `s₁[G] + u`，否则
    `m₁ + s₂[G] + u − w₁`）→ `gather` payload → `scan` 前缀和得新格 `lo` `hi`；
    `n(m₁ + m₂) + n + m₁ + m₂ ≥ 2^63` 拒绝。是 prelude 定义，`Tm.catDef_den`（e6adc7a）：`cat ≜ ⦇𝟙, cons⦈ʳₚ`（带参数的右 fold，AOP §3.5 Thm 3.1，`foldRP`，`foldRP_up`）；原：融合形式，`⟦cat 行⟧ = ⟦定义⟧` 未证],
  [`snoc` `cons`], [`(𝟙 × τ) ≫ cat`、`(τ × 𝟙) ≫ cat`；这里的 `τ` 是逐行单元素格 `[i, i + 1)`（`scan`），
    不经 Λ 行、不 `canon`。`snoc` 是 prelude 定义 `(𝟙 × τ) cat`，`Tm.snocDef_den`（e6adc7a）；原：融合形式，`⟦snoc 行⟧ = ⟦定义⟧` 未证。`cons` 仍是 native 行（CATSNOC-DFN 决定 `nil`/`cons` 保留为 native 行）],
  [`zip`], [两侧格界 → `scan(min)` 宽 → EXPAND → `gather` 两 payload 各在 `s₁[G] + u`、`s₂[G] + u` →
    `scan` 前缀和得新格；拒绝条件同 `cat`],
  [`sum`（`⦇0, +⦈`）], [格界 → EXPAND → `gather` 元素 `v` → 每格首元素（偏移 0）标段 → 自左向右分段
    `scan(add)`（i64）从 0 得前缀和 `W`，测坏步（溢出或 null `−2^63`）；float atom（f32、f64 同一条规则）是一次
    分段 `scan(fadd)`，`pre` 链把元素加宽到 f64（`widen t`），进位是不舍入的 f64 和，`post` 链 `fto t` 把每行舍入
    一次到 `t`，该值为 `2^63`（NaN）即坏步（`sumTail`/`sumTailF`，与 `sums` 共用）→ `scatter(or)` 得坏格、`scatter(last)` 取每格末行的和（空格为 0）
    → null 元素跳过：`sum = catMaybes ≫ sum`，全 null 的格得 0（owner 决定 O，2026-12-21，同 q）；非 null 值的 i64 溢出报错并指出行（owner 决定 L）；`n·m + n + m ≥ 2^63` 拒绝。值对象为 i64、f32 或 f64
    （`sumAtoms`），含义是 `sumDen`（`Tab.sum_holds`）：i64 上是 `stepAt add` 的左折叠；float atom 上每个元素
    加宽到 f64、在 f64 上左折叠 `⦇0, fadd⦈`、结果舍入一次到 `t`（f32 `[2^24, 1, 1]` 得 `2^24+2`，逐步舍入会得
    `2^24`；f64 上舍入是恒等，结果不变）。融合行只用在没有 universe 的对象上；target 有 universe
    （声明的有限对象，或泛型常量里的数变量）时 elaborator 展开 prelude 里的定义文本（行带 `prelude :=`，由 `.prim` 规则选行或文本：`sum` 是 `catMaybes ≫ ⦇{(∗,0)}, plus⦈`（`catMaybes` 去掉 atom 的 null，float 上是 null 字，±∞ 保留），
    `length` 是 `⦇{(∗,0)}, π₁ succ⦈`，定理 `sumDen_fold`），所以每一步都留在对象内：`−3…3` 上 `[3,3,−3] sum` 无结果（中间和 6），`1…5` 上
    `length` 被拒（fold 的基是字面量 `0`，按字面量读在目标上，`0 ∉ 1…5`）；float atom 上定义 `⦇0, plus⦈` 每步舍入，与 `sumDen` 不同，故
    float atom（`r.native`）上规则选 `Prim.cut`，融合行照跑。造出新数的 row 必须带 `dfn`],
  [`sums`（q 的 `sums`，`x : κ×ν ⟶ γ` ↦ `κ×ν ⟶ γ`）], [`canon(x)` → 全 key 列 `seen`（组数少于行数即 `x` 不简单，
    报错并给出该位置）→ `κ` 列 `seen` 得每个 key 的首行 → `scatter(last)` 得段标 `seg` → 分段 `scan(add)`（种子 0）得
    前缀和 `W` → `scan` 测溢出（`v` 与 `W − v` 同号、`W` 异号）或 null `−2^63` → 分段 `scan(or)` 把坏步传到该 key
    之后各行 → null 按 0 计入前缀和（owner 决定 O，2026-12-21，同 q）；非 null 值的 i64 溢出报错并指出行（owner 决定 L）。值对象为 i64、f32 或 f64（`sumAtoms`）：float atom 上同一段标
    做一次分段 `scan(fadd)`（种子 `+0`，自左向右，q 的顺序；`pre` 加宽到 f64，`post` `fto t`），每个前缀值是 f64
    累加值舍入一次到 `t`，该值为 `2^63`（NaN）为坏步，同样分段 `scan(or)` 传播。不排序 `canon` 之外的东西、不回置换。
    含义是组合 `agg(dom(x) (𝟙 × ≥) dom(x), F(x) sumDen)`（`rowDens` 即此组合），本行是它的融合形式（定理
    `Tab.sums_holds`，无前提）。`sums` 没有 prelude 文本，`build` 直接跑行],
  [`$`（`x $ F`，`x : A ⟶ N` ↦ `A ⟶ F`，只在 `castOK N F` 的原子对之间）], [`scan` map（`Op.cast s t`，在编码列上）：
    每个值换成 `t` 中表示同一个数的字（`QAtomicType.embed`，不舍入），无像时写 null 字 `2^63`（任何像都不是它：
    `word_ne_nul`）→ `scan` map（`Op.ne`，对常量列 `2^63`）得 0/1 标志 → where（`keep`）→ `canon`。无新 kernel、无新
    导出。`Tab.cast_holds`：结果是 `embed` 在需求值上的图，无前提；像是规范字（`embed_canonical`：无 NaN、无 `−0`）。
    不在 `castOK` 中的对（浮点 → 整数、宽 → 窄）在 elaboration 时报错],
  [一元浮点动词 `sqrt` `neg` `abs` `exp` `log` `sin` `cos` `tan` `asin` `acos` `atan` `floor` `round`（`x : A ⟶ F` ↦ `A ⟶ F`，
    `F` 为 f32/f64；`floatOps`）], [`f32` 先 `scan` map `f32to64` 宽化 → `scan` map（该行的 `Op`：`fsqrt` …）→ `scan` map
    `fto t` 写回规范字（NaN 写 null）→ `scan` map `Op.ne` 得标志 → where（`keep`）→ `canon`，与 `$` 同形
    （`keep_canon_holds`），末两步与值动词共用（`ftoCols`）。无新 kernel、无新导出。`Tab.floatOp_den`：结果是 `floatDen o`
    在需求值上的图，无前提；`√−1`、`log −1` 无行。`floor` 与 `round`（就近取整、平局取偶，IEEE roundTiesToEven，
    `Op.roundEven`；q 无 `round`）回 `i64`（末步 `Op.ofF64 .i64`），NaN 与 `i64` 外的值无行。整数对象上按名报错，提示先 `$`],
  [`mix`（`R ⟶ R`，`R` 为 i64；dataframe F8 的随机源）], [`scan` map（`Op.mix`：splitmix64 在计数 `u` 处，`(u + 1)·γ`
    的 finaliser 右移一位，值在 `[0, 2^63)`，`Op.mixWord`）；每个值都有像，不 `keep`。无新 kernel、无新导出：Rust 是
    `op_word` 的一个分支。`Tab.mixOp_den`：结果是 `mixOn` 在需求值上的图。`rand(s, x) ≜ ⟨dom(x) $ R, ⊤ s⟩plus mix`
    等是库定义（`frameRand`）],
  [二元浮点动词 `xexp`（q 的 `x xexp y` = `x^y`；`⟨x, y⟩ : A ⟶ F×F` ↦ `A ⟶ D`，`F` 为 f32/f64，`D` 为 f64；
    `floatOps` 中 `Op` 读两个操作数（`Op.readsAcc`）的行）], [同一元浮点动词，一次 `scan` map 读两列：两操作数经
    `f32to64` 宽化 → `fpow`（libm `pow`）→ `Op.ofF64` → `Op.ne` 标志 → where（`keep`）。无新 kernel、无新导出。
    `Tab.floatOp_den`：结果是 `floatDen fpow` 在需求值上的图；负底数配整数指数有值（`(−2)^3 = −8`，
    `exp(y·log x)` 在此无值，这是本行存在的理由），NaN 无行],
  [`cons°`], [格界 → where(`s < e`) → `gather`：首元素 = payload 第 `s` 个，尾 = 格 `[s + 1, e)`（`scan`），
    共享原 payload，不建新 payload；`n + m + 1 ≥ 2^63` 拒绝],
  [`snoc°`], [同 `cons°`：格 `[s, e − 1)` 与 payload 第 `e − 1` 个],
  [`cat°`], [格界 → EXPAND(`e − s + 1`)（每格的每个切点）→ `gather` `s` `e` → `scan` 切点 `s[G] + u`；
    两段 `[s, s + u)`、`[s + u, e)` 共享原 payload；`n(m + 1) + n + m + 1 ≥ 2^63` 拒绝],
  [`split(n)` / `rsplit(n)`], [`[lo, hi)` 切成 `(lo, lo + n)` `(lo + n, hi)`（`rsplit` 用 `hi − n`），只保留 `0 ≤ n ≤ hi − lo` 的行：`colMap` 比较、`whereCol` 选行、`colArr` 算切点、`gather` 组成，不复制 payload，每格 O(1)；
    与规格的联系 `split_eq` / `rsplit_eq`、`rowOK_splitAt` / `rowOK_rsplitAt`],
  [`inits` ✅ 80d8756 `Tm.initsDef_den`（原：草稿，待审）], [`Λ(prefix)`：`prefix` 行 → `lam` 行；一个数组的前缀互为真前缀，`lam` 的升序格即按长度递增，`[]` 在前],
  [`tails` ✅ 8d5f17e `Tm.tailsDef_den`（原：草稿，待审）], [`Λ(cat°)F(π₂)`：`cat°` 行 → `lam` 行（格内按切点递增）→ 取格 payload 的第二列，格界不变（无 kernel）；
    后缀按长度递减，`[]` 在后],
  [`concat` ✅ b6887db `Tm.concatDef_den`（原：草稿，待审）], [`⦇nil, cat⦈`：`fold` 行（`Tab.foldRounds`，每轮 `cons°`），步骤为 `cat` 行],
  [`filter(p)` ✅ b9a44cb `Tm.filterDef_den`（原：草稿，待审）], [`⦇nil, dom(π₂p) snoc ∪ (𝟙 − dom(π₂p)) π₁⦈`：`fold` 行，每轮 `≫ dom p`、`⟨,⟩`、`snoc` 行、`−`、`∪`],
  [`takewhile(p)` ✅ 8d5f17e `Tm.takewhileDef_den`（原：草稿，待审）], [`⦇nil, dom(π₁p) cons ∪ (𝟙 − dom(π₁p)) nil⦈ʳ`：`foldr` 行（每轮 `snoc°`），每轮 `≫ dom p`、`⟨,⟩`、`cons` 行、`−`、`nil`、`∪`],
  [`hylo(c, S)` ✅ bb475b4 `GenK.hylo_sound`（原：草稿，待审）], [`μX. c ≫ G(X) ≫ S` 在需求键 `D` 上：节点 `N = μN. D ∪ ran(N ≫ ch)`（`ch` = `c` 后接
    `G` 的成员关系），再 `D ≫ μX. N ≫ φ(X)`；两处都是 `Tab.mu`（`∪` 行的轮次），不建中间结构；无环时至多 `|N| + 2` 轮；
    有环则报错 ✅ d514044（原：草稿，待审）：`νP. dom(N ≫ ch ≫ P)`（`Tab.nu`）自 `N` 起，非空即有节点从自身可达，不给静默的 `𝟘`。`μ(F)` 上的 `⦇h⦈` 先走按层运行 `Tab.cataRounds`（§8.7 ✅ 986fbaa、1f3a255），本行是它不适用时的节点路径],
  [`μX : F(X)`，`F` 对 `X` 线性（semi-naive，owner 2026-11-22 定 D）], [`Tm.linIn k b`（`X` 只出现在 `∪`、`°`、`own`
    之下，或 `≫` `∩` `⟨,⟩` 的一侧）时编译为 `Tab.muLin`：状态 `(X, Δ)` 自 `(𝟘, 𝟘)` 起，每轮 `T = F(Δ)`（`pack`），
    `X' = T ∪ X` 与 `Δ' = T − X`（再 `pack`）共用 `T ++ X` 的一次 `asc` + `seen`（`Tab.unionDiff`：`∪` 行取各组首行，`−`
    行取无 `X` 行的组；`Tab.unionDiff_ok` 证二者即 `union`、`diff`），`Δ'` 为空即停；`F` 只读上一轮新增的行。轮数、上限与报错同 `Tab.mu`；
    `F(X ∪ Y) ⊑ F(X) ∪ F(Y)`（`Tm.den_linIn`）使之与 `Tab.mu` 同解（`Tab.muLin_holds`、`GenK.mu_sound`）],
  [`loop(F)`（prelude 定义，`Tm.loopDef_den`（11d846a）；原：草稿，待审）], [`P ≫ loop(F)`：在 `ran P` 的每个 `(c, ys)` 上，以 `c` 起、沿 `ys` 的左折叠
    （`Tab.foldRounds` + `cons°`），每轮 `p ≫ F(ran p)`，`p` 为该轮的对 `(acc, y)`],
  [`merge(Q)`（prelude 定义，`Tm.mergeDef_den`、`Tm.mergeDef_row`（a58f429）；原：草稿，待审）], [状态 `((x, y), acc)` 自 `((x, y), [])` 起，以 `cat(x, y)` 为时钟跑 `|x| + |y|` 轮
    `Tab.foldRounds`：`Q` 按对角读（同 `front`）：`l = dom(⟨a, b⟩ ≫ (Q(D) ∩ D))`，`D = ran ⟨a, b⟩`
    （`a`、`b` 为两侧 `cons°` 的头；`(a, b) Q (a, b)` 的键），`l` 或 `y` 空时取 `a`，否则取 `b`，
    `snoc` 到 `acc`；结果 `π₂`],
  [`thinL(Q)`（prelude 定义，`Tm.thinLDef_den`（09a7562）；原：草稿，待审）], [`⦇nil, bump(Q)⦈ʳ`（`Tab.foldRounds` + `snoc°`）；`bump` 在对 `(x, ys)` 上：
    `u = ys ≫ cons°` 得 `(b, bs)`，`Q` 按对角读（同 `front`，`Q(D) ∩ D`）：`(x, b) Q (x, b)` 时 `x :: bs`，
    `(b, x) Q (b, x)` 时 `ys`，`ys` 空或两者皆否时 `cons`（`x :: ys`）],
  [`F(R)` ✅ `Tab.map`、`Tab.map_holds`（原：草稿，待审）], [格界 → EXPAND → `gather` 元素成平铺 payload `v`（`T` 行）→ `⟨pos, v⟩ ≫ R`（按位置作键）；
    每个位置恰一个像（`R` 在这些元素上是函数）时，像按位置序即新 payload，格宽不变（`Vals.cells`），一遍完成；
    否则（某元素 0 个或 ≥ 2 个像）为左折叠 `⦇nil, ⟨π₁, π₂R⟩ snoc⦈`（`Tab.foldRounds` + `cons°`，每元素一轮）；
    `n·m + n + m ≥ 2^63` 拒绝],
)

== 已排序表上的 `rank` 与归并（✅ 6a5c7c5、f436b04；接进 `muLin` `star` d9d6194，`∪` `−` `≫` 的接线未做；原：草稿，待审）

`X` 是 canonical 的表（`n` 行，按 `(key, val)` 升序、无重复），`T` 是任意表（`m` 行）；行看作 `k×v` 上的元素，序是
`Obj.lt`（`asc` 的序）。先例后式，`X = 10 30 50`，`T = 30 40 60`，跟踪 `T` 的第 1 行 `40`：

```
40 {rank(X)} 2        // X 中小于 40 的行有 2 个（10、30）；X[2] = 50 ≠ 40，所以 40 ∉ X，是新行
40 ↦ 输出位置 2 + 0     // rank + 它在新行 40 60 中的序号 0；50 让出一位到 3：X ∪ T = 10 30 40 50 60
```

规格都是关系的复合，没有新的语义：
- `rank(X) ≜ Λ(> X) length : k×v ⟶ ℕ`　　`// t ↦ X 中小于 t 的行数`
- 成员测试：`t ∈ X` ⇔ `r = rank(X)(t) < n` 且 `asc(X)` 的第 `r` 行等于 `t`；由它得 `T ∩ X` 与 `T − X`（`keep`）。
- 归并：`X ∪ T`，`T` 也 canonical 时由 `rank` 直接给出每行的输出位置，不排序。

#tbl(c-sem, (auto, 1fr), ([运算（✅ 6a5c7c5；原：草稿，待审）], [由哪些运算与 kernel 复合]),
  [行比较 `P < T`、`P = T`（两表各 `m` 行，逐行）], [`P ++ T`（concat）→ `asc ≫ seen` 得 `2m` 行的组号 `g`（已排序的行上，
    组号随序递增，相等 ⇔ 同组）→ `scatter(last)` 经 `asc` 的排列把 `g` 写回输入位置 → `gather` 出前后两半 →
    `scan` map `lt`、`eq`。上例最后一轮 `P = 30 50 50`、`T = 30 40 60`：组号 `0 2 2 ┃ 0 1 3`，`lt = 0 0 1`，`eq = 1 0 0`。
    比较用的就是 `asc` 自己的序，所以对每个 `Obj`（`prod`、`arr` 的 `cells` 键、`sum`、`1+atom`）是同一条路径],
  [`rank(X)` on `T`（二分，`L = ⌈log₂ n⌉ + 2` 轮；`n = 0` 时 `r = 0`、无命中）], [状态 `base`（`m` 行，自 `0` 起）与标量
    `len`（自 `n` 起，与数据无关）。`len > 1` 时一轮：`half = len / 2`，`q = base + half − 1`（`scan`）→ `P = X[q]`
    （`gather`，`arr` 侧只取 `lo` `hi`，再 `pack`）→ 行比较 `c = P < T` → `base += c · half`（`scan`）→ `len −= half`。
    末两轮：`r = base + (X[base] < T)`；命中 `h = (X[min(r, n − 1)] = T)`。
    上例：`base = 0 0 0` → 探 `X[0] = 10`，`1 1 1` → 探 `X[1] = 30`，`1 2 2` → `X[base] = 30 50 50`，
    `r = 1 2 3`，`h = 1 0 0`],
  [`T − X`、`T ∩ X`（`X` canonical）], [`rank` → `keep`（`h = 0` 的行，或 `h = 1` 的行）；保持 `T` 的行序。上例 `T − X = 40 60`],
  [`X ∪ T`（两者都 canonical）；`Δ' = T − X` 共 `d` 行，其 rank 为 `rΔ`], [新行的位置 `posΔ = rΔ + pos`（`scan`）；
    `scatter(add)` 把 `1` 写到 `rΔ`（`n + 1` 格：每个 `X` 行之前落入的新行数）→ `scan(add)` 前缀和 `c` →
    `posX = pos + c`（`scan`）；`ix = scatter(last)`（`posX ++ posΔ` ↦ `pos`，`N = n + d` 格）→
    `gather`（`X ++ Δ'`，在 `ix`）。上例：`rΔ = 2 3`，`posΔ = 2 4`，计数 `0 0 1 1`，`c = 0 0 1`，`posX = 0 1 3`，
    `ix = 0 1 3 2 4`，`X ++ Δ' = 10 30 50 40 60` ↦ `10 30 40 50 60`],
  [`(X ∪ T, T − X)`（`Tab.mergeDiff`，`μ` 的 semi-naive 轮与 `star`）], [`T` 先 `canon`（`m` 行）→ `rank` 一次 → 上两行共用它。
    选用规则：`m · L ≤ n` 时用它，否则用 `Tab.unionDiff`（一次 `asc` 排全部 `X ++ T`）；两者所表的关系相同，
    所以选哪条不带证明义务（同 `Tab.bitsWin`）],
)

#tbl(c-run, (auto, 1fr, 1fr), ([每轮的代价], [`unionDiff`（现状）], [`mergeDiff`]),
  [与 `n = |X|` 成正比], [concat、`asc`（`n + m` 行全部重排，`cells` 键读整个 payload）、`seen`、来源标记的
    `gather` 与两次分段 `scan` + `scatter`、每列一次 `gather`],
    [concat（`X` 在前，对齐的块原样搬移）、一列 `i64` 上的 `scatter(add)` + 两次 `scan` + `scatter(last)`、每列一次 `gather`；
    `X` 不再排序、不再 `seen`],
  [与 `m = |T|` 成正比], [同上各一遍], [`L` 轮，每轮：每列一次 `gather`、`2m` 行的 concat + `asc` + `seen`、
    一次 `scatter`、两次 `gather`、三次 `scan`],
  [kernel 调用数（`c` 列）], [约 `4c + 12`，与 `n` 无关], [约 `L · (3c + 8) + 2c + 8`：小调用多，线程交接（`pool` 自旋）
    是要量的代价，所以有上面的选用规则],
)

- 定律：`Vals.rank_spec`（已证，`Rel/RepMerge.lean`；同文件的 `Vals.cmpRows_spec`、`Vals.bisect_spec`）——`X` 严格升序（`Obj.lt`）时 `r[i]` 是 `X` 中 `Obj.lt` 于 `T[i]` 的行数，`h[i] = 1` ⇔
  `T[i]` 是 `X` 的行；`Tab.mergeDiff_holds`（已证，同文件）——`X` 严格升序、两表 `WF`、`X.mergeDiff T = .ok (V, U)` 时
  `V.Holds = X.Holds ∪ T.Holds`、`U.Holds = T.Holds − X.Holds`，且 `V`、`U` 严格升序。这正是 `union_holds`、
  `rdiff_holds`、`canon_sorted` 对 `unionDiff` 给出的结论，所以 `muLin_holds`、`star_holds` 只换这一步的引理。
  行比较由 `kasc_grade`、`kseen_ok`、`kseen_runs`、`ValsB.lt_of_codes`、`Obj.lt_trichotomy` 连到 `Obj.lt`。
- 不新增 kernel、不新增导出：二分是 Lean 中的循环（同 `fixOn`），每轮调用已有的行。§4.1 移出的 `bin search` 是 q 的
  verb；这里的 `rank` 是关系 `Λ(> X) length`，由已有 kernel 复合。
- 没有解决的：`X ∪ T` 每轮仍写出整个 `X'`（一遍 concat + 每列一遍 `gather`），所以一轮仍与 `n` 成正比，只是不再排序。
  要与 `|Δ|` 成正比，`μ` 的状态须是若干已排序段而不是一张 canonical 表；那是另一种表示，本节不提。
- 融合 kernel（未提议）：一遍归并两段已排序的编码列（逐块推进两个游标）可把 `L` 轮合成一遍；它是优化，
  定理为「= 上表的二分复合」，按 §4.8「融合 kernel」在量出需要之前不加。

== Rust 侧

#tbl(c-rs, (auto, 2.5fr, 1fr, 1fr), ([IO 导出（不是 kernel）], [形状], [Lean 模型], [定律]),
  [`own_map`], [`(path) (t) : IO ((n : USize) × {e : Enc // Enc.WF t n e})`（K3，原 `(path) : IO OwnFile`）：mmap 一个列文件；`own::check`
    拒绝会读越界的块，并查类型码 = `t.code`、`t = .u1` 时每块的值 ≤ 1（同 `Column.u1Ok`）、每个带 null 标志的块里真有 null 行、
    布局是 writer 的（`coc_std`，即 `Coc.foRStd`，使 `Arr.read` 不报错）。子类型运行时擦除，Rust 返回的对象形状不变],
    [`ownParse`；`WF` 由 `Enc.wf?`（移到 `Rel/Kernel/Db/Own.lean`）判定], [—],
  [`own_write`], [`(path) (code) (count) (e : @& Enc) : IO Unit`（K3，原收 `parts`）：写临时文件再 rename；`.pos` 列由 extern 跳过], [`ownImage`], [`ownParse_ownImage`],
  [`own_write_one`], [`(path) (count : USize) : IO Unit`（S4b，原 `own_write_file` 的 kind 5）：`1` 的一侧写成 kind 5 文件，只有行数、没有 part], [`ownImage ⟨0, 5, count, #[]⟩`], [—],
  [`own_head`], [`(path) : IO (Option QAtomicType × USize)`（S4b，原 `own_map_file`）：只读文件头，`none` 是 `1` 的一侧，`some t` 是类型码为 `t.code` 的列，无此类型码则拒绝；不交出 part，所以不查 part、并 unmap], [`ownHeadOf`（`ownParse` 加类型码查找）], [—],
  [`csv_read`], [`(path cols) : IO (USize × List Enc)`：CSV 直接读成按声明的 schema 定型的 foR 列，不经解码的整列], [`csvWords`], [—],
  [`csv_write`], [`(path cols n es) : IO Unit`：每块取列的一段，格式化后按序写临时文件再 rename], [`csvText`], [`csvWords_csvText`],
)
- IO 导出读写文件，不做关系运算，所以不在上面「allegory 运算 → kernel」表里占行，也不计入 5 个 kernel。
  输出键是 `N` 时写一张重编号的新表；其它键写 key 表与 val 表（磁盘上 `key/`、`val/`）。mmap 读入的 float 列读时检查规范形。

#grid(columns: (1fr, 1fr), gutter: 8pt,
  card(c-rs, [crate 结构])[`scan.rs` `gather.rs` `scatter.rs` `asc.rs` `seen.rs` 各一个导出；`pack.rs` 是分块编解码（不导出）；
    `pod::Elt`、`by_width!`（u1、char、i8–i64、f32、f64）、`pool` 保留。`RELK.txt` = 5 个 kernel 加保留的 `stop`、
    `coc_encode`、`coc_decode`（`doc/finished/plan-archive.md` 第 5 节 R4）；`RELIO.txt` = IO 导出（`own_map` `own_write` `csv_read` `csv_write`）。
    `syms` gate 读两个文件：二者不相交，并集 = crate 定义的 `qlean_*`。],
  card(c-rs, [融合 kernel])[如 join、intern、group ids：只是优化，每个配一条定理说明它等于上表中的某个复合；
    在第二个真实需要出现前不加。例外：`join1`（一对一 `≫`，owner 2026-12-12 批准）。],
)
// ───────────────────────────── 5
= 分层（目录 = Lake library）

#tbl(c-syn, (auto, auto, auto, 1fr, auto), ([层], [目录], [lib], [内容], [axiom]),
  text(fill: c-sem)[core], [`Rel/Core/`], [RelCore], [`Core.Rel α β`，`≫ ° ∩ ∪ 𝟙 𝟘`，`mu`，`nu`], [`propext` `Quot.sound` `Classical.choice`],
  text(fill: c-run)[kernel], [`Rel/Kernel/`], [RelKernel], [`Enc`（foR）、5 个 extern、driver；`RunOnly`：run-only linter（§1.1）], [Classical],
  text(fill: c-run)[kernel spec], [`Rel/KernelSpec/`], [RelKernel], [其余部分引用的 kernel 引理], [],
  text(fill: c-run)[run-time], [`Rel/Run/`], [RelRun], [`Obj` `Vals` `Rel` `Known` `Alg` `Tm` `Gen` `Tm.gen`；只调用 `@[extern]` kernel，linter 检查], [precompiled],
  text(fill: c-syn)[证明 + 语言], [`Rel/`、`Rel/Lang/`], [Rel], [`Rep*` 律、`KernelWF`、`Lang.Den`（语义）、`GenSound`], [],
  text(fill: c-rs)[Rust], [`crate/`], [`relk`], [5 个 kernel 的 `qlean_*`（`RELK.txt`）与 IO 导出（`RELIO.txt`）], [—],
)

= Gate

`make check` = #box[build] · pc9-time · allcov · crate-test · syms · tags · index-complete · axioms · noreduce · panic · bang ·
pointfree · decode · listban · kernel-tested · externs · compile-diff（`#rel_compile` 生成的常量对 `Tm.code` 差分）；`syms` 读
`RELK.txt` 与 `RELIO.txt` 两个列表。run-only linter（§1.1）不是单独的 gate：它在 elaboration 时报错，所以 `build` 绿即通过。

// ───────────────────────────── 7
= TODO：清零 gap

按依赖顺序。现有的是 `Tm.gen` 与 `Tm.gen_sound`，假设为 `Tm.GenHyp`。

#tbl(c-run, (auto, auto, 1fr, auto), ([序], [gap], [缺什么], [能否证明]),
  [1], [`foldI`], [由 `fold` 定义，运行时是 fused 行 `foldIRow`（B6）；行与定义由 `Prim.den_foldIRow` 与 `GenK.foldI_sound` 相连], [已证],
  [2], [`share` 含自由变量], [共享部分必须是闭项；开项在每次绑定下重算是代码的错], [✅ de83595 04d6115 2c5fd08 32ff518（原：能：改 `Expand` 不共享开项，无需新证明）],
  [3], [`setify` / `asc` 行], [`asc`、`seen` 改为 kernel 后，缺的是它们的定律：float 不满足 `Obj.Ordered`（NaN）；缺「排序后的排列唯一」（`¬ lt` 反对称）], [✅ `Tm.asc_den`、`rowOK_asc`、`lam_sound`（原：能：float 用保序位映射后有全序；反对称是常规证明。与 float 编码同批做）],
  [4], [`hylo`], [按轮迭代 = lfp，需要 `den_local`（body 在一组 key 上的输出只依赖这组 key）], [✅ 06a7c56（原：多半能（positive body）；可能要加 locality 前提）],
  [5], [`lam` `E` `front`], [同一集合有多种数组表示；需要 D2 canonical table（有序、无重复）], [✅ ad4299f（原：能：先实现 canonical 形式（`doc/finished/rel-denotation-design.md` §7.1））],
  [6], [`call`], [泛型定义还没有语义（stage 5）], [✅ f57f461（原：能：语义 = 展开成定义的项）],
  [—], [body 非 positive 的 `μ` / `ν`], [非单调函数的不动点，Knaster–Tarski 不适用，迭代可能振荡], [不能；改为 elaboration 时报错，不再是 gap],
)

其它 TODO：
- ✅ 1ab20ac（原：`Tm` 加 `inl` `inr` `mem`；行 `inl°` `inr°` 随之删除。）
- 每个运算的归属（构造子 / 定义 / native 行 / fused 行），结论取自 `doc/finished/tm-minimal-design.zh.typ` §3：

#block(breakable: false)[#tbl(c-syn, (auto, 1fr), ([归属], [运算]),
  [构造子], [`mem`（`∋`） `inl` `inr`；`fold` `foldr` `hylo`（AOP 的标准递归组合子；`μ(F)` 上 `⦇h⦈` 是定义 `hylo(α°, h)`，其 fused 行 `Tab.cataRounds` 由 `GenK.cata_sound` 绑定 ✅ 1f3a255）],
  [纯定义], [`E` `×` 积 object 的 universe `<`（对 native 行 `lt`）],
  [定义 + fused 行], [`dom` `ran` `nil` `est` `front` `foldI` `length` `sum` `flat` `succ` `max` `min` `lt`（任意 object 上的序，决定 F）`le`（`lt ∪ dom(π₁ ∩ π₂)`，`Tm.leDef_den`）`τ`（`Tm.τDef_den`（9fee149））`cat`（`Tm.catDef_den`（e6adc7a））`snoc`（`Tm.snocDef_den`（e6adc7a））`positions`（`Tm.positionsDef_den`（fc6214f））`loop`（`Tm.loopDef_den`（11d846a））`thinL`（`Tm.thinLDef_den`（09a7562））`merge`（`Tm.mergeDef_den`（a58f429））`asc`（`Tm.asc_den` ✅ b34db9e；行 = 定义定理 ✅ e96e272（原：待 D3e-asc，定理未证））],
  [native 行], [`cons` `zip` `cons°`；`at`（二元行）；`plus minus times div mod divide`；`$`；浮点运算],
)]

- `flat` 已不是构造子（行 `flatRow`，定理 `Tm.flat_den`）；`foldI` 改为「定义 + fused 行」（tm-minimal-design §3.2）。`fold` `foldr` `hylo` 是 AOP 的标准递归组合子，留作构造子。
- ✅ cdcb7fc（原：去掉 `Syn`、`Tm.Le`、`Tm.Eqv`、`Hom.den`（`Rel/Lang/Syn.lean`）与 #9；`Tm.Ax` 改为改写引理 `⟦lhs⟧ρ = ⟦rhs⟧ρ`；freyd 需要的范畴在 `relaop` 自建。）`relaop` 在 freyd，不在本仓库，这里没有核对。
- symmetric division 不加构造子：它是定义 `R/S ∩ (S/R)°`（`Pre.symDiv`），由 `rdiv` `meet` `conv` 组成，表层语法 `R ÷ S`（已完成）。
- 带参数对象的 relator 不加语法：与 `obj G(A) = …` 同名、每个位置一个参数的定义就是 `G` 的 relator，例 `obj P(A) = [A]` 与
  `P(S : A ⟶ B) : P(A) ⟶ P(B) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°`（`Rel/Programs/CylinderList.lean`）。有这个定义时不登记导出的 relator
  （`pfRelator`）、不以「已定义」拒绝这个名字，`G(S)` 解析到它；它写在 `obj` 行之后，声明时检查参数个数与类型
  `G(A) ⟶ G(B)`（`S : A ⟶ B`，两边解析后比较）。没有这个定义的 `obj` 照旧。理由：书中 `P(A)` 与 `P(R)` 同名；`P` 不是 PF，其 relator 是 Egli-Milner。
  - 这个定义只有在程序同时带着 relator 律（AOP §5.1）的已证 `theorem` 行时才被接受；缺一条，程序不 elaborate，错误信息写出缺的那条律（`Expand.relatorLaws`，行按语法匹配，律中的变量各是该行的不同参数，位置与复合的括号不计，`ran` 按常量认）。律是：
    - 复合：`G(R S) = G(R) G(S)`；单调：`if R ⊑ S then G(R) ⊑ G(S)`；逆：`G(R°) = G(R)°`。
    - 恒等，二选一。一是 `G(𝟙) = 𝟙`，`N` 用这一种。二是在规范值上，通过一个定义 `c`（到 `G(A)`）写三行：(i) `ran(c) G(𝟙) ran(c) = ran(c)`，在规范值上 `G(𝟙)` 是相等；(ii) `𝟙 ⊑ c c°`，`c` 是 entire；(iii) `c ⊑ G(𝟙)`，每个值与它的规范像 `G(𝟙)` 相关。三行合起来说每个 `G(𝟙)` 类恰含一个规范值；(iii) 排除空洞的 `c`：`c = nil` 不满足，因为 `[0] {P(𝟙)} []` 不成立。`P` 取 `c = setify`。
    - 理由：AOP p.119 的 `P id = id` 是子集关系的反对称性；我们的 `∋` 是 `listMem`，只在规范数组（严格升序）上是外延的：`[0 1] {P(𝟙)} [1 0]`，而 `[0 1] ≠ [1 0]`，所以 `P(𝟙) = 𝟙` 不成立，只在规范值上成立。证明：`N` 是 `Tm.nComp_den` 等（`mapDen_*`），`P` 是 `pDen_comp` `pDen_mono` `pDen_recip` 与 `Tm.pCanon_den` `Tm.pEntire_den` `Tm.pClass_den`（`Rel/Lang/Laws/EstPoly.lean`），各行在 `Rel/Programs/CylinderList.lean`。
- 先 calc（CALC-FIRST，owner）：程序能从自己的行推出的定律，在程序里写成 `calc`，引用之前的行；`by …_den` 只留给原语（构造子、prelude 行、
  `Λ` 与 relator 的律）。例 `nComp` 由 `Fcomp` 推出。理由：`_den` 引理在 Lean 里重述程序的项，calc 只读程序自己的行。
  一步也可以引用本行的假设：`if h : A = B then …` 里写 `:= h`，`h` 是无参数的律，在两边共有的上下文中按同余改写；`⊑` 假设要求上下文单调（`Tm.pol`）。例 `alSolve`。
- 改名 ✅：`Den` 304facc；旧的 `Dem` 类型 be8198d 删除，名字 `Dem`（`abbrev Dem := Nat → Bool`）现在是环境 `δ` 的类型，`Tm.dem` 读它，保留这个名字（04d6115）；`CRel`（索引中已无此名）；`Rel A B`（`tab` ┃ `lazy` ┃ `bits`）3a00d75，原 `Rel k v` 是 `Tab`；`Tm : Obj → Obj → Type` 没有 `d`，`d` 在环境 `δ` 里 04d6115；`Fn` 96f0426
  （原：去掉 `Den` `Dem` `CRel`，`Rel k v` 改为 `Rel A B`（`tab` ┃ `lazy`），`Tm` 去掉 `d`：做法是 `d` 移入环境 `δ`（tm-minimal-design §5）；`Fn d A B` 仍在 `GenK` 里使用，本文不处理）。
  余下一处：名字 `Dem` 还在。旧类型 `Dem` 已删（be8198d 的记录），04d6115 把同一个名字用作环境 `δ` 的类型（`abbrev Dem := Nat → Bool`，`Rel/Run/Lang/Tm.lean`，`Tm.dem` 的参数）。
- kernel 缩到 5 个：原语 `scan` `scatter`，优化 `gather` `asc` `seen`（各配「= 原语复合」的定理）、编码只留 foR（块长 `lg` 每列可选 ✅ a2dca9e（原：未做））、原子 u1 char i8–i64 f32 f64 sym；q 专用 kernel 留在 qlean 的副本（tag `qlean-base`）。
  - 已做：导出只有 `scan` `scatter` `gather` `asc` `seen`，加融合 kernel `bitrows`、`join1`，以及 `coc_encode` `coc_decode` `stop`（`crate/RELK.txt`）；编码只留 foR（`items.json` 8.3）。
  - 原子的清单已由 §4.3 取代：`QAtomicType` 是上面八类加 `u8` `date` `datetime`，`general` 只是类型变量的占位（`Rel/Kernel/Value.lean`），不再收窄。
  - 未做：`seen` 的「= 原语复合」定理（§4.4 的表写着它未写成 `scan` / `scatter` 的复合），`gather` `asc` 的这条定理这次没有核到。

// ───────────────────────────── 8
= `μ(F)`：多项式函子的初始代数（工作表步 1–12 与 R0–R8 ✅ 已在 master；原：设计，待审）

数据类型是多项式函子 `F` 的初始代数 `α : F(μ(F)) ⟶ μ(F)`（B&dM §2.6）：`F` 的每个 `+` 是一个构造子，`α = [c₁,…,cₖ]`；
`B` 上的 `F`-代数也是一个 `[h₁,…,hₖ]`，`⦇[h₁,…,hₖ]⦈` 把每个 `cᵢ` 换成 `hᵢ`。先例后式，`F = 1 + X`（Nat），`(+m) = ⦇m, succ⦈`，跟踪 `2`：

```
2 {α°} inr(1) {𝟙 + X} inr(m+1) {[m, succ]} m+2        // 已知 1 {X} m+1；α° 拆开构造子，F(X) 在子节点上递归，代数合并
X = α° F(X) h   ⟺   X = ⦇h⦈                           // UP（B&dM 2.10，图序）：⦇h⦈ 是这个方程的唯一解
```

#tbl(c-syn, (auto, auto, auto, 1fr), ([数据类型], [函子 F], [初始代数 α], [例（每个都是一个 catamorphism）]),
  [Nat], [`1 + X`], [`[zero, succ]`], [`(+m) = ⦇m, succ⦈`；`⦇zero, succ ∪ 𝟙⦈` 是 `≥`],
  [Bool], [`1 + 1`], [`[true, false]`], [`not = ⦇false, true⦈`；`even = ⦇true, not⦈`（在 Nat 上）],
  [snoc list], [`1 + X×A`（`μ(1+X×A)`，snoc 视图）], [`[nil, snoc]`], [今天的 `fold`：`⦇e,S⦈`],
  [cons list], [`1 + A×X`（`μ(1+A×X)` 即 `[A]`，cons 视图）], [`[nil, cons]`], [今天的 `foldr`：`length = ⦇zero, π₂ succ⦈ʳ`],
  [非空 list `[A]⁺`（`Obj.nonEmpty A`）], [`A + A×X`], [`α` 行（`Prim.map = true`）；在同一组数组列上复用今天的 `[τ, (𝟙×nonEmpty) cons]` 代码], [`⦇w,S⦈ = toList fold1(w,S)`；2026-12-02 决定，见 `list-as-fix.zh.typ`],
  [tip tree], [`A + X×X`], [`[tip, bin]`], [],
  [node tree], [`1 + X×A×X`], [`[null, node]`], [`Quicksort` 的 `hylo(c, [nil, join])` 的中间结构],
  [forest], [`1 + A×X×X`], [`[nil, cons]`], [`cons(a, 子节点的 forest, 其余兄弟的 forest)`；rose tree 是积 `A × μ(1 + A×X×X)`（根的 `A` 配子节点的 forest）],
)

- 上表没有 `A×[X]`：`[X]` 不是 `PF` 的构造子（§8.1 项 1）。rose tree 写成一个多项式的 `fix`（上表的 forest）：把 `Tree = A×Forest` 代入 `Forest = 1 + Tree×Forest` 即得，只用已有的一个位置 `X` 与一个 `fix`；
  两个互指的 sort 要多 sort 的 `fix`，是新概念，不取。
- `Party` 的 `hylo(⟨𝟙, kids(B)⟩, S)` 是键上余代数的 hylo（P10 = X：由 `GenK.hylo` 运行），不造 `μ(F)` 的值；它的函子 `E×[X]` 是复合 `G(T(X))`，`G(Y) = E×Y`
  （§8.1 项 1），所以不需要 `[X]` 在 `PF` 里。

== 已定（由已有规则决定）

#tbl(c-syn, (auto, 1.5fr, 1fr), ([项], [设计], [依据]),
  [1 `PF`], [`PF ::= 1 | A | X | PF+PF | PF×PF`，`A` 是闭的 `Obj`（不含 `X`；可以是 `[A′]`）。作用在 `Obj` 上：`F(B)` 把 `X` 换成 `B`，其余是 `Obj` 的
    同名构造子（`one` `sum` `prod`）。作用在 `Tm` 上：`F(R)` 在 `X` 处是 `R`，`A` 与 `1` 处是 `𝟙`，`×` 处 `⟨π₁F₁(R), π₂F₂(R)⟩`，
    `+` 处 `[F₁(R) inl, F₂(R) inr]`。list 不是 `PF` 的构造子：它是 `μ(1 + A×X)` 这一例，程序里的 `[B]` 是这个 `fix` 的 type functor `T(B)`
    （对象 `arr B`，项 6），`T(R)` 是已有的行 `F`（`mapRow`）。`A×[X]` 是 `PF` 与 `T` 的复合 `G(T(X))`，`G(Y) = A×Y`（regular functor，嵌套的 `fix`）：
    它的作用是 `PF.map G` 用在项 `T(R)` 上。复合可作键上 `hylo(c, h)` 的函子（`Party`），不可作 `fix` 的参数：`fix` 只取 `PF`],
    [`hyloG`（`Elab.lean`）今天沿 `×` `+` `[ ]` 造 `G(X)` 的四条规则里，`X` `×` `+` 三条就是 `PF.map`，`[ ]` 一条是 `T(R)`（发出 `mapRow`），是复合不是 `PF` 的情形；
    不写第二个函子作用。`hyloG` 的前三条改为「先从两个类型读出 `PF`，再调 `PF.map`」，`[ ]` 一条不变。
    显式的 `PF` 还消去它今天的歧义：`hylo` 的源与目标是同一个对象（或 `S` 的源尚未解出）时，等于该对象的常量也被读成 `X`。
    范围：`PF` 只有一个位置 `X`；`[X]×X` 这样 `T(X)` 与单独的 `X` 混用的复合要两个位置（`G(Y, X)` 在 `Y` 处代入 `T(X)`），等 P3 = G 的编号位置，
    今天没有程序用它（`Rel/Programs` 与 `Rel/Lang/Test*` 的 `hylo` 只有 `E×[X]`、`1 + X×N×X` 与 `1 + X`）；两个位置的 `F(A, X)`（type functor 要它）不在其中，它是 P3 = G 的编号位置；幂 `E` 也不在其中，它是 lax，不是 `Relator`（P5 = L，§8.2）],
  [2 relator], [每个 `PF` 的 `F(R)` 是 relator（B&dM 5.1）：`F(𝟙) = 𝟙`，`F(R)F(S) = F(RS)`，`R ⊑ S ⟹ F(R) ⊑ F(S)`，`F(R°) = F(R)°`。
    对 `PF` 归纳证一次（`PF.mapDen_id` `_comp` `_mono` `_recip`）。语义 `PF.mapDen` 在 `Core.Rel` 上只用已有的 `rprodMap`、`junc` 配 `inl` `inr`。
    relator 的复合仍是 relator（四律各由两边的同一律得到），所以 `G(T(X))` 也是；`T` 的四律是 list 已证的那一份（`mapDen`）],
    [UP 引用单调（`mu_fix`）；fusion `h g = F(g) k ⟹ ⦇h⦈ g = ⦇k⦈` 引用 `F(R)F(S) = F(RS)`；`α°` 的自然性引用 `F(R°) = F(R)°`。
    已证的：type functor `T`（list）的四律 `mapDen_id` `mapDen_comp` `mapDen_recip` `mapDen_mono`；✅ a45d46d：结构 `Relator` 与实例 `PF.relator`、`listRelator`，`PF.mapDen`、`PF.map_den`（原：`PF` 的情形里 `×` 只有 `rprodMap_comp_id`，`+` 没有）],
  [3 成员 `∋ᶠ`], [`∋ᶠ : F(X) ⟶ X` 对 `PF` 归纳：`X` 处 `𝟙`，`A` `1` 处 `𝟘`，`×` 处 `π₁∋ ∪ π₂∋`，`+` 处 `[∋, ∋]`。复合 `G(T(X))` 的成员是 `∋ᴳ ∋`
    （`∋` 是 list 的成员，构造子 `mem`）。它是 lax natural `F ⇝ id`：`F(R) ∋ᶠ ⊑ ∋ᶠ R`。局部性：`F(X)` 在 `a` 上的值只读 `X` 在 `a {∋ᶠ}` 的点上的值],
    [`Tm.kids` 今天算的就是 `c ∋ᶠ`（hylo 的子节点），`Tm.den_local` 就是这条局部性；二者按 `PF` 及它与 `T` 的复合重述，不新增。
    ✅ c36ceae：`PF.mem`、`PF.mem_lax`、`PF.mapDen_local`；未做：`Tm.kids` `Tm.den_local` 按它重述（`items.json` FIXF-3、FIXF-4 的备注）],
  [4 代数], [`F`-代数 `[h₁,…,hₖ] : F(B) ⟶ B` 是已有的和情形 `[R,S]`（`Pre.junc`）；构造子 `cᵢ ≜ inᵢ α` 是普通定义。不加语法],
    [§2.1 的规则：定义用语言已有的形式写出],
  [5 `⦇h⦈`], [`⦇h⦈ ≜ hylo(α°, h) = μX. α° F(X) h`。`hylo(c, h)` 对任意余代数 `c : K ⟶ F(K)` 不变；`hylo(c, h) = hylo(c, α) ⦇h⦈`
    （先展开成 `μ(F)` 的值，再折叠）是定律，不是执行路径。`⦇h⦈` 在 `μ(F)` 的值上，按层的 fused 运行（§8.7）适用时用它；
    不适用时按定义走节点路径 `GenK.hylo`（读 `α°`；决定 D，2026-11-30）。✅ 6f19ec2：源为 `μ(F)` 的 `⦇h⦈` elaborate 为 `hylo(α°, h)`（`Env.foldOver`）；✅ 986fbaa、1f3a255：按层运行由 `GenK.cata_sound` 绑定到本定义（步 10、11）],
    [`hylo` 已是构造子，`⦇h⦈` 没有其余构造子写不出的 `den`，所以是定义（tm-minimal-design §1.2 条件 1）],
  [6 数组], [`arr E` 留作对象，它同时是 `1 + X×E`（`α = [nil, snoc]`）与 `1 + E×X`（`α = [nil, cons]`）的初始代数；不加 `μ(1 + X×E)` 这个孪生类型（list-as-fix 之后：`μ(1+A×X)` 与 `μ(1+X×A)` 是 `arr A` 上的两个视图，`μ(A+A×X)` 按 2026-12-02 决定是保证非空的 `Obj.nonEmpty A`，其 `⦇[w,S]⦈ = toList fold1(w,S)`。Elab 的 `alphaView` 为 nonEmpty 返回 map 行 `α`，为 cons、snoc 返回各自的构造子配对；prelude 的 `alpha` 已删。见 `list-as-fix.zh.typ`）。
    `⦇e,S⦈ = hylo([nil,snoc]°, [⊤ ran(e), S])`，`⦇e,S⦈ʳ = hylo([nil,cons]°, [⊤ ran(e), S])`（`Tm.fold` 的 `e : V ⟶ V`，代数的 `1 ⟶ V` 分量是 `⊤ ran(e)`，
    即 `foldStep` 里的那一项）。`fold` `foldr` 留作构造子，`Tab.foldRounds` 是这两个定义的 fused 运行，由上面两条等式绑定 ✅ dcc6737 `fold_eq_hylo`、`foldr_eq_hylo`（原：待证定理）。
    数组就是结构列可由位置算出的树的数组布局（§8.7「list、rose tree 与数组」），所以不另存 `d` `p` tag],
    [CLAUDE.md「search before creating a type」；§7 与 tm-minimal-design 决定 E：`fold` `foldr` `hylo` 是 AOP 的标准递归组合子，留作构造子。
    改成「定义 + fused 行」要 owner 撤销决定 E（上一次同样的提议已撤回），本节不提],
  [6′ 自然数], [新原子 `Obj.nat`：`El = ℕ`（Lean 的 `Nat`），存为 `u64` foR 列；写入超过 `2^64 − 1` 的值时报错并指出行，不回绕。`nat` 是 `1 + X` 的初始代数（`α = [0, succ]`），`alphaView` 为它返回 `[0, succ]`。
    带参数的 fold `⦇e,S⦈ₚ`（AOP §3.5 Thm 3.1，今天只在 list 上：`cat ≜ ⦇𝟙, cons⦈ʳₚ`）推广到任意 `μ(F)`。prelude 的计数不走这里：按决定 R 计数是 `Obj.long`，前提 `0 ≤ n`，没有 `1 + X` 的结构；`take` `drop` `rtake` `rdrop` 是 `split(n)` `rsplit(n)` 的投影，不递归（owner M，2026-12-17，取代同日的 H）：`split(n) ≜ cat° ≫ (sized(n) × 𝟙)`，`rsplit(n) ≜ cat° ≫ (𝟙 × sized(n))`，`sized(n) ≜ dom(length ≫ n°)`；例：`drop ≜ split(n) ≫ π₂`。`n` 超过长度时无结果（不截断）。
    运行是按 `n` 计数的循环，不把数展开成链（2026-12-13 决定 C；原子 `nat` 取代「`long` 非负部分的视图」，同日 owner 决定）],
  [`nat` 的 `El` 就是 Lean 的 `Nat`，证明直接用其归纳与良基性，不必经 `long` 的 coreflexive 与 `toInt.toNat` 转一道；`loop` 会丢 fold 的定律（UP、fusion），对 `n` 递归应是 `ℕ` 上的 catamorphism],
  [7 一个 UP], [`hyloUP`：`c ∋ᶠ` 良基（每个点 `Acc`）时 `X = c F(X) h ⟺ X = μX. c F(X) h`。`⟸` 是 `mu_fix`（relator 单调），`⟹` 对 `Acc` 归纳、每步用局部性。
    特例：`c = [nil,snoc]°`（按长度良基）得 `foldUP`，`[nil,cons]°` 得 `foldrUP`，`c = α°` 得 B&dM 2.10。
    `forest_ind` 不是它的特例：它没有良基前提（`K` 有环也成立），是 `μ` 上的归纳，只用单调；它改为第二条泛型引理 `hyloInd`
    （`P` 在子节点的值上成立则在该点成立 ⟹ `P` 在 `μX. c F(X) h` 上成立）在复合 `E×T(X)`（项 1；`Party` 的函子，不是 `PF`）的特例。两条都不需要 `El(μ(F))`],
    [DRY：强定理证一次，弱的按特例得到。P5 = L（§8.2）：两条陈述在 `Relator` 上，所以 `forest_ind` 是 `hyloInd` 在实例的复合 `E×T(X)` 上的特例。
    ✅ fac3a23：`hyloUP`、`hyloInd` 陈述在 `MonoRelator` 上，`foldUP` `foldrUP` `forest_ind` 是它们的特例],
  [8 布局], [数组：平坦的 `lo` `hi` 布局不变。`lo` `hi` 是#emph[一列数组]的布局，不是一个数组的：`arr b` 的列 = `els` 加 `lo` 加 `hi`，第 `i` 行是格 `els[lo[i], hi[i])`，
    所以各格可以共享、重叠同一份 `els`；单独一个数组不需要 `lo` `hi`。`arr (arr b)` 把内层的 `lo` `hi` 放进它自己的 payload。
    非 list 的 `F`：`μ(F)` 的一列原样复用这个布局，是树的数组布局（§8.7）：第 `i` 行的 `[lo, hi)` 划出该树的 preorder 节点行，节点行是这一列共享的 payload；
    节点按 preorder 排，一行 = 深度 `d` 加形状 `F(1)` 的列（tag 与 payload，按 §1 的 `sum` `prod` `arr` 列布局）；父向量 `p`（根指向自己）由 `d` 算出。
    `α°` 只写新的 `lo` `hi`（共享节点行），`α` 是 `cat`。不加 kernel。
    原设计「节点表 `c : K ⟶ F(K)` 加根键，由 `hylo` 按键间接折叠」被 owner 否决（2026-11-28），不再是 `μ(F)` 的布局；
    程序自己给出的键上余代数 `hylo(c, h)`（`Party` 的 `kids(B)`、`Quicksort` 的 `c`）仍由 `GenK.hylo` 在键上运行（P10 = X，§8.7）],
    [owner 2026-11-28：用 Vector 的 treetable。Apter,「Treetable: a case-study in q」, Vector 24(4), §2（父向量 `p`，根指向自己）；
    深度列 `d` 不在该文中，是它的 `p scan i` 的长度减 1（§8.7）],
  [9 lax natural 在程序里], [今天已能说：泛型定义 `φ : G₁(A) ⟶ G₂(A)` 加一条对 `R` 泛型的定理，由 Lean 定理认证，如
    `theorem prefixLaxNatural(R : A ⟶ B) : F(R) prefix ⊑ prefix F(R) by …`。`α` 与 `α°` 是（严格）自然的：type functor `T(R) ≜ ⦇F(R, 𝟙) α⦈` 满足
    `α T(R) = F(R, T(R)) α`（list 一例是已证的 `alphaNatSnoc`），`α°` 由 `F(R°) = F(R)°` 取逆得到。`∋ : [X] ⇝ X` 是 list 这个 type functor `T` 的成员（构造子 `mem`），不由项 3 对 `PF` 的归纳给出；项 3 在复合处引用它。
    `Λ` 把 lax natural `∋ᶠ : F ⇝ id` 变成 `Λ(∋ᶠ) : F ⇝ E`（`T` 上即 `setify = Λ(∋)`），对函数 `f` 严格自然：`F(f) Λ(∋ᶠ) = Λ(∋ᶠ) E(f)`；`τ = Λ(𝟙) : id ⇝ E` 同理],
    [已有的认证定理（索引中名字含 lax、natural）：`prefixLaxNatural` `movesLax` `zipLax` `fold1Lax` `zipNatural`
    `singleton_natural`（`τ`，前提 `f` 是函数）；`E` 的 relator 律 `EDen_comp` `EDen_union` `EDen_absorb`；`∋` `est` `front` 有含义与若干律
    （`Tm.mem_den` `Tm.est_den` `Tm.front_den` `estMap_den` `fmapEstCompLeFmapEpsComp`）。对函子泛型的陈述现在有两条：`hyloLax`、`hyloFusion`（`Rel/Core/Initial.lean`；`hyloFusion` 带 `hyloUP` 的前提 mem/loc/wf）；list 的 `mapDen_id` `mapDen_comp` `mapDen_recip` `mapDen_mono` 是 `listRelator` 的实例，`foldrDen_fusion` `Tm.foldr_fusion_den` `Tm.fold_fusion_den` 是 `hyloFusion` 的实例。仍写死在 list 上的三条各有原因：`Tm.prodComp_den`（`prodComp` 对常量 `E` 泛型，`gmapComp_den` 固定了 `E`，两者不是同一陈述）、`transW` 与 `tauEstR`（`fold1Lax` 的前提在同一程序内按陈述原文查找，不改前提查找就不能换成泛型版）。
    未逐条读：`∋` `est` `front` 是否已有形如 `F(R) φ ⊑ φ G(R)` 的定理（索引里没有以 lax 命名的），步骤 3 先核对],
)

== P1–P5：已定（2026-11-28）

P3 P4 P5 由 owner 决定；P1 P2 由 owner 交给 fable 按已有规则决定（CLAUDE.md、§0 §1 §4、§8.7–§8.8 与 G J L）。P1 P2 的首要标准是 owner 给的（CLAUDE.md「a program and its proof go together」）：哪个选项让 `μ(F)` 上的 `rel_program` 与它的证明写成一个，即含义陈述的值类型 `El(μ(F))` 就是 kernel-checked 的断言所说的那张存储的节点行数组，没有第二个表示要手工对应。本节没有待定项；P6–P8 也已由 owner 定（§8.6）；§8.7 的 P9 P10 由 owner 交给 fable 按「DRY, efficient」决定（P9 = V、P10 = X，2026-11-28）；§8 没有待 owner 决定的项。
`Obj.El` 在 `Rel/Run/Core.lean`（RelRun），不在 `Rel/Core`；`{propext, Quot.sound}` 的限制只管 `Rel/Core`，所以它只约束 P5 = L 放进 `Rel/Core` 的那一部分，不约束 P1（这条限制已于 2026-12-06 取消，见 §0）。

#strong[P1 白话。]问题：程序里的 `bin(tip(a), tip(b))`，在证明里是 Lean 的什么值。U 的回答：就是 q 里会存的那张表，节点按 preorder 一行一个，每行只写种类与 payload：

```
bin(tip(a), tip(b))  =  [bin, tip a, tip b]                      // 三行；没有指针，没有深度
欠的子树数：1 {bin：−1 +2} 2 {tip a：−1} 1 {tip b：−1} 0          // 从欠 1 棵起，每行还 1 棵、再欠它的子节点数；恰在末行到 0
[bin, tip a] 读完还欠 1；[tip a, tip b] 第一行后已到 0 却还有行      // 这两个行表都不是值
```

规则：`El(μ(F))` = 形状行的 list，加一个条件 `TreeOK`「欠数从 1 起，恰在末行到 0」。`α` 是「根行后接各子树的行」，`α°` 把它拆回去；两棵树相等 ⇔ 两个行 list 相等。
含义与存储是同一个东西，与 `El(arr b) = List b.El` 对 `lo` `hi` 的关系相同；A、B 说的是同一批值，但各要另证一次「含义 = 存储的行表」。

#strong[P2 白话。]问题：`μ(F)` 的值能不能像数、symbol、数组那样放进表的一列，被 `=` `∪` `asc` `distinct`（`seen`）使用。E 的回答：能，办法就是数组列的办法。取 `a = 5`、`b = 6`，四个格共享一份节点行：

```
格 0  bin(tip(5), tip(6))  =  [bin, tip 5, tip 6]          asc 给出的次序：格 3 0 1 2      // 行表逐行比较，字典序，tip 在 bin 前
格 1  bin(tip(5), tip(6))  =  [bin, tip 5, tip 6]          seen 给出的组号：0 1 1 2，共 3 组  // 格 0 与格 1 是同一个值，同一组
格 2  bin(tip(5), tip(7))  =  [bin, tip 5, tip 7]
格 3  tip(5)               =  [tip 5]
```

规则：两个值相等 ⇔ 两格的行逐行相等（P1 = U），所以比较一列树就是比较一列数组（`AscKey.cells`，`els` 取形状列）：不加 kernel，不要字典表。
不进列（F）的话，一侧是 `μ(F)` 的表不能 `canon`、不能 `≫`、不能 `∪`，连 `⦇h⦈ : μ(F) ⟶ B` 自己也得不到 canonical 的表。

#tbl(c-run, (auto, 1fr, 1.3fr), ([问题], [已定（决定者）], [理由；未取的选项]),
  [P1 `El(μ(F))`：语义里 `μ(F)` 的元素是什么], [
    #strong[已定：U]（fable）。`El(μ(F))` = 数组的一格读出的节点行（`els[lo, hi)`）：`{l : List (El(F(1))) // TreeOK F l}`，形状行（§8.7）的 preorder 表加良形谓词。
    `TreeOK` 只看形状行：欠的子树数从 1 起，每行减 1 再加该行的 `X` 位置数 `m`，恰在末行到 0。存储里的 `d` 列由形状决定，不在 `El` 里],
    [理由：程序与证明写成一个（首要标准）：U 下 `⟦−⟧` 陈述的 `El(μ(F))` 的值就是 `μ(F)` 列一格读出的行表，所以程序关于存储的列的 kernel-checked 断言（check、spec、发出代码的 soundness）与含义说的是同一个值；A B C 的含义是另一个类型，每个程序的证明都要先过一条手工的「含义 ↔ 行表」对应。存储与含义是同一个东西（CLAUDE.md「`Arr` 是实现，`List` 只用于证明」：`rep` 在 `μ(F)` 的列上是读出每格的行，同 `arr`）；DRY：相等就是行表相等，P2 的「相等 ⇔ code 相等」不必再证一次。
    D 不成立：owner 定的树的数组布局与 G 的 `μ(G)` 都要 `μ(F)` 有值。探针通过（下表）。\
    未取：A　W-type `W F.Shape F.Pos`（相等要 `funext`，没有 `DecidableEq`）。B　按 `F` 内位置索引的归纳族 `PEl F`（一阶，但 `F` 的常量须不含 `fix`）。
    C　无类型的树 `Raw` 加谓词（U 是它把 `Raw` 取为存储的形式）。D　不加 `Obj.fix`（`⦇h⦈` 没有类型为 `μ(F) ⟶ B` 的项）。\
    代价（步 6）：`Obj` 与 `PF` 互归纳，`Obj` 多一个构造子（`Obj.El` 被 116 个模块、`Obj.arr` 被 139 个模块使用，每个对 `Obj` 的 `match` 加一支）；
    `α` 的语义是行的拼接，不是 defeq；行类型与 `m` 要写成一个函数 `PF.Sh : PF → (S : Type) × (S → ℕ)`，与 `El` 互递归（`m` 的类型里有行类型，两个函数的签名不能互指）；
    `(PF.Sh F).1 = El(F(1))` 对闭的 `F` 是 `rfl`，对变量 `F` 是一条定理，所以 `rep` 按 `PF` 递归读形状列，不经 `Vals (F(1))` 转换],
  [P2 `μ(F)` 的值进不进列（相等 ⇔ code 相等）], [
    #strong[已定：E]（fable）。进：`μ(F)` 的列是普通的列，`=` `∪` `asc` `seen` `canon` 在它上面成立。一格的键是数组的 `AscKey.cells`，`els` 取形状列，`d` 不参与；
    `<` 是形状行的字典序，即 `Obj.lt` 在 `[F(1)]` 上已有的那一条],
    [理由：程序与证明写成一个（首要标准）：E 下程序里 `=` `∪` `asc` 用的 code 相等与证明里 `El(μ(F))` 的相等是同一个行表相等，check 与定理引用同一个事实；F 下 `μ(F)` 上的 `=` 只在证明里有、程序里写不出，带 `μ(F)` 一侧的断言没有可运行的 check。「一切都是关系」：一侧是 `μ(F)` 的表也是 `Tab`，而 `canon` `≫` `∪` `÷` 都先取 `ValsB.cols`（`use_site`：`Rel/Run` 的 `Canon` `Comp` `SetOps` `Div` `Merge` `Bits`），
    所以 F 不是零工作量，它让 `⦇h⦈` 的结果不能 canonical。DRY：P1 = U 下相等是行表相等，就是 `arr` 已有的 `cells`；不加 kernel，不要字典表，不要 hash-consing。
    探针：`cells` 今天已接受多列的 `els`（下表）。`μ(F)` 的 payload 是 `PF.Cols`，所以每个深入 payload 的结构函数各加一个 `PF` 伙伴（步 7）：`ValsB.row` `rowsImpl` `cols` `cellsOkOn` `concat`、写读路径 `fillBad` `readValsB` `symIn` `encValsB`、`Vals.none` `zeros`、`Tab.treeCheck`；`gather` 只动 `lo` `hi`，不需要。\
    未取：F　不进（`=` `∪` `asc` 在 `μ(F)` 上 elaboration 时报错）],
  [P3 程序怎样叫一个声明的 `F` 的 `F(R)`], [
    #strong[已定：G]（owner）。带参数的对象声明就是 `PF`：`obj G(X) = 1 + X×A`；`G(B)` 是对象，`G(R)` 是它的 relator，`μ(G)` 是初始代数。
    参数可以多个：`obj G(A, X) = 1 + X×A`，`G(R, S)` 是两个位置的 relator，type functor 是 `T(R) ≜ ⦇G(R, 𝟙) α⦈`；prelude 的 `L( )`（list 的 relator，书上的 type functor `list`）是这个 `T`。
    右侧的 `[ ]` 套着 `X` 时 `G` 是与 `T` 的复合：`G(B)` `G(R)` 照常，`μ(G)` 在 elaboration 时报错并写出该位置。
    程序给出同名定义时 `G(R)` 是那个定义（§7）],
    [理由：定律才能对一个有名字的 relator 陈述，声明的 `μ(F)` 才有可写的 type functor。代价（步 8）：`Grammar` 加对象参数与 `μ( )`，`PF` 的位置从一个 `X` 改为编号的位置。\
    未取：H　不命名，`F(R)` 用已有的 `×`、`[· inl, · inr]`、`L( )`、`𝟙` 写出],
  [P4 lax natural 的声明形式], [
    #strong[已定：J]（owner）。陈述形式 `φ : G₁ ⇝ G₂`，展开为包含式 `theorem …(R : A ⟶ B) : G₁(R) φ ⊑ φ G₂(R)`，并可作另一条定理的前提。
    `G₁` `G₂` 是 P3 = G 声明的名字（J 依赖 G）],
    [理由：泛型定律（lax natural 的复合、`∋ᶠ` 是最大的 lax natural `F ⇝ id`）才有可引用的前提。名字含 lax 的已有 7 条定理是它展开后的形式，陈述不变。\
    未取：I　不加，仍只写展开后的普通定理],
  [P5 relator 这个概念放在哪里], [
    #strong[已定：L]（owner）。`Rel/Core` 加结构 `Relator`（`map` 及 id、复合、单调、converse 四律）；list、`×`、`+`、每个 `PF` 是实例，实例的复合也是实例；`E`（存在像）是 lax，不是 `Relator`；
    UP、fusion、lax natural 的定律陈述在它上面],
    [理由：已有三个实例（list、`×`、`+`），不是为单个使用者造的抽象；`Party` 的函子 `E×[X]` 是实例的复合，`hyloInd` 陈述一次，`forest_ind` 是它的特例。\
    约束：放进 `Rel/Core` 的（结构，`×` `+` 恒等与复合的实例，陈述在它上面的定律）须留在 `{propext, Quot.sound}` 内。探针：list 的四律今天依赖 `Classical.choice`（下表），
    所以 list、`E`、`PF` 的实例留在 `Rel/Lang/Laws`（它们的 `map` 在 `Obj.El` 上，本来就不在 Core），不搬进 Core。
    （2026-12-06 owner 取消这条公理约束：Core 允许 `Classical.choice`；实例留在 `Rel/Lang/Laws` 仍因 `Obj.El` 不在 Core。）\
    未取：K　只有 `PF`，四律与 UP 陈述在 `PF` 与 `Obj.El` 上],
)

探针（`/data/tmp/fixf/`，不在仓库里；`lean` 对主检出 `cd2e5de` 的 olean 检查，各 0 error）：

#tbl(c-run, (auto, 1.5fr, 1fr), ([探针], [量了什么], [结果]),
  [`probe.lean`], [直接写 `inductive Fix (F) | mk : F.app (Fix F) → Fix F`；`Obj` 与 `PF` 互归纳], [前者被 kernel 拒绝（非严格正）；后者被接受，无公理],
  [`probeU.lean`（P1）], [`F = 1 + X×A×X` 在 `Rel.Core.Rel` 上：行类型、`TreeOK`、函数 `α`（结果保持 `TreeOK`）、`α° = (graph α)°`、
    `F(X)` 只用 `junc` `rprodMap` `inl` `inr`、`⦇h⦈ = μX. α° F(X) h`；Lambek（`α` 单且满）；一个值 `node(null, a, null) {⦇size⦈} 1`；相等用 `decide`],
    [都能陈述；Lambek 与该值已证；公理只有 `propext` `Quot.sound`],
  [`probeObj.lean`（P1）], [玩具 `Obj` 与 `PF` 互归纳并带 `fix`：`El` 与 `PF.Sh` 的互递归；`El` 原有五条等式；`deriving DecidableEq, Repr`；`El` 上的 `DecidableEq`；常量里含 `fix` 的 `F`（树的树）],
    [都通过，无公理；五条等式仍是 `rfl`。`(PF.Sh F).1 = El(F(1))`：闭的 `F` 是 `rfl`，变量 `F` 不是（归纳证出）],
  [`probeCells.lean`（P2）], [一个 `cells` 键，`els` 两列（`sum` 布局：`u1` 的 tag 加带 null 的 `A` 列），4 个格即上面白话里的四个值；Lean 体 `ascCodes` `ascGrade` 与 Rust 的 `kasc` `kseen`],
    [两边都给出次序 `3 0 1 2`；`kseen` 给 3 组、组号 `0 1 1 2`。`ValsB.cols`（`Rel/Run/Canon.lean:32`）对任何 `arr` 侧已把 payload 的全部列作为 `els` 传入],
  [`probeAx.lean`（P5）], [`#print axioms`：list 的四律与 `×`、`E` 已证的律], [`mapDen_id` `mapDen_comp` `mapDen_recip` `mapDen_mono` 依赖 `Classical.choice`；`rprodMap_comp_id` `EDen_comp` 只用 `propext` `Quot.sound`],
)

- 没有量的：真实的 `Obj` 加一支之后各模块的 `match` 与派生实例；对任意 `PF` 的 Lambek（只证了 `1 + X×A×X` 一例）；`hyloUP`；一侧是 `μ(F)` 的真实 `Tab` 经 `canon` 的全程。都在步 6、7、11 里做。
  ✅ 3cc0a32：真实的 `Obj` 加了 `fix` 一支，对任意 `PF` 的 Lambek 已证（`Rel/Lang/Laws/Lambek.lean`）；✅ fac3a23：`hyloUP`。余下一项（一侧是 `μ(F)` 的真实 `Tab` 经 `canon`）在步 7。

== 取代什么、保留什么

- 取代：`hyloG` 的「从两个类型猜 `G`」→ 显式 `PF`；`foldUP` `foldrUP` `forest_ind` 三份各自的归纳 → `hyloUP` 与 `hyloInd` 的特例；list 的三条 fusion → `hyloFusion` 的特例，四条 `mapDen_*` → `listRelator` 的实例；relator 定律今天只有 list 的一份：它是 type functor `T` 的，留下；对 `PF` 的一份是新加的，不取代它；两份与 `×` `+` 的律都成为 `Relator` 的实例（P5 = L；`E` 是 lax，不是），陈述不变；
  `μ(F)` 的值的布局「节点表加根键」→ 树的数组布局（§8.7）；`⦇h⦈` 在 `μ(F)` 的值上的运行「`GenK.hylo` 读 `α°` 这张表」→ 适用时按层运行 `Tab.cataRounds`（✅ 986fbaa、1f3a255，§8.7），否则仍走 `GenK.hylo` 读 `α°`（节点路径，决定 D）。
- 保留：`Tm` 的 28 个构造子（P1 = U：加叶子 `α` ✅ 3f80c85）；`fold` `foldr` `mu` 的运行（`Tab.foldRounds`、`Tab.muLin`、`Tab.fixOn`）；5 个 kernel；数组布局；
  `hylo(c, h)` 在键上余代数 `c` 上的运行 `GenK.hylo`（P10 = X：原样保留；它的两处 `Tab.mu` 与环检查 `Tab.nu` 不变）；
  `Party` 的 `UnderR`（`μX. 𝟙 ∪ B° X` 是线性 `μ`，不是 hylo，不受影响）。

== 工作表（P1–P5、P9、P10 已定）

#tbl(c-run, (auto, 1.4fr, 1fr, auto), ([步], [内容], [文件], [依赖]),
  [1], [✅ 5858ed8。`PF`（`const (A : Obj)`，暂不互归纳；步 6 改为互归纳）、`PF.app`、`PF.map : Tm A B → Tm F(A) F(B)`；`hyloG` 的 `X` `×` `+` 规则改为读出 `PF` 再调 `PF.map`，`[ ]` 规则（`mapRow`，与 `T` 的复合）不变], [`Rel/Run/Lang/Tm.lean`、`Elab.lean`], [—],
  [2], [✅ a45d46d。`PF.mapDen`、`PF.map_den`；结构 `Relator` 与 `×` `+` 恒等、复合的实例（在 `Rel/Core`，构造性；P5 = L）；`PF`、list 的实例（在 Lang；`E` 是 lax，不是实例；list 的四律已证，依赖 `Classical.choice`）], [新 `Rel/Core/Relator.lean`、新 `Rel/Lang/Laws/Relator.lean`；`Den.lean`], [1],
  [3], [✅ c36ceae。`∋ᶠ`、`F(R) ∋ᶠ ⊑ ∋ᶠ R`、局部性；`Tm.kids` `Tm.den_local` 按它重述], [`Relator.lean`、`Tm.lean`、`Den.lean`], [2],
  [4], [✅ fac3a23。`hyloUP`、`hyloInd`（陈述在 `Relator` 上）；引理 `foldStep = [nil,snoc]° F(X) [⊤ ran(e), S]`（与 `ʳ` 的一条）；`foldUP` `foldrUP` 改为 `hyloUP` 的特例、`forest_ind` 改为 `hyloInd` 的特例（三条的陈述不变）], [新 `Rel/Lang/Laws/HyloUP.lean`（GEN-F3 并入 `Rel/Core/Initial.lean`）；`FoldUP.lean`、`PartyCost.lean`], [3],
  [5], [✅ dcc6737。`⦇e,S⦈ = hylo([nil,snoc]°, [⊤ ran(e), S])` 与 `ʳ` 的一条：构造子与定义的绑定定理], [`Rel/Lang/Laws/FoldUP.lean`], [4],
  [6], [✅ 3cc0a32、3f80c85（叶子 `α`）、6f19ec2（elaboration）。`Obj.fix`（`Obj` 与 `PF` 互归纳）、`PF.Sh`（行类型与子节点数 `m`）、`El(μ(F))` = 行表加 `TreeOK`（P1 = U，§8.2）、叶子 `α` 及其 `den`、Lambek 同构；`⦇h⦈` 在源为 `μ(F)` 时 elaborate 为 `hylo(α°, h)`], [`Rel/Run/Core.lean`、`Tm.lean`、`Den.lean`、`Elab.lean`], [1],
  [7], [`μ(F)` 的列 = `arr` 布局，`els` = preorder 节点行（§8.7）：`Schema` 把 `μ(F)` 布局为格 `lo` `hi` 加节点行 `d`、`F(1)` 的列（P9 = V：存 `d`，不存 `p`）；`α`（`cat` 加一行）、`α°`（一遍 `scan` → where，共享节点行）；
    `ValsB.cols` 的 `.fix` 一支：一个 `cells` 键，`els` 取形状列，不含 `d`（P2 = E）；检查 `Tab.treeCheck`（`d` 与形状一致，报错写出节点与两个子节点数；现只在 `input` 跑，✅ f13af83）；新的 `Gen.*` 常量同步改 `Expand.node`], [`Rel/Run/Lang/GenK.lean`、`Expand.lean`、`Schema.lean`、`Rel/Run/Canon.lean`；新 `Rel/Run/Tree.lean`。
    已做（列与 `PF` 伙伴）：`Rel/Run/Core.lean`（`ValsB` `.fix` 一支、`PF.Cols`、`row` `rowsImpl` `rowsImpl_eq`）、`Canon` `Gather` `Cols` `Struct` `Table`、`Tree`；✅ 232b221：`α` 按需运行（`GenK.ofVals`，`α°` 为 `Tab.alphaConv`）；✅ 38fbc13：`α°` 对任意 `F`（`Vals.alphaConvK`，`alphaConv` 在至多一个 `X` 位置时派给 `alphaConv1`）；原生 / C 计划布局（决定 G）随 plan 侧删除（cfbe4db），不再是项；`Obj.key` 与 `Rel/Rep*`、`ObjOrder` 的定理未改], [6],
  [8], [✅ 42160d5、b1c5e7b、795054e。表层（P3 = G、P4 = J）：对象参数（`PF` 的位置改为编号的位置）、`μ( )`、`G(R)`、陈述形式 `φ : G₁ ⇝ G₂`；B&dM §2.6 的例子作为程序（`(+m)` `even` `≥`）；relator 与 lax 定律对 `G` 陈述], [`Grammar.lean`、`Elab.lean`、`Rel/Programs/Aop/`], [6],
  [9], [✅ FIXF-9。本文 §2 的「递归」行、§4.2 的 `hylo` 行、§7 的归属表按结果改写], [本文], [各步之后],
  [10], [✅ 986fbaa、1f3a255。`Tab.cataRounds`：`⦇h⦈` 在 `μ(F)` 列上的按层运行（§8.7 的五步；函数快路与关系路）；`d → p`（`Tab.parents`）只给检查与显示用], [`Rel/Run/Tree.lean`], [7],
  [11], [✅ 986fbaa、1f3a255：`Tab.cataRelStep_rep`、`Tab.cataFnStep_rep`、`Tab.cataFnRounds_levels`、`GenK.cata_sound`（`cataRounds` 的结果 `= ⟦hylo(α°, h)⟧`，无 `places` 前提）。思路：证它满足 `X = α° F(X) h`，再由 `hyloUP` 得唯一（良基量 = 格的行数）；`Tab.treeCheck` 通过 ⟹ `TreeOK`；`α` `α°` 保持 `TreeOK`], [新 `Rel/RepTree.lean`], [4、10],
  [12], [✅ f24ae60（`Tm.treeMapGen`、`GenK.treeMap_sound`）。`T(f)`：`f` 在 payload 上是函数时的一遍列 map，定理 `= ⟦⦇F(f, 𝟙) α⦈⟧`；其余情形运行定义本身（经步 10）], [`Rel/Run/Tree.lean`、`Rel/RepTree.lean`], [8、10],
)

- 步 8 的现状：陈述形式 `φ : G₁ ⇝ G₂` ✅ bcf7425（`prefix : F ⇝ F`，`A5_7_ListBeads`）；relator 与 lax 定律对声明的 `G` 陈述，以 `by lemma(G)` 引用对 functor 泛化的引理（`theorem` 与 `φ : G ⇝ G` 都可）：`by` 把引理先作用于 `G` 的 `PF`（`Embed.certify`），因为 `G(R)` 展开后的项无法反推 `G`；程序的 `G(R)°` 是 `convTm` 把逆推到叶的项，故 `gmapConv_den` 的左边写作 `PF.mapConv`（叶为闭关系时二者在每个 `F` 上相等，已证：`PF.convTm_map`）（relator 定律即 `PF.relator` 的字段，lax 的 `idG : G ⇝ G` 即恒等 lax 变换，不再逐条陈述：`A6_TreeTip` 的 `gmapId` `gmapComp` `gmapConv` `gmapMeet` `idG` 随它删除（GEN-TREE）；`PF.convTm_map` ✅ 795054e，在 `Rel/Lang/Laws/AopA6_TreeTip.lean`）。表层写法 `obj G(X) = …`、`μ( )`、`G(R)`、`by lemma(G, …)` 已可用（✅ 42160d5）。

== 决定（2026-11-30）

FIXF 复核（`/data/tmp/fixf-review/review.md` §4）的五项，owner 都选了推荐项：

- D：按层运行不适用的 `μ(F)` 上的 `⦇h⦈` 走节点路径 `GenK.hylo`；目标 B 以验收程序收口。因为 CLAUDE.md 的目标是「程序按所写运行，fused kernel 是由定理绑定的优化」，`⦇h⦈ ≜ hylo(α°, h)` 照写就是节点路径，代码已如此（`TmGen.lean:407`）。
- A：「`d − d[lo]` 是 preorder 深度」成为 `ValsB.WFOn` 在 `.fix` 一支的子句，由生产者证；`GenK.cata`、`α°`、`Tab.treeMap` 的逐次 `ValsB.treeCheck` 删去（`input` 保留；✅ f13af83）。因为 `d` 不在 `WF` 里时每个读者都要用解码加栈扫描重查，违反「kernel 在编码块上计算」。
- G：`μ(F)` 列的原生 / C 计划布局推迟。plan 侧已于 cfbe4db 删除（决定 K），此项作废。
- K：保留 `Obj.fix`，树不改成 LISTFIX 式的视图。因为它已绿、P2 = E 成立；改动要推翻 P1 = U 与决定 M 并重做步 6、7。
- M：保留 `Tm.gen` 里已证的折叠匹配器（`cataOf?_den`、`CataPeel.den`），不加 `Tm` 构造子 `cata`。因为匹配器已有证明；加构造子要推翻 §8.1 项 5，并给每个 `Tm` 遍历加一支（`alpha` 叶子用了 3 次提交）；下一个 fused 模式再加构造子。

决定的落实（每步一个 agent；R0 与 R8 是机械步；全部 ✅）：

#tbl(c-run, (auto, 1.6fr, 1fr, auto), ([步], [内容], [复用], [依赖]),
  [R0], [✅ 8aadd0f。`items.json` 与本文的状态修复（FIXF-8、10、11、12 的备注与依赖；本节）], [—], [—],
  [R1], [✅ 38fbc13。`α°` 对任意 `F` 运行（解除一个 `X` 位置的限制，`Vals.alphaConv`）：相对深度、`whereCol` 取子节点起点、`Tab.rollF` 放到 `X` 位置。验收：节点路径到 `α°`], [`Tab.levels` 的前四行、`whereCol`、`Tab.rollF`], [R2],
  [R2], [✅ f13af83。`d` 进 `WFOn`：子句加生产者的证明，再删 `GenK.cata`、`Tab.treeMap` 的逐次检查（先一个 opus 步，再每个文件一个 sonnet 步）], [`treeCheck_fix`、`Vals.alpha_spec`], [—],
  [R3], [FIXF-12g：`Tm.gen` 接 `Tab.treeMap`，`GenSound`（✅ f24ae60）], [`Tab.treeMap_holds_rel`、`TreeMapBody.den`], [—],
  [R4], [✅ 90cf688（`fixBinAccept`）、02cb6d7（`A6_TreeTip` 移植；GEN-TREE 起这些行在 `Rel/Lang/Test/FixTree.lean`，`A6_TreeTip` 已删）。验收程序（二叉树 `μ(1 + X×X)`：`two α°`、`leaf ⦇h⦈`、`two ⦇h⦈`、一个非空树上的 `T(f)`），放进 `Rel/Lang/TestFixCata.lean`，之后移植 `A6_TreeTip`], [`Tm.cata_cancel_den`、`Tm.cataUP_den`], [R1],
  [R5], [✅ bcd76d0（`showTree`）。`print` 一个 `μ(F)` 的值], [`ValsB.row` 在 `.fix`], [R1],
  [R6], [✅ 986fbaa。融合运行在多个位置：`Tab.cataFnStep` 的定理与单层的轮数定理（优化，R4 通过后）], [`rollF_row`、`levels_children`、`Tab.cataRelStep_rep` 的类比], [R4],
  [R7], [✅ 1f3a255。`GenK.cata` 选路（`GenK.cataLevels`，§8.7 第 4 步）：多个 `X` 位置走函数步，守卫不过或报错退到节点路径；`places ≤ 1` 的限制去掉], [R6、`GenK.cata_sound`], [R6],
  [R8], [✅ FIXF-9。文档行（§2、§4.2 `hylo`、§7、§8.4、§8.7）], [—], [R1–R7],
)

== 步 6、7 落地时定的两项

#tbl(c-run, (auto, 1fr, 1.2fr), ([问题], [已定（决定者）], [理由]),
  [步 7：`μ(F)` 的列在 Lean 里是什么类型], [
    #strong[已定：M]（fable）。`ValsB` 加 `.fix` 一支，它的 payload 是与 `ValsB` 互递归的伙伴 `PF.Cols`；`Obj.fix` 与 `PF` 不改。
    ✅ 已在 master（步 7）],
    [`.fix F` 一支若递归到 `F.app .one`，它不是子项，结构递归不过；所以 payload 由 `PF` 上的伙伴给出],
  [步 6：叶子 `α` 的类型], [
    #strong[已定：带等式字段]（FIXF-6f，3f80c85）。`alpha (F) (h : A = F.app (.fix F)) : Tm A (.fix F)`；`α°` 是 `conv (alpha F rfl)`],
    [等式 `h` 代替下标 `Tm (F.app (.fix F)) (.fix F)`：`cases` 不能对这个下标做（`Rel/Run/Lang/Tm.lean` 的 doc comment）],
)

== 程序里的多项式 relator：`F(R)` 怎样写、怎样运行

先例后式，`G(X) = 1 + X×A`，`R = {(1,7),(1,8)}`，跟踪 `inr(1, a)`：

```
inr(1,a) {inr°} (1,a) {⟨π₁R, π₂⟩} (7,a) {inr} inr(7,a)     以及 inr(8,a)        // R 有两个像，G(R) 就有两个像：G(R) 是关系，不只是 map
G(R) = [inl, (R×𝟙) inr] = inl° inl ∪ inr° ⟨π₁R, π₂⟩ inr                       // PF.map 展开成已有的构造子，没有新的运行路径
```

- 声明（P3 = G）：写 `obj G(X) = 1 + X×A`，文法即 `1 | A | X | F+F | F×F`，右侧是已有的对象表达式加参数名（`[ ]` 套着 `X` 时是与 `T` 的复合，下表末行，不可取 `fix`）。不声明时仍可
  直接写上面第二行的右侧（`×`、`[· , ·]`、`inl` `inr`、list 的 `L( )` 今天都可写）。
- 类型里并排写即函子作用，向右嵌套（2026-12-01 已定）：`N P L A` 就是 `N(P(L(A)))`，同书上的 `NPLA`；多个参数的函子保留括号，`F(N A, N P L A)`；项里并排仍是复合，`N(S)` 的括号不省。
- `R` 是任意关系时每一例都能运行，结果是有限表：`F(R)` 在需求键（`Known.dom`）上求值，同 §1 的 `lazy`。
- `F(R)` 作用的是 `F(A)` 的值，它按 §1 的 `sum` `prod` `arr` 列布局，不是树：下表与 `μ(F)` 的列布局无关，该布局不改它。`μ(F)` 的列里出现的是形状 `F(1)` 的列（同一套布局），
  `⦇h⦈` 每层的 `F(X)` 由形状列加子节点的值列拼出（§8.7 第 3 步），不经下表的 join。

#tbl(c-sem, (auto, 1fr, 1.4fr, auto), ([F 的情形], [展开成的项], [运行（§4.2、§4.3 的行）], [kernel]),
  [`X`], [`R`], [`R` 自己的表], [—],
  [`1`、常量 `A`], [`𝟙`], [`lazy`：`dom` 已知即 `dom ⟨K, K⟩`（`asc → seen → gather`）], [`asc` `seen` `gather`],
  [`F₁×F₂`], [`⟨π₁F₁(R), π₂F₂(R)⟩`], [`π₁ ≫ F₁(R)` 是在第一列上的 `≫`（按该列 `asc`、取组、组内展开）；`⟨ , ⟩` 是 `Tab.pair`
    （`Rel/Run/Struct.lean:160`）：按源行相等再做一次 `Tab.comp`。`R×𝟙` 因此是两次 join，不是一次：没有「在一列上 join、其余列随行带走」的融合形式],
    [五个都用],
  [`F₁+F₂`], [`inl° F₁(R) inl ∪ inr° F₂(R) inr`], [`inl°`：按 tag 列取行（`Tab.inlConv`，`Struct.lean:182`：`scan` 取反 tag → where → `gather` → `canon`）；
    `inl`：加 tag 列与另一侧的空列；`∪`：拼接 → `canon`（`Rel/Run/SetOps.lean:42`）。即带 tag 的并],
    [`scan` `scatter` `gather` `asc` `seen`],
  [`T(F₁)`，写作 `[F₁]`（与 list 的 type functor 复合，不是 `PF` 的情形）], [行 `F`（`mapRow`）作用于 `F₁(R)`], [`Tab.map`（`Rel/Run/Fix.lean:165`）。`F₁(R)` 在这些元素上是函数时一遍：格宽 `scan(sub)` → EXPAND → `gather` 成平铺 payload →
    `⟨pos, v⟩ ≫ R` → 像按位置序即新 payload。某元素 0 个或 ≥ 2 个像时退为左折叠 `⦇nil, ⟨π₁, π₂R⟩ snoc⦈`（`Tab.foldRounds`），轮数 = 最长格的长度],
    [五个都用；关系情形另乘轮数],
)

- 与 `hylo(c, h)` 的关系：键上余代数的 `hylo(c, h)` 的体是 `c F(X) h`，`X` 是这一轮已算出的节点值的表（一般是关系）；`GenK.hylo`（`Rel/Run/Lang/GenK.lean:344`）每轮
  运行的就是上表的行。所以多项式 relator 不需要新 kernel，也不需要 `μ(F)` 的列（P2）就能运行。
- 与 `μ(F)`、`⦇h⦈` 的关系：`⦇h⦈` 的含义仍是取 `c = α°` 的同一个 `μ`，但在 `μ(F)` 的值上它不这样运行，而是 `μ(F)` 列上的按层运行（§8.7）；
  `T(R)` 与非函数的 `R` 也在那里。
- 可做的融合（未提议，按 §4.5「融合 kernel」等量出需要）：`R×𝟙` 的一次 join；`[R]` 在关系情形的一遍展开（每格像数的乘积行）。各配定理「= 上表的复合」。

== 复核：「数组是唯一的数据结构」

逐条对照代码。结论先行：代码里唯一的#emph[存储]是列（`Vals`，`Rel/Run/Core.lean:506`），但含义有两种——表的含义是集合，数组值的含义是 `List`。

#tbl(c-run, (auto, 1.5fr, auto), ([论点], [代码里的事实（文件:行）], [判定]),
  [赞成 1：一套 kernel、一种 Expand/Gen 形状], [5 个 kernel（`crate/RELK.txt`）；每个 `Obj` 都是若干列。但列的布局已有四种，不止数组：`prod` 多列、`sum` 的 tag 加两列、
    `arr` 的 `lo` `hi` 加 payload（`Core.lean:423-429`），以及位矩阵 `Rel.bits`（`Rel/Run/Lang/Lazy.lean:23-31`）], [成立；「数组」应读作「列」],
  [赞成 2：数组 = `μ(1+X×A)`，数组的 fold 是泛型 fold 的特例], [`foldStep` `foldrStep`（`Rel/Lang/Den.lean:239-255`）、`foldUP` `foldrUP`（`Rel/Lang/Laws/FoldUP.lean:13-82`）。
    数组同时是 `1+A×X` 的初始代数；「特例」今天是两份各自的证明，§8.1 项 7 才把它们变成特例], [成立 ✅ fac3a23（原：待 §8.4 步 4）],
  [赞成 3：序与重数是显式的], [`Obj.arr` 的注释「order and multiplicity are part of the value」（`Core.lean:420-426`）；`El (.arr b) = List b.El`（`Core.lean:444`）], [成立],
  [赞成 4：一种含义（`List`）], [数组#emph[值]的含义是 `List`（`Obj.El`，`Core.lean:441-446`）；#emph[表]的含义是谓词 `Tab.Holds R x y ↔ ∃ i, key.row i = x ∧ val.row i = y`
    （`Core.lean:669-670`），行的次序与重复不在含义里], [要改：两种含义],
  [反对 1：集合有多种数组表示，`∪` `∩` 的律只在置换与重复之下成立，范式要排序或去重], [律不是「至多差一个置换」：`union_holds` 是 `Holds` 上的恰好相等（`Rel/RepSetOps.lean:280-288`）。
    范式存在：`Tab.canon` 与证明 `Tab.Canonical`（`Rel/Run/Canon.lean:54-61`）。代价属实：`Tab.union` 是拼接 → `canon`（`SetOps.lean:42`），每次一遍 `asc` 加 `seen`。
    已有的减免：产生处已知 canonical 时用 `…Of` 形式跳过 `canon`（`lamOf`，`Rel/Run/Div.lean:40`）。格内的集合（`𝒫B` 存为 `[B]`）：`lamDen` 只取严格升序的那一个 list
    （`Den.lean:507-510`，`Pairwise B.lt`），`setify = Λ(∋)` 把任意数组规范化], [前半不成立（含义已是集合）；代价成立],
  [反对 2：树没有原生布局], [`Obj` 没有树的情形（`Core.lean:423-429`）；今天的树是键关系加 `hylo`（`Rel/Programs/PartyCalc.lean:42`，`GenK.lean:344`）],
    [今天成立；§8.1 项 8 改为 `arr` 布局后不成立：它是 `[ℕ × F(1)]` 的列加不变量 `TreeOK`，仍是列，不是新的存储],
  [反对 3：没有序或索引时按键查找是 O(n)], [`≫` 每次按中间列排序两侧（`Tab.comp`，`Rel/Run/Comp.lean:127-134`；§4.2 的 `≫` 行），不保留索引。已有的两条快路：键是位置时（key 对象是 `.long` 的数对象，§2）
    查找是 `gather`；canonical 表上的二分 `Vals.bisect`（`Rel/Run/Merge.lean:32-45`，`Vals.rank_spec`，`Rel/RepMerge.lean:327`）。但二分只被 `Tab.mergeDiff` 调用。
    未读：`Tab.comp` 是否利用一侧已 canonical], [对 `≫` 成立；位置键与二分是例外],
  [反对 4：不可变更新是 O(n)], [`Tab.mergeDiff`（`Merge.lean:64-84`）不再排序 `X`，但仍写出整个 `X'`（§4.4「没有解决的」）；`snoc` `cat` 重建 payload（§4.3 的 `cat` 行）。
    便宜的只有拆：`cons°` `snoc°` `cat°` 共享原 payload（§4.3）], [成立],
  [反对 5：bag 与 `𝒫` 没有规范数组], [`𝒫` 有：按 `Obj.lt` 严格升序（`lamDen`；`Obj.lt` 在 `Rel/ObjOrder.lean:50`，float 经保序位映射，§7 TODO 3）。bag：索引里没有名字含 bag 或 multiset 的声明，rel 没有这个对象], [`𝒫` 不成立；bag 成立（不存在）],
)

对三条建议：

#tbl(c-run, (auto, 1.5fr, auto), ([建议], [代码里的事实], [差什么]),
  [数组只作存储], [已是现状：CLAUDE.md「`Arr` is the implementation, `List` is for proofs only」；表的含义是谓词], [只差表述（P6 = N，已定）],
  [「集合」= 已排序去重的数组，作为带类型的不变量；`∪` = 归并，查找 = 二分], [不变量存在但不是类型：表上是证明 `Tab.Canonical`，格内写在 `Λ` 的含义里；`[B]` 这个类型不区分集合与 list。
    归并与二分已写好并已证（`Tab.mergeDiff_holds`，`RepMerge.lean:698`），但 `use_site` 显示调用者只有 `Rel/Run/Merge.lean`、`RepMerge`、`MergeTest`：
    ✅ d9d6194：`muLin` 与 `star` 的每轮经 `Tab.unionDiffSel`（`Rel/Run/Merge.lean`）调用 `mergeDiff`，与 §4.4 的选用规则一致
    （原：没有运行路径用它。这与 §4.4（草稿）写的选用规则「`m·L ≤ n` 时用 `mergeDiff`」不一致，代码里 `Tab.muLin` 不调用它）], [类型（P7 = O，已定：不加）；接线（P8 = T，已定）：`muLin` `star` ✅ d9d6194，`∪` `−` 与 `≫` 的 `bisect` 未做],
  [「树」= 带键的节点表数组], [现状（`Party`、`Quicksort`）是程序自己的键关系，不是 `μ(F)` 的值。owner 否决把它作为 `μ(F)` 的布局（2026-11-28）；
    `μ(F)` 的值改为`arr` 布局（§8.7）：preorder 的节点行，没有键], [P9 = V、P10 = X，已定（§8.7）],
)

已定（owner，2026-11-28）：

#tbl(c-run, (auto, 1fr, 1.2fr), ([问题], [已定（决定者）], [理由；未取的选项]),
  [P6 这句话怎样表述], [
    #strong[已定：N]（owner，2026-11-28）。改为「列是唯一的存储；表的含义是集合（谓词），数组值的含义是 `List`；集合是数组上的不变量（升序去重），树是数组上的不变量（`μ(F)` 列的 `arr` 布局，§8.7 的 `TreeOK`），图是键关系（`Tab`）」],
    [N 与代码一致，只改 CLAUDE.md 与本文的措辞。未取：M　保留「数组是唯一的数据结构」],
  [P7 集合要不要是 `Obj` 的一种], [
    #strong[改定：R]（owner，2026-12-12；原 O，2026-11-28）。`𝒫B` 是对象 `A.P`（SET-TYPE bfb551f），`Λ : A ⟶ 𝒫B`、`τ ≜ Λ(𝟙)` 照 AOP；升序去重数组是它的存储，只在 kernel 与 `Den` 中可见；`setify ≜ Λ(∋)` 取代 `unelems`。#strong[改定：Z = L3 + M2]（owner，2026-12-15；原 L2，2026-12-13）：`𝒫B` 的含义是商类型（`Finset`）；set 与 bag 的格存升序数组，只在建立格时（`setify`、`bagify`）排序一次；格的相等是逐项比较（遇第一个不同即停）；跨行按格值分组、去重仍用 `asc` + `seen`：M2 的 `hgroup` 实测后不建（HGROUP、HGROUP-A 实测：真实调用点上省不到 1.5 倍——格值分组上限 53 ms，占 tick-check 0.4%；原子键 `compGroups` 上 hash 分组 + scatter 在 10 线程只有 `kasc`+`kseen` 的 0.65–0.85 倍，`/data/tmp/set-unsorted/lessons.md`）。此外 Rel 不隐式排序，要序处写显式 `asc`],
    [零代价，`[B]` 上的集合律仍要带 `setify`。未取：R　加对象 `set B`（`Obj` 多一个构造子，是 `arr` 的孪生布局；撤销 D2 = C）],
  [P8 已排序的事实用不用于 `∪` `−` `≫`], [
    #strong[已定：T]（owner，2026-11-28）。接线：两侧已 `Canonical` 时 `∪` `−` 与 `muLin` 的每轮走 `mergeDiff`（规则 `m·L ≤ n`）；`≫` 的一侧已按中间列 canonical 时用 `bisect`],
    [不加 kernel，`∪` `−` 的定理已有（`mergeDiff_holds`）；`≫` 用二分是新代码加新定理，且小调用多（§4.4 的代价表），要先量。未取：S　现状（`union` = 拼接 → `canon`；`mergeDiff` 无调用者）],
)

== `μ(F)` 的列是树的数组布局：布局与 `⦇h⦈` 的运行（✅ 已在 master，见各行；原：设计，待审）

`μ(F)` 的一列不是新种类的表：它就是 §8.1 项 8 的 `arr` 布局，`els` 取 preorder 的节点行（`d` 加形状 `F(1)` 的列），第 `i` 格 `[lo[i], hi[i])` 读成 `els` 的一段，即一棵树。
字段与 `arr` 相同（`m` `lo` `hi` 与 payload），但在 Lean 里它是 `ValsB` 自己的 `.fix` 一支，不是 `arr` 的特例：payload 是 `d`（`Arr .i64 m`）加 `PF.Cols F m`，行类型是 `F.Sh.1`，不是 `Obj.El`。
原因：`.fix F` 一支若递归到 `F.app .one` 就不是子项，结构递归不过；`PF.Cols` 与 `ValsB` 互递归，每个下降到 payload 的 `ValsB` 函数有一个 `PF` 伙伴，`arr` 的切片读法 `sliceRows` 与 sum 的读法 `sumRowOf` 等组合子由两边共用，不抄逻辑。
一格读出的行不成树（`TreeOK` 不成立）时读作 `Obj.dflt`（`Obj.treeOf`）。
所以一棵树是一个节点行的数组；没有树专用的表，也没有树专用的 kernel。以下「格」「节点行」都按这个意思读。

来源：Stevan Apter,「Treetable: a case-study in q」, Vector 24(4)（`archive.vector.org.uk/art10500340`）。
读法：经网页抓取工具的两次摘要读到，不是逐字的原文（直接下载被站点拒绝，403）；下面引的 q 片段是摘要转述的，采用前应对照原文。
该文 §2 给出父向量：`p[i]` 是元素 `i` 的父的下标，根指向自己（例 `p:0 0 1 1 0 4 5 5 5`）；§3 的 treetable 是记录按父子关系排列的 keytable，
叶是底表的记录，父是子的汇总（rollup），根是总计。该文没有深度列；行按 preorder 排是从它的例子与 `construct` 按路径键排序推出的，文中没有这个词。
Hsu 的论文按 owner 的更正没有采用，本节不引它。下面凡写「Vector §n」的都是这篇文章。

先例后式，`F(X) = A + X×X`，`α = [tip, bin]`，形状 `F(1) = A + 1×1`（按 §1 的 `sum` 布局：tag 列加可空的 `A` 列）：

```
bin(tip(a), tip(b))                          t = bin(bin(tip(3), tip(4)), tip(5))
i  tag  A  d  p                              i  tag  A  d  p        // i = preorder 位置 = 节点号
0  bin  ·  0  0                              0  bin  ·  0  0        // 根：p[0] = 0，指向自己（Vector §2）
1  tip  a  1  0                              1  bin  ·  1  0
2  tip  b  1  0                              2  tip  3  2  1        // d = 到根的步数；p = 左边最近的 d 少 1 的行
                                             3  tip  4  2  1
                                             4  tip  5  1  0
t {⦇𝟙, plus⦈} 12：
层 2  节点 2 3        tip           值列 v₂ = 3 4
层 1  节点 1 4        bin, tip      节点 1 的子节点 = 层 2 的第 [0, 2) 个：(3, 4) {plus} 7；节点 4：5      v₁ = 7 5
层 0  节点 0          bin           子节点 = 层 1 的第 [0, 2) 个：(7, 5) {plus} 12                         // 3 轮 = 最大深度 + 1
```

#tbl(c-run, (auto, 1fr), ([列], [内容]),
  [格 `lo` `hi`], [一个 `μ(F)` 的值 = 节点行的区间 `[lo, hi)`：一棵子树的全部节点，按 preorder 连续。与 `arr` 的格同一个东西（§4「5 个 kernel」的 `lo` `hi`）：
    多个格可以共享、嵌套同一份节点行（一个节点的子树是它所在格的子区间）],
  [`d`], [节点到所在树的根的步数。存的是它被建造时所在的树里的深度；读一个格时用相对值 `d − d[lo]`。
    `d` 不是独立的事实：形状行的序列已经决定了树（每行带着自己的子节点数），所以相等与含义都不看 `d`（P1 = U、P2 = E）。
    存它是因为由形状算深度要一遍带栈的顺序扫描（一行可以同时结束任意多个祖先），不是 `Op` 集里某个运算的 `scan`；有了 `d`，分层是一次 `asc`。
    它由 `α` 生成（`scan(add)`），不由人维护；`TreeOK` 说它与形状一致],
  [形状 `F(1)`], [一行 = `F` 把每个 `X` 换成 `1` 的值，按 §1 的 `sum` `prod` `arr` 列布局：`+` 是 tag 列（节点的种类），`A` 是 payload 列（`A = [A′]` 时是普通的 `arr A′` 列），`1` 不占列。
    节点的子节点数 `m` = 它的形状里 `X` 位置的个数（对 `PF` 归纳：`X` 为 1，`A` 与 `1` 为 0，`×` 相加，`+` 按 tag 取一支）。`PF` 是多项式，所以 `m` 只由 tag 列决定：
    `m` = 不在任何 `+` 之下的 `X` 的个数，加每个 tag 列按 tag 值查出的常数（该分支里不在更深的 `+` 之下的 `X` 的个数；该列为空时 0）。
    子节点依 `X` 位置从左到右的次序排，即兄弟在 preorder 里的次序],
  [`p`（不存，P9 = V）], [父节点的行号，根指向自己。`p` 是关系 `p : ℕ ⟶ ℕ`（函数，键是位置）；子节点关系是 `p°` 去掉根的自环，祖先是 `p p`、`p p p` …],
)

- `d → p`：`p[i] = max{ j < i : d[j] = d[i] − 1 }`，没有这样的 `j` 时 `p[i] = i`（根）。运行：每个节点出两行，作为父的 `(d[i] + 1, i)` 与作为子的 `(d[i], i)`，
  拼接 → `asc`（层、位置）→ 层内 `scan(max)` 向后填「最近的父行」→ `scatter` 回 `i`。与 §4「5 个 kernel」里 `gather` 用原语写出的那一条同形，不加 kernel。
- `p → d`：`d[i]` = `i` 沿 `p` 走到根的步数，即 Vector §2 的路径 `p scan i` 的长度减 1。运行：`d ← 0`，再每轮 `d ← d[p] + 1`（`gather` 加 `scan(add)`，根不动），轮数 = 最大深度。
- 良形（一个格）：`El` 里的 `TreeOK` 只看形状行（P1 = U，§8.2）。存储多一列 `d`，它与形状一致即下面三条，三条合起来推出 `TreeOK`（步 11）：`d[lo]` 在格内最小且只出现一次；相邻行 `d[i+1] ≤ d[i] + 1`；每个节点按 `d → p` 得到的子节点数 = 它的形状的 `m`。
  决定 A（2026-11-30，✅ f13af83）：「每个格内 `d − d[lo]` 是该行的 preorder 深度」是 `ValsB.WFOn` 在 `.fix` 一支的一条子句，由生产者各证一次：`α`（`Vals.alpha_spec`）、`α°` 与 `gather`（payload 不变）、`concat`（payload 追加）、`T(f)`（`d` 不动）。
  所以运行路径（`GenK.cata`、`α°`、`Tab.treeMap`）不再逐次检查；只有表从外面进来时跑一次检查（`input`）：`Tab.treeCheck` 在入口把列整列 `Coc.decode` 一次，在 Lean 数组上逐节点检查树形与深度（run-only 认可的例外 C，因为树小，§1.1），不过则报错并写出节点与两个数（`μ(F) column: node 4 has 1 child, its shape (bin) has 2`）。
  `α` `α°` `T(f)` 造出的表由定理保持 `TreeOK` 与这条子句（同 `Tab.Canonical` 与 `…Of` 形式的关系）。
- `α°`（拆根；任意 `F` ✅ 38fbc13，`Vals.alphaConvK`；未了：它重复了 `Tab.levels` 的前几行）：根行给出形状；它的子节点是格内 `d = d[lo] + 1` 的行，`scan` 测出 → where 得各子树的起点，相邻起点成格。一遍，只写新的 `lo` `hi`，共享节点行（同 `cons°`）。
- `α`（造节点）：新的根行后接各子树的行，子树的 `d` 加上（新深度 − 原相对深度）（`scan(add)`）：是 `cat` 行加一行。复制子树的行，代价 = 子树的大小；
  所以结果仍是树的 `⦇h⦈`（`h` 里有 `α`）总代价是各节点子树大小之和，至多 `n ·` 深度。

=== `⦇h⦈` 的运行：按层，自最深层向上（`Tab.cataRounds`，✅ 986fbaa、1f3a255）

含义不变：`⦇h⦈ = μX. α° F(X) h`（§8.1 项 5），是 `Core.Rel` 里的关系。下面是它在 `μ(F)` 列上的 fused 运行，由工作表步 11 的定理（`GenK.cata_sound`）绑定；与 `fold` 之于 `Tab.foldRounds` 同一种关系。

#tbl(c-run, (auto, 1.6fr, auto), ([步], [做什么], [kernel]),
  [1 展开], [需求的格 → 节点行，带格号 `G` 与相对深度（`∋` 行的 EXPAND 与 `gather`，§4.3）], [`scan` `scatter` `gather`],
  [2 分层], [`asc`（键 `d`，稳定，层内仍是 preorder）→ `seen` 得层界。元数列 `m`：每个 tag 列一次 `scan`（按 tag 值选常数），各列相加，不读 payload；层内 `scan(add)` 得 `m` 的前缀和 `s`。
    preorder 下，一层里各节点的子节点在下一层中连续且按父的次序排，所以节点的子节点 = 下一层的第 `[s, s + m)` 个：不需要 `p`，不需要 join], [`asc` `seen` `scan`],
  [3 一层一轮], [自最深层向上。本层的 `F(X)` = 形状列，加每个 `X` 位置一列（`gather` 下一层值列的第 `s + j` 个，`j` 是该节点里这个位置之前的 `X` 位置数，
    由 tag 决定，同 `m`）。没有别的情形：`PF` 里 `X` 只单独出现，值列不复制、不拼接。
    按 tag 取行（where），各自 `≫ hᵢ`，结果按节点 `scatter` 成本层的值列], [`gather` `scan` `scatter`；`hᵢ` 自己的行],
  [4 选路], [`GenK.cataLevels` 选路（✅ 986fbaa、1f3a255）：至多一个 `X` 位置时走关系步 `Tab.cataRelStep`，本层的值是表 `X : 节点 ⟶ B`，`X` 位置是 `子节点 ≫ X`（`≫` 行与 `Tab.pair`）；
    多于一个时走函数步 `Tab.cataFnStep`，值是与节点对齐的一列，先过运行时守卫 `F.places + L.T < 2^63`。守卫不过或任一轮报错，退到节点路径 `GenK.hylo`（读 `α°`；决定 D，2026-11-30），含义由定义给出。
    定理：`Tab.cataRelStep_rep`、`Tab.cataFnStep_rep`、`Tab.cataFnRounds_levels`（`Rel/RepCataFn.lean`）、`GenK.cata_sound`（= ⟦hylo(α°, h)⟧，无 `places` 前提）。
    关系步里没有像的节点没有行，它的祖先经 `≫` 也没有像：`h` 是部分的或多值的都由这一路给出，不报错], [五个都用],
  [5 取根], [层 0 的值按格号 `G` 给回需求的格], [`gather`],
)

- 轮数 = 最大深度 + 1，每轮只读相邻的一层。节点路径（`GenK.hylo` 读 `α°`，现只作退路）是 `Tab.mu` 的至多 `|N| + 3` 轮，每轮在全部节点上重算并 `canon`，另加可达节点 `μ` 与环检查 `ν`。
  按层运行不需要这两个：格内的行就是全部节点，非根的 `p[i] < i` 所以没有环。
- 「把子节点归并到父，以 `p` 为键」的特例：`h` 是结合的 `Op`（如求和）时，一层就是一次以 `p` 为下标的 `scatter(add)`；Vector §2 的 `@[count[d]#0;i;+;d]`
  （叶数据加到每个祖先，那里的 `d` 是叶数据不是深度）与 §3 的 rollup 是这个特例。它可作 fused 行，配定理「= 上表的五步」；未提议，等量出需要。
- 留下的：`Tab.fixOn` `Tab.mu` `Tab.muLin`（`μ` `ν`）不变；`Tab.foldRounds` 不变（见下「数组」）；`GenK.hylo` 运行键上余代数的 `hylo(c, h)`（P10 = X），并作为按层运行不适用时 `μ(F)` 上 `⦇h⦈` 的节点路径（决定 D）。
- 5 个 kernel 之外不加：每一步都是 §4 的 kernel 在 foR 列上的调用，没有一步解码。`d` 的值域是深度，foR 的位宽很小。

=== `T(f)` 与 `F(R)`

- `T(f)`（type functor，`F(A, X)` 两个位置，P3 = G）：`f : A ⟶ A'` 在出现的 payload 值上是函数时，`T(f)` 是 payload 列上的一遍 map，`d` 与 tag 列不动，`lo` `hi` 不动：
  取 payload 列 → `⟨pos, v⟩ ≫ f` → 像按位置序即新的 payload 列（§4.3 `F(R)` 行的函数情形，同一个检查「每个位置恰一个像」）。定理 `= ⟦⦇F(f, 𝟙) α⦈⟧`（工作表步 12，✅ f24ae60：`Tm.treeMapGen`、`GenK.treeMap_sound`）；`f` 不是 payload 上的函数时走 cata 或节点路径。
- `T(R)`，`R` 不是函数：一棵树对应到各节点独立取像得到的每一棵树（像数是各节点像数之积），某节点无像则整棵树无像。不走列 map：运行定义 `⦇F(R, 𝟙) α⦈` 本身，
  即上面的关系路，值是树（`α` = `cat`）。正确但贵：结果行数可以是指数的，这是关系本身的大小，不是布局造成的。
- `F(R)`（一层的 relator，§8.5）作用在 `F(A)` 的值上，那不是树，§8.5 的表不变。`μ(F)` 列里它只以「第 3 步拼出的 `F(X)`」出现：`X` 是函数时是 `gather`，`X` 是关系时是第 4 步的关系路。

=== list、rose tree 与数组

#tbl(c-syn, (auto, auto, 1fr), ([类型], [形状 `F(1)`], [数组布局里的树]),
  [cons list `1 + A×X`], [`1 + A`：tag 加可空的 `A`], [一条链：`d = 0 1 2 …`，`p[i] = i − 1`（根 `p[lo] = lo`），末行是 `nil`。payload 列就是元素按下标的次序],
  [snoc list `1 + X×A`], [`1 + A`], [同一条链从另一端读：根是最后一个元素],
  [forest `1 + A×X×X`（rose tree = `A ×` forest）], [`1 + A`：tag 加可空的 `A`], [`nil` 行没有子节点；`cons` 行带 `A`，两个子节点：先是它的子节点的 forest，再是其余兄弟的 forest。
    所以 preorder 里一个树节点后面紧跟它的各子节点，每串兄弟以一行 `nil` 结束；`n` 个树节点共 `2n + 1` 行。子节点数按 tag 是常数（0 或 2），没有随行变的格宽],
  [node tree `1 + X×A×X`], [`1 + A`], [`null` 行没有子节点、没有 payload；`node` 行两个子节点。`null` 行必须存：省掉它就分不出只有一个子节点时是左还是右],
)

- forest 的代价：`d` 是这个 `fix` 里的深度，第 `k` 个兄弟比第一个深 `k − 1`，所以按层运行的轮数 = 最长的「向下或向右」的链，不是 rose tree 的高度。

- 数组保持 `lo` `hi`（已定，§8.1 项 6；owner 2026-11-20）。按 DRY 它不是另一种东西：`[E]` 的格就是 cons list 的树，其结构列都能由位置算出
  （`d = i − lo`，`p = i − 1`，tag 在 `i < hi` 时是 `cons`），所以不存；不加 `μ(1 + E×X)` 的列。
- `Tab.foldRounds` 是 `Tab.cataRounds` 在这个情形的样子：层 = 下标，每层每格一个节点，第 2 步的 `asc` `seen` 不需要。两者各自由定理绑定到同一个定义 `hylo(α°, h)`；
  不把已证的 `foldRounds` 改写成 `cataRounds` 的实例（它的引理都在 `lo` `hi` 上陈述），等 `cataRounds` 写出后再看是否合并。

=== `μ(F)` 列上的运算：哪些要 kernel

每个运算先是关系，再是复合。结论：都不要新 kernel，都在编码列上。

#tbl(c-sem, (auto, auto, 1.5fr, auto), ([运算], [关系], [rel 中的复合], [要不要]),
  [父、祖先（Vector §2：`p[i]`）], [`p`、`p p`], [键是位置：`gather`], [只给检查与显示],
  [到根的路径、根（Vector §2：`p scan e`、`p over e`）], [`μX. 𝟙 ∪ X p` 的像], [线性 `μ`（`Tab.muLin`），或每轮一次 `gather`], [只给 `p → d`；`⦇h⦈` 不用],
  [子节点（Vector §2：`where p=e`；§6 的 `children`）], [`p°` 去掉根的自环；`Λ(p°)`], [按层运行里是前缀和区间 `[s, s + m)`（`scan`）；一般情形是 `asc → seen` 给 `lo` `hi`（`Λ` 行）], [要，已在第 2 步],
  [兄弟的区间], [`p p°`], [同上：同一个父的子节点在一层里连续], [要，同上],
  [叶（Vector §2：`til[count p] except p`）], [`m = 0` 的节点], [形状列上的 `scan`], [第 2 步的副产品],
  [子树（按 `d` 选）], [`α°` 及其迭代], [根的各子树：`scan` 测 `d = d[lo] + 1` → where（一遍）。全部节点的子树终点：自顶向下每层一次 `gather`（终点 = 下一个兄弟的起点，没有则取父的终点）], [`α°` 要；全部终点暂不要],
  [汇总到祖先（Vector §2、§3 的 rollup）], [`⦇h⦈`，`h` 是求和], [每层一次 `scatter(add)`，下标 `p`], [fused 行，未提议],
  [删除子树], [到 `μ(F)` 的 `⦇h⦈`，`h` 丢掉一些分支], [where 留下的行 → `gather`。存 `d` 时没有指针要改；存 `p` 时还要 `p − (p 之前被删的行数)`：`scan(add)` → `gather` → `scan(sub)`], [不作原语；有程序需要时作 fused 行],
  [提升（删一个节点，子节点归祖父）], [到 `μ(F)` 的 `⦇h⦈`], [该节点的子树区间内 `d − 1`（`scan`），再删该行；要子树终点], [同上],
  [加节点], [`α`], [`cat` 行加一行], [要],
)

=== 对 P1、P2、relator、`hyloUP` 的影响

- 含义仍是关系：这个布局只是 `μ(F)` 的列的 `rep`，`⦇h⦈` `T(R)` `α` 的 `den` 仍在 `Core.Rel` 里；§8.1 项 1–7、9 不变（`PF`、relator 四律、`∋ᶠ`、`hyloUP`、`hyloInd`、lax natural）。
- `hyloUP` 多一个用处：步 11 的定理由它证（`cataRounds` 的结果满足 `X = α° F(X) h`，`α° ∋ᶠ` 按格的行数良基，所以它就是 `μ`）。
- P1 = U（§8.2）：`El(μ(F))` 就是合法的 preorder 行表，`μ(F)` 的列是它的存储。P2 = E：`μ(F)` 的列的键是 `cells`，代价与数组相同。
- P5 = L 不受这个布局影响。P3 = G 给出可写的 `T(f)`。

已定（fable，按 owner 的「DRY, efficient」，2026-11-28）。owner 把 P9 P10 交给 fable；标准依次是：程序与证明写成一个（CLAUDE.md），DRY（`μ(F)` 的列是 §8.1 项 8 的 `arr` 布局），高效（内存 IO 是速度上限，在编码列上算）。
引用的代码都按索引（`decl_range`）读过；`Tab.cataRounds` 已在 master（§8.7），但 P9 的位宽比较仍是推导，没有量。

#tbl(c-run, (auto, 1fr, 1.3fr), ([问题], [已定（决定者）], [理由；未取的选项]),
  [P9 结构列存哪一个（`d` 与 `p` 都由形状行决定，存一个作索引；两个都存不列为选项）], [
    #strong[已定：V]（fable，按 owner 的「DRY, efficient」，2026-11-28）。存 `d`；`p` 不存，只在检查与显示时由 `d → p` 算出],
    [理由：程序与证明写成一个：`d` 是值，不是行号，一格读出的行表 `(d − d[lo], F(1))` 只由这一段行决定，所以 `rep` 仍是「读出每格的行」，同 `arr`（P1 = U）；`p` 是指向本列的行号，读出的行表还取决于这一段放在 payload 的哪里。\
    DRY：移动或共享 payload 行的运算在 `d` 上原样可用。`ValsB.gather` 的 `arr` 一支只取 `lo` `hi`，payload 不动（`Rel/Run/Gather.lean:124-135`）；`ValsB.concat` 只把第二侧的 `lo` `hi` 加 `m₁`，payload 走泛型的递归（`Rel/Run/Cols.lean:231-248`；`use_site`：`Rel/Run` 的 `SetOps` `Comp` `Div` `Merge` `Bits` `List`）。
    W 下 `p` 是 `lo` `hi` 之外的第三种位置列，这些运算各要一支专门的平移与一条引理（拼接时的平移是标量加，便宜；代价是多出的机制）。\
    高效：foR 的位宽按块定（`Column.widthAt`；块长 `2^lg`，`6 ≤ lg ≤ 16`：`Column.blk` `Column.lgOk`，`Rel/Kernel/Value.lean:226-236`）。`d` 的残差不超过深度；`p` 的一块里只要有一行的父在远处（根的靠后的子节点），这一块就要 `log n` 位；在链上两者相同，都是块长（推导，未量）。
    按层运行（§8.7 第 2 步）只读 `d`；W 每次先跑 `p → d`（轮数 = 深度，每轮一次全列 `gather`）。\
    两者相同的：`α°` 都不重写节点行（`d` 读相对值；`p` 的行号仍有效，但子树格的根不再指向自己，要改由「行号 = `lo`」认出根）；`α` 都要给每棵子树的行加一个常数（`d` 加深度差；`p` 加位置差，另把各子树的根指向新根）。删除子树：`d` 不改，`p` 要减去它之前被删的行数（§8.7 的运算表）。\
    未取：W　存 `p`（行仍按 preorder，格仍是区间），`d` 由 `p → d` 算出：父的查找是一次 `gather`，但 `⦇h⦈` 的按层运行不用它],
  [P10 键上余代数的 `hylo(c, h)`（`Party` 的 `kids(B)`、`Quicksort` 的 `c`）怎样运行], [
    #strong[已定：X]（fable，按 owner 的「DRY, efficient」，2026-11-28）。不变：键上的 `hylo(c, h)` 仍由 `GenK.hylo` 在键上运行（可达节点 `μ`、环检查 `ν`、自底向上的 `μ`）；树从不存储，`c` 把一个键关联到它的子节点的键；按层运行只用于 `μ(F)` 的值。
    owner 否决带键的节点表（§8.1 项 8），这里按它针对 `μ(F)` 的值的布局读，不指键上的 `hylo(c, h)`],
    [理由：程序与证明写成一个：X 的运行已有定理 `GenK.hylo_sound`（`Rel/Lang/GenKHylo.lean:29-85`，被 `GenSound.lean:1529` 引用）：它表示 `μX. c F(X) h`，没有良基前提（有环时是报错的表）。
    Y 要先证 `hylo(c, h) = hylo(c, α) ⦇h⦈`（§8.1 项 5：是定律，不是执行路径；要 `c ∋ᶠ` 良基），`Party` 的函子 `E×[X]` 不是 `PF`（`fix` 只取 `PF`，§8.1 项 1），还要先把程序改写成 forest `1 + E×X×X` 上的余代数。\
    DRY：Y 删不掉 X 的机制。展开 `hylo(c, α)` 本身就是键上的 hylo，仍要可达节点的 `μ` 与环检查 `ν`（`Rel/Run/Lang/GenK.lean:349-356`）才知道在哪里停，所以 Y 是在 X 之后再加一次按层运行，不是一条路径取代另一条。
    两条路径各管一个事实：关系给出的图（`Tab`，可共享，有环时报错）与 `μ(F)` 的值（树），即 §8.8 的边界。\
    高效：X 每个键只算一次；Y 把共享复制开：`c : k ↦ (k − 1, k − 2)`，根键 30（键 0 … 30），X 算 31 个节点，Y 展开 2 692 537 行（`T(k) = 1 + T(k−1) + T(k−2)`，`T(0) = T(1) = 1`）；展开还要按路径排序才得到 preorder（Vector §4 的 `construct`）。\
    X 自己的代价：第二个 `Tab.mu` 每轮在全部节点上重算，至多 `|N| + 3` 轮。每个节点只算一次的轮（`Hylo.rounds`，`Rel/HyloSpec.lean:46-50`：每轮只算子节点都已算完的节点）今天只有规范，`use_site` 只在 `HyloSpec` 内；接上它是 `GenK.hylo` 的优化，Y 不解决它。\
    未取：Y　先把 `c` 展开成 `μ(F)` 的值（`hylo(c, α)`，节点行的数组），再 `⦇h⦈` 按层运行],
)

== `μ(F)` 列的范围：`μ(F)` 的边界

逐条核对「每个 `μ(F)` 的值是一棵有限的有序树，一种布局盖住全部」：

#tbl(c-run, (auto, 1.5fr, auto), ([说法], [核对], [判定]),
  [`F` 由 `1` `A` `X` `+` `×` 组成时（`PF`，§8.1 项 1），`μ(F)` 的每个值是一棵有限的有序树], [成立：初始代数的值由有限次 `α` 造出，每个节点的子节点数有限。
    `F` 没有不含 `X` 的分支时（`F = X`、`F = A×X`）没有基例：elaboration 拒绝 `fix X` 与 `fix (A×X)`，不是空的类型，所以说法对被接受的 `F` 成立], [成立],
  [每个 `+` 分支是一种节点], [只对积之和的形式成立。`(1 + X)×A` 的 `+` 在 `×` 之下：不必先展开成 `A + X×A`，因为节点的种类就是形状 `F(1) = (1 + 1)×A` 的各 tag 列的值], [改为：节点的种类 = 形状的 tag 列],
  [分支里 `X` 的出现次数是子节点数，`A` 的位置是 payload], [成立：`PF` 是多项式，节点的种类（各 tag 列的值）定了，`X` 的出现次数就定了，是每个 tag 的常数，不随行变（`m` 的算法见 §8.7 的形状行）。
    rose tree 的「各行不同的子节点数」不在一行里：它是 forest `1 + A×X×X` 的一串 `cons` 行], [成立],
  [payload 是 list（`[A]`）], [`[A]` 不含 `X`，是常量 `A` 取 `arr A′` 的情形：一个普通的 `arr` 列，自带 `lo` `hi` 与自己的 payload，与子节点数无关], [成立],
  [`F(X) = 1 + X×A×X` 给出 `null` 与 `node(l, a, r)`], [成立；`null` 行要存（§8.7 的表）], [成立],
  [子节点的次序是兄弟的 preorder 次序], [成立；它也是形状里 `X` 位置从左到右的次序], [成立],
  [一种布局（`p` `d` tag payload）盖住每个 `μ(F)`，只有 tag 集与子节点数随 `F` 变], [布局是 `d` 加 `F(1)` 的列；随 `F` 变的是 `F(1)` 的全部列（tag、payload），不只是 tag 集；子节点数由 tag 决定。`p` 是算出的], [改措辞],
  [不含 `X` 的 `F`（`A×B`、`A + B`）是普通的列，即深度 0 的树], [成立：`μ(F) = F`，每个值一个节点，`d` 恒为 0、`p` 指向自己，都不存，剩下的 `F(1) = F` 就是 §1 的列], [成立],
)

`μ(F)` 列之外（都不是多项式函子的初始代数）：

#tbl(c-run, (auto, 1.5fr, auto), ([不在其中], [为什么], [rel 里用什么]),
  [`[ ]` 套着 `X` 的函子（`A×[X]`；regular functor，嵌套的 `fix`）], [不是多项式：一行的子节点数随行变，形状要带格宽，`m` 要读 payload。
    rose tree 这一例与多项式的 `fix` 同构（`A × μ(1 + A×X×X)`），所以不需要另一种布局；一般的改写可能要互指的多个 sort（`[[X]]`：外层与内层的 list 各一个），未设计],
    [改写成多项式的 `fix`；键上的 `hylo(c, h)` 可直接以它为函子（§8.1 项 1）],
  [共享（DAG、hash-consing）], [`p` 每行只有一个父；Vector §2 另有 parent–child 表 `PC`（每条边一行），那才放得下多个父。
    注意区别：多个格共享同一段节点行是存储的共享，各格读出的仍是树], [键关系 `Tab` 加 `hylo(c, h)`（P10 = X）],
  [无限或有环的值（stream、`νF`）], [没有最深的一层，`d` 没有定义；根指向自己这个约定也要靠无环才不含糊], [未设计],
  [无限分支（`C ⟶ X`，`C` 无限）], [`PF` 的文法里没有指数；`C` 有限时就是 `X×…×X`，在其中], [未设计],
  [商（bag、`𝒫`）], [兄弟的次序不该算，但表记录了它。只能靠规范代表：`𝒫` 存为升序去重的 `[B]`（P7 = O），`μ(F)` 列不知道这个不变量], [集合 = 升序去重的数组],
  [一般的图], [不是树], [`Tab`],
)

- 结论：这个布局的边界就是 `μ(F)` 的边界。`⦇h⦈`（按层运行）与 `T(f)` 只作用在 `μ(F)` 上；关系用 `Tab`；集合用升序去重的数组。
- stream 与 DAG 在出现真实的使用之前不设计（规则「第二个真实的实例出现前不加抽象」已经决定，不需要 owner；DAG 今天唯一的使用者是键上的 `hylo`，见 P10 = X）。
- 来源对这些说法的支持：Vector §2 的 `p` 每个元素恰一个父、根自指，§3 的 treetable 的父是子的汇总，都是树；§2 的 `PC` 表每条边一行，
  与上面「多个父要用边的表」一致。该文没有讨论 stream、商类型与 regular functor（rose tree 改写成 forest）；这三处的结论是本文自己的推导，没有来源。

== F-代数在 Rel 中的对应

UP = universal property（泛性质）：`α X = F(X) h ⟺ X = ⦇h⦈`。先例后式，`F = 1 + X`，`h = [m, succ]`，跟踪 `2`（§8 开头的例）：

```
2 {α°} inr(1) {F(X)} inr(m+1) {h} m+2        // X = α° F(X) h 在 2 上读一次；已知 1 {X} m+1
```

「代码/文档」列的名字都对照过索引（`decl_info`）；原标「设计」的现都已在 master，见各行 ✅。

#tbl(c-syn, (auto, 1.5fr, 1fr), ([F-Alg 的概念], [Rel 中的对应], [代码/文档]),
  [函子 `F`], [relator `F(R)`：单调，保持复合与 `𝟙`，`F(R°) = F(R)°`], [§8.1 项 2、§8.5；`Relator`（✅ a45d46d，P5 = L，`Rel/Core`）；list 一例 `mapDen_mono` `mapDen_recip`；`PF.map`（✅ 5858ed8）],
  [代数 `h : F(B) → B`], [任意关系 `h : F(B) ⟶ B`，可以多值、可以部分；`⦇e,f⦈` 的 `[e, f]`], [`Pre.junc`；§8.1 项 4],
  [初始代数 `α : F(T) ≅ T`], [同一个 `α`，是函数；在 Rel 里仍是初始的（对任意关系 `h` 都有唯一的 `⦇h⦈`）。list 的 `[nil, cons]`], [`Obj.fix`（✅ 3cc0a32，P1 = U：行表加 `TreeOK`）；§8.1 项 6],
  [catamorphism `⦇h⦈`], [`α X = F(X) h` 的唯一解，即 `X = α° F(X) h`；`⦇h⦈ ≜ hylo(α°, h)`], [`foldUP` `foldrUP`；`hyloUP`（✅ fac3a23，§8.1 项 7）],
  [同态 `α X = F(X) h`], [lax 的两半：`F(X) h ⊑ α X ⟹ ⦇h⦈ ⊑ X`（`⦇h⦈` 是最小解）；`α X ⊑ F(X) h ⟹ X ⊑ ⦇h⦈`（也是最大解）。
    fusion：`h g = F(g) k ⟹ ⦇h⦈ g = ⦇k⦈`，把 `=` 换成 `⊑` 或 `⊒` 仍成立], [`forest_ind`；`Tm.fold_fusion_den`（list）；`hyloInd`（✅ fac3a23）],
  [F-余代数 `c : K → F(K)`], [不是另一个概念：`c = d°`，是代数 `d : F(K) ⟶ K` 的 converse。`hylo(c, h) = μX. c F(X) h`；它是 `X = c F(X) h` 的唯一解要 `c ∋ᶠ` 良基],
    [`Tm.hylo`、`GenK.hylo`；P10 = X],
  [自然变换 `φ : F → G`], [lax natural：`F(R) φ ⊑ φ G(R)`；`R` 是函数时取等号。`∋` `est` `front`], [`Tm.mem_den` `Tm.est_den` `Tm.front_den`；`prefixLaxNatural`；§8.1 项 9；`φ : F ⇝ G`（✅ bcf7425，P4 = J）],
)

Rel 比 Fun 多出的：

- `Λ(⦇h⦈) = ⦇Λ(F(∋) h)⦈`（B&dM 的 Eilenberg–Wright 引理）：关系的 fold 等于幂对象 `E` 上的函数的 fold，右边的代数 `Λ(F(∋) h) : F(E(B)) ⟶ E(B)` 是函数。
  对任意关系 `h` 成立，没有关于 `h` 的前提；条件是 `F` 是 relator、`α` 是初始代数、`Λ` 存在（power allegory）。rel 里 `E(B)` 存为升序去重的 `[B]`，所以另要每个点的像有限。
  索引里没有这条定理（未证）。`Party` 的 `best ≜ Λ(party(B)) est(R(r)°)` 是左边的形状，`gfold` 是集合上的函数 fold；已证的是包含式 `gfoldBest` `guestsBest`，各带自己的前提。
- 用 `⊑` 推理：最小解（`μ`）与 lax 同态，上表「同态」行；Fun 里只有等式。
- 余代数是代数的 converse，上表「F-余代数」行；所以 `hylo` 只要一个 `μ`，不需要第二套对偶的定律。

= 沿函数的三个运算：`f*`、`∃_f`、`∀_f` 与伴随

记号：`f : A ⟶ B` 是关系，`P ⊑ 𝟙_A`，`Q, X ⊑ 𝟙_B`（余自反 = 集合）。本节所有定义体都是已有运算的复合，没有 `∃`，没有新类型。
本节的名字都已在代码里，按索引名引用；各条标出文件与提交。

== 例：一个点上的三个运算

`t` 4 行，`f = dept`：`0 {f} a`、`1 {f} a`、`2 {f} b`、`3 {f} b`；`P` = passed = `{1, 2, 3}`；`Q = {b}`。每条 trace 读一个点：

```
b {f°} 2 {P} 2 {f} b            // b ∈ ∃_f(P)：b 的某一行 2 通过
2 {f} b {Q} b {f°} 2            // 2 ∈ f*(Q)：2 的 dept 在 Q 里
b ∈ ∀_f(P)：f° b = {2, 3}       // b 的每一行 2、3 都在 P；a：f° a = {0, 1}，0 ∉ P，所以 a ∉ ∀_f(P)
```

一般式（`f` 任意关系）：

- `f*(Q) = 𝟙 ∩ f Q f°`：`{a : f a 落在 Q}`，把 `Q` 沿 `f` 拉回 `A`。
- `∃_f(P) = 𝟙 ∩ f° P f`：`{b : f° b 里有 P 的点}`。
- `∀_f(P) = 𝟙 ∩ f \ (P f)`：`{b : f° b 的每个点都在 P}`；`b ∉ ran f` 时 `f° b` 为空，空真，所以 `b` 属于它。

== 三个定义

`pull`、`any`、`every` 是 Core 的定义（`Rel/Core/Along.lean`，提交 a873618；单独成文件，因为改 `Rel/Core/Rel.lean` 会重编所有模块）；prelude 里是同一批的 `.rel` 文本（`Rel/Lang/PreludeDfn.lean`，提交 694c8df）。
三者都是重要概念，所以单独命名，不受「禁止一行包装」的限制。

#tbl(c-sem, (auto, 1.4fr, 1.4fr, auto), ([数学], [Core 定义], [prelude 定义], [q]),
  [`f*(Q)`], [`Rel.Core.Rel.pull f Q := 𝟙 ∩ f ≫ Q ≫ f°`], [`pull(f, Q) ≜ dom(f Q)`], [`where f in Q`],
  [`∃_f(P)`], [`Rel.Core.Rel.any f P := 𝟙 ∩ f° ≫ P ≫ f`], [`any(f, P) ≜ ran(P f)`], [`any P by f`],
  [`∀_f(P)`], [`Rel.Core.Rel.every f P := 𝟙 ∩ ldiv f (P ≫ f)`], [`all(f, P) ≜ ran(f) − ran((dom(f) − P) f)`], [`all P by f`],
)

- 定义体只用 `dom` `ran` `\` `−` 与复合，没有新类型，也没有 `Fibration` 一类的结构。
- `every` 对照 `Rel.Core.Rel.ldiv_apply`（`ldiv R S b c = ∀ a, R a b → S a c`）：取 `R = f`，`S = P ≫ f`，`b = c`，读作 `∀ a, f a b → P a`；`b ∉ ran f` 时成立。
- 为什么有两个名字：prelude 的 `all` = `ran(f) ∩ every`（q 的 `all … by` 只给 `ran f` 的组，不含空纤维），两者不相等，所以不共用一个名字。
  prelude 的名字取 q 函数名（规则「定义按 q 的函数命名」），Core 里 q 没有的右伴随叫 `every`。`pull` `any` 在 Core 与 prelude 里指同一个关系，共用名字。
- prelude 的 `∀` 用 `−` 写法，不用 `𝟙 ∩ f \ (P f)`：`\` 需要 universe，prelude 在无界对象上拒绝它（见语法一节对 `\` 的说明）；`−` 写法在每个对象上都能建。
- q 的 `any`/`all`（对一个 list）是沿 `f = !`（到 `1` 的映射）的这两个运算；q 的 `where` 已被「位置的集合」占用。
- prelude 层加了 `Tm.pullDef` `Tm.anyDef` `Tm.allDef`（`Rel/Lang/PreludeDfn.lean`，提交 694c8df），`Tm.pullDef_den` `Tm.anyDef_den` 各一条，做法同 B10c；没有加 `Gen.*` 常量、`Tm` 构造子、`prims` 行。`Tm.allDef` 的 `_den` 是下面的 T5。

== 定律

Core 里的定理 T1–T4 在 `Rel/Core/Along.lean`（提交 a873618；924a893 去掉了多余的 `_hQ`），constructive（公理只有 propext、Quot.sound）；Core 里没有 `dom` `ran` `simple` `entire` 的声明，所以前提写成 `f° ≫ f ⊑ 𝟙`、`P ⊑ f ≫ f°`。
T2 的两个方向各有辅助引理 `any_le_of_le_pull` `le_pull_of_any_le`。T3 `any_inter_pull` 需要 `f° ≫ f ⊑ 𝟙` 与 `P ⊑ 𝟙`；T4 `any_comp` `pull_comp` 需要集合参数 `⊑ 𝟙`。
T5 与带撇的版本在 `Rel/Lang/Laws/Along.lean`，形式同 `Laws/AopS2_10` 的 `Tm.*_den`，因为 `#rel_compile` 的 den 证明引用的是关于 `Tm.den` 的定律：
- T5 `Tm.allDef_den` 与 `Tm.allDef_ldiv_den`（a873618）；后者对 `U` 没有前提。
- T1'–T4' `Tm.pullDef_le_iff` `Tm.anyDef_le_iff` `Tm.anyDef_inter_pullDef` `Tm.anyDef_pullDef` `Tm.anyDef_comp` `Tm.pullDef_comp`（924a893）。
- 程序用的桥 `Tm.allCall_ldiv_den` `Tm.anyCall_pullCall_den`（1d4d9b2）。

#tbl(c-sem, (auto, 1.7fr, auto, 1.3fr), ([编号], [陈述], [前提], [由哪条已有定律]),
  [T1 `pull_le_iff_le_every`], [`pull f X ⊑ P ↔ X ⊑ every f P`（`f* ⊣ ∀_f`）], [`f` 任意；`X, P ⊑ 𝟙`], [`Rel.Core.Rel.le_ldiv_iff`：`X ⊑ ldiv f (P≫f) ↔ f ≫ X ⊑ P ≫ f`，再 `f ≫ X ⊑ P ≫ f ↔ pull f X ⊑ P`],
  [T2 `any_le_iff_le_pull`], [`any f P ⊑ Q ↔ P ⊑ pull f Q`（`∃_f ⊣ f*`）], [`f° ≫ f ⊑ 𝟙`（simple）；`P ⊑ f ≫ f°`（`P ⊑ dom f`）；`P, Q ⊑ 𝟙`], [`⇐` 只用 simple，`⇒` 只用 `P ⊑ dom f`；两个方向各陈述，`↔` 由两者得到。`Lang.simple_of_fun`],
  [T3 `any_inter_pull`], [Frobenius：`any f (P ∩ pull f Q) = any f P ∩ Q`], [`f° ≫ f ⊑ 𝟙`], [`⊒` 对任意 `f` 成立，是 `Rel.Core.Rel.modular` 的一个实例；`⊑` 才要 simple],
  [T4 `any_comp` `pull_comp`], [`any (f ≫ g) P = any g (any f P)`；`pull (f ≫ g) Q = pull f (pull g Q)`], [`f` `g` 任意], [`comp_assoc` 加一次 `ran`/`dom` 的吸收；`Tm.dom_comp_le_den`],
  [T5 `Tm.allDef_den`], [`(Tm.allDef f P).den ρ = (𝟙 ∩ ⟦f⟧° ≫ ⟦f⟧) ∩ every ⟦f⟧ ⟦P⟧`，即 `∀_f = ¬∃_f¬`], [`P` 余自反；classical（在 `Rel.Core` 外）], [`¬∃a. f a b ∧ ¬P a ⟹ ∀a. f a b → P a`。推论：在 `U ⊒ ran f` 内，`meet (ran f) (ldiv f (comp P f) U U)` 与 `Tm.allDef f P` 同一个 `den`（经 `Lang.ldivDen`）],
  [T1'–T4'], [T1–T4 对 `Tm.pullDef` `Tm.anyDef`，经 `pullDef_den` `anyDef_den`；T3' 写成 `any(c, pull(c, Q)).den = (meet (ran c) Q).den`（`c` simple）], [同 T1–T4], [T1–T4 与 `_den` 引理],
)

已有、不用重证：`Tm.dom_den` `Tm.ran_den` `dom_den'`、`Tm.dom_inter_den`、`Lang.fun_of_simple` `Lang.dom_of_entire`、`le_rdiv_iff`。
`Tm.map_inter_coreflexive_den`（`Laws/AopA5_1`）讲的是数组上的 `map`，不是这些形状，不复用。

== 用途 1：`ran(c) ∩ Q` 改写成 `ran(c*(Q) c)`（T3'）

- 例：`c` 是 `m` 行的表（simple），`Q` 是谓词。左边 `ran(c) ∩ Q` 对 `c` 的 `m` 行取 `ran`，再与 `Q` 求交；右边 `ran(pull(c, Q) c)` 的 `ran` 只作用在被留下的 `k` 行上。
- 一般式：`c` simple ⟹ `any(c, pull(c, Q)) = ran(c) ∩ Q`（T3，`P := 𝟙`）。
- 今天没有任何 `Tm` 项在 `c` 的 `m` 行上算出 `c*(Q)` 而不排序（A0 对 `Rel/Run/Lang/GenK.lean` 与 `Run/*` 的读结果，没有测量）：
  - `dom(c Q)`（`pull` 的 prelude 文本）：`Tab.ran c` 一次 `kasc`，`compGroups` 一次 `kasc`（`m + |Q|` 行），`canon`/`compMat` 一次，再加 `Tab.dom` 一次，约 3 轮 `kasc`+`kseen`，每轮 ≥ `m` 行。
  - `T ∩ ≤`（`T` 是表 `c`）：`bound` 的 `Tab.dom` `Tab.ran`、`cut` 的两次 `Tab.comp`、`Tab.inter` 的 `select`，约 5 轮。
  - 只有叶子 `Tab.cmpPairs`（`colMap` + `Tab.keep`，即 `Rel.whereCol` 的 scan、scatter、gather）不排序；但每条通向它的路都先经过 `Tab.comp` `Tab.dom` `Tab.ran` `Tab.canon` 或 `Tab.inter`，各是一次 `kasc`。
- 所以这一项不是今天的 O(m) 过滤：T3' 的两边在今天有同样量级的排序，本用途现在只是一条等式，不是加速。
- 能使它成为加速的是一个不排序的 `pull` 行：在 `c.val` 处 gather `Q` 的谓词位，再 `whereCol`/`keep`，配一条定理。这是 P1 的测量才能证明值得做的优化，条目 ADJ-R，没做。
- 不做自动改写（Goal：程序按写的运行）：程序员写右边的形状并引用 T3'。

== 用途 2：`∀_f` 不走除法路径（T5）

- 今天 `\` 的运行是 `Tab.ldivOf`（`Rel/Run/Div.lean`）：不取补，而是 join `r° ≫ ⟨𝟙, s⟩`（`compOne`），对 join 排序，再对 `r.val ++ Q.key` 排序，按组比较两个计数，
  最后补上空真部分 `(ran UB − ran R) × ran UC`；两个输入各 `canon` 一次，加至少 4 次 ≥ `m` 行的排序。
- `¬∃¬` 的程序（prelude `all`）：先取不满足 `P` 的行，再对这 `k` 行取 `ran`（`asc` + `seen`），最后与 `U` 做一次 `−`（`asc`，`|U| + k'` 行）。这一次 `−` 总是在：补是相对 `U` 的。
  「取不满足的行」一步的代价按用途 1：今天是 `−` 加 `comp`，不是 O(m) 过滤。两边都包含 `U` 的空纤维。
- 与 §4 的 `R\S` 行并存：该行（按计数比较，`Tab.ldivSel` 按大小选 bitrows）仍是程序里每个 `\` 的运行，包括 `𝟙 ∩ f \ (P f)`。
  识别「`S = P ≫ R`、`P` 余自反」是按项形状的改写，Goal 排除；`all` 是另一个程序文本，由 T5 的推论与除法文本相连。
- 融合行（prelude 文本 = 定义，行 = 快速运行，`Tm.<sym>Def_den` 相连，B10c 的规则）等第二个真实程序与一次测量；P2 对 `\` 的计时就是那次测量。

== 用途 3：证明里组级检查变成行级检查（T1'、T2'）

- 例：要证 `ran f ⊑ ∀_f(P)`（每个非空的 dept 组全通过）。T1 取 `X := ran f`：`ran f ⊑ every f P ⟺ pull f (ran f) ⊑ P`，而 `pull f (ran f) = 𝟙 ∩ f ≫ ran f ≫ f° = dom f`，所以只要证 `dom f ⊑ P`：每一行通过。
- 一般式：`X ⊑ ∀_f(P) ⟺ f*(X) ⊑ P`；左边是对组的断言，右边是对行的断言，由 `dom_den'` 推出，不用打开 `kseen`。

== Beck–Chevalley

不需要 pullback 类型：`f : A ⟶ C`、`g : B ⟶ C` 的 join 就是 `p = f ≫ g° : A ⟶ B`。`g*(∃_f(P)) = ∃_p(P)`：先沿 `f` 取存在，再沿 `g` 拉回，等于沿 join 取存在。
一条 trace（`B` 是另一张表 `s`，`g = s.dept`，`g(5) = b`；`P`、`f` 同上例）：

```
5 {g} b {∃_f(P)} b {g°} 5       // 5 ∈ g*(∃_f(P))：5 的 dept b 有通过的行
5 {p°} 2 {P} 2 {p} 5            // 5 ∈ ∃_p(P)，p° = g f°，p = f g°；经 b：5 {g} b {f°} 2
```

一般式：`g*(X) = any(g°, X)`（`recip_recip`），所以 `g*(∃_f(P)) = any(g°, any(f, P)) = any(f ≫ g°, P)`，即 T4 的 `any_comp` 取 `g := g°`，一步 `comp_assoc`。
含义：谓词可以下推过 join，不用物化 join。

== 程序与测量

提交 1d4d9b2。每个程序用 `theorem n if A ⊑ B then L = R by lemma` 陈述它的断言：
- `Rel/Programs/AllBy.lean`：`out`、`outDiv`（`all` 形式与除法形式相等，T5）。
- `Rel/Programs/AnyPull.lean`：`out`、`outRan`（`any(c, pull(c, Q)) = ran(c) ∩ Q`，T3'）。
- 前提 `A ⊑ B` 是定理的假设；对字面量数据证明它们是条目 ADJ-P3。

测量：6 行数据，2000 次运行；内核数 = plan（已于 cfbe4db 删除）里 `qlean_*` 调用点的个数。

#tbl(c-sem, (1.6fr, auto, auto), ([程序], [内核数], [时间]),
  [`any(c,pull(c,Q))`], [95], [303 µs],
  [`ran(c) ∩ Q`], [52], [86 µs],
  [`all(f,P)`], [123], [282 µs],
  [`ran(f) ∩ (f \ (P f))`], [268], [433 µs],
)

- `all` 比 `\` 形式快约 1.5×。
- 当 `Q` 是表字面量时，Frobenius 形式不划算（95 对 52 个内核，303 对 86 µs）；只有 `Q` 是 scan 谓词时才划算，那要 ADJ-R 才有。

== 已定

- 位置：本节放在文件末尾，作顶层 `=`。原因：主题不是 `μ(F)`（上一节 `F-代数在 Rel 中的对应` 的父节），放在末尾不改变 §0 §1 §4 §7 的编号。
- §4 的「allegory 运算 → kernel」不加行：三个运算是已有行的复合。
- 没有未定的问题；工作项见 `PLAN.md` 的 ADJ-R。
