#import "tbl.typ": tbl, soft

#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "rel_module 是 Lean 的子集")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  footer: context align(center, text(8pt, fill: gray)[#counter(page).display()]))
#set text(font: ("Libertinus Serif", "Noto Serif CJK SC", "Noto Sans CJK SC"), size: 10pt, fill: ink, lang: "zh", region: "cn")
#set par(justify: false, leading: 0.75em)
#show raw: set text(font: ("JuliaMono", "Noto Sans CJK SC"), size: 8.6pt)
#show raw.where(block: false): it => box(fill: luma(240), inset: (x: 2.5pt), outset: (y: 2.5pt), radius: 2pt, it)
#show raw.where(block: true): it => block(width: 100%, fill: rgb("#f3f1ea"), inset: 9pt, radius: 4pt,
  stroke: (left: 2.5pt + c-run), it)
#set heading(numbering: "1.1")
#show heading: set text(font: "Noto Sans CJK SC", weight: "bold")
#show heading.where(level: 1): set text(14pt, fill: c-syn)
#show heading.where(level: 2): set text(11pt, fill: c-sem)
#set list(marker: text(fill: c-syn)[▸])
#let card(color, title, body) = block(width: 100%, fill: soft(color), stroke: (left: 3pt + color),
  inset: 9pt, radius: (right: 4pt))[#text(weight: "bold", fill: color, font: "Noto Sans CJK SC", title) \ #body]

#align(center)[
  #text(18pt, weight: "bold", font: "Noto Sans CJK SC")[rel_module 是 Lean 的子集] \
  #text(9pt, fill: gray)[设计 · 2026-12-11 · master 3f525bb · owner 已定：Lean 写法（G）、整个文件是 Lean 声明（K）]
]

#card(c-syn, [结论])[
  - 一个 Rel 程序文件就是一个 Lean 文件：import 之后一条 `rel_module`，之后的定义、定理都是 Rel 声明，不加 attribute，写法是 Lean 的。
  - 定理的证明只许 AOP 的 calc：每步由 Rel 的律或定义展开给出（§6）。以后可能放宽。
  - `Grammar.lean` 删除。它的两个职责分开：解析交给 Lean；只许 Rel 词汇由一个 linter 检查，它读 elaborate 后的项（`Expr`），不读文本。
  - 运行路径不变：文件末尾的 `#rel_compile` 把本模块自己的定义的 Lean 项读成 `Lang.Expr`，之后由 `Expand` 调 `Elab` 得 `Tm`、调 `Tm.gen` 得代码，与今天相同。
  - 每个关系的类型写在对象上（`N A ⟶ P (N A)`），不写在 `El` 的 whnf（weak head normal form，把项的头部化简到不能再化简：`Obj.El (N A)` 化成 `List A.El`）上（`List A.El → …`）。于是 Lean 自己推出复合的中间对象，没有 `(β := …)`。
]

= 例子：CylinderList 的 `upIdDom` 与 `movesTotal`

今天（`Rel/Programs/CylinderList.lean:63`，emitter 打印的 `X'` 行，节选）：

```
lean theorem upIdDom' {«upIdDom#0» : Obj} : Eq (α := _root_.Rel (List «upIdDom#0».El) (List «upIdDom#0».El))
  (Eq ⊓ Relation.Comp (β := List (List «upIdDom#0».El)) (@Lang.lamDen «upIdDom#0».arr «upIdDom#0».arr (@up.rel «upIdDom#0» ⊔ Eq)) …
```

新写法：

```lean
variable {A B : Obj}

def moves : N A ⟶ P (N A) := Λ (up ⊔ 𝟙 ⊔ down)

theorem upIdDom : dom (Λ (up (A := A) ⊔ 𝟙)) = 𝟙 := calc
  dom (Λ (up ⊔ 𝟙)) = 𝟙 := lamUnionDom up 𝟙 upDom (by rel_step [τ] lamIdDom)

theorem movesTotal : dom (moves (A := A)) = 𝟙 := calc
  dom moves = dom (Λ ((up ⊔ 𝟙) ⊔ down)) := by rel_step [moves] rfl
  _         = 𝟙                          := lamUnionDom (up ⊔ 𝟙) down upIdDom downDom
```

- 已检查的（`/data/tmp/CALC-LEAN/notation/P11.lean`，公理 `{propext, Classical.choice, Quot.sound}`）：上面的 `variable`、
  `⟶`、`moves` 定义和两个陈述原样 elaborate；`up ≫ moves` 的中间对象由 Lean 推出。
- 未检查的：上面写的两个证明。临时文件里的证明借用今天的 `X'` 定理（`upIdDom'`）和按 whnf 陈述的律；律迁移后才能写成上面的形式。
- `(A := A)` 只出现在陈述里没有别处能定下对象时（Lean 的规则：没有被约束的隐式参数要写出）。

= 对象与类型

- `Obj` 留着：编译器按它分派列与 kernel（架构 §0：「程序用 `Obj`、数学用 `.El`」）。
- `A ⟶ B` 是 `Core.Rel A.El B.El`（`abbrev`）。每个 Rel 定义与律都以它陈述。
- `𝟙` 在程序的 scope 里不带参数（`Eq`，对象由类型定）；`Rel.Core` 的 `𝟙 α` 只在 Core 的证明里打开。
- 例：`Λ {A B : Obj} (R : A ⟶ B)` 用在 `up` 上，Lean 要推出 `A`、`B`。
  - 旧写法 `up : Rel (List X.El) (List X.El)`：要倒推「哪个对象的 `.El` 是 `List X.El`」，即 `?A.El =?= List X.El`。
    `.El` 不是单射，Lean 解不出（P2：`Application type mismatch`），只能手写 `Λ (A := X.arr) (B := X.arr) up`，即 `X'` 行里的 `(β := …)`。
  - 新写法 `up : N X ⟶ N X`：Lean 直接把 `?A ⟶ ?B` 与 `N X ⟶ N X` 对齐，`?A := N X`，写 `Λ up` 即可。
- *与 PLAN 不同*：L6「每个 `d.rel` 的类型取对象类型的 whnf」反过来。要用 `List` 的 Mathlib 引理时，证明里 `simp only [Obj.El]` 展开一次。

= 记号

Mathlib 已有的运算用 Mathlib 的符号（owner 12-06）；其余是 `Rel.Lang` 里的 `scoped notation` 或普通函数应用。
合成、逆、恒等属于其余：Mathlib 对 `Rel α β = α → β → Prop` 只有 `Relation.Comp`（它的 `∘r` 是 `Logic/Relation.lean` 的 `local` 记号）、`flip`、`Eq`，没有公开记号，所以用 `≫ ° 𝟙`，展开后正是这三个 Mathlib 常量。不换成 `SetRel`（owner 12-12）。

#tbl(c-syn, (auto, auto, 1fr), ([Rel], [Lean], [展开为]),
  [`R S`（并列）], [`R ≫ S`], [`Relation.Comp`],
  [`R°`], [`R°`], [`flip`],
  [`∩ ∪ ⊑ 𝟘 ⊤`], [`⊓ ⊔ ≤ ⊥ ⊤`], [Mathlib 格运算],
  [`R − S`、`∼R`], [`R \ S`、`Rᶜ`], [Mathlib `SDiff`、`HasCompl`],
  [`𝟙`], [`𝟙`], [`Eq`，对象由类型定],
  [`dom(R)` `Λ(R)` `E(R)` `est(R)`], [`dom R` `Λ R` `E R` `est R`], [prelude 定义或 `Tm` 构造子的含义（`lamDen` …）],
  [`∋`], [`∋`], [`memDen`],
  [`F(R)` `L(S)` `N(S)` `P(S)`], [`F R` `L S` `N S` `P S`], [relator 的 `map`；与同名的对象函数 `N A` 都由 `open` 带入时，Lean 按参数类型选（见下）],
  [`⟨R,S⟩`、`[R,S]`], [`⟨R, S⟩`、`[R, S]`], [`pair`、`junc`；与 Lean 的匿名构造子、列表字面量重载，按期望类型选（pilot 测）],
  [`⦇e,f⦈`、`⦇R⦈ʳ`], [同], [`fold`、`foldr` 的含义],
  [`R/S`、`R\S`、`R ÷ S`], [`R / S`、`R ⧵ S`、`R ÷ S`], [`rdiv` `ldiv` `symDiv`；`\` 已是 `SDiff`，所以左除法用 `⧵`],
  [`R*`、`μX : φ`], [`star R`、`μ X, φ`], [`Core.Rel.mu (fun X => φ)`],
  [`… where e ≜ t`], [Lean 的 `where e := t`], [一个辅助 `def`],
  [`{(a,1 2 3)}`], [`{(a, [1, 2, 3])}`], [关系字面量：Lean 自己的 `{p, q}`（`Singleton`、`Insert`），一对是 `lit`，几对是它们的 `⊔`；元素的对象由期望类型定],
  [签名 `moves : N A ⟶ P N A`], [`moves : N A ⟶ P (N A)`], [类型变量是文件头的 `variable {A B : Obj}`],
  [`theorem t if h then s`], [`theorem t (h : …) : s`], [Lean 的假设参数],
  [`φ : G₁ ⇝ G₂`], [`theorem φLax (R : A ⟶ B) : G₁ R ≫ φ ≤ φ ≫ G₂ R`], [直接写它的含义；*与架构 §8.2 不同*：不再有专门的语句形式],
)

对象名与 Lean 的记号同名（`ℕ`、`[A]`、`×`、`+`）时同样用 `scoped` 重载，按期望类型 `Obj` 或 `Type` 选。

- `+` 在对象上是 scoped `instance : Add Obj`（Lean 按类型选 `HAdd` 的实例），不是记号重载；`×` 是 scoped 记号重载。
- 提升（§e）：`f⟪F₁, …, Fₙ⟫` 是 `fam fun i => f (fib F₁ i) …`（`Rel/Lang/Hom.lean`，9c6299d），把定义 `f` 逐键作用在族 `Fₖ : K ⟶ X × Y` 上；
  `fib`/`fam` 是柯里化 `Rel(K, A × B) ≅ (K → Rel(A, B))`（`Laws/Fam.fibIso`），`def f (R S : N ⟶ N)` 不必接受族。
- 对象函数与 relator 同名（`N A` 与 `N S`）：Lean 只在两个名字都来自 `open` 时按参数类型选；当前名字空间里的名字遮住
  `open` 带入的同名名字（程序写了 `def N (S)` 之后，`N A` 报 `Application type mismatch`）。
  - 所以程序自己的同名对的写法是：对象函数 `O.N`、relator `M.N`，各在一个子名字空间，再 `open O M`（`Rel/Programs/CylinderListLean.lean`）。
  - prelude 的 `L`、`P` 本来就分在 `Rel.Obj` 与 `Rel.Prog`，都由 `open` 带入，不受影响。
- 程序的 scope 不 `open Rel.Core.Rel`（只为名字也不行）：它带出 Core 的 scoped `≫ ° 𝟙 α`，与 `Rel.Prog` 的同形记号成为歧义
  （`Ambiguous term R°`）。要用 Core 的定义就写全名（`Core.Rel.rpair`）。
- Core 类层的定义（`Rel.Core.DivisionAllegory.thin`、`PowerAllegory.est` 等）是唯一来源：程序的定义直接写它在 `RelObj`
  上的实例（全名），不在 Rel 词汇里重写一遍；词汇 linter 把 `Rel.Core` 的类定义与 `RelObj` 认作 Rel 常量（owner D，2026-12-15）。
- 量过（`Rel/Lang/TestHom.lean`，profiler）：重载记号 `⟶`、`⟨R, S⟩`、`[R, S]`、`×`、`+`、无参数的 `𝟙` 都按期望类型选对，Lean 自己的读法在同一 scope 照常；13 个例子合计 27.5 ms。

= 定义：`rel_module` 之后的 `def`

程序文件在 import 之后写一条 `rel_module`（`Rel/Lang/RelAttr.lean`），把本模块记为 Rel 程序；之后每个声明都是 Rel 声明，不加
attribute：定义查词汇，定理查陈述与证明的写法（§6）。别的模块引用它时，按它所在的模块是否 `rel_module` 认作 Rel 常量。
运行由文件末尾一条 `#rel_compile n` 做（选项 V）：它对整个模块的定义一次做下表步 2–3，一个 `Program`、一张 share 表。

#tbl(c-run, (auto, 1fr), ([步], [做什么]),
  [1], [Lean elaborate 定义体，得到 `Expr`。],
  [2], [`#rel_compile` 把各定义的 `Expr` 读成 `Lang.Expr`。读哪些常量：本 `rel_module` 在它之前、前面的 `#rel_compile` 没有编译过的声明，按源码顺序，去掉实例与前一条 `#rel_compile` 生成的程序（`Compile.own`）；Rel 名字是常量名的最后一段（`O.N`、`M.N` 都是 `N`，`Compile.short`）。前面一条编译过的声明记在 `compiledExt`，当作 import 进来的程序读，不重编，`den` 不再证。],
  [3], [`Expand` 驱动其余步骤，与今天相同：调 `Elab` 得 `Tm`，调 `Tm.gen` 得代码（编号、`GenK`、`GenSound` 检查），登记 `n.d` 等常量。],
  [4], [`d.den : ∀ ρ, ⟦t⟧ρ = d …`：生成的项 `t` 的含义就是 Lean 的 `def d`（`Compile.proveDens`，`simp` 用 `rel_den`、`rel_hom` 两组引理）。证不出的定义报一条 warning，写出定义名与原因，每模块一次，由 `#guard_msgs` 钉住；读 universe 槽的定义带前提「槽里是该对象的 universe」（架构第 268 行的调用处绑定）。],
)

- 「程序与证明一起」：步 3 失败，定义就不 elaborate；步 4 证不出的定义现在是钉住的 warning，迁移的目标是一条也不剩。
- *与架构 §1 不同*：前端 `Parse` → `Elab` 变成 Lean elaborate → `#rel_compile` 读取 → `Elab`。`Elab` 的分析（`settleLit`、`numCheck`、`generalise`、单态化）照旧在 `Lang.Expr` 上运行。
- `Expr` 读一次就译成 `Tm`，之后编译与证明都在 `Tm` 上：`Tm` 只有几十个带对象类型的构造子，Lean 里能写它的含义 `⟦t⟧` 并证明 `GenSound`；`Expr` 是 Lean 的全部语法，在 Lean 里没有可证明的含义。
- 遗留的重复：对象现在由 Lean 和 `Elab` 各推一次。第二步让 `Elab` 读 `Expr` 里的类型，删掉它自己的推断。

= 其它语句：也是普通 Lean

不加新命令。每条语句写成 Lean 已有的声明（`law` 由 `@[rel law]` 标出）；词汇 linter 照样管它们。读写磁盘也是普通 Lean：输入是
定义的参数，读和写是 `main : IO Unit` 里的 IO 调用，不另设 attribute，因为参数的 `den` 对每个输入都成立，不需要
“ρ 的第 k 个槽位是这个 opaque”的前提。

#tbl(c-syn, (auto, 1fr), ([今天], [Lean]),
  [`obj Cell = 0…80`], [`abbrev O.Cell : Obj := Obj.long` 与 `def M.Cell : Cell ⟶ Cell := range 0 80`（见下）],
  [`obj N(A) = [A]`], [`def N (A : Obj) : Obj := A.arr`（P10 已这样写）],
  [`obj F : f64`], [`def F : Obj := .atom .f64`],
  [`obj Job = {AxleF, AxleB}`], [`def Job : Obj := elems [AxleF, AxleB]`；元素常量见下],
  [`schema S = {k : K, …}`], [`def S : Obj := schema [k : K, …]`],
  [`schema S from "dir"`、`obj V from "dir" c`], [`schema% "dir"`、`values% "dir" c`：term elaborator，编译时读磁盘（同 Lean 的 `include_str%`）],
  [`input t : A ⟶ B from "dir"`], [用到它的定义带参数 `(t : A ⟶ B)`；`main` 用 `Table.readCols "dir"` 读出后传入],
  [`dictionary D : S ⟶ [C]`], [参数 `(D : S ⟶ N C)`；`main` 读出字典后传入],
  [`output t to "dir"`], [`main` 把定义作用于读出的输入，用写表的 IO 函数（`Table.writeCsv` 等）写出],
  [`test e = f`、`check`], [`#guard`：编译时算两边并比较；比的是 `#rel_compile` 生成的可运行常量（见下）],
  [`print e`], [`#eval e`],
  [`rel_program X where`], [`namespace X`],
  [`rel_program X from Y upto n`], [`Y` 里可替换的定义写成参数，变体是以别的实参实例化；pilot 定],
)

- 区间对象 `obj ℕ = 0…40`：今天的 `Expand.objInfo` 不给它自己的 atom，对象就是 `Obj.long`；区间只活在它的 universe
  （`ObjInfo.uni`）里，由 `≤(ℕ,ℕ)` 这类受 universe 约束的行读。所以写成两个声明：对象 `O.ℕ := Obj.long`，universe
  `M.ℕ := range 0 40`（`range lo hi` 是 `lo…hi` 上的 coreflexive，`Rel/Lang/Hom.lean`）。两者同名，像 `O.N`、`M.N`
  一样按类型选；`ℕ` 是 Mathlib 的记号，所以两条 `local notation`。
  - 不用 typeclass 把 universe 挂在对象上：`O.ℕ` 是 `abbrev`，实例搜索只看到 `.atom .i64`，每个区间会共用一个实例。
  - 积与和的 universe 是两边 universe 的 relator（`U × V`、`U + V`），与 `Elab.uniOf` 相同，不另写。
- `≤(A,A)` 是 `leq U`：行 `cmpRelRow false` 带一个关系参数，即 universe（`ordRelDen false A U`）；无界的 `obj X` 给 `𝟙`。
- 有限对象的元素名：已建的是一元素的情形。`obj K = {a}` 是 `Obj.one`，元素 `abbrev K.a : K.El := ()`，字面量写
  `{(K.a, …)}`。多元素对象按 `objInfo` 是 `Obj.long`、universe `range 0 (n−1)`、第 i 个元素是码 i，元素 `abbrev X.a : X.El := i`；已建（E2 `eb97aef`），`TestCompileObj`、`Test/AC` 用它。
  原先的两条路（`@[rel]` 读 `elems [...]` 生成名字；`inductive` 加 `deriving`）都没有采用：元素名就是 `rel_module` 里的普通声明。
- 字面量里的数不经 `settleLit`：区间对象的字面量越界（`{(a, 41)}` 在 `0…40` 上）今天会报错，新写法还没有对应的检查。
- 运行路径：文件末尾一条 `#rel_compile n`（`Rel/Lang/RelCompile.lean`，选项 V）把本模块自己的定义按声明顺序读回
  `Lang.Expr`，整体作为程序 `n` 交给 `Embed.define`（`Expand`、`TmGen`、`den` 证明，一张 share 表），生成 `n.d : Except String (Tab A B)`。
  - 读回规则：universe `M.X := range lo hi` 与元素 `K.a : K.El` 不单独成声明，随对象读：`Obj.long` 带 universe 是 `obj X = lo…hi`，
    `Obj.one` 带一个元素是 `obj K = {a}`，别的组合报错；`leq U` 读成 `≤(A,A)`，`U` 必须是 `A` 的 universe（数对象上是 `𝟙`）；
    Lean 的 `{(a, v), …}`（`Singleton`/`Insert`）按书写顺序读成字面量的行，元素常量读成它的名字，`()` 读成 `∗`。
  - 程序常量 `n` 记进 `Expand.relRegistry` 的 `progs`，它编译的声明记进 `compiledExt`：下一条 `#rel_compile` 不把它们当本程序的定义读回，
    而把程序 `n` 当作 import 进来的程序读。
  - `CylinderListLean` 的 `run.x`、`y`、`row`、`c`、`w` 用 `#guard` 与 `cylinderList` 的同名表比较（`Tab.toList` 是 `@[csimp]`），都无错且相等；
    集合对象的元素没有 `BEq`，按 `reprStr` 比（集合的列表升序唯一）。`run.R.rel`、`run.cost.rel` 与 `cylinderList` 的 `rfl` 相等
    （把 universe 改成 `0…39` 两者都不再相等，所以它检查了 universe 与 `≤` 的读回）；`Q.rel` 不 `rfl` 相等，原因未查。
    原程序的 `test` 行还没有改写成 `#guard`。

= 围栏：`@[rel]` 的检查

- 读每个声明 elaborate 后的陈述与定义体（`Expr`），不读文本。
- 允许：Rel 常量，即 `rel_module` 里声明的（程序与 prelude 的定义与定理）或带 `@[rel]` 的（`Tm` 构造子的含义、基本律），
  `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ Eq`（`/` `\` 是左右除法，`-` 是差集），命题联结词。
  `Obj`、它的构造子与 `Obj.El` 也在内（`Rel.Lang.Hom` 里标 `@[rel law]`）：elaborate 后的陈述里处处有它，`𝟙` 就是 `@Eq A.El`。
  `Obj.atom` 所取的 `QAtomicType` 构造子、印出的 universe 字面量所用的 `Gen` 列构造（`Gen.atom`、`Gen.sumV`、`Gen.optV` 等）同样在内。
- instance 参数与证明参数不查：按函数的 binder 是 instance-implicit（`[…]`）或类型是命题跳过，不按常量名。实例由类型选、证明
  无关，类型本身照查。
- 拒绝：其它常量，例如 `List.map`、`Nat.add`、裸写的 `Lang.lamDen`、`True`。报错写出常量名，以及它在陈述还是定义体里；
  不给它在项里的位置：attribute 拿不到 info tree（信息树：elaborator 记下的语法到项的对应）。
- 哪个文件受检，由文件自己的 `rel_module` 声明，不由目录推断；任何目录的文件都可以写它。`Rel.Programs` 下的文件缺这条命令时，
  它的每个声明报错。linter 逐个看文件里的声明，不是只看已标的。
- `rel_module` 必须在所有声明之前：在它之前声明的名字逐个列出并报错，因为它们未受检查。
- `rel_module` 里写 `@[rel]` 报错：位置已经说明它是 Rel 声明。
- `rel_program`、旧 prelude（`Source.lean`）与旧程序已全部删除（GEN-G2），`Rel.Programs` 下的每个程序都是 `rel_module`。
- 定理的证明只许 AOP 的 calc，由 linter 读证明的语法树检查：
  - 证明是一个 `calc`，每步 `_ = e := h` 或 `_ ≤ e := h`。
  - `h` 是 Rel 定理（可带实参，实参同样受限），或 `by rel_step [d₁, …] h'`：`dᵢ` 是 Rel 定义（AOP 的 {definition of d}）或 Rel 定理，一步可用多条（owner 12-16），`h'` 同 `h` 或 `rfl`。
  - `h` 也可以是一条 Rel 定理（`↔` 或 `GaloisConnection`）的一个方向：`(h).1`、`(h).2`、`.mp`、`.mpr`，或
    `GaloisConnection.le_u`/`l_le`/`le_iff_le` 作用在 `h` 上；linter 按展开后的项判定，`∧` 的投影照样报错（owner 12-16，F）。
  - `GaloisConnection` 定理用 `GaloisConnection.monotone_intro` 证明：两边单调、unit、counit 四个实参，各是
    `fun xs =>` 加一步或一个 calc。
  - 实参还可以写类型标注 `(x : T)`、显式 `@f`、比较截面 `(· ≤ ·)`（`≥ < >` 同）、非定理的 Rel 投影与点标识符
    （`.El`、`.L`），以及重载的 Rel 记号（owner 12-18，domino-short）。
  - 只有一步、只重述一条定理或一个定义的 calc 报错：它没有内容，直接引用那条定理或定义。
  - 其它写法（`simp`、`omega`、裸写的 Lean 项）报错，写出步与行。
  - 每步由 Lean 检查；`@[rel]` 只查写法，所以 `Embed` 的匹配器照样删除。
- 基本律是 `Allegory`、`DivisionAllegory`、`PowerAllegory`、`InitialAlgebra` 的字段及 `Core.Rel` 实例对它们的证明：证明用任意 Lean tactic。
  `Rel.Core` 的其它定理同样只许 calc，由 `make relcore` 用本节的 linter 检查（owner 12-16，X）。律标 `@[rel law]`，程序文件可以引用，不可以声明。
- 基本律以 allegory 公理为底（owner 12-12）；其余的律（prelude 的 `domLeId`、`domCompDom`、`Ecomp` 等）由它们 calc 推出：
  - 每个 hom-set 的格（`⊓ ⊔ ≤ ⊥ ⊤`）、合成（结合、`𝟙` 为单位、单调）、逆（对合、反转合成、单调）、modular law（Freyd 2.15）、
    power allegory 的 `Λ` 与 `∋`、除法 `÷`、`⦇e,S⦈` 与 `μ` 的泛性质、原语的定义（`domDef`）。
  - Mathlib 已有的律不重述，在 Laws 模块里写 `attribute [rel law] inf_comm inf_le_left …` 收进名字表（已验证：`relExt` 记为 law）；
    重述一遍的定理（如 `meetComm := inf_comm`）删除。
  - 程序只能引用名字表里的定理，不是任意 Lean 定理：关于 `List`、`Nat` 或逐点 `∀ x y` 的引理进不了表，否则 calc 退化为逐点证明。
  - 集合关系满足的律多于 allegory 公理；一条律（如 `lamEps`、`estMap`）从公理推出太长时留作基本律，旁注原因。
- 所有证明的公理照旧只许 `{propext, Quot.sound, Classical.choice}`。
- `@[rel den]` 标的定理是叶子：证明可用任意 Lean，linter 不读它的语法；它的陈述照样受词汇检查。
  它只是迁移的过渡形式，只许减少（`make relden`）；迁移的目标是下节的 calc 与 `@[rel law]`。`@[rel den]` 只许标在定理上。
- 检查分在两处，因为两者拿到的东西不同（`Rel/Lang/RelAttr.lean`）：
  - `rel_module` 命令把当前模块记进一个持久的环境扩展（`relModExt`），导入的模块的记录随 import 带入。
  - `@[rel]` attribute 只拿到声明名：记名字表，查陈述与定义体的词汇（读 `Expr`），拒绝程序模块里的 `@[rel law]`。
  - linter 拿到命令的语法树：查 `rel_module` 里每个声明的词汇与定理证明的写法；查 `Rel.Programs` 下缺 `rel_module` 的文件。
- `Rel/Lang/TestRelAttr.lean` 用 `#guard_msgs` 钉住各种违例的报错原文（缺 `rel_module`、声明在 `rel_module` 之前、多余的
  `@[rel]`、词汇外常量、程序里声明 `law`、非 calc、别的 tactic、引用非 Rel 定理、只重述一条的 calc、
  `@[rel den]` 标在定义上、手写的 `def : Program`）和一个通过的程序；程序模块的部分把
  `env.mainModule` 设到 `Rel.Programs` 下，结束时还原。`Rel/Lang/TestRelModule.lean` 是 `Rel.Programs` 之外的 `rel_module`。

= 删除与保留

#tbl(c-run, (auto, auto, 1fr), ([文件], [行数], [结果]),
  [`Grammar.lean`], [635], [删除],
  [`Embed.lean`], [3091], [匹配器删除（即 PLAN L8）；emitter 先改成下节的生成器，迁移后删除],
  [`Parse.lean`], [306], [只剩文本前端用的部分删除，pilot 时逐个查使用处],
  [`Expand.lean`], [1674], [定理检查（`ThmSig`、`theoremChecks`、`citationArgs`）与 `reread` 删除：定理由 Lean 检查；运行部分保留],
  [`Syntax` `Elab` `TmGen` `GenK` `Tm`], [—], [保留],
)

= 迁移：手写，不用生成器

- 每个 `rel_program` 由人（agent）照原程序手写成 `rel_module` 文件（owner 决定 T）：定义照抄成 Lean 的 `def`，定理写成
  一条平的 calc（§6），`test` 写成跟在 `#rel_compile` 后面的 `#guard`；有证明覆盖的 `test` 不留（owner 决定 G）。
- 原行是 `by Tm.X_den` 的定理：缺的律写成 Laws 模块里的一条无点律，按它所属的结构放（§6），程序 calc 引用它。
- 逐个去掉证明里写出的参数（`(A := …)`），文件仍 elaborate 就保留删除。这一步由 Lean 判定，不靠文本规则。
- 顺序：先 prelude（`Rel/Programs/Prelude/Lean.lean`，`prelude-sync` gate 对照旧 prelude 的行），再逐个程序；全部移植后删除
  `rel_program`、`Grammar.lean` 与匹配器（✅ GEN-G2，`prelude-sync` gate 随旧 prelude 删除）。PLAN 的 M1–M4、L6–L8 由这一项取代。

= 测试：`test` 语句的改写（E4，owner 批准 review-5 的 Z）

旧 `rel_program` 里的测试语句按下表改写；一个测试若已被某条定理覆盖，就不留（owner 决定 G）。

#tbl(c-run, (auto, 1fr), ([旧语句], [新写法]),
  [`test e = 字面值`], [删；每个没有定理描述的 `def` 留一个 `#guard`，作为意图的例子],
  [`test e₁ = e₂`], [写成 calc 定理；已有同名 law 则删],
  [语法、解析测试], [删：文本前端随 `rel_program` 删除],
  [报错文本], [`#guard_msgs` 钉在 `#rel_compile` 的报错上],
  [`print e`], [`#eval`],
  [`from Y upto n`], [Lean 的 `for` 或 `List.range` 外循环，调用编译后的常量],
  [集合比较], [按值比较（无序数组按集合比），不比 `reprStr`],
)
