#import "tbl.typ": tbl, soft

#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "rel_program 是 Lean 的子集")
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
  #text(18pt, weight: "bold", font: "Noto Sans CJK SC")[rel_program 是 Lean 的子集] \
  #text(9pt, fill: gray)[设计 · 2026-12-11 · master 3f525bb · owner 已定：Lean 写法（G）、整个文件是 Lean 声明（K）]
]

#card(c-syn, [结论])[
  - 一个 Rel 程序文件就是一个 Lean 文件：定义是 `@[rel] def`，定理是 `@[rel] theorem`，写法是 Lean 的。
  - 定理的证明只许 AOP 的 calc：每步由带 `@[rel]` 的律或定义展开给出（§6）。以后可能放宽。
  - `Grammar.lean` 删除。它的两个职责分开：解析交给 Lean；只许 Rel 词汇由一个 linter 检查，它读 elaborate 后的项（`Expr`），不读文本。
  - 运行路径不变：文件末尾的 `#rel_compile` 把 `@[rel]` 定义的 Lean 项读成 `Lang.Expr`，之后由 `Expand` 调 `Elab` 得 `Tm`、调 `Tm.gen` 得代码，与今天相同。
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

@[rel] def moves : N A ⟶ P (N A) := Λ (up ⊔ 𝟙 ⊔ down)

@[rel] theorem upIdDom : dom (Λ (up (A := A) ⊔ 𝟙)) = 𝟙 := calc
  dom (Λ (up ⊔ 𝟙)) = 𝟙 := lamUnionDom up 𝟙 upDom (by rel_step [τ] lamIdDom)

@[rel] theorem movesTotal : dom (moves (A := A)) = 𝟙 := calc
  dom moves = dom (Λ ((up ⊔ 𝟙) ⊔ down)) := by rel_step [moves] rfl
  _         = 𝟙                          := lamUnionDom (up ⊔ 𝟙) down upIdDom downDom
```

- 已检查的（`/data/tmp/CALC-LEAN/notation/P11.lean`，公理 `{propext, Classical.choice, Quot.sound}`）：上面的 `variable`、
  `⟶`、`moves` 定义和两个陈述原样 elaborate；`up ≫ moves` 的中间对象由 Lean 推出。
- 未检查的：上面写的两个证明。临时文件里的证明借用今天的 `X'` 定理（`upIdDom'`）和按 whnf 陈述的律；律迁移后才能写成上面的形式。
- `(A := A)` 只出现在陈述里没有别处能定下对象时（Lean 的规则：没有被约束的隐式参数要写出）。

= 对象与类型

- `Obj` 留着：编译器按它分派列与 kernel（架构 §0：「程序用 `Obj`、数学用 `.El`」）。
- `A ⟶ B` 是 `Core.Rel A.El B.El`（`abbrev`）。每个 `@[rel]` 定义与律都以它陈述。
- `𝟙` 在程序的 scope 里不带参数（`Eq`，对象由类型定）；`Rel.Core` 的 `𝟙 α` 只在 Core 的证明里打开。
- 例：`Λ {A B : Obj} (R : A ⟶ B)` 用在 `up` 上，Lean 要推出 `A`、`B`。
  - 旧写法 `up : Rel (List X.El) (List X.El)`：要倒推「哪个对象的 `.El` 是 `List X.El`」，即 `?A.El =?= List X.El`。
    `.El` 不是单射，Lean 解不出（P2：`Application type mismatch`），只能手写 `Λ (A := X.arr) (B := X.arr) up`，即 `X'` 行里的 `(β := …)`。
  - 新写法 `up : N X ⟶ N X`：Lean 直接把 `?A ⟶ ?B` 与 `N X ⟶ N X` 对齐，`?A := N X`，写 `Λ up` 即可。
- *与 PLAN 不同*：L6「每个 `d.rel` 的类型取对象类型的 whnf」反过来。要用 `List` 的 Mathlib 引理时，证明里 `simp only [Obj.El]` 展开一次。

= 记号

Mathlib 已有的运算用 Mathlib 的符号（owner 12-06）；其余是 `Rel.Lang` 里的 `scoped notation` 或普通函数应用。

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
  [`… where e ≜ t`], [Lean 的 `where e := t`], [一个辅助 `@[rel] def`],
  [`{(a,1 2 3)}`], [`{(a, [1, 2, 3])}`], [关系字面量：Lean 自己的 `{p, q}`（`Singleton`、`Insert`），一对是 `lit`，几对是它们的 `⊔`；元素的对象由期望类型定],
  [签名 `moves : N A ⟶ P N A`], [`moves : N A ⟶ P (N A)`], [类型变量是文件头的 `variable {A B : Obj}`],
  [`theorem t if h then s`], [`theorem t (h : …) : s`], [Lean 的假设参数],
  [`φ : G₁ ⇝ G₂`], [`theorem φLax (R : A ⟶ B) : G₁ R ≫ φ ≤ φ ≫ G₂ R`], [直接写它的含义；*与架构 §8.2 不同*：不再有专门的语句形式],
)

对象名与 Lean 的记号同名（`ℕ`、`[A]`、`×`、`+`）时同样用 `scoped` 重载，按期望类型 `Obj` 或 `Type` 选。

- `+` 在对象上是 scoped `instance : Add Obj`（Lean 按类型选 `HAdd` 的实例），不是记号重载；`×` 是 scoped 记号重载。
- 对象函数与 relator 同名（`N A` 与 `N S`）：Lean 只在两个名字都来自 `open` 时按参数类型选；当前名字空间里的名字遮住
  `open` 带入的同名名字（程序写了 `def N (S)` 之后，`N A` 报 `Application type mismatch`）。
  - 所以程序自己的同名对的写法是：对象函数 `O.N`、relator `M.N`，各在一个子名字空间，再 `open O M`（`Rel/Programs/CylinderListLean.lean`）。
  - prelude 的 `L`、`P` 本来就分在 `Rel.Obj` 与 `Rel.Prog`，都由 `open` 带入，不受影响。
- 程序的 scope 不 `open Rel.Core.Rel`（只为名字也不行）：它带出 Core 的 scoped `≫ ° 𝟙 α`，与 `Rel.Prog` 的同形记号成为歧义
  （`Ambiguous term R°`）。要用 Core 的定义就写全名（`Core.Rel.rpair`）。

= 定义：`@[rel] def`

程序文件里每个声明都带 `@[rel]`：定义上它查词汇，定理上它查陈述与证明的写法（§6）；两者都把名字记进同一张表，之后的项才能用它。
运行由文件末尾一条 `#rel_compile n` 做（选项 V）：它对整个模块的定义一次做下表步 2–3，一个 `Program`、一张 share 表。

#tbl(c-run, (auto, 1fr), ([步], [做什么]),
  [1], [Lean elaborate 定义体，得到 `Expr`。],
  [2], [`#rel_compile` 把各定义的 `Expr` 读成 `Lang.Expr`。哪个常量是哪个 Rel 名字，由它自己的 `@[rel]` 记下；这是唯一一张表。],
  [3], [`Expand` 驱动其余步骤，与今天相同：调 `Elab` 得 `Tm`，调 `Tm.gen` 得代码（编号、`GenK`、`GenSound` 检查），登记 `n.d` 等常量。],
  [4], [未建：`d.den : ⟦d.body⟧ρ = d`，即生成的 `n.d.rel` 就是 `@[rel] def d` 的定理。现在两者之间只有 `#guard`（值）与 `rfl`（`R`、`cost`）的检查。],
)

- 「程序与证明一起」不变：步 3、4 任一步失败，定义就不 elaborate。
- *与架构 §1 不同*：前端 `Parse` → `Elab` 变成 Lean elaborate → `@[rel]` 读取 → `Elab`。`Elab` 的分析（`settleLit`、`numCheck`、`generalise`、单态化）照旧在 `Lang.Expr` 上运行。
- `Expr` 读一次就译成 `Tm`，之后编译与证明都在 `Tm` 上：`Tm` 只有几十个带对象类型的构造子，Lean 里能写它的含义 `⟦t⟧` 并证明 `GenSound`；`Expr` 是 Lean 的全部语法，在 Lean 里没有可证明的含义。
- 遗留的重复：对象现在由 Lean 和 `Elab` 各推一次。第二步让 `Elab` 读 `Expr` 里的类型，删掉它自己的推断。

= 其它语句：也是普通 Lean

不加新命令。每条语句写成 Lean 已有的声明，作用由 `@[rel]` 的参数区分（`input`、`output`、`dictionary`、`law`）；词汇 linter 照样管它们。

#tbl(c-syn, (auto, 1fr), ([今天], [Lean]),
  [`obj Cell = 0…80`], [`@[rel] abbrev O.Cell : Obj := Obj.long` 与 `@[rel] def M.Cell : Cell ⟶ Cell := range 0 80`（见下）],
  [`obj N(A) = [A]`], [`@[rel] def N (A : Obj) : Obj := A.arr`（P10 已这样写）],
  [`obj F : f64`], [`@[rel] def F : Obj := .atom .f64`],
  [`obj Job = {AxleF, AxleB}`], [`@[rel] def Job : Obj := elems [AxleF, AxleB]`；元素常量见下],
  [`schema S = {k : K, …}`], [`@[rel] def S : Obj := schema [k : K, …]`],
  [`schema S from "dir"`、`obj V from "dir" c`], [`schema% "dir"`、`values% "dir" c`：term elaborator，编译时读磁盘（同 Lean 的 `include_str%`）],
  [`input t : A ⟶ B from "dir"`], [`@[rel input "dir"] opaque t : A ⟶ B`：证明时值未知，运行时从磁盘读],
  [`dictionary D : S ⟶ [C]`], [`@[rel dictionary] opaque D : S ⟶ N C`],
  [`output t to "dir"`], [`@[rel output "dir"] def …`],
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
- 有限对象的元素名：已建的是一元素的情形。`obj K = {a}` 是 `Obj.one`，元素 `@[rel] abbrev K.a : K.El := ()`，字面量写
  `{(K.a, …)}`。多元素对象按 `objInfo` 是 `Obj.long`、universe `range 0 (n−1)`、第 i 个元素是码 i；还没有程序用到，未建。
  原先的两条路（`@[rel]` 读 `elems [...]` 生成名字；`inductive` 加 `deriving`）都没有采用：元素名就是普通的 `@[rel]` 声明。
- 字面量里的数不经 `settleLit`：区间对象的字面量越界（`{(a, 41)}` 在 `0…40` 上）今天会报错，新写法还没有对应的检查。
- 运行路径：文件末尾一条 `#rel_compile n`（`Rel/Lang/RelCompile.lean`，选项 V）把本模块的 `@[rel]` 定义按声明顺序读回
  `Lang.Expr`，整体作为程序 `n` 交给 `Embed.define`（`Expand`、`TmGen`、`den` 证明，一张 share 表），生成 `n.d : Except String (Tab A B)`。
  - 读回规则：universe `M.X := range lo hi` 与元素 `K.a : K.El` 不单独成声明，随对象读：`Obj.long` 带 universe 是 `obj X = lo…hi`，
    `Obj.one` 带一个元素是 `obj K = {a}`，别的组合报错；`leq U` 读成 `≤(A,A)`，`U` 必须是 `A` 的 universe（数对象上是 `𝟙`）；
    Lean 的 `{(a, v), …}`（`Singleton`/`Insert`）按书写顺序读成字面量的行，元素常量读成它的名字，`()` 读成 `∗`。
  - 程序常量 `n` 登记为 law：下一条 `#rel_compile` 不会把它当本程序的定义读回。
  - `CylinderListLean` 的 `run.x`、`y`、`row`、`c`、`w` 用 `#guard` 与 `cylinderList` 的同名表比较（`Tab.toList` 是 `@[csimp]`），都无错且相等；
    集合对象的元素没有 `BEq`，按 `reprStr` 比（集合的列表升序唯一）。`run.R.rel`、`run.cost.rel` 与 `cylinderList` 的 `rfl` 相等
    （把 universe 改成 `0…39` 两者都不再相等，所以它检查了 universe 与 `≤` 的读回）；`Q.rel` 不 `rfl` 相等，原因未查。
    原程序的 `test` 行还没有改写成 `#guard`。

= 围栏：`@[rel]` 的检查

- 读每个声明 elaborate 后的陈述与定义体（`Expr`），不读文本。
- 允许：带 `@[rel]` 的常量（程序与 prelude 的定义、`Tm` 构造子的含义），`≫ ° ⊓ ⊔ ≤ ⊥ ⊤ \ ᶜ Eq`，命题联结词，已通过 linter 的定理。
  `Obj`、它的构造子与 `Obj.El` 也在内（`Rel.Lang.Hom` 里标 `@[rel law]`）：elaborate 后的陈述里处处有它，`𝟙` 就是 `@Eq A.El`。
  `Obj.atom` 所取的 `QAtomicType` 构造子、印出的 universe 字面量所用的 `Gen` 列构造（`Gen.atom`、`Gen.sumV`、`Gen.optV` 等）同样在内。
- instance 参数与证明参数不查：按函数的 binder 是 instance-implicit（`[…]`）或类型是命题跳过，不按常量名。实例由类型选、证明
  无关，类型本身照查。
- 拒绝：其它常量，例如 `List.map`、`Nat.add`、裸写的 `Lang.lamDen`、`True`。报错写出常量名，以及它在陈述还是定义体里；
  不给它在项里的位置：attribute 拿不到 info tree（信息树：elaborator 记下的语法到项的对应）。
- 程序文件（模块名在 `Rel.Programs` 下）里没有 `@[rel]` 的声明报错：linter 逐个看文件里的声明，不是只看已标的。
  例外是 `rel_program` 定义的常量：它的 elaborator 把常量记进 `Expand.relRegistry`，linter 按这条记录放行，不按类型
  `Program`，因为手写的 `def : Program` 没有经过 `rel_program` 的检查。
- 定理的证明只许 AOP 的 calc，由 linter 读证明的语法树检查：
  - 证明是一个 `calc`，每步 `_ = e := h` 或 `_ ≤ e := h`。
  - `h` 是带 `@[rel]` 的定理（可带实参，实参同样受限），或 `by rel_step [d₁, …] h'`：`dᵢ` 是带 `@[rel]` 的定义（AOP 的 {definition of d}），`h'` 同 `h` 或 `rfl`。
  - 其它写法（`simp`、`omega`、裸写的 Lean 项）报错，写出步与行。
  - 每步由 Lean 检查；`@[rel]` 只查写法，所以 `Embed` 的匹配器照样删除。
- 基本律（`Rel.Core`、prelude 的律，如 `lamUnionDom`、`upDom_den`）标 `@[rel law]`：证明用任意 Lean tactic，程序文件可以引用，不可以声明。
- 所有证明的公理照旧只许 `{propext, Quot.sound, Classical.choice}`。
- `@[rel den]` 标的定理是叶子：证明可用任意 Lean，linter 不读它的语法；它的陈述照样受词汇检查。
  它只是迁移的过渡形式，只许减少（`make relden`）；迁移的目标是下节的 calc 与 `@[rel law]`。`@[rel den]` 只许标在定理上。
- 检查分在两处，因为两者拿到的东西不同（`Rel/Lang/RelAttr.lean`）：
  - `@[rel]` attribute 只拿到声明名：记名字表，查陈述与定义体的词汇（读 `Expr`），拒绝程序模块里的 `@[rel law]`。
  - linter 拿到命令的语法树：查程序模块里命令声明的每个常量有没有 `@[rel]`，以及定理证明的写法。
  - 程序模块由 `env.mainModule` 在 `Rel.Programs` 下判定。
- `Rel/Lang/TestRelAttr.lean` 用 `#guard_msgs` 钉住八种违例的报错原文（未标记、词汇外常量、程序里声明 `law`、非 calc、
  别的 tactic、引用未标记的定理、`@[rel den]` 标在定义上、手写的 `def : Program`）、一个 `@[rel den]` 定理、
  一个 `rel_program` 和一个通过的程序；程序模块的部分把 `env.mainModule` 设到 `Rel.Programs` 下，结束时还原。

= 删除与保留

#tbl(c-run, (auto, auto, 1fr), ([文件], [行数], [结果]),
  [`Grammar.lean`], [635], [删除],
  [`Embed.lean`], [3091], [匹配器删除（即 PLAN L8）；emitter 先改成下节的生成器，迁移后删除],
  [`Parse.lean`], [306], [只剩文本前端用的部分删除，pilot 时逐个查使用处],
  [`Expand.lean`], [1674], [定理检查（`ThmSig`、`theoremChecks`、`citationArgs`）与 `reread` 删除：定理由 Lean 检查；运行部分保留],
  [`Syntax` `Elab` `TmGen` `GenK` `Tm`], [—], [保留],
)

= 迁移：生成器，不手写

- 定义、`test`、对象：Expand 已有每个定义的 `Tm`。新写一个打印器 `Tm → Lean` 文本，按 `@[rel]` 那张表反向给名字。
- 定理：陈述取原来的 Rel 行（它写的是 `dom(Λ(up ∪ 𝟙))`），用同一个打印器打出；证明按原行的证明分三种，都由生成器产出：
  - 原行是 calc（含 `lean theorem X' := calc …`）：打印器把这个 calc 逐步打出，名字换成生成的定义。
  - 原行是 `by Tm.X_den`：生成器在 Laws 模块生成一条 `@[rel law]`（陈述同一打印器打出，证明 `by simpa [rel_den] using Tm.X_den`），该行打成引用它的一步 calc。
  - 以上都做不到的行才借 Rel 行的证书 `X.rel`（`by simpa only [rel_den, rel_hom] using X.rel …`），标 `@[rel den]`，列入 `relden-allow.txt`。
- 逐个去掉证明里写出的参数（`(A := …)`），文件仍 elaborate 就保留删除。这一步由 Lean 判定，不靠文本规则。
- 注释按位置带过去（emitter 已有，e22d1c8）。
- 顺序：先手做 CylinderList（每种语句都有）并量它的 elaboration 时间对比 master，再在全部程序上跑生成器，最后删除 `Grammar.lean` 与匹配器。
  PLAN 的 M1–M4、L6–L8 由这一项取代。

= pilot 要量的

- 重载记号（`⟨R, S⟩`、`[R, S]`、`ℕ`）的 elaboration 时间，以及是否都按类型选对。
- 关系字面量里的数按期望类型读成 atom 的值。
- `d.den` 能否由 `rfl` 证明。
- `from Y upto n` 的写法。
- 有限对象元素名的两条路（§5）。

这些由测量决定，不是待定的设计；哪一项推翻上面的记号，再回来问。

= pilot 结果（N1，部分完成）

它对本文的修正已并入 §3、§6；这里只留量到的与仍未建成的。

已建并提交的：`Rel/Lang/Hom.lean`（记号）、`Rel/Lang/RelAttr.lean`（`@[rel]` 名字表、词汇检查、程序模块 linter）、
`Rel/Programs/CylinderListLean.lean`（由 `make gen-lean` 从 `CylinderList.rel` 生成，替代手写的过渡版本与
`HomPrelude.lean`；§1 的例子，公理 `{propext, Classical.choice, Quot.sound}`）。

== 量到的

- 重载记号：`⟶`（与 `Quiver.Hom`）、`⟨R, S⟩`、`[R, S]`、`×`（`Type`、`Obj`、关系三种读法）、`+`、不带参数的 `𝟙` 都按期望类型选对；
  Lean 自己的读法（`⟨1, 2⟩ : ℕ × ℕ`、`[1, 2] : List ℕ`、范畴里的 `X ⟶ Y`）在同一 scope 里照常 elaborate。
  13 个例子的 elaboration 合计 27.5 ms（`Rel/Lang/TestHom.lean`，profiler）。
- elaboration 时间（同一台机器）：新文件 1 个对象函数、2 个定义、2 个定理，`lake env lean` wall 0.80 s、user+sys 0.83 s；`lake lean` wall 3.61 s、user+sys 4.63 s。
  master 的 `CylinderList.lean` 整个程序（17 个定义、测试、约 28 个定理（lessons Y9 的计数）、运行路径）`lake lean` wall 20.04 s、user+sys 32.43 s。
  两者范围不同（新文件没有运行路径、只有 2 个定理），不能当作对比结论；整个程序迁完后重量。
- N2S：字面量里的数按期望类型读成 atom 的值（`Int64`）；`ℕ` 的对象与 universe 两条 `local notation` 按类型选对。
  与旧程序的常量比：`moves`、`zipF` 与 `cylinderList.*.rel` `rfl` 相等；`R`、`x` 不是：旧的 universe 是压缩列上的 `Tm.uni`，
  旧的字面量是 `Tab` 的 `rep`，新写法是 coreflexive 与 `lit`。
- 未量：`d.den` 能否 `rfl`、`from Y upto n`。它们依赖 `@[rel] def` 的读取步骤（下），pilot 没有建成。

== 没有建成的，与原因

- §4 的步 2–3 按选项 V 建成（文件末尾一条命令把已标记的定义收成一个 `Program` 再走原路，见 §5 的 `#rel_compile`）；
  逐声明增量的 share 表没有建。定义本身仍是关系（Lean 的 `def`），运行的是生成的 `n.d`；步 4（`n.d.rel` 等于 `d` 的定理）未建。
- §5 各行：`obj N(A) = [A]`、`obj … = 0…40`、一元素的有限对象已建；`obj F : f64`、多元素有限对象、`schema`、`input`、`dictionary`、
  `output`、`test`/`#guard`、`print`/`#eval`、`from Y upto n` 未建（`CylinderList` 没有用到前几项）。
- CylinderList 其余 15 个定义与其余定理（约 26 个）未迁：它们引用的律（`lamLax`、`unionSlides`、`upLax`、`zipLax2`、fold 的律 …）要先按对象重述，
  `⦇e, f⦈`、`est`、`E`、除法、`μ` 的记号也未建。
