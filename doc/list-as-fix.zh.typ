// palette and page: the same as rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "list 作为 μ(1 + A×X)")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); list 作为 `μ(1 + A×X)` #h(1fr) LISTFIX · H · f17abd8 · 2026-11-29 ],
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
  #text(22pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[list 作为 `μ(1 + A×X)`] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[LISTFIX 设计：一个对象、三个声明的视图（H）、基础定律、非空 list 与 `trans`、工作项] \
  #v(2pt) #text(9pt, fill: gray)[分支基 f17abd8 · 2026-11-29 · 只是设计，未改 Lean 代码]
]
#v(6pt)

owner 的两个决定（2026-11-29）。F：`[A]` 是 `G(A,X) = 1 + A×X` 的初始代数，`F(S)` 是它的 type functor。H（取代 G 的「拒绝」）：程序里声明的三个形式都接受，载体都是数组：

#tbl(c-syn, (auto, auto, 1fr, 1fr), ([声明], [elaborate 成], [`α`], [`⦇h⦈`]),
  [`μ(1 + A×X)`], [`[A]`], [`[nil, cons]`], [右折叠 `⦇[e,S]⦈ʳ`],
  [`μ(1 + X×A)`], [`[A]`], [`[nil, snoc]`], [左折叠 `⦇[e,S]⦈`],
  [`μ(A + A×X)`], [`[A]⁺`：`[A]` 上的 coreflexive `nonEmpty ≜ dom(at(0))`], [`[τ, cons]`（载体上是 `[τ, (𝟙×nonEmpty) cons]`，§2.3）], [`⦇[w,S]⦈ = fold1(w, S)`],
)

本文回答它怎样落到代码上，以及 owner 的问题「载体永远是数组，list 与非空 list 都是，会不会出问题」。记号沿用架构文档：图序复合，`F(S)` 是 list 的 relator（行 `mapRow`）。

#card(c-syn, [结论])[
  - 对象只有一个：`Obj.arr A`。三个声明的形式是它的三个#emph[视图]：视图留在 elaborator 的类型 `OTy` 里（`.fix F`），`objOf` 把它送到 `Obj.arr A`；`Obj.fix` 在这三个形式上不出现，没有孪生类型（架构 §8.1 项 6）。
  - 会出问题的只有一处，且有规则挡住：数组的值不带代数，`⦇h⦈` 与 `α` 用哪一个只能从#emph[声明的类型]读（§2.2 的例：同一段文本在 `[1 2 3]` 上给 `1` 或 `0`）。
  - 视图在类型里是严格的（两个类型相等要连视图相等），只在「没有类型流出」的两处被忘掉：复合的中间对象、一条断言的两边。所以没有静默选错折叠方向的路径：选不到视图的折叠在签名处报错（§2.3）。
  - `[A]` 传给要 `[A]⁺` 的关系：接受，空 list 没有像（就是复合）；不拒绝、不插入 `nonEmpty`。视图不对 `[]` 作任何断言；关于 `[]` 的事实是定理 `fold1NonEmpty`（§2.4）。
  - 只在 `nonEmpty` 下成立的定律有四条（§2.5）；UP 与 fusion 不需要 `nonEmpty`。
  - 目标程序 `trans` 写成 `obj NE(A, X) = A + (A×X)` 加 `trans : μ(NE([α])) ⟶ [[α]] ≜ ⦇[F(τ), zip F(cons)]⦈`。与 owner 写的形式差两处：`μ( )` 里要声明的函子（P3 = G；内联形式今天不被接受），代数写在 `[ ]` 里（§5.2）。
  - 定律行不进 prelude（import 成环）：放进 prelude 之后的程序 `listFix`（§3）。
  - `F(F(S)) trans ⊑ trans F(F(S))` 成立，等式不成立（§5.3）；cp 的方形作为 `⊑` 成立（§6）。
]

= 架构文档与 owner 决定的差异

没有相反的设计；下面每处先写现状，再写处理。

#tbl(c-syn, (auto, 1.2fr, 1.2fr), ([处], [架构文档 / 代码的现状], [处理]),
  [1 §8.1 项 6], [`arr E`「同时是 `1 + X×E`（`α = [nil, snoc]`）与 `1 + E×X`（`α = [nil, cons]`）的初始代数；不加孪生类型」],
    [H 就是这一句：两个函子都能在程序里写出，都落在 `arr E` 上。`F` 由 cons 形式定义（LF-1 ✅），`[nil, snoc]` 的初始性是定理 `foldUP`],
  [2 §8.1 项 5], [源为 `μ(F)` 的 `⦇h⦈` elaborate 为 `hylo(α°, h)`（`Env.foldOver`）],
    [三个 list 形式上 elaborate 为 `foldr` / `fold` / `fold1`：它们是同一个 `hylo(α°, h)` 的 fused 运行，由 `foldr_eq_hylo` `fold_eq_hylo`（项 6，✅ dcc6737）与新的 `fold1UP`（§5.1）绑定。LF-7 写进项 5],
  [3 §8.4 步 8、LF-6（90940c3）], [`oty` 的 `.fix` 一支（`Rel/Run/Lang/Elab.lean:979-995`）对「链形且带 payload」的 `G` 报错（`PF.rows`，`950-955`）],
    [三个形式改为接受（§2.6，LF-6a/6b）；其余链形带 payload 的 `G`（如 `(A×X) + 1`、`A + X×A`）仍报错，消息列出三个接受的形式],
  [4 §8 开头的表], [非空 list `A + A×X` 的 `α` 写 `[wrap, cons]`], [载体是数组时要写 `[τ, (𝟙×nonEmpty) cons]`：`cons°` 在 `[a]` 上给 `(a, [])`，不限制就有两种拆法（§2.5）。LF-7 加注],
  [5 代码内部], [裸的 `[A]` 上 `α` 是 `[nil, cons]`（`Elab.lean:1376`），不带标记的 `⦇h⦈` 却是左折叠（`Grammar.lean:186-189`）：两个默认值指的是不同的代数],
    [不改：prelude 的 `length` `sum` `concat` 都靠左折叠的默认。所以裸的 `[A]` 是「没有视图」，不是 cons 视图；要右折叠写 `⦇h⦈ʳ` 或声明 `μ(1 + A×X)`],
  [6 `foldOver`], [只从复合的左因子取（`Elab.lean:1961-1964`）；折叠本身是定义的体时拿不到声明的源，树的 `μ(F)` 也一样], [LF-6b：体是折叠时从声明的源注入，树与 list 同一处],
  [7 §4.3 的 `cat` 行（文档 `504`）], [写 `⟨π₂, π₁ r⟩ loop(s)`；`Rel/Programs/Prelude.lean:63` 已是常量初值的 fold（LF-3a ✅）], [改文档（LF-7）],
)

= 一个对象，三个视图

== 为什么对象只有 `Obj.arr A`

同一个值 `[5 7]` 在两个 `El` 里：

```
El(.arr N)            =  List ℕ                       [5, 7]
El(.fix (1 + N×X))    =  {l : List (1 + ℕ) // TreeOK}  [inr 5, inr 7, inl ∗]      // 形状行表，末行是 nil 行（Core.lean 的 El 与 PF.Sh）
```

#tbl(c-run, (auto, 1.3fr, 1.3fr, auto), ([选项], [做法], [代价], [判定]),
  [A `El` 恒等], [让 `El(.arr A)` 与 `El(.fix G)` 定义相等], [`Obj.El` 被 116 个模块、`Obj.arr` 被 139 个模块使用（架构 §8.2 的数）；`List b.El` 上的引理全部重述], [不取],
  [B `Obj.arr` 是 `Obj.fix` 的记号], [删 `Obj.arr`], [同 A，另加列布局：owner 2026-11-20 定的 `lo` `hi` 布局要作为 `μ(F)` 列的特例重证], [不取],
  [C 同构定理], [两个类型都留，证 `El(.arr A) ≃ El(.fix G)`], [第二份 list 类型加一座桥：CLAUDE.md 禁止的副本], [不取],
  [D 初始代数是性质], [对象只有 `Obj.arr A`；「初始」是 UP 定理（`foldrUP` `foldUP` `fold1UP`），不是第二个构造], [`mapDen` 换定义（LF-1 ✅）；声明的 `μ(G)` 是视图（H，本节）], [#strong[取]],
)

H 不改这张表：它只决定 D 之下程序里怎样#emph[写]。G 的写法是拒绝 `μ(1 + A×X)`；H 接受它，并让它 elaborate 到同一个 `Obj.arr A`。

== 数组的值不带代数：`⦇h⦈` 与 `α` 从哪里读

先例。同一段文本 `⦇[{(∗,0)}, π₁]⦈`，步 `π₁ : N×N ⟶ N` 在两个函子下类型相同，值 `[1 2 3]` 是同一个数组：

```
sR : μ(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈     obj L(A, X) = 1 + (A×X)    [1 2 3] {sR} π₁(1, π₁(2, π₁(3, 0))) = 1     // 步读 (x, acc)
sL : μ(R(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈     obj R(A, X) = 1 + (X×A)    [1 2 3] {sL} π₁(π₁(π₁(0, 1), 2), 3) = 0     // 步读 (acc, x)
```

`α°` 同理，值 `[3]` 在三个视图下拆成三个不同的东西：

```
[3] {α°} inr(3, [])     // μ(1 + A×X)：cons(3, nil)
[3] {α°} inr([], 3)     // μ(1 + X×A)：snoc(nil, 3)
[3] {α°} inl 3          // μ(A + A×X)：τ(3)；不是 cons(3, [])，因为 [] 不在 [A]⁺ 里
```

规则：`⦇h⦈` 与 `α` 的代数由它所在处#emph[声明的类型]决定，不由值、也不由 `h` 的类型决定。

- 不能由值决定：值只是 `lo` `hi` 加 payload，三个视图下是同一份。
- 不能由 `h` 的类型决定：`1 + A×B` 与 `1 + B×A` 在 `A = B` 时是同一个类型（上面的 `sR` `sL`）；`A = 1` 时 `1 + 1×B` 还与 `A + A×B` 重合。
- 所以 `OTy` 必须留住声明的 `fix`（下一节）。裸的 `[A]` 没有视图：不带标记的 `⦇h⦈` 是左折叠、`α` 是 `[nil, cons]`，与今天一样（§1 第 5 处）。

== `OTy` 留住视图，`Obj` 仍是 `.arr`

```
μ(L(N))   {oty}  OTy.fix (1 + N×X)   {objOf}  Obj.arr N        El = List ℕ      // 视图只活在 elaboration 里
[N]         {oty}  OTy.arr N           {objOf}  Obj.arr N
```

- `OTy.fix F`（`Elab.lean:33-41`）已有，不加构造子。新的只有一个读法 `PF.listView : PF OTy true → Option (ListView × OTy)`：按 `PF` 的构造子读出三个形式之一与 payload `A`（`ListView = cons | snoc | nonEmpty`）。
- `objOf`（`Elab.lean:1032-1038`）是 `OTy` 变成 `Obj` 的唯一一处：`.fix F` 在 `listView` 有值时给 `.arr A`。所以 `Tm`、`den`、运行、列布局都只见到数组。
- 视图在 `OTy` 里是#emph[严格]的：`unify` 是 Lean 的 `isDefEq`（`Elab.lean:678-692`），`Obj.fix F` 与 `Obj.arr A` 是不同的项，不相等。这与 `Obj.named`（`Elab.lean:27-29`）是同一个先例：`OTy` 区分 `Obj` 不区分的东西。
- 视图只在两处被忘掉，这两处都没有类型从被合一的那一对里流出：

#tbl(c-run, (auto, 1fr, 1.2fr), ([位置], [例], [为什么可以忘]),
  [复合的中间对象], [`moves trans`：`moves` 的目标 `[[α]]`，`trans` 的源 `μ(NE([α]))`], [复合的类型是（左的源，右的目标），中间对象不出现在结果里；「把值传过去」就是这一处],
  [一条断言的两边], [`F(F(S)) trans ⊑ trans F(F(S))`：两边的源是 `[[α]]` 与 `μ(NE([α]))`], [`test` `theorem` 与 calc 的一行没有结果类型；两边是同一个 hom 集里的关系],
)

- 其余各处（`∩` `∪` `−` `[R,S]` 的两个操作数、定义的体对声明的类型）照旧严格。显式换视图写 `𝟙(T)`：`x 𝟙(μ(L(N))) ⦇h⦈`。
- 这条规则挡住的错。折叠拿不到视图时按裸数组 elaborate，它的源就是裸的 `[N]`，于是在签名处与声明的视图不相等：

```
s : μ(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈ 𝟙      // 折叠不是体，也没有左因子：按裸数组是左折叠，源 [N]
error: `s` is declared μ(L(N)) ⟶ N, but its body is [N] ⟶ N                       // declared（Elab.lean:2195-2206），已有的消息形式，LF-6b 的 test 钉实际文本
```

- 没有取的做法：让视图与 `[A]` 在 `unify` 里相等（视图只是注记）。那样上面的 `s` 通过检查，折叠方向静默地是左；两个视图在 `∩` 处相遇时留下哪一个取决于合一的次序。
- `zonk` 不改（留住视图）；要看数组结构的地方用 `OTy.carrier`（把 list 视图换成 `.arr A`，递归）。`uniOf`（`Elab.lean:425-444`）与 `OTy.fixed`（`2620-2625`）在 `.fix F` 上的结果与 `.arr A` 相同（都是「没有 universe」与「看 `A`」），不用改。

== `[A]` 传给要 `[A]⁺` 的关系：接受，空 list 没有像

```
[1 9] [2]  {trans}  [[1 2]]          // 非空：照常
[]         {trans}  无                // 空：没有像。moves 总给 3 行，所以 moves trans 处处有定义
```

#tbl(c-sem, (auto, 1.3fr, auto), ([做法], [依据], [判定]),
  [拒绝（`[A]` 与 `[A]⁺` 是两个类型，之间要一个转换项）], [转换项的两端是同一个 `Obj.arr A`，它的含义只能是 `𝟙` 或 `nonEmpty`：`[A]⁺` 成了要到处搬运的孪生类型。「一切都是关系」：传值是复合，复合本来就可以是部分的（`x at(0)` 在空 list 上也没有像，没有人拒绝它）], [不取],
  [插入 `nonEmpty`（`x trans` elaborate 成 `x nonEmpty trans`）], [`nonEmpty fold1(w, S) = fold1(w, S)`（`fold1NonEmpty`）：插入的项不改变关系，只多跑一次 `dom(at(0))`], [不取],
  [接受：中间对象处忘掉视图（§2.3）], [结果就是复合：`x trans` 在 `x` 给出 `[]` 的行上没有像], [#strong[取]],
)

- 视图不是保证。`⊤ : K ⟶ μ(NE(A))` 是载体上的 `⊤`，含 `(k, [])`；`∼R`、`R/S` 同理。把 `[A]⁺` 做成有保证的类型要把 `⊤` `∼` `/` 在该类型上相对化，是一套新的子对象类型，今天只有一个使用者，不建。
- 「程序与证明写成一个」：视图对 `[]` 不作断言，所以没有未检查的断言；「`trans` 的定义域在 `nonEmpty` 里」是 kernel-checked 的定理 `fold1NonEmpty`，程序 `listFix` 带着它（§3）。需要「值域在 `nonEmpty` 里」的程序自己陈述 `R = R nonEmpty`。

== 只在 `nonEmpty` 下成立的定律

先例。`cons` 的消去律在 `(3, [])` 上不成立，`α°` 在 `[3]` 上有两种拆法：

```
(3, []) {cons} [3] {fold1(w,S)} w(3)          (3, []) {𝟙×fold1(w,S)} 无        // cons fold1(w,S) ≠ (𝟙×fold1(w,S)) S
[3] {τ°} 3    与    [3] {cons°} (3, [])                                        // [τ, cons]° 不 simple；(𝟙×nonEmpty) 挡掉第二种
```

#tbl(c-sem, (auto, 1fr, 1.2fr), ([定律], [`[A]`（cons 视图）], [`[A]⁺`（载体上）]),
  [`α` 是同构], [`α° α = 𝟙`，`α α° = 𝟙`], [`α = [τ, (𝟙×nonEmpty) cons]`；`α° α = nonEmpty`，`α α° = 𝟙 + (𝟙×nonEmpty)`：恒等换成 `nonEmpty`],
  [反射 `⦇α⦈`], [`⦇[nil, cons]⦈ʳ = 𝟙`], [`fold1(τ, cons) = nonEmpty`],
  [type functor 的恒等], [`F(𝟙) = 𝟙`], [`fold1(τ, cons) = nonEmpty`：子对象上的恒等是 `nonEmpty`],
  [消去律（`α ⦇h⦈ = G(𝟙,⦇h⦈) h` 的分量）], [`nil ⦇[e,S]⦈ʳ = e`；`cons ⦇[e,S]⦈ʳ = (𝟙×⦇[e,S]⦈ʳ) S`], [`τ fold1(w,S) = w`；`(𝟙×nonEmpty) cons fold1(w,S) = (𝟙×fold1(w,S)) S`],
)

不需要 `nonEmpty` 的：

- UP `fold1UP`：`X = τ° w ∪ (cons° (𝟙×X) S) ⟹ X = fold1(w, S)`。方程自己推出 `X` 在 `[]` 上没有像（`τ°` 与 `cons°` 都到不了 `[]`），所以 `(a, [])` 那一支在 `𝟙×X` 处消失。
- fusion：`fold1Fmap`、`fold1Lax`（✅ LF-3b）。
- 定义域：`nonEmpty fold1(w, S) = fold1(w, S)`（`fold1NonEmpty`）。

== elaboration 的规则（LF-6 的定值）

#tbl(c-run, (auto, 1.6fr), ([处], [规则]),
  [`μ(G(B, …))` 的接受], [`G` 链形且带 payload 时：`PF.listView` 有值则接受（`.fix F`），否则报错并列出三个形式。读法按构造子：`1 + A×X` → cons，`1 + X×A` → snoc，`A + A×X`（两个 `A` 相等）→ nonEmpty；`1` 是 `.one` 或 `.const (.base "1")`（与 `Elab.lean:56` 的 `PF.Ob OTy` 实例同一个 `1`）。`1 + 1×X` 读作 cons（先试 cons）],
  [`⦇h⦈`，源的视图 cons / snoc], [走数组折叠的同一段代码，方向 `d` 取视图（cons 为右），元素对象与 `A` 合一，结果的源是 `.fix F`],
  [`⦇h⦈`，源的视图 nonEmpty], [elaborate 表达式 `fold1(w, S)`：`h` 写成 `[w, S]` 时取两个分量，否则 `w = inl h`、`S = inr h`。结果的源是 `.fix F`。所以它与程序里写的 `fold1(w, S)` 是同一个项，calc 的 `≜ trans` 之后可以直接写 `fold1(…)`],
  [`⦇h⦈ʳ`，源有 list 视图], [报错：`⦇h⦈ʳ on a declared μ(…): the declaration fixes the fold; write ⦇h⦈`],
  [视图怎样到达折叠], [左因子的目标（`fixSource`，已有）；或折叠是定义的体时声明的源（新，§1 第 6 处）。其余位置的折叠拿不到视图，按裸数组，签名处报错（§2.3）],
  [`α`，目标有 list 视图（`α(S, T)` 给出对象时才知道）], [cons：`[nil, cons]`；snoc：`[nil, snoc]`；nonEmpty：`[τ, (𝟙×nonEmpty) cons]`。类型 `F(μ(F)) ⟶ μ(F)`],
  [`objOf`], [`.fix F` 在 `listView` 有值时给 `.arr A`],
)

= 基础 `_den` 定律

「基础」= 在含义上逐点证的定律（`Tm.den ρ lhs = Tm.den ρ rhs`，程序里写 `theorem … by Rel.Lang.Tm.…_den`）。下表除末两行都已在 `Rel/Lang/Laws/ListFix.lean`（f17abd8）；行号读自该文件，索引里还没有这个模块（§7 开头）。

#tbl(c-sem, (auto, 1.5fr, auto, auto), ([程序里的名字], [陈述], [Lean 定理（行）], [状态]),
  [`foldrUP`], [`X = nil°e ∪ (cons°(𝟙×X)S) ⟹ X = ⦇[e,S]⦈ʳ`], [`Tm.foldrUP_den`，`Laws/FoldUP.lean:189-196`], [已有；prelude `106`],
  [`foldrNil` `foldrCons`], [`nil ⦇[e,S]⦈ʳ = e`；`cons ⦇[e,S]⦈ʳ = (𝟙×⦇[e,S]⦈ʳ) S`], [`19`、`33`], [✅ LF-2],
  [`foldrFusion`], [`e T = e'`，`S T = (𝟙×T) S'` `⟹` `⦇[e,S]⦈ʳ T = ⦇[e',S']⦈ʳ`], [`Tm.foldr_fusion_den`，`55`], [✅ LF-2],
  [`foldrFusion` 的来源], [`foldrFusion` 与 `Tm.fold_fusion_den` 是泛型律 `hyloFusion` 的实例；`mapDen_id` `mapDen_comp` `mapDen_recip` `mapDen_mono` 是 `listRelator` 的实例], [`Laws/HyloUP.lean`], [✅ CYL-SIMP S1–S3],
  [不并入泛型的三条], [`Tm.prodComp_den`：`prodComp` 对常量 `E` 泛型，`gmapComp_den` 固定 `E`；`transW`、`tauEstR`：`fold1Lax` 的前提在同一程序内按陈述原文查找，换成泛型版要改查找], [—], [保留],
  [`typeFunctor`], [`F(S) = ⦇[nil, (S×𝟙)cons]⦈ʳ`], [`68`], [✅ LF-1、LF-2],
  [`prodCross`], [`(𝟙×B)(A×𝟙) = A×B`], [`95`], [✅ LF-2],
  [`zipLax2`], [`(F(S)×F(T)) zip ⊑ zip F(S×T)`；`zipLax` 是 `S = 𝟙` 的特例（`126`）], [`106`], [✅ LF-3b],
  [`tauNat`], [`τ F(S) = S τ`，对任意关系 `S`], [`140`], [✅ LF-3b],
  [`fold1Fmap`], [`F(f) fold1(w, S) = fold1(f w, (f×𝟙) S)`], [`190`], [✅ LF-3b],
  [`fold1Lax`], [`w ⊑ w' T`，`(𝟙×T) S ⊑ S' T` `⟹` `fold1(w, S) ⊑ fold1(w', S') T`], [`220`], [✅ LF-3b],
  [`catNat`], [`(F(S)×F(S)) cat = cat F(S)`], [`276`], [✅ LF-3a],
  [`concatFold`], [`⦇[nil, cat]⦈ = concat`：行 = 定义，calc 可引用的形式（`Tm.concatDef_den` 是 prelude 体的那一条，名字已被占）], [`293`], [✅ LF-3a],
  [`fold1UP`], [`X = τ° w ∪ (cons° (𝟙×X) S) ⟹ X = fold1(w, S)`], [`Tm.fold1UP_den`（新）], [LF-4c],
  [`fold1NonEmpty` `fold1Tau` `fold1Cons`], [`nonEmpty fold1(w,S) = fold1(w,S)`；`τ fold1(w,S) = w`；`(𝟙×nonEmpty) cons fold1(w,S) = (𝟙×fold1(w,S)) S`], [新], [LF-4c],
)

定律行放在哪里（LF-3a 的发现）：

```
Laws.ListFix  {import}  Laws.Cylinder  {import}  PreludeConcat  {import}  Programs.Prelude       // Prelude 不能反过来 import ListFix
```

- 这不是可以绕开的次序：`catNat` `concatFold` `fold1Fmap` 说的是 prelude 的定义，它们的 Lean 定理必须在 prelude 之后；`Prelude.lean` 又是 `module`，`ListFix` 不是。
- 定值：新文件 `Rel/Programs/ListFix.lean`，程序 `listFix`，import `Rel.Programs.Prelude` 与 `Rel.Lang.Laws.ListFix`，只有定理行与两个 calc（§4）。用它的程序写 `open Rel.Programs.prelude Rel.Programs.listFix in`；先例是 `Rel.Programs.frame`（`frameGroup` 等这样打开它）与 `Rel/Lang/EmbedTest.lean:92` 的 `thm`。
- `foldUP` `foldrUP` 留在 prelude（它们的 Lean 定理在 `Laws/FoldUP.lean`，prelude 已 import）。
- `cons = inr α`（书上的 `cons = α∘inr`）是和的律 `inr [R,S] = S`（程序定理 `u2Junc`，`Rel/Programs/Aop/A5_3.lean:16`），不是 list 的基础定律。`cat` 已是常量初值的 fold（LF-3a ✅，`Prelude.lean:63`）；`merge` 是 `loop` 剩下的唯一使用者。

= `consNat` 与 `concatNat` 的 calc

两个 calc 在不同的代数上：`consNat` 用 cons 代数（右折叠）的定律，`concatNat` 用 snoc 代数（左折叠）的定律，因为 `concat ≜ ⦇[nil, cat]⦈` 是左折叠。所引的定律都已有 Lean 证明；两个 calc 本身未经 elaboration（LF-4b）。

```
theorem consNat(S : α ⟶ β) : cons F(S) = (S×F(S)) cons := calc
  cons F(S)
    = := typeFunctor(S)
  cons ⦇[nil, (S×𝟙)cons]⦈ʳ
    = := foldrCons(nil, (S×𝟙)cons)
  (𝟙×⦇[nil, (S×𝟙)cons]⦈ʳ) (S×𝟙) cons
    = := typeFunctor(S)
  (𝟙×F(S)) (S×𝟙) cons
    = := prodCross(S, F(S))
  (S×F(S)) cons
```

```
theorem concatNat(S : α ⟶ β) : concat F(S) = F(F(S)) concat := calc
  concat F(S)
    = := concatFold
  ⦇[nil, cat]⦈ F(S)
    = := foldFusion(nil, cat, nil, (𝟙×F(S))cat, F(S))     // 前提 1：nil F(S) = nil（nilF，Tm.fmap_nil_den）
  ⦇[nil, (𝟙×F(S))cat]⦈                                    // 前提 2：cat F(S) = (F(S)×𝟙)((𝟙×F(S))cat)，即 catNat 加 prodCross
    = := fmapFusion(F(S), nil, cat)                       // F(f)⦇[e,S]⦈ = ⦇[e,(𝟙×f)S]⦈，Tm.fmap_fold_den
  F(F(S)) ⦇[nil, cat]⦈
    = := concatFold
  F(F(S)) concat
```

- `foldFusion`（`Rel/Programs/Aop/A5_5.lean:9`）与 `fmapFusion`（`Aop/A5_5_TypeFunctor.lean:16`）移进 `listFix`，原处的两个程序改为打开 `listFix`。
- `foldFusion` 的两个前提在 calc 的一步里怎样交付，照 `cylLaws` 引 `qfoldLe` 的先例（`Rel/Programs/Cylinder.lean:171-178`：前提是程序里已有的定理）；交付不了时把前提 2 写成一条两步的 calc 定理 `catStep`。这是 LF-4b 唯一的未定点。

= 非空 list `[α]⁺` 与 `trans`

== `fold1` 与它的 UP

`μ(A + A×X)` 上的 `⦇[w, S]⦈` 是 prelude 的 `fold1(w, S)`（`Prelude.lean:66`，LF-4a ✅）：普通的右折叠，累加器取 `1 + β`，空的情形显式。

```
fold1(w : α ⟶ β, S : α×β ⟶ β) : [α] ⟶ β ≜ ⦇[inl, (((𝟙×inl°) π₁ w) ∪ ((𝟙×inr°) S)) inr]⦈ʳ inr°

[]      {⦇…⦈ʳ} inl ∗                          {inr°} 无                 // 空 list：没有像
[3]     {⦇…⦈ʳ} (3, inl ∗) {(𝟙×inl°)π₁ w} w(3)  {inr} inr(w 3)   {inr°} w(3)
[2, 3]  {⦇…⦈ʳ} (2, inr(w 3)) {(𝟙×inr°) S} S(2, w 3) …
```

- 常量初值 `inl : 1 ⟶ 1 + β`，所以是普通的 `⦇[e,S]⦈ʳ`，不用 `loop`、不用 `hylo`；运行是 `Tab.foldRounds`。
- `genStep`、`qStep` 的「累加器为空」分支已删（LF-9）：`genFold` `qFold` 现在是 `μ(NE(…))` 上的 `fold1`，基例是 `F(τ τ)` `F(τ)`；`qfoldLe` 由 `fold1Lax` 加 `tauEstR` 与 `fusion` 给出。
- 「`⦇[w,S]⦈` 就是 `fold1(w,S)`」由 `fold1UP` 说出（§2.5）。证明由 `foldrUP` 搭：令 `Y ≜ nil° inl ∪ X inr`，由 `X` 的方程得 `Y = nil° inl ∪ (cons° (𝟙×Y) step)`，`foldrUP` 给 `Y = ⦇[inl, step]⦈ʳ`，再 `X = Y inr°`（LF-4c）。

== `trans`：目标程序

```
obj NE(A, X) = A + (A×X)
trans : μ(NE([α])) ⟶ [[α]] ≜ ⦇[F(τ), zip F(cons)]⦈            // B&dM p.269：⦇F(τ), zip F(cons)⦈

[[5 6 7 8]]            {trans}  [5] [6] [7] [8]
[1 2 3 4] [5 6 7 8]    {trans}  [1 5] [2 6] [3 7] [4 8]
[1 9] [2]              {trans}  [[1 2]]                       // zip 截到较短的一列
[]                     {trans}  无
```

- 与 owner 写的 `trans : μ([α]+[α]×X) ⟶ [[α]] ≜ ⦇F(τ), zip F(cons)⦈` 差两处，都是已有的语法规则，不是新的决定：
  - `μ( )` 只取声明的 `G` 或 `G(B, …)`（P3 = G，`Elab.lean:979-984`）；内联形式里没有绑定位置 `X` 的写法，今天被拒（探针 `ProbeH.lean`：「expected an object, found 'X'」）。加内联形式是给同一个东西第二个写法，本文不加。
  - 折叠的括号里是一个代数，写 `[w, S]`（`Grammar.lean:187`）。
- 对象变量可以出现在 `μ(G(…))` 里：`μ(NE([α]))` 在签名里走到了 LF-6 的拒绝处，树函子上 `μ(G([α]))` elaborate 通过（探针 `ProbeH.lean`）。
- 四行中前三行是 `/data/tmp/listfix/Probe.lean` 里对 `fold1(F(τ), zip F(cons))` 通过的 test；视图下的 elaboration 给出同一个项（§2.6）。
- 与现在的 `trans`（`Cylinder.lean:26`）的区别：现在的结果每行是集合（`Λ`，升序去重），新的是按行序的 list。所以 `Cylinder.lean:48`、`63`、`64` 的三条 test 要重钉；`gen` 之后的 test 不变，因为 `cp ≜ Λ(𝟙×∋)` 仍把候选规范化（推断，LF-5 以运行结果为准）。

== 自然性：等式不成立，成立的是 `⊑`

取 `S` 在 `9` 上无定义，矩阵 `[1 9] [2]`：

```
[1 9] [2]  {trans}    [[1 2]]  {F(F(S))}  [[S1 S2]]          // 先截断，9 被丢掉
[1 9] [2]  {F(F(S))}  无                                     // 9 没有 S-像
```

- 所以 `trans F(F(S)) ⋢ F(F(S)) trans`；成立的是 `F(F(S)) trans ⊑ trans F(F(S))`（`transNat`），`S` 处处有定义或矩阵各列等长时取等号。
- `fusion` 用的就是 `⊑` 这个方向，且 `S = est(R)`（在空 list 上无定义），所以等式本来就用不上。
- `zip` 的等式版 `(F(S)×F(T)) zip = zip F(S×T)` 同样为假（被截掉的元素要有像）；需要的只是 `zipLax2`。

```
theorem transNat(S : α ⟶ β) : F(F(S)) trans ⊑ trans F(F(S)) := calc
  F(F(S)) trans
    := ≜ trans
  F(F(S)) fold1(F(τ), zip F(cons))
    = := fold1Fmap(F(S), F(τ), zip F(cons))
  fold1(F(S) F(τ), (F(S)×𝟙) zip F(cons))
    ⊑ := fold1Lax(F(S) F(τ), (F(S)×𝟙) zip F(cons), F(τ), zip F(cons), F(F(S)))
  fold1(F(τ), zip F(cons)) F(F(S))
    := ≜ trans
  trans F(F(S))

前提 1：F(S) F(τ)  = Fcomp  F(S τ)  = tauNat  F(τ F(S))  = Fcomp  F(τ) F(F(S))
前提 2：(𝟙×F(F(S))) (F(S)×𝟙) zip F(cons)
          = prodCross        (F(S)×F(F(S))) zip F(cons)
          ⊑ zipLax2(S, F(S)) zip F(S×F(S)) F(cons)
          = Fcomp            zip F((S×F(S)) cons)
          = consNat(S)       zip F(cons F(S))
          = Fcomp            zip F(cons) F(F(S))
```

`fusion`（`Cylinder.lean:106-133`）随之变短：`transLax(est(R))` 换成 `transNat(est(R))`，其后 `F(F(est(R))) F(est(R)) = F(F(est(R)) est(R)) ⊑ F(concat est(R))` 引已有的 `estConcat(R)`（`Cylinder.lean:85`），不再经 `P`。未经 elaboration。

= cp 的方形

约定的方形 `(S×P(T)) cp = cp P(S×T)`，`cp ≜ Λ(𝟙×∋)`：作为等式有三个缺口，`(S×P(T)) cp ⊑ cp P(S×T)` 无条件成立。

#tbl(c-run, (auto, 1.4fr, 1fr), ([缺口], [反例（右边有、左边没有）], [补上的条件]),
  [1 空候选], [`(a, [])`，`a ∉ dom(S)`：右边 `cp` 给 `[]`，`P(S×T)` 把 `[]` 关联到 `[]`；左边 `S×P(T)` 在 `a` 上无像], [`dom(S) = 𝟙`，或候选非空],
  [2 `S` 多值], [`S a a₁`、`S a a₂`：右边可以到 `{(a₁,y₁), (a₂,y₂)}`；左边的结果都是 `{a'}×ys'`，第一分量只有一个], [`S` 是 simple（`S°S ⊑ 𝟙`）],
  [3 `P` 的目标未规范化], [按 `Cylinder.lean:27` 的文本，`P(S×T)` 关联到成员集合对得上的每一个 list（含重复、乱序）；`cp` 的结果只有升序去重的那一个。按文本读出，未运行核对], [`P` 的目标限制到规范集合（后接 `ran(setify)`）],
)

`S = 𝟙` 时缺口 1、2 消失，只剩 3。9.9c 画这个方形时按 `⊑` 标，或先修 `P`（不在本项的工作项里）。

= 工作项

每项一个 agent。证明项给 opus，其余 sonnet：build 在证明上失败、或定值对不上代码时停下报告，不自己设计。每个 worktree 只 build 所列模块；`make check` 在 master 上按批跑一次。
交回前跑的便宜 gate：pointfree、listban、axioms 与所列模块的 build。

- 行号的来源：索引 `/home/dh/repo/rel/.lake/build/refactor-index.db` 早于 LF-3a/3b 的合入，没有模块 `Rel.Lang.Laws.ListFix`，`Laws.Cylinder` 的行号也是旧的。下面 `Laws/ListFix.lean`、`Laws/Cylinder.lean`、`Elab.lean`、`Expand.lean`、`Prelude.lean`、`Cylinder.lean` 的行号都对着 f17abd8 的文件核过；主检出重建索引之后再发 LF-5（它要查 `use_site`）。
- 路径省去前缀 `Rel/`；`Elab.lean` = `Rel/Run/Lang/Elab.lean`，`Expand.lean` = `Rel/Run/Lang/Expand.lean`，`Laws/` = `Rel/Lang/Laws/`。

#tbl(c-run, (auto, auto, 1.6fr, auto), ([项], [模型], [内容], [依赖]),
  [LF-1], [—], [✅ bcb21e1：`mapDen` 是 `foldrDen nilDen ((T×𝟙) cons)`], [—],
  [LF-2], [—], [✅ 97e3b7c：`foldrNil` `foldrCons` `foldr_fusion` `typeFunctor` `prodCross`], [—],
  [LF-3a], [—], [✅ 7801552：`cat` 是常量初值的 fold；`catNat` `concatFold`], [—],
  [LF-3b], [—], [✅ a5f1b19、fad33fa：`zipLax2` `tauNat` `fold1Fmap` `fold1Lax`], [—],
  [LF-4a], [—], [✅ 9879922：prelude 的 `alpha`、`fold1`], [—],
  [LF-6（G）], [—], [✅ 90940c3，被 H 取代：它的拒绝由 LF-6a 改为接受], [—],
  [LF-6a], [sonnet], [`PF.listView`、`oty` 接受三个形式、`objOf` 给 `.arr`], [—],
  [LF-6b], [sonnet], [视图下的 `⦇h⦈`；复合中间与断言两边忘掉视图；体是折叠时注入声明的源], [LF-6a],
  [LF-4b], [sonnet], [程序 `listFix`：定律行、`consNat` `concatNat`；prelude 加 `nonEmpty`], [—],
  [LF-4c], [opus], [`fold1UP` `fold1NonEmpty` `fold1Tau` `fold1Cons` 的 Lean 定理与程序行], [LF-4b],
  [LF-5], [sonnet], [`Cylinder`：`trans` 写成目标程序，`transNat`，`fusion` 变短，删 `transLax` `estConcatP`], [LF-4b、LF-6b],
  [LF-9], [sonnet], [✅ 00f66f3、22f2bbb、0ca0216：`Cylinder` 的 `genFold` `qFold` 写成 `fold1`，删 `genStep` `qStep`、`stepFuse` 与只被它们用的 `den` 引理], [LF-5],
  [LF-6c], [sonnet], [视图下的 `α`；删 prelude 的 `alpha`], [LF-6b、LF-4b],
  [LF-7], [sonnet], [架构文档对齐（§1 的 7 处）], [以上合入后],
  [LF-8（可选）], [opus], [`catNat` 由基础定律换成 calc], [LF-4b],
)

第一批 LF-6a 与 LF-4b 并行（文件不相交）；第二批 LF-6b 与 LF-4c；第三批 LF-5 与 LF-6c。

== LF-6a（sonnet）：读出视图，接受，`Obj` 给 `.arr`

- `Elab.lean`，`PF.rows`（`950-955`）之后加：
  - `inductive ListView | cons | snoc | nonEmpty`（`deriving BEq`）。
  - `PF.listView : PF OTy true → Option (ListView × OTy)`，按构造子匹配，`X` 的编号不看（声明里只剩一个位置）：
    - `.sum e (.prod (.const A) (.X _) _) _`：`e` 是 `1` 给 `(cons, A)`；`e` 是 `.const B` 且 `B == A` 给 `(nonEmpty, A)`。
    - `.sum e (.prod (.X _) (.const A) _) _`：`e` 是 `1` 给 `(snoc, A)`。
    - 其余 `none`。「`e` 是 `1`」= `.one` 或 `.const (.base "1")`。
- `oty` 的 `.fix` 一支，`Elab.lean:988-994`：LF-6 的判据不变（`rs.all (·.1 ≤ 1) && rs.any (·.2)`），成立时不再一律报错：`F.listView` 有值则 `pure (.fix F)`，否则报错，文本定为
  `μ(…): a chain with a payload is a list; the accepted forms are 1 + A×X and 1 + X×A (the list [A]) and A + A×X (the non-empty list)`。
- `objOf`，`Elab.lean:1038`：`.fix F` 一支先 `match F.listView`，`some (_, A)` 时 `return .arr (← objOf objs dp A)`，否则原样。
- `Lang/TestFixObj.lean:39-65`：`fixListL` `fixListR` `fixListNE` 三个程序去掉 `#guard_msgs` 与期望的报错，改为通过（`idT : T ⟶ T ≜ 𝟙`）；加一个仍被拒绝的程序 `obj G(X) = (A×X) + 1`，钉上面的文本。文件头的注释（`3-6` 行）改成 H。
- build：`Rel.Run.Lang.Elab`、`Rel.Programs.Prelude`、`Rel.Lang.TestFixObj`、`Rel.Lang.TestFixFold`。未定点：无。

== LF-6b（sonnet）：视图下的折叠

- `Elab.lean`，`objOf` 之后加 `OTy.carrier`：`.fix F` 在 `listView = some (_, A)` 时是 `.arr A.carrier`，`.prod` `.sum` `.arr` 递归，其余原样。
- `Elab.lean`，`unify`（`688-692`）之后加 `unifyC p what x y`：`defEq x y` 成立即止；否则取 `mc`，调用 `unify p what (zonk mc x).carrier (zonk mc y).carrier`。
- 把 `unify` 换成 `unifyC` 的五处，别处不换：`Elab.lean:1238`、`1243`（`lComp` `lThen` 的中间对象）、`1973`（复合）、`Expand.lean:638`（`unifySides` 的两个 `unify`）、`Expand.lean:1052`（定理各步的两个 `unify`）。
- 折叠，`Elab.lean:2008-2009`（`.fold p d r` 一支开头）：`env.foldOver = some F` 且 `F.listView = some (v, A)` 时不走 `hyloFold`：
  - `d = true`：报错 `⦇h⦈ʳ on a declared μ(…): the declaration fixes the fold; write ⦇h⦈`。
  - `v` 是 cons 或 snoc：以 `foldOver := none`、方向 `v == .cons` 走本支余下的数组折叠（`2010-2021`），得 `.rel q (.arr e) w`；`unify` `e` 与 `A`；返回 `.rel q (.fix F) w`。
  - `v` 是 nonEmpty：`r` 是 `.junc _ w S` 时取 `w` `S`，否则 `w` 是 `inl` 复合 `r`、`S` 是 `inr` 复合 `r`（表达式层）；以 `foldOver := none` elaborate 表达式 `fold1(w, S)`（调用 prelude 定义的那个 `Expr` 形式），得 `.rel q (.arr e) b`；`unify` `e` 与 `A`；返回 `.rel q (.fix F) b`。`fold1` 不在作用域（程序没有打开 prelude）时报错 `⦇h⦈ on μ(A + A×X) is the prelude fold1(w, S); open Rel.Programs.prelude`。
  - `listView = none`：`hyloFold`，不变。
- 注入声明的源，`mkDef`（`Elab.lean:2392`）：体是 `.rel e`、`e` 是 `.fold ..`、`ty = some ty` 时，`zonk` 后的 `oty env vs ty.1` 若是 `.fix F`，以 `foldOver := some F` elaborate 体（`2420` 的 `elabE env'' none e`）。这是类型里有对象变量的定义走的路（`trans`；没有族参数，所以不是 `2423` 的族一支，那一支不注入，与 `fixSource` 一致）。类型里没有对象变量的无参数定义（`sR` `sL` `s1`）在 `Expand.lean:986-990` 的 `[], .rel e, ty, []` 一支：同样的条件下，`989` 的 `elabE env none e` 改为以 `foldOver := some F` 调用，`F` 取 `oty env [] ty.1`。未定点：无。
- test，加在 `Lang/TestFixObj.lean` 末尾（`obj N = 0…9`，`obj K = {a}`，`x : K ⟶ [N] ≜ {(a,1 2 3)}`，`L` `R` `NE` 三个声明如 §2.2、§5.2）：
  - `sR : μ(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈`，`test x sR = {(a,1)}`；`sL : μ(R(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈`，`test x sL = {(a,0)}`。
  - `s1 : μ(NE(N)) ⟶ N ≜ ⦇[𝟙, π₁]⦈`，`test x s1 = {(a,1)}`，`test x s1 = x fold1(𝟙, π₁)`，`test x 𝟙 sR = x sR`；空 list：`test nil s1 = 𝟘`（`nil : 1 ⟶ [N]`，复合的中间对象处忘掉视图）。
  - 两个被拒绝的程序，各钉报错：`s : μ(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈ 𝟙`（签名处，§2.3 的消息）与 `sR' : μ(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈ʳ`。
- build：`Rel.Run.Lang.Elab`、`Rel.Run.Lang.Expand`、`Rel.Programs.Prelude`、`Rel.Lang.TestFixObj`、`Rel.Lang.TestFixFold`、`Rel.Programs.Cylinder`（确认没有程序因 `unifyC` 改变）。

== LF-4b（sonnet）：程序 `listFix`

- `Programs/Prelude.lean:68`（`head`）之后加一行：`nonEmpty : [α] ⟶ [α] ≜ dom(head)`，注释「the non-empty lists, as a coreflexive」。
- 新文件 `Programs/ListFix.lean`：import `Rel.Programs.Prelude`、`Rel.Lang.Laws.ListFix`、`Rel.Lang.Laws.AopA5_5`、`Rel.Lang.Laws.AopA5_5_TypeFunctor`；`open Rel.Programs.prelude in rel_program listFix where`。在 `Lang/AllPrograms.lean:141` 旁加 `import Rel.Programs.ListFix`。
- 定理行，陈述照 §3 的表，`by Rel.Lang.Tm.<名>_den`：`foldrNil` `foldrCons` `foldrFusion`（`Tm.foldr_fusion_den`）`typeFunctor` `prodCross` `zipLax2` `tauNat` `fold1Fmap` `fold1Lax` `catNat` `concatFold`，加 `nilF(S : α ⟶ β) : nil F(S) = nil`（`Tm.fmap_nil_den`，`Laws/AopA5_5_TypeFunctor.lean:107`）。参数的类型照 prelude 的 `foldrUP`（`Prelude.lean:106`）的写法。
- 把 `foldFusion`（`Programs/Aop/A5_5.lean:9`）与 `fmapFusion`（`Programs/Aop/A5_5_TypeFunctor.lean:16`）两行原样移入；那两个程序的 `open`（`A5_5.lean:6`、`A5_5_TypeFunctor.lean:7`）加 `Rel.Programs.listFix`，文件加 import。引用这两条的程序只有它们自己所在的两个（`Rel/Programs` 下的文本搜索，f17abd8），没有别的 `open` 要改。
- §4 的两个 calc `consNat` `concatNat`。
- 某一行的陈述与 Lean 定理的项对不上时：照该定理的 doc comment 调整陈述的写法（不改 Lean）；仍不过则停下报告。未定点（唯一）：`foldFusion` 的前提的交付（§4 末）。
- build：`Rel.Programs.Prelude`、`Rel.Lang.Laws.ListFix`、`Rel.Programs.ListFix`、`Rel.Programs.Aop.A5_5`、`Rel.Programs.Aop.A5_5_TypeFunctor`、`Rel.Lang.AllPrograms`。

== LF-4c（opus）：`fold1` 的 UP 与 `nonEmpty` 下的定律

- `Laws/ListFix.lean`，`Tm.fold1Lax_den`（`220-260`）之后加四条，`fold1(w,S)` 的项是 `Tm.fold1Of w S`（`160`），`τ` 的项照 `Tm.tauNat_den`（`140`），`nonEmpty` 的项取 LF-4b 的 `nonEmpty` elaborate 出的体：
  - `Tm.fold1UP_den`：前提 `X.den ρ = (τ° w ∪ (cons° (𝟙×X) S)).den ρ`，结论 `X.den ρ = (Tm.fold1Of w S).den ρ`；陈述的形式照 `Tm.foldrUP_den`（`Laws/FoldUP.lean:189-196`），证明照 §5.1 由它搭。
  - `Tm.fold1NonEmpty_den`：`nonEmpty fold1(w,S) = fold1(w,S)`。`Tm.fold1Tau_den`：`τ fold1(w,S) = w`。`Tm.fold1Cons_den`：`(𝟙×nonEmpty) cons fold1(w,S) = (𝟙×fold1(w,S)) S`。
- `Programs/ListFix.lean`：四条定理行 `fold1UP` `fold1NonEmpty` `fold1Tau` `fold1Cons`。
- build：`Rel.Lang.Laws.ListFix`、`Rel.Programs.ListFix`；axioms。未定点：无（证明本身是工作）。

== LF-5（sonnet；calc 不过转 opus）：`Cylinder`

- `Programs/Cylinder.lean`：
  - `1-2` 加 `import Rel.Programs.ListFix`；`13` 的 `open` 加 `Rel.Programs.listFix`。
  - `15`（`obj N`）之后加 `obj NE(A, X) = A + (A×X)`；`26` 换成 `trans : μ(NE([α])) ⟶ [[α]] ≜ ⦇[F(τ), zip F(cons)]⦈`；`17-21` 的注释随改。
  - `48`、`63`、`64` 的 test 按运行结果重钉。
  - `101`（`transLax`）换成 §5.3 的 `transNat` calc；`102-103`（`estConcatP` 与它的注释）删；`27` 的 `P` 留给 cp 的方形。
  - `fusion` 的 `114-118` 换成三步：`⊑ := transNat(est(R))` 得 `(𝟙×(moves trans F(F(est(R))) F(est(R)))) zip F(cons)`；`= := Fcomp(F(est(R)), est(R))` 得 `(𝟙×(moves trans F(F(est(R)) est(R)))) zip F(cons)`；`⊑ := estConcat(R)` 得 `119` 行已有的 `(𝟙×(moves trans F(concat est(R)))) zip F(cons)`。
- `Laws/Cylinder.lean`：删 `estConcatP_den`（`47` 起）、`Tm.transLax_den`（`461` 起）、`Tm.estConcatP_den`（`520` 起）；`colAt`（`368`）`colAt_lax`（`372`）`Tm.ixTm`（`387`）`Tm.ixTm_den`（`391`）`Tm.transCall`（`404`）`positionsL_true`（`414`）`Tm.transCall_iff`（`420`）`Tm.powerTm`（`449`）`Tm.powerTm_den`（`455`）逐个查 `use_site`，只被已删的声明使用的一并删。
- build：`Rel.Lang.Laws.Cylinder`、`Rel.Programs.Cylinder`、`Rel.Diag.WalkTest`、`Rel.Lang.Laws.ListFix`、`Rel.Programs.ListFix`（两者都 import `Laws.Cylinder`）；`#rel_diagram` 的 pin 与 `test/DiagCylLaws.lean` 由 master 的 gate 重钉。未定点：无（test 的值由运行给出）。

== LF-6c（sonnet）：视图下的 `α`

- `Elab.lean:1388-1390`（`constant` 的 `.alpha` 结尾）：目标 `zonk` 后是 `.fix F` 且 `F.listView = some (v, A)` 时，elaborate 表达式 `[nil, cons]`（cons）、`[nil, snoc]`（snoc）、`[τ, (𝟙×nonEmpty) cons]`（nonEmpty），用 `unifyC` 把它的类型对到 `F(μ(F)) ⟶ μ(F)`（`1389` 行已有的 `F.app fun _ => .fix F`），返回这个 `Pre` 而不是 `.alpha`；`build` 的 `.alpha` 一支（`2957-2960`）因此只见到树的 `μ(F)`。
- `Programs/Prelude.lean:65` 的 `alpha` 与内建的 `α` 在裸 `[A]` 上是同一个东西（`Elab.lean:1376`）：`Rel/Programs` 下没有使用者（文本搜索，f17abd8）；再查 `Rel/Lang` 与 `test/`，没有则删这一行。`nonEmpty` `snoc` `τ` 不在作用域时报错，文本与 LF-6b 的同形：`α on μ(…) needs the prelude; open Rel.Programs.prelude`。
- test（`Lang/TestFixObj.lean`）：三个视图上各一条 `α° α` 的 test，期望照 §2.5 的表（cons、snoc：等于 `𝟙`；nonEmpty：等于 `nonEmpty`）。未定点（唯一）：`α` 在程序里给对象的写法（`Elab.lean:1378-1387` 的 `objs`），照已有 test 的写法；没有先例时停下报告。
- build：`Rel.Run.Lang.Elab`、`Rel.Programs.Prelude`、`Rel.Lang.TestFixObj`、`Rel.Lang.TestFixFold`。不挡 LF-5：目标程序不用 `α`。

== LF-7（sonnet）：架构文档

`doc/rel-architecture.zh.typ`，各处一两句，重编 PDF：

- `733`（§8 的表，非空 list）：`α` 注「载体上是 `[τ, (𝟙×nonEmpty) cons]`；`μ(A + A×X)` elaborate 成 `[A]` 上的视图，`⦇[w,S]⦈ = fold1(w,S)`」。
- `769-770`（§8.1 项 5）与 `772-775`（项 6）：加 H 的一句与 §1 第 2 处的绑定定理；`F` 由 cons 形式定义（LF-1）。
- `850-852`（P3 = G）与 `906`、`913`（步 8）：`μ(G)` 在三个 list 形式上是 `arr` 的视图（本文 §2），其余链形带 payload 的 `G` 报错。
- `504`（§4.3 的 `cat`）：换成 `Prelude.lean:63` 的 fold；`F(R)` 行加「含义按定义是 `⦇[nil, (S×𝟙)cons]⦈ʳ`」。
- `701`（§7 归属表「纯定义」）：加 `fold1` `nonEmpty`。

== LF-8（可选，opus）

`catNat` 由基础定律换成 calc：先补和与 pair 的函子律，再写 calc，删 `Tm.catNat_den`（`Laws/ListFix.lean:276`）。build：`Rel.Programs.ListFix`、`Rel.Lang.Laws.ListFix`。

= 探针

`/data/tmp/listfix/`，不在仓库里。

#tbl(c-run, (auto, 1.4fr, 1fr), ([文件], [量了什么], [结果]),
  [`Probe.lean`（878f679）], [`fold1`、`trans ≜ fold1(F(τ), zip F(cons))` 的 elaboration；`trans` 在一列、两列、不等长三个矩阵上的 test], [0 error；把期望值改错时报 claim failed],
  [`Probe2.lean`（878f679）], [`concatNat` 的 calc，`≜ concat` 作第一步], [被拒：`concat` 是行，`≜` 不展开；因此要 `concatFold`],
  [`ProbeH.lean`（f17abd8 的 olean）], [对象变量在 `μ(G(…))` 里；内联的 `μ([α]+([α]×X))`], [树函子上 `μ(G(α))`、`μ(G([α]))` 通过；`μ(NE([α]))` 走到 LF-6 的拒绝处；内联形式被拒（「expected an object, found 'X'」）],
)

没有量的：

- `unifyC` 与视图下的折叠（要改 elaborator，LF-6b 的 test 就是测量）。
- 两个 calc 与 `transNat` 的 elaboration；`foldFusion` 的前提在 calc 的一步里怎样交付。
- `Cylinder` 的 test 重钉后的值；`P` 是否到达未规范化的 list（§6 缺口 3）。
