// palette and page: the same as rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "list 作为 fix(1 + A×X)")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); list 作为 `fix(1 + A×X)` #h(1fr) LISTFIX · master 878f679 · 2026-11-29 ],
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
  #text(22pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[list 作为 `fix(1 + A×X)`] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[LISTFIX 设计：一个对象、基础定律、两个 calc、非空 list 与 `trans`、工作项] \
  #v(2pt) #text(9pt, fill: gray)[master 878f679 · 2026-11-29 · 只是设计，未改 Lean 代码]
]
#v(6pt)

owner 的决定（2026-11-29，选项 F）：`[A]` 是 `G(A,X) = 1 + A×X` 的初始代数；`F(S)` 是它的 type functor；`α = [nil, cons]`；
`consNat`、`concatNat` 由 fold 定律推出。本文回答它怎样落到代码上。记号沿用架构文档：图序复合，`F(S)` 是 list 的 relator（行 `mapRow`）。

#card(c-syn, [结论])[
  - 对象只有一个：`Obj.arr A`。「是初始代数」是一条性质（`foldrUP`，已有），不是第二个构造；`Obj.fix (1 + A×X)` 不出现在任何程序里。
  - `F(S)` 按定义是 type functor：`mapDen` 的定义从左折叠改成 `⦇[nil, (S×𝟙)cons]⦈ʳ`（一个定义，两条引理重证）。
  - 新的基础 `_den` 定律 7 条，另加乘积律 `prodCross`（§3）；`consNat`、`concatNat`、`transNat` 是程序里的 calc（§4、§5）。
  - `cat` 可以写成常量初值的普通 fold（把 `ys` 作为带标签的第一个元素；探针通过），按「`loop` 是最后手段」应当改。`catNat` 先作基础定律，之后可换成 calc。
  - 要 owner 点头的一处：程序里写 `fix(1 + A×X)` 时是拒绝并指向 `[A]`（本文的选择），还是 elaborate 成 `[A]`（§2 末）。
  - 协调者要的等式 `trans F(F(S)) = F(F(S)) trans` 在一般的 `S` 上不成立；成立的是 `F(F(S)) trans ⊑ trans F(F(S))`，`fusion` 用的正是这个方向。
  - cp 的方形作为等式有 3 个缺口，作为 `⊑` 成立（§6）。
]

= 架构文档与 owner 决定的差异

没有相反的设计；有 5 处要对齐。每处先写现状，再写处理。

#tbl(c-syn, (auto, 1.2fr, 1.2fr), ([处], [架构文档 / 代码的现状], [处理]),
  [1 §8.1 项 6], [`arr E`「同时是 `1 + X×E` 与 `1 + E×X` 的初始代数；不加孪生类型」。与 owner 的决定一致，但没有说哪一个是定义],
    [`1 + A×X`（cons）是定义性的：`F` 由它定义。`[nil, snoc]` 的初始性是已证的定理 `foldUP`，不删],
  [2 §1「递归」行], [「输出数组只用 `snoc` 在末尾追加构造」；代码里 `mapDen` 是左折叠 `⦇[nil, (𝟙×T)snoc]⦈`（`Rel/Lang/Den.lean:548-551`），即 snoc 函子的 type functor],
    [只改含义的定义（§2）。运行不变：`Tab.map`、`Tab.foldRounds` 与 `Tab.map_holds`（`Rel/Lang/GenKFold.lean:971-1059`）陈述在 `mapDen` 上，定义换了、值相等],
  [3 §8.4 步 8 / FIXF-8a（71fab8a）], [`oty` 的 `.fix` 一支（`Rel/Run/Lang/Elab.lean:949-980`）对任何 `PF` 都返回 `.fix F`。所以今天写 `obj L(A,X) = 1 + A×X`、`fix(L(N))`
    得到的是 `fix F` 的树列（`El` = 形状行表加 `TreeOK`，带一行 `nil`），即项 6 与 §8.7 禁止的孪生 list],
    [`fix(G)` 在「链形且带 payload」的 `G` 上拒绝并指向 `[A]`（§2、工作项 LF-6）],
  [4 §4.3 的 `cat` 行], [写 `r ≜ ⟨nil,𝟙⟩ loop(s)`；`Rel/Programs/Prelude.lean:63` 是 `r ≜ ⦇[nil, s]⦈`], [改文档（LF-7）],
  [5 §8 开头的表], [把非空 list `A + A×X` 列为 `fix` 的一例], [它是 `[A]` 的子对象，不是 `Obj.fix` 的值（§5）；表里加注（LF-7）],
)

= 一个对象：`Obj.arr A` 与 `Obj.fix (1 + A×X)`

先例后式。同一个值 `[5 7]` 在两个 `El` 里：

```
El(.arr N)            =  List ℕ                       [5, 7]
El(.fix (1 + N×X))    =  {l : List (1 + ℕ) // TreeOK}  [inr 5, inr 7, inl ∗]      // 形状行表，末行是 nil 行（Core.lean 的 El 与 PF.Sh）
```

两个类型不是 `rfl` 相等；让它们是「一个对象」只有下面四种办法。

#tbl(c-run, (auto, 1.3fr, 1.3fr, auto), ([选项], [做法], [代价], [判定]),
  [A `El` 恒等], [让 `El(.arr A)` 与 `El(.fix G)` 定义相等], [要改其中一个 `El`：`Obj.El` 被 116 个模块、`Obj.arr` 被 139 个模块使用（架构 §8.2 的数）；
    `List b.El` 上的引理全部重述], [不取],
  [B `Obj.arr` 是 `Obj.fix` 的记号], [删 `Obj.arr`，`[A]` 展开为 `.fix (1 + A×X)`], [同 A，另加列布局：`fix F` 列存 `d` 与 `nil` 行，owner 2026-11-20 定的 `lo` `hi` 布局要作为它的特例重证], [不取],
  [C 同构定理], [两个类型都留，证 `El(.arr A) ≃ El(.fix G)`], [第二份 list 类型加一座桥：每条 list 定律要么证两遍，要么经桥搬运。就是 CLAUDE.md 禁止的副本], [不取],
  [D 初始代数是性质], [对象只有 `Obj.arr A`。`α ≜ [nil, cons]` 是 prelude 定义；「初始」= `X = α° G(𝟙,X) h ⟺ X = ⦇h⦈ʳ`，即已有的 `foldrUP`（`hyloUP` 在 `c = [nil,cons]°` 的特例，`foldr_eq_hylo`，`Rel/Lang/Laws/FoldUP.lean:140-144`）。
    `Obj.fix F` 留给结构列不能由位置算出的 `F`], [`mapDen` 换定义（LF-1）；`fix(G)` 在链形且带 payload 的 `G` 上拒绝（LF-6）], [#strong[取]],
)

- 依据：架构 §8.1 项 6、§8.7「list、rose tree 与数组」已经写明 `[E]` 的格就是 cons list 的树、结构列由位置算出（`d = i − lo`，tag 在 `i < hi` 时是 `cons`）、不加 `fix(1 + E×X)` 的列。D 是把这句话执行到底。
- 初始代数只确定到同构，所以 C 的同构是 D 的推论（两个初始代数之间的唯一同态），不是基础事实；没有程序搬运值，就不陈述它。
- `F(S)` 是 type functor「按定义」：`T(S) ≜ ⦇G(S,𝟙) α⦈ = ⦇[nil, (S×𝟙)cons]⦈ʳ`。把 `mapDen T` 定义成 `foldrDen nil ((T×𝟙) ≫ cons)`，行 `mapRow` 的含义经 `Prim.den_mapRow`（`Rel/Lang/Laws/Cylinder.lean:68-78`）就是它。
  - 改定义还是加一条定律：`mapDen` 被 17 个模块使用，但经 `mapDen_iff`（92 处、15 个模块）与 `mapDen_all2`（13 处）读；按索引展开定义本身的只有 `mapDen_iff`（`Den.lean:553-583`）与 `mapDen_snoc`（`AopA5_5_TypeFunctor.lean:50-57`）。所以改定义 = 重证这两条，其余不动。
  - `All2`（`Den.lean:1640-1643`）本来就是按 `nil` / `cons` 归纳的，`mapDen_all2` 之后的证明都已是 cons 形。
  - 若 LF-1 发现第三处展开而重证超出一个 agent，退路是不改定义、加定律 `mapDen T = foldrDen …`（由 `mapDen_all2` 与 `foldrUP` 证）；陈述相同。
- `fix(G)` 的规则（LF-6）只有一条，按判据写，不按某个函子的名字：`G` 是「链形且带 payload」时拒绝。
  - 链形 = `G` 的每一行至多一个 `X` 位置：`fix(G)` 的每个值是一条链，结构列由位置算出。
  - 带 payload = 某一行有 `const` 分量：值是一个数组（加末行的 payload）。`1 + A×X`、`1 + X×A` 的消息写 `[A]`；`A + A×X` 的消息写「`[A]` 的子对象，用 `fold1`」（§5）。
  - 不带 payload 的链（`1 + X`，自然数，FIXF-8b 的 `(+m)`）放过：它不是 list 的孪生。
  - 先例：`fix` 套 `[ ]` 位置已被拒绝（71fab8a）。
- 另一种做法是把这样的 `fix(G)` elaborate 成 `.arr A`、它的 `α` 成 `[nil, cons]`、`⦇h⦈` 成 `Tm.foldr`：owner 的句子「`[A]` 是 `fix(1 + A×X)`」在语法上也成立，代价是 `oty` `Tm.alpha` `foldOver` 三处各加一支改写。
  本文取拒绝（一个对象只有一个写法）；这是要 owner 点头的一处，两种做法下 LF-1…LF-5 相同，只有 LF-6 不同。
- 取拒绝时程序里没有 `fix(L(A))` 这个写法；「`[A]` 是 `fix(1 + A×X)`」由 `foldrUP` 与 `typeFunctor` 两条定律说出。

= 基础 `_den` 定律：最小集合

「基础」= 在含义上逐点证的定律（形式同 `Tm.zipLax_den`、`Tm.movesLax_den`：`Tm.den ρ lhs = Tm.den ρ rhs`，程序里写 `theorem … by Rel.Lang.Tm.…_den`）。其余由它们在 Lean 里推出，或在程序里用 calc 推出。

#tbl(c-sem, (auto, 1.3fr, 1.2fr, auto), ([名字], [陈述], [来源], [状态]),
  [`foldrUP`], [`X = nil°e ∪ (cons°(𝟙×X)S) ⟹ X = ⦇[e,S]⦈ʳ`], [`Tm.foldrUP_den`，`FoldUP.lean:189-196`], [已有],
  [`foldrNil` `foldrCons`], [`nil ⦇[e,S]⦈ʳ = e`；`cons ⦇[e,S]⦈ʳ = (𝟙×⦇[e,S]⦈ʳ) S`　— `α ⦇h⦈ = G(𝟙,⦇h⦈) h` 的两个分量], [`foldrDen_empty` `foldrDen_cons`，`Den.lean:301-327`], [新，各几行],
  [`typeFunctor`], [`F(S) = ⦇[nil, (S×𝟙)cons]⦈ʳ`　— `mapRow` = type functor], [`Prim.den_mapRow` 加 LF-1 的定义；`foldSeed_den`（`FoldUP.lean`）], [新，LF-1 后是展开定义],
  [`catNat`], [`cat F(S) = (F(S)×F(S)) cat`], [`Prim.den_cat`（`PreludeRows.lean:93-102`）、`mapDen_all2`、`All2.append`（`Cylinder.lean:348-352`）；反向要一条 `All2` 按 `++` 拆开的引理（新）], [新；可由 calc 取代，见下],
  [`concatDef`], [`concat = ⦇[nil, cat]⦈`　— 行 = 定义，calc 可引用的形式], [`Tm.concatDef_den`，`PreludeConcat.lean:46-65`], [新的陈述形式，见下],
  [`zipLax2`], [`(F(S)×F(T)) zip ⊑ zip F(S×T)`], [推广 `Tm.zipLax_den`（`Cylinder.lean:294-312`，只动第二个分量）；`zipLax` 成为它在 `S = 𝟙` 的特例], [新，§5 用],
  [`tauNat`], [`τ F(S) = S τ`　— 对任意关系 `S`], [`Prim.den_tau`（`PreludeRows.lean:61-68`）、`Tm.τDef_den`（`PreludeTau.lean:36-42`）。已有的 `singleton_natural_den` 带「`f` 是函数」的前提，那是集合的 `τ`], [新，§5 用],
)

由基础定律在 Lean 里推出（不逐点证；`Tm.fold_fusion_den` 由 `foldUP_den` 推出的同一做法，`AopA5_5.lean:28-39`）：

#tbl(c-sem, (auto, 1.5fr, 1fr), ([名字], [陈述], [由什么]),
  [`foldrFusion`], [`e T = e'`，`S T = (𝟙×T) S'` `⟹` `⦇[e,S]⦈ʳ T = ⦇[e',S']⦈ʳ`], [`foldrUP`、`foldrNil`、`foldrCons`],
  [`foldrLax`], [`e ⊑ e' T`，`(𝟙×T) S ⊑ S' T` `⟹` `⦇[e,S]⦈ʳ ⊑ ⦇[e',S']⦈ʳ T`], [已有：`Tm.tex_fusion_den`，`AopA10_4_Tex.lean:42-59`],
  [`fold1Fmap` `fold1Lax`], [§5], [`foldrFusion`、`foldrLax`、和的律],
)

三个问题的回答：

- #strong[`mapRow` = type functor]：`typeFunctor`，一条；LF-1 之后它的证明只是展开定义。`F` 仍是行 `mapRow`，`typeFunctor` 是它的「行 = 定义」绑定定律；不经 `obj L(A, X)` 与 `fix(L(A))`（§2 的规则拒绝它）。
- #strong[`cons = α∘inr`]（图序 `inr α = cons`）：`α ≜ [nil, cons]` 是 prelude 定义，所以这是和的律 `inr [R,S] = S`，已有（程序定理 `u2Junc`，`Rel/Programs/Aop/A5_3.lean:16`；Lean `Tm.u2_junc_den`，`Rel/Lang/Laws/AopA5_3.lean:66-67`）。不是 list 的基础定律。`cons` 仍是 native 行（CATSNOC-DFN），§7 的归属不变：是 `α` 由 `cons` 定义，不是反过来。
- #strong[`cat` 要不要改成 fold]：改，但不是 `xs` 上的 `⦇[e,S]⦈ʳ`。`xs` 上的 fold 在 `([], [7])` 只给常量初值，够不到 `[7]`；把 `ys` 作为带标签的第一个元素，初值就是常量 `nil`：

```
cat : [α]×[α] ⟶ [α] ≜ ⟨π₂ inr, π₁ r F(inl)⟩ cons ⦇[nil, ((𝟙×inr°) π₂) ∪ ((𝟙×inl°) s)]⦈   where s ≜ ⟨π₂,π₁⟩cons, r ≜ ⦇[nil, s]⦈

([1 2], [7])  {⟨π₂ inr, π₁ r F(inl)⟩ cons}  [inr [7], inl 2, inl 1]  {⦇…⦈}  [] → [7] → [2 7] → [1 2 7]
([], [7])     {⟨π₂ inr, π₁ r F(inl)⟩ cons}  [inr [7]]                {⦇…⦈}  [] → [7]
```

  - 已运行：`/data/tmp/listfix/Probe4.lean` 里这个定义在 `([], [7])`、`([1 2], [7])`、`([1 2], [])` 三个 test 上通过。只用 `cons`，所以与 `snoc ≜ (𝟙×τ) cat` 不成环。
  - 所以「初值是输入值」不是留 `loop` 的理由；按 CLAUDE.md 的规则 `cat` 改成这个 fold（LF-3a：`Prelude.lean:63` 的文本，重证 `Tm.catDef_den`，`PreludeCat.lean:89-122`）。运行不变：`cat` 是「定义 + fused 行」，跑的是行。
  - `catNat` 随之可以是 calc：`foldFusion`（步的前提由 `consNat` 给）、`fmapFusion`、`r F(S) = F(S) r`（同样由 `foldFusion` 与 `consNat`）、和与 pair 的函子律。这条 calc 长，且和、pair 的几条律 prelude 里还没有；
    所以先把 `catNat` 作基础定律证（`Prim.den_cat` 上几行，与 `cat` 的定义文本无关），calc 是之后的替换（LF-8，可选）。最小集合里 `catNat` 标「可取代」。
  - `merge` 是 `loop` 剩下的唯一使用者，不属于本项。
- #strong[探针发现]：`concat`、`cat`、`F` 在程序里 elaborate 成行（`.prim`，带 `prelude := …`），calc 的 `≜ concat` 不展开它（`/data/tmp/listfix/Probe2.lean` 的报错：「`≜ concat` unfolds a definition, but both sides are not one term」）。
  所以每个带 fused 行的名字在 calc 里要一条「行 = 定义」的定律；`concatDef` 就是它，`typeFunctor` 是 `F` 的那一条。

= `consNat` 与 `concatNat` 的 calc

两个 calc 在不同的代数上：`consNat` 用 cons 代数（右折叠）的定律，`concatNat` 用已有的 snoc 代数（左折叠）定律，因为 `concat ≜ ⦇[nil, cat]⦈` 是左折叠。
两个 calc 未经 elaboration：所引的新定律还没有 Lean 证明。

```
theorem consNat(S : α ⟶ β) : cons F(S) = (S×F(S)) cons := calc
  cons F(S)
    = := typeFunctor(S)
  cons ⦇[nil, (S×𝟙)cons]⦈ʳ
    = := foldrCons(nil, (S×𝟙)cons)
  (𝟙×⦇[nil, (S×𝟙)cons]⦈ʳ) (S×𝟙) cons
    = := typeFunctor(S)
  (𝟙×F(S)) (S×𝟙) cons
    = := prodCross(S, F(S))                    // (𝟙×B)(A×𝟙) = A×B，索引里没有；LF-2 新加，照 Tm.prodComp_den（Cylinder.lean:267-279）
  (S×F(S)) cons
```

```
theorem concatNat(S : α ⟶ β) : concat F(S) = F(F(S)) concat := calc
  concat F(S)
    = := concatDef
  ⦇[nil, cat]⦈ F(S)
    = := foldFusion(nil, cat, nil, (𝟙×F(S))cat, F(S))     // 前提 1：nil F(S) = nil（Tm.fmap_nil_den，AopA5_5_TypeFunctor.lean:95-109）
  ⦇[nil, (𝟙×F(S))cat]⦈                                    // 前提 2：cat F(S) = (F(S)×𝟙)((𝟙×F(S))cat)，即 catNat 加 prodCross
    = := fmapFusion(F(S), nil, cat)                       // F(f)⦇[e,S]⦈ = ⦇[e,(𝟙×f)S]⦈，Tm.fmap_fold_den（已有）
  F(F(S)) ⦇[nil, cat]⦈
    = := concatDef
  F(F(S)) concat
```

- `foldFusion`（`Tm.fold_fusion_den`）与 `fmapFusion` 今天是 `aopA5_5`、`aopA5_5_TypeFunctor` 两个程序里的定理；LF-4 把这两行移进 prelude，原处改为引用。
- `concatNat` 不用 `typeFunctor`：它只要 `catNat`、`concatDef` 与已有的两条左折叠定律。`fmapFusion` 的证明读 `mapDen_snoc`，LF-1 重证后不变。
- `foldFusion` 的两个前提怎样在 calc 的一步里交付（`cylLaws` 引 `qfoldLe` 时由程序里已有的定理交付），LF-4 照那个先例做；交付不了时把前提 2 先写成一条两步的 calc 定理 `catStep`。

= 非空 list `[α]⁺` 与 `trans`

== `[α]⁺` 是 `[α]` 的子对象

`[α]⁺ = fix(A + A×X)` 不是第二个 `Obj.fix` 的值，也不是新的 `Obj`：它是 `[α]` 上的 coreflexive `ne ≜ dom(head)`（`Cylinder.lean:34` 的 `dom(π₂ head)` 就是它）。与 §2 同一条规则：载体永远是 `Obj.arr`，一个 `PF` 对应载体上的一个代数与一条 UP。

#tbl(c-syn, (auto, auto, 1fr, 1fr), ([PF], [载体], [代数], [UP]),
  [`1 + X×A`], [`[A]`], [`[nil, snoc]`], [`foldUP`（已有）],
  [`1 + A×X`], [`[A]`], [`α = [nil, cons]`], [`foldrUP`（已有）],
  [`A + A×X`], [`ne ⊑ 𝟙` 于 `[A]`], [`[τ, (𝟙×ne) cons]`：`[a]` 只经 `τ` 拆开，不经 `cons(a, [])`], [`fold1` 的定义加 `foldrUP`（下）],
)

非空 list 上的 fold 写成普通的右折叠，累加器取 `1 + β`，空的情形显式：

```
fold1(w : α ⟶ β, S : α×β ⟶ β) : [α] ⟶ β ≜ ⦇[inl, ((𝟙×inl°) π₁ w ∪ (𝟙×inr°) S) inr]⦈ʳ inr°

[]      {⦇…⦈ʳ} inl ∗                         {inr°} 无                 // 空 list：没有像，dom(fold1) ⊑ ne
[3]     {⦇…⦈ʳ} (3, inl ∗) {(𝟙×inl°)π₁ w} w(3) {inr} inr(w 3)   {inr°} w(3)
[2, 3]  {⦇…⦈ʳ} (2, inr(w 3)) {(𝟙×inr°) S} S(2, w 3) …
```

- 常量初值 `inl : 1 ⟶ 1 + β`，所以是普通的 `⦇[e,S]⦈ʳ`，不用 `loop`、不用 `hylo`；运行是 `Tab.foldRounds`。
- 不用 `genStep` 的「累加器为空」分支：那要求 fold 的值从不为空。`trans` 不满足：一列为 `[]` 时 `F(τ)` 给 `[]`，下一步会把它误读成「还没有开始」。
- `fold1` 是 prelude 定义；`genFold` `qFold` 是另两个使用者（书上都是非空 list 上的 fold），它们改不改不属于本项。
- `fix(A + A×X)` 写在程序里时按 §2 的判据拒绝（链形），消息指向 `[A]` 与 `fold1`。

== `trans` 的类型与运行

```
trans : [[α]] ⟶ [[α]] ≜ fold1(F(τ), zip F(cons))            // B&dM p.268：catallist (list wrap, list cons · zip)

[[5 6 7 8]]            {trans}  [5] [6] [7] [8]
[1 2 3 4] [5 6 7 8]    {trans}  [1 5] [2 6] [3 7] [4 8]
[1 9] [2]              {trans}  [[1 2]]                       // zip 截到较短的一列
[]                     {trans}  无                            // 空的情形：没有像
```

- 类型仍是 `[[α]] ⟶ [[α]]`；`[[α]]⁺` 是它的定义域 `ne`，不出现在类型里。`moves` 总给 3 行，所以 `moves trans` 处处有定义。
- 已运行：上面四行与 `fold1`、`alpha ≜ [nil, cons]` 在 `/data/tmp/listfix/Probe.lean` 里 elaborate 通过，前三行作为 `test` 通过（第四行未写成 test）。
- 与现在的 `trans` 的区别：现在的结果每行是集合（`Λ`，升序去重），新的是按行序的 list。所以 `Cylinder.lean:48` 与 `63-64` 的三条 test 要重钉；`gen` 之后的 test 不变，因为 `cp ≜ Λ(𝟙×∋)` 仍把候选规范化（推断，LF-5 以运行结果为准）。

== 自然性：等式不成立，成立的是 `⊑`

取 `S` 在 `9` 上无定义，矩阵 `[1 9] [2]`：

```
[1 9] [2]  {trans}    [[1 2]]  {F(F(S))}  [[S1 S2]]          // 先截断，9 被丢掉
[1 9] [2]  {F(F(S))}  无                                     // 9 没有 S-像
```

- 所以 `trans F(F(S)) ⋢ F(F(S)) trans`，等式 `trans F(F(S)) = F(F(S)) trans` 在一般的 `S` 上为假。
- 成立的：`F(F(S)) trans ⊑ trans F(F(S))`（`transNat`）。`S` 处处有定义（`dom(S) = 𝟙`）或矩阵各列等长时取等号。
- `fusion` 用的就是 `⊑` 这个方向，且 `S = est(R)`（在空 list 上无定义），所以等式本来就用不上：`Cylinder.lean:112-114` 的一步是 `F(F(est(R))) trans ⊑ trans …`。
- 需要的 zip 定律只是 `⊑`，但要两个分量都动：`zipLax2`（§3）。`zipLax_den` 只动第二个分量，不够；`zipNatural_den`（`⟨F(R),F(S)⟩ zip = F(⟨R,S⟩)`，`AopA1_7_Pointfree.lean:11-32`）是同源的两列，长度相等，也不是这一条。
  `zip` 的等式版 `(F(S)×F(T)) zip = zip F(S×T)` 同样为假（被截掉的元素要有像），不需要它。

`fold1` 的两条定律（在 Lean 里由 `foldrFusion`、`foldrLax` 与和的律推出，LF-3）：

```
fold1Fmap(f, w, S)      : F(f) fold1(w, S) = fold1(f w, (f×𝟙) S)
fold1Lax(w, S, w', S', T) if w ⊑ w' T, (𝟙×T) S ⊑ S' T then fold1(w, S) ⊑ fold1(w', S') T
```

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

`fusion`（`Cylinder.lean:106-133`）随之变短：`transLax(est(R))` 换成 `transNat(est(R))`，其后 `F(F(est(R))) F(est(R)) = F(F(est(R)) est(R)) ⊑ F(concat est(R))` 引已有的 `estConcat(R)`，
不再经 `P`：`transLax`、`estConcatP` 与它们的 Lean 定理（`Tm.transLax_den` `Cylinder.lean:491-548`，`estConcatP_den` `44-66`、`Tm.estConcatP_den` `550-574`；`use_site` 只有各自的定义处）删除。未经 elaboration。

= cp 的方形

约定的方形 `(S×P(T)) cp = cp P(S×T)`，`cp ≜ Λ(𝟙×∋)`：作为等式有三个缺口，`(S×P(T)) cp ⊑ cp P(S×T)` 无条件成立。

#tbl(c-run, (auto, 1.4fr, 1fr), ([缺口], [反例（右边有、左边没有）], [补上的条件]),
  [1 空候选], [`(a, [])`，`a ∉ dom(S)`：右边 `cp` 给 `[]`，`P(S×T)` 把 `[]` 关联到 `[]`；左边 `S×P(T)` 在 `a` 上无像], [`dom(S) = 𝟙`，或候选非空],
  [2 `S` 多值], [`S a a₁`、`S a a₂`：右边可以到 `{(a₁,y₁), (a₂,y₂)}`；左边的结果都是 `{a'}×ys'`，第一分量只有一个], [`S` 是 simple（`S°S ⊑ 𝟙`）],
  [3 `P` 的目标未规范化], [按 `Cylinder.lean:27` 的文本，`P(S×T)` 关联到成员集合对得上的每一个 list（含重复、乱序）；`cp` 的结果只有升序去重的那一个。按文本读出，未运行核对], [`P` 的目标限制到规范集合（后接 `ran(setify)`）],
)

`S = 𝟙` 时缺口 1、2 消失，只剩 3。9.9c 画这个方形时按 `⊑` 标，或先修 `P`（不在本项的工作项里）。

= 工作项

按顺序；每项一个 agent，证明项给 opus，其余 sonnet（build 在证明上失败即停下报告）。每个 worktree 只 build 所列模块；`make check` 在 master 上按批跑一次。
agent 交回前跑的便宜 gate：pointfree、listban、axioms 与所列 importer 的 build。

模块名省去前缀 `Rel.Lang.`（`Laws.Cylinder` = `Rel.Lang.Laws.Cylinder`），文件名省去 `Rel/Lang/`。

#tbl(c-run, (auto, auto, 1.5fr, 0.9fr, auto), ([项], [模型], [改什么（文件:行）], [build / gate], [依赖]),
  [LF-1], [opus], [`mapDen` 改为 `foldrDen nil ((T×𝟙) ≫ cons)`：`Den.lean:548-551`；重证 `mapDen_iff`（`553-583`，由 `foldrDen_empty` `foldrDen_cons` `301-327`）与 `mapDen_snoc`（`Laws/` 下 `AopA5_5_TypeFunctor.lean:50-57`）。陈述都不变。
    出现第三处展开且重证不了时停下报告（退路见 §2）],
    [`Den`、`GenKFold`、`Laws.Relator`、`Laws.Cylinder`、`Rel.RepSums` 与 `Laws` 下的 `AopA5_5_TypeFunctor`；pointfree、axioms], [—],
  [LF-2], [opus], [新 `Laws/ListFix.lean`：`Tm.foldrNil_den` `Tm.foldrCons_den`（由 `Den.lean:301-327`，形式照 `Tm.fold_cancel_den`，`Laws/AopA5_5.lean:13-19`）、`Tm.foldr_fusion_den`（照 `28-39`，用 `Tm.foldrUP_den` `Laws/FoldUP.lean:189-196`）、
    `Tm.typeFunctor_den`（`Prim.den_mapRow` `Laws/Cylinder.lean:68-78`）、`Tm.prodCross_den`（新，照 `Laws/Cylinder.lean:267-279`）],
    [新模块；allcov（新文件要被 import）、axioms], [LF-1],
  [LF-3a], [opus], [`Rel/Programs/Prelude.lean:61-63`：`cat` 换成 §3 的 fold 文本，注释随改；重证 `Tm.catDef_den`（`PreludeCat.lean:89-122`）。`Laws/ListFix.lean`：`Tm.catNat_den`（`Prim.den_cat` `PreludeRows.lean:93-102`、`All2.append` `Laws/Cylinder.lean:348-352`，加按 `++` 拆 `All2` 的引理）、
    `Tm.concatDef_den` 的 calc 可引用形式（由 `PreludeConcat.lean:46-65`；项的形状照 `Probe2.lean` 报错里 `concat` 的那一项）], [`PreludeCat`、`PreludeConcat`、`Rel.Programs.Prelude`、新模块], [LF-2（同一文件）],
  [LF-4a], [sonnet], [`Rel/Programs/Prelude.lean:64` 之后加两行，文本照 `Probe.lean:9-10`：`alpha : 1+(α×[α]) ⟶ [α] ≜ [nil, cons]` 与 `fold1`], [`Rel.Programs.Prelude`], [—],
  [LF-3b], [opus], [`Laws/ListFix.lean`：`Tm.zipLax2_den`（推广 `Laws/Cylinder.lean:294-312`，`Tm.zipLax_den` 改为它的特例）、`Tm.tauNat_den`（`PreludeRows.lean:61-68`、`PreludeTau.lean:36-42`）、
    `Tm.fold1Fmap_den` `Tm.fold1Lax_den`（由 `Tm.foldr_fusion_den`、`Tm.tex_fusion_den` `Laws/AopA10_4_Tex.lean:42-59`、`junc_inr` `Laws/Relator.lean:111-113`；项的形状取 LF-4a 的 `fold1` elaborate 出的体）],
    [新模块、`Laws.Cylinder`], [LF-2、LF-4a],
  [LF-4b], [sonnet], [`Rel/Programs/Prelude.lean`：`2-10` 加 import `Laws.ListFix` 与两个 `AopA5_5*`；`103-104` 之后加定律行 `foldrNil` `foldrCons` `foldrFusion` `typeFunctor` `prodCross` `catNat` `concatDef` `nilF`（`Tm.fmap_nil_den`）`zipLax2` `tauNat` `fold1Fmap` `fold1Lax`，
    把 `foldFusion`（`Rel/Programs/Aop/A5_5.lean:9`）与 `fmapFusion`（`Aop/A5_5_TypeFunctor.lean:16`）移入，再加 §4 的两个 calc。calc 不过（含 `foldFusion` 的前提交付不了）即停下报告，转 opus],
    [`Rel.Programs.Prelude`、`Rel.Programs.Aop.A5_5`、`Rel.Programs.Aop.A5_5_TypeFunctor`、`Rel.Programs.Cylinder`], [LF-3a、LF-3b],
  [LF-5], [sonnet（calc 不过转 opus）], [`Rel/Programs/Cylinder.lean`：`26` 换成 `trans ≜ fold1(F(τ), zip F(cons))`；`48`、`63`、`64` 的 test 按运行结果重钉；`101` 换成 §5 的 `transNat` calc；`103`（`estConcatP`）换成程序定理 `estConcat` `by Rel.Lang.Tm.estConcat_den`（陈述照 `Laws/Cylinder.lean:80-96`；程序里今天没有这一行）；
    `fusion` 的 `112-118` 按 §5 改；`27` 的 `P` 留给 cp 的方形。`Laws/Cylinder.lean`：删 `44-66`、`491-548`、`550-574` 与只被它们用的引理（`use_site` 逐个查）],
    [`Rel.Programs.Cylinder`、`Laws.Cylinder`；`#rel_diagram` 的 pin 由 master 的 gate 重钉], [LF-4b],
  [LF-6], [sonnet], [`Rel/Run/Lang/Elab.lean:949-980`（`oty` 的 `.fix` 一支，`pfOfExp` `982-998` 之后）：`F` 链形且带 payload 时报错（§2 的规则），消息写出 `[A]` 或「`[A]` 的子对象，用 `fold1`」；加一条错误文本的 test。
    先查 `Rel/Programs`、`Rel/Lang/Test*` 里有没有被拒绝的 `fix(G)`，有则停下报告。owner 选 elaborate 成 `[A]` 时本项重写],
    [`RelRun`、`Rel.Programs.Prelude`], [owner 对 §2 末的回答],
  [LF-7], [sonnet], [`doc/rel-architecture.zh.typ`：§1 的差异 1、2、4、5 各一句；§4.3 `F(R)` 行加「含义按定义是 `⦇[nil, (S×𝟙)cons]⦈ʳ`」，`cat` 行换成新的 fold；§7 归属表「纯定义」加 `alpha` `fold1`；§8.4 步 8 加 `fix(G)` 的规则；重编 PDF],
    [typst compile], [LF-1…LF-6 合入后],
  [LF-8（可选）], [opus], [`catNat` 由基础定律换成 calc（§3）：先补和与 pair 的函子律，再写 calc，删 `Tm.catNat_den`], [`Rel.Programs.Prelude`、新模块], [LF-4b],
)

- 架构文档要改（LF-7），改动都是措辞与两行表项；§0、§4.4 的 kernel 表、§8 的 P1–P10 都不变。
- 9.9c 在 LF-5 之后才有 `consNat` `concatNat` `transNat` 三个可画的方形；cp 的方形按 §6。

= 探针

`/data/tmp/listfix/`，不在仓库里；对 master 878f679 的 olean 运行（`lake env lean` 加三个 `--load-dynlib`）。

#tbl(c-run, (auto, 1.4fr, 1fr), ([文件], [量了什么], [结果]),
  [`Probe.lean`], [`alpha ≜ [nil, cons]`、`fold1`、`trans ≜ fold1(F(τ), zip F(cons))` 的 elaboration；`trans` 在一列、两列、不等长三个矩阵上的 test；`F(cons°) F(inr) F(alpha) = 𝟙` 在一个值上], [0 error；把期望值改错时报 claim failed，所以 test 确实在跑],
  [`Probe2.lean`], [`concatNat` 的 calc，`≜ concat` 作第一步], [被拒：`concat` 是行，`≜` 不展开；因此要 `concatDef`（§3）],
  [`Probe4.lean`], [`cat` 的 fold 形式（§3）在 `([], [7])`、`([1 2], [7])`、`([1 2], [])` 上的 test], [0 error],
)

没有量的：两个 calc 与 `transNat` 的 elaboration（缺 Lean 定律），以及 `foldFusion` 的两个前提在 calc 的一步里怎样交付（把定律写成 `if` 假设的探针在语法上没过，未再试）；LF-1 重证的大小；`Cylinder` 的 test 重钉后的值；`P` 是否到达未规范化的 list（§6 缺口 3）。
