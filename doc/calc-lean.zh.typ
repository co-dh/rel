// palette: one colour per layer, as in rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")   // syntax
#let c-sem = rgb("#7a3e9d")   // semantics
#let c-run = rgb("#2e7d4f")   // run-time / compiler
#let c-rs  = rgb("#b5541c")   // Rust
#let ink   = rgb("#222831")

#set document(title: "Rel 证明即 Lean calc")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); Rel 证明即 Lean calc #h(1fr) CALC-LEAN · 2026-12-08 ],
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

#align(center)[#text(20pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[Rel 证明即 Lean calc] \
  #text(10pt, fill: gray.darken(20%))[CALC-LEAN 设计定稿 · 数据见 `/data/tmp/CALC-LEAN/results.md`]]

#card(c-syn, "决定")[
- `rel_program` 是 Lean 的严格子集：展开成普通 Lean 声明，每个证明由 Lean 的 elaborator 检查；这一层只圈定词汇（Rel 项、已登记的定义、Rel 定律）。
- 证明写成 Lean 的 `calc`；每步的检查固定为一条路径，没有搜索，没有备选列表。
- 定律是 Lean 定理：对关系全称量化，前提是假设（stage B）；每条 `=` 定律另生成逆形式。
- 书中的步骤原样保留：CylT 的 8 个失败无一需要改正文。
- 匹配器（`calcMatch` 一族）整体删除，每一块由 Lean 已有的机制替代（§6）。
]

= 一个实例：`movesPreC` 的三步

`Rel/Programs/CylinderList.lean:92-99` 的 `movesPreC`，写成新形式：

```
theorem movesPreC(S : A ⟶ B) : N(S)° (up ∪ 𝟙 ∪ down) ⊑ (up ∪ 𝟙 ∪ down) N(S)° := calc
  N(S)° (up ∪ 𝟙 ∪ down)
  _ = N(S°) (up ∪ 𝟙 ∪ down) := Lconv(S)
  _ ⊑ (up ∪ 𝟙 ∪ down) N(S°) := movesPre(S°)
  _ = (up ∪ 𝟙 ∪ down) N(S)° := Lconv(S)
```

三种步各取一个真实步骤（第三种取自同文件 `unionPre:198-202`）：

#tbl(c-sem, (auto, 1fr, 1fr), ([种类], [步骤], [Lean 如何检查]),
  [整条定律], [`movesPreC` 第 2 步 \ `N(S°) M ⊑ M N(S°) := movesPre(S°)`],
  [目标恰是定律在 `S := S°` 的实例；步骤证明就是项 `movesPre (S°)`，无 tactic。],
  [上下文中 `rw`], [`movesPreC` 第 1 步 \ `N(S)° M = N(S°) M := Lconv(S)`],
  [定律 `N(S)° = N(S°)` 只覆盖左因子；`rw [Lconv S]` 把 `N(S)°` 换成 `N(S°)`（`congrArg` 由 `rw` 提供），然后 `den_norm`，然后 `rfl`。],
  [上下文中 `grw`], [`unionPre` 第 1 步 \ `P(P(S)) (∋ ∋) ⊑ ∋ P(S) ∋ := pMem(P(S))`],
  [目标 `PP ∘r (E ∘r (mem ∘r (E ∘r mem))) ≤ …`；定律 `PP ∘r (E ∘r mem) ≤ E ∘r (mem ∘r PS)` 以 reassoc 形式 `∀ Z, PP ∘r (E ∘r (mem ∘r Z)) ≤ …` 在 `Z := E ∘r mem` 处用；`grw` 由 `@[gcongr] comp_mono` 提供单调性，然后 `den_norm`，然后 `rfl`。P2.log 中已闭合。],
)

- `M` 即 `up ∪ 𝟙 ∪ down`。
- 第 3 步与第 1 步同一条定律，方向相反：`rw` 读等式的两个方向，不需要第二条定律。

= 规则

#tbl(c-syn, (auto, 1fr, 1fr), ([步骤写法], [含义], [检查（固定，不搜索）]),
  [`_ = t := law(args)`], [定律覆盖整项], [证明项就是 `law args`],
  [`_ = t := law(args)`], [定律在上下文中], [`rw [law args]`；`den_norm`；`rfl`],
  [`_ ⊑ t := law(args)`], [定律覆盖整项], [证明项就是 `law args`],
  [`_ ⊑ t := law(args)`], [定律在上下文中], [`grw [law args]`；`den_norm`；`rfl`],
  [`_ = t := ≜ d`], [展开定义 `d`], [`by unfold d`],
  [`_ ⊑ t := h`], [引用假设], [同上两行，`h` 作定律],
)

- “覆盖整项”与“上下文中”不是两次尝试：先把 `law args` 作为整项证明交给 Lean；类型不等才走 `rw`/`grw` 一行。两者由目标形状决定，不是候选列表。
- `rw`/`grw` 只补书中省略的上下文（`congrArg` 或单调性）；`den_norm` 是 `denSimp` 的规则集（`Embed.lean:581-603`）作为 `simp only` 集合；`rfl` 收尾。
- 一条步骤失败，错误就是 Lean 的错误：剩下的目标原样给出。

== `by` 的封闭集合

- 现在 `byTactic` 接受任意 Lean tactic 序列（`Grammar.lean:154-155`，`leanTokens Tactic.tacticSeq`）。改为只接受 `rw`、`grw`、`unfold`、`intro`（间接相等），方括号中的参数只能是 Rel 定律或假设。
- 理由：子集的边界由词汇圈定；任意 tactic 让证明脱离 Rel 定律，等于在子集里开一个后门。
- 现有 21 个带 `by` 的步骤（`A6_7`、`A6_3`、`A7_7_TakeWhile`、`ListFix:105`、`Mss:99/101`、`S2_30:21`、`EmbedTest:358-371`）多是 `simp only [Tm.den, …]` 加手工 `erw`：它们要么改成上表的一行，要么把手工部分提成一条 Lean 定理登记为 Rel 定律再引用。

= 定律是 Lean 定理

== 现状与问题

- 现在一条定律是 `n.proof.m : ∀ σ ρ, premises → …`，在 `ρ' = ρ.bind k ⟦arg⟧` 处使用（`Val.bind`，`Rel/Lang/Den.lean:39`）。
- `Val.bind` 在对象处留下 cast：`ρ.bind k X k A' B' = hA ▸ hB ▸ X`（`Den.lean:50`），这就是 `dropCasts`（`Embed.lean:723-733`）存在的原因。

== 生成的形式

#tbl(c-sem, (auto, 1fr), ([形式], [内容]),
  [主形式], [`∀ (R S … : Rel _ _), premises → ⟦lhs⟧ = / ≤ ⟦rhs⟧`，参数是关系，不经 `ρ`，无 cast；前提是 Lean 假设（stage B）。],
  [逆形式], [每条 `=` 定律生成 `⟦lhs⟧° = ⟦rhs⟧°`，左右各自按 `(RS)° = S°R°` 推到叶子。],
  [reassoc 形式], [左边是复合 `L₁ ∘r L₂` 的定律另生成 `∀ Z, L₁ ∘r (L₂ ∘r Z) ≤ R ∘r Z`（Mathlib `@[reassoc]` 的模式）。],
)

- 用哪一个形式由目标决定：取左边在目标中出现的那个形式。是判定规则，不是搜索——目标中出现的子项是唯一的。
- 例：`unionPre` 第 1 步，`pMem` 的左边 `PP ∘r (E ∘r mem)` 在右结合的目标中不出现，reassoc 形式的左边 `PP ∘r (E ∘r (mem ∘r ?Z))` 出现，取后者。
- 例：步骤 50，`P(X)` 中 `X` 同时以本身和逆出现；一条 `=` 定律的主形式和逆形式的左边都在目标中，两者都 `rw`。

== 闭常量的 den 引理

- 闭常量（无自由变量的 `Tm`）的含义不依赖 `ρ`，也不带 cast：生成一条 `@[simp]` 引理 `⟦c⟧ρ = ⟦c⟧`，`den_norm` 用它把 `ρ` 和 cast 一起消去。
- 来源：步骤 3、4、68、69 都是 cast 携带的 `𝟙`/`uni` 残余（`Tm.uni_cast_comp_den`，`Den.lean:1040` 正是手工版的这一条）。
- 引用参数也不带 cast：步骤 26 与 `lpComp` 的超时同源（不是 `whnf` 超时，是携带 cast 的 `𝟙`）。

= 度量与 8 个失败

#tbl(c-run, (auto, auto, auto, auto, 1fr), ([实验], [闭合/失败], [heartbeats], [时间], [内容]),
  [E0], [75 / 6], [1.33M], [79 s], [试验 tactic：多个备选逐个尝试],
  [E1a], [75 / 6], [803k], [65.5 s], [按目标的头部选备选；共享 `DenMemo`],
  [E1b], [73 / 8], [857k], [66.5 s], [固定为 `rw`/`grw`，无备选（本设计）],
  [E2], [69 / 12], [815k], [71 s], [E1b 去掉 `fold` simp（弃用：多 4 个失败）],
  [匹配器 CylM], [全部], [—], [55.4-56.4 s], [现行],
)

#tbl(c-sem, (auto, auto, 1fr), ([原因], [步骤], [补法]),
  [(a) cast/`ρ` 残余], [3、4、68、69、26], [闭常量 den 引理 + 无 cast 的参数],
  [(b) 改写后未再归一化], [24、25（(a) 补后也含 26）], [`rw`/`grw` 后固定跑 `den_norm`],
  [(c) 逆的读法], [50], [生成逆形式，主形式与逆形式都 `rw`],
)

- 三个原因都在机制里，书中步骤一个字都不改。
- 代价：66 s 对匹配器的 56 s。`perf` 显示时间在 `replace_rec_fn` 和分配，不在搜索。记为以后的优化，不是设计判据。

= 要删的匹配器，及替代

行号均为 `Rel/Run/Lang/Embed.lean`。

#tbl(c-run, (auto, auto, 1fr), ([块], [行], [替代]),
  [`dropCasts`], [723-733], [闭常量 den 引理],
  [`unifyConv`、`convRows`], [706-717、608-616], [生成的逆形式],
  [`calcMatch`、`calcMatchUnder`], [646-701], [`rw` / `grw`],
  [`lawInContext`、`holes`、`fillsE`/`alignE`/`fillChainE`、`fillStep`], [1036-1077、856-886、930-1031], [`rw` / `grw` 提供上下文],
  [`denMonoAt`、`ctorArgs`、`chainE`、`assocRight`], [890-928], [`@[gcongr]` 引理（`Rel/Core/Rel.lean:95-101`）与 reassoc 形式],
  [`denAssocEq`、`denUnfoldEq`], [621-641], [`den_norm` 中的 `comp_assoc`、`unfold`],
  [`siblingValuation`、`siblingProof`], [739-802], [前提是 Lean 假设，由 `exact`/引用解出],
  [`Res.*`、`freshVar`], [815-850], [Lean 的 calc 链],
  [`Tm.Fills`、`Tm.Assoc`], [`Rel/Lang/Den.lean:1857-1926`], [随匹配器删除；只被它引用],
)

保留：`leOfEq`（805-812）、`goalOf`（418-430）、`denRules`/`DenMemo`/`denSimp`（432-603，即 `den_norm`）、`den_mono`（`Den.lean:1596`，`GenSound` 在用）、`Tm.pol`（`Tm.lean:411`）。

= 与 `rel-architecture.zh.typ` 的差别

#tbl(c-syn, (auto, 1fr, 1fr), ([架构文档], [现在写的], [本设计]),
  [§1 卡片「改写引理」（第 249 行）], [每条律写成 `⟦lhs⟧ρ = ⟦rhs⟧ρ`], [律对关系量化，不经 `ρ`；CALC-LAW 落地时改这张卡片],
  [§8 CALC-FIRST（第 781 行）], [`by …_den` 只留给原语（构造子、prelude 行、`Λ` 与 relator 的律）], [不变：原语的 `_den` 定理登记为 Rel 律，按名引用，`law(args)`；`by` 不再接任意 tactic],
  [§8 步 8（第 990 行）], [`by lemma(G, …)` 先把引理作用于 `G` 的 `PF`（`Embed.certify`），因为展开后的 `G(R)` 反推不出 `G`], [不变：引用照样显式写 `G`，由 Lean 统一；`Embed.certify` 的这一步在 CALC-STEP 中保留],
)

= 未决缺口的位置

#tbl(c-sem, (auto, 1fr, 1fr), ([缺口], [现象], [位置]),
  [DUPVAR], [显式引用推断出错误的对象（`Expand.lean:712-742` `citationArgs`）], [stage B 的引用 elaboration：参数由 Lean 统一，不再自推对象],
  [SUFFIX], [展开器把 `unelems ; elems` 约去（`Elab.lean:576-579` `Pre.compFuse`），定律的 `… unelems ∘ Z` 无可匹配], [约去写成 `@[simp]` 引理（候选 `Prim.den_unelemsRow`，`Laws/Power.lean:163`），`rw` 之后的 `den_norm` 使用],
  [逆调用], [`⟦f.conv⟧ = ⟦f⟧°` 没有现成事实], [定义被认证时生成（由 `convTm_den`，`ConvSpec.lean:148` 专门化）],
  [pMap 前提], [匹配器的前提解除报错], [stage B：前提是 Lean 假设],
  [`⇐` 步], [Lean 无 `→` 的 `Trans`；核心只有 `Trans Iff Iff Iff`（`Init/Core.lean:1040`）与带 `Eq` 的两条], [不需新实例：Mathlib `Prop.le` 即 `(· → ·)`（`Order/Defs/Prop.lean:29`），`Prop.partialOrder`，`instTransGE`（`Order/Defs/PartialOrder.lean:129`）；`⇐` 链就是 `Prop` 上的 `≥` calc。目前无 `rel_program` 用 `⇐`。],
)

= 迁移条目（依赖顺序）

#tbl(c-run, (auto, 1fr, auto), ([条目], [内容], [依赖]),
  [CALC-LAW], [定律生成为 Lean 定理：前提作假设，`=` 定律的逆形式，复合左边的 reassoc 形式], [—],
  [CALC-DENC], [闭常量 `@[simp]` den 引理；引用参数去 cast], [CALC-LAW],
  [CALC-SYN], [calc 写法改为 `_ = t := law(args)`；经旧 parser 的 `Syntax` 一次性迁移全部 calc 文本（不用正则）], [—],
  [CALC-STEP], [`closeByTactic` 中每步：整项证明，否则 `rw`/`grw`、`den_norm`、`rfl`], [CALC-LAW、CALC-DENC、CALC-SYN],
  [CALC-BY], [`by` 封闭为 `rw`/`grw`/`unfold`/`intro`；改写 21 个现有 `by` 步], [CALC-STEP],
  [CALC-DEL], [删除匹配器（§6）], [CALC-STEP、CALC-BY],
  [CALC-WRAP], [去掉 CylinderList 包装：`upN`、`downN`、`idN`、`upDom`、`downDom`、`upIdDom`、`nonEmptyComp`], [CALC-DEL],
  [CALC-DUP 等], [DUPVAR、SUFFIX、逆调用、pMap、`⇐`（§7）], [CALC-STEP],
)
