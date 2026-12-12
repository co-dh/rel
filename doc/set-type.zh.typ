// palette: one colour per layer, as doc/rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "集合类型 P(A)")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); 集合类型 `P(A)` #h(1fr) master 6684061 · 2026-12-01 ],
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
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[集合类型 `P(A)`] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[数组是集合的实现，不是它的类型：`El(P A)` 是有限集合，升序数组由一条定理绑定] \
  #v(2pt) #text(9pt, fill: gray)[master 6684061 · 2026-12-01 · 设计，待审 · 取代 `rel-architecture` 的 P7 = O 与 D2 = C]
]
#v(6pt)

owner 的方向（2026-12-01）：数组是集合的实现细节，不出现在类型系统与 `rel_program` 里，如同 Lean 的 `Array` 以 `List` 为模型。
本文只是设计，不含代码改动。全文用同一个例子：`ℕ` 上的集合 `{0,1}`，它今天有两个数组写法 `[0 1]` 与 `[1 0]`。

```
今天   obj P(A) = [A]      El(P ℕ) = List          [0 1] {P(𝟙)} [1 0]      所以 P(𝟙) ≠ 𝟙
本文   P(A) 是类型构造子    El(P ℕ) = 升序 list      {0,1} {P(𝟙)} {0,1}      只有这一对，P(𝟙) = 𝟙
```

= 今天的三个问题是同一个原因

`Rel/Programs/CylinderList.lean:24` 写 `obj P(A) = [A]`，所以 `El(P A) = List A.El`（`Obj.El`，`Rel/Run/Core.lean:541`）：
一个集合有无穷多个元素代表它（任意次序、任意重复）。「升序去重」只是注释与 `Λ` 的含义（`lamDen`，`Rel/Lang/Den.lean:511`），不是对象的一部分。

#tbl(c-sem, (auto, 1.3fr, 1fr), ([问题], [今天的事实], [`El(P A)` 是集合之后]),
  [`P(𝟙) ≠ 𝟙`], [`[0 1] {P(𝟙)} [1 0]`、`[0] {P(𝟙)} [0 0]`（`pDen_iff`：两边成员相同即成立；`/data/tmp/cyl-poly/pid.lean` 已由 kernel 检查）],
    [成员相同的两个值是同一个值（§3 的 `set_ext`），`P(𝟙) = 𝟙` 是一条无前提的定理],
  [恒等律要三行], [`pCanon` `pEntire` `pClass`（CylinderList 87–89 行）把恒等律限制在 `ran(setify)` 上；`transSet`（72 行）单独说 `trans` 不看排列],
    [三行与 `transSet` 删除，换成一行 `pId : P(𝟙) = 𝟙`],
  [`gen` 写 `E(al)` 而书写 `Pα`], [`al` 是函数，但 `P(al)` 把 `{x}` 关联到 `[al x]`、`[al x, al x]`、… 无穷多个 list，不是函数，不能运行成表],
    [2026-12-02 保证 `L⁺(A)` 非空后，`al` 是 map。`gen` 照书 p.181 写 `cp P(al)`，由已有 `pMap` 融合为 `E(al)`（U1）],
)

类型没区分集合与序列还放过了一个错误：CylinderList 38–39 行把 `Q`、`qFold` 的目标声明为 `P(L(ℕ))`，而体 `… zipF list(al)` 的结果是序列 `N(L(ℕ))`
（所以 52 行还要再写一次 `setify`）；今天两者都是 `[L(ℕ)]`，检查通过。

= 决定一览

#tbl(c-run, (auto, 1.4fr, 1.5fr), ([编号], [决定], [理由（细节见所列各节）]),
  [S1 模型], [`El(P A) = {l : List A.El // l.Pairwise A.lt}`：按 `Obj.lt` 严格升序的 list 的 subtype。不用 `Finset`，不用 `Quot`],
    [现有证明用的正是这两个字段（`lamDen_iff` 161 处使用）；`Finset` 要 Mathlib（rel 没有任何 `require`）；`Quot` 要把每条证明提升一遍（§3）],
  [S2 序], [`Obj.lt`，即 `Obj.key` 的字典序（`Rel/ObjOrder.lean:32, 64`）。`P(A)` 的 key 与 `[A]` 的 key 同一个公式],
    [它已是 `asc` kernel 排行的序，对每个 `Obj` 递归定义，且 `Obj.key_inj` 无前提成立；不引入第二个序（§4）],
  [S3 绑定], [一个新的 native 行 `elems : P(A) ⟶ [A]`（集合 ↦ 它的升序 list），存储上是恒等；它就是 `Array.toList`。
    三条定理：`set_ext`、`set_of_list`、`row_set`（§3、§6）],
    [`P(A)` 是 `[A]` 上 coreflexive「严格升序」的分裂，`elems` 是分裂出的单射；其余运算都由它与已有构造子定义],
  [S4 运算], [`Λ(R) : A ⟶ P(B)`、`∋ : P(A) ⟶ A`、`E(R)`、`union`、`P(S)` 都以 `P` 为类型；`setify : [A] ⟶ P(A)`；`P(S)` 是 prelude 提供的 relator。
    `Tm` 的构造子不增不改：表层 `Λ(R)` 即 `lam R ≫ elems°`，`P(A)` 上的 `∋` 即 `elems ≫ mem`（§5）],
    [`Tm.lam`（271 处）、`lamDen`（236 处）、`Tm.mem`（178 处）的使用点与全部 `…Def_den` 定理不动；构造子最小性规则（`tm-minimal-design` §1.2）：有定义的不是构造子],
  [S5 kernel], [不变，5 个。`P(A)` 的列与 `[A]` 的列是同一个类型（`lo` `hi` 加 payload），没有解码，没有新 kernel],
    [集合的表示本来就是升序数组；改的只是 Lean 怎样读一个格（§6）],
  [S6 `Obj`], [新构造子 `Obj.set (b : Obj)`，各处的 `match` 多一行、转到 `.arr b` 的同一段代码],
    [`El` 不同就必须在 `Obj` 里可区分；它是已有概念的第二个实例，见 S7],
  [S7 DRY], [一般概念是「子对象 = 分裂的 coreflexive」。已有实例：`Obj.fix F`（`El` 是 `List` 的 subtype，谓词 `TreeOK`，读格用 `Obj.treeOf`）。
    `Obj.set` 是第二个实例，照它做；现在不加一般的 `Obj.sub A p`（§8）],
    [谓词必须是 `Obj` 里的数据（编译器按 `Obj` 分派），而两个实例的载体不同：`fix` 的载体不是任何已有的 `Obj`],
  [S8 字面量], [集合值写作 `{1,2}`。`{…}` 是一个记号、读在两层：项位置是关系（序对的集合），格位置是集合值；语法范畴 `rel` 与 `relLit` 已把两层分开（§7）],
    [关系本来就是序对的集合，`obj K = {a}` 也已用同一记号；两个范畴没有共同的位置，不需要向前看],
  [S9 取代 P7 = O], [§9 的文字；撤销 D2 = C（`𝒫B` 存为 `[B]` 这个#emph[类型]），保留它的存储],
    [P7 = O 当时的反对理由是「`arr` 的孪生布局」；S5、S6 表明没有第二个布局],
  [S10 迁移], [CylinderList：`P(al)` 取代 `E(al)`，删 `transSet` 与 (i)–(iii)，加 `pId`；EstPoly：`pDen` 改在 `.set` 上，删 4 条引理，加 `pId` `pMap`（§10）],
    [],
)

= 模型：升序 list 的 subtype（S1）

```
Obj.El (.set b) = {l : List b.El // l.Pairwise b.lt}          // 新增的一行；.arr b 仍是 List b.El
{0,1} = ⟨[0, 1], _⟩        [1, 0] 与 [0, 0] 不是 El(P ℕ) 的元素
```

#tbl(c-sem, (auto, 1.2fr, 1.4fr), ([候选], [与现有证明的距离], [判定]),
  [`Finset`], [Mathlib 的类型。`lakefile` 没有 `require`；CLAUDE.md：每个依赖要 owner 批准], [不取：为一个类型引入整个 Mathlib],
  [`Quot`（list 按成员相同取商）], [每个读集合的函数（`Obj.key`、`row`、打印）都要先证明它与代表无关再 `Quot.lift`；`Obj.key` 在商上只能通过「取升序代表」定义，
    即仍要 subtype 的内容；现有引理没有一条陈述在商上], [不取：多一层，且仍需要规范代表],
  [升序 list 的 subtype], [`lamDen_iff`（`Den.lean:516`）的两个合取项 `ys.Pairwise B.lt ∧ ∀ b, b ∈ ys ↔ T a b` 就是「subtype 的证明」与「成员」；
    唯一性 `pw_eq`（`Laws/Eunion.lean:36`）、`lt_sorted_unique`（`AscOrder.lean:13`）、`lamDen_unique`；存在性 `sort_pw`、`lamDen_total`（`Eunion.lean:177`）都已证],
    [#strong[取]。相等可判定（`List` 的），`Obj.key` 是 `[A]` 的公式作用在 `.val` 上，与已有的 `Obj.fix` 同一种 `El`],
)

模型是集合，由两条定理说明，都是已有引理的直接推论：

```
set_ext     : s = t ↔ ∀ b, b ∈ s.val ↔ b ∈ t.val          // 成员相同即相等；pw_eq
set_of_list : ∀ l : List A.El, ∃ s : El(P A), ∀ b, b ∈ s.val ↔ b ∈ l    // 每个有限集合都有元素；sort_pw + Obj.key_inj
```

- `P(A)` 是#emph[有限]幂集。`Λ(R)` 仍只在像有限的点有定义，`dom(Λ(S)) = 𝟙` 这类前提、`lamLax` `transLax` 的前提都保留；本文只去掉恒等律的三行与 `transSet`。
- `Obj.dflt (.set b) = ⟨[], _⟩`（空集）；读格的函数 `Obj.setOf b l := if h : l.Pairwise b.lt then ⟨l, h⟩ else Obj.dflt _`，与 `Obj.treeOf`（`Core.lean:595`）同形。
- `Obj.flat (.set b) = false`，与 `.arr` 相同：`Tm.fuseLam` 在它上面不融合，保守且正确。`b` flat 时 `P(b)` 其实有限且 key 单射，可以是 `true`，等有程序需要时再证。

= 序从哪里来（S2）

```
Obj.lt A x y  :=  A.key x < A.key y                     // List Nat 的字典序，Rel/ObjOrder.lean:64
key (.set b) s = s.val.foldr (fun x k => 1 :: b.key x ++ k) [0]      // 与 .arr b 的一行相同，作用在 .val 上
{0,1} < {0,2} < {1}        // 按升序成员逐个比较；前缀在前
```

#tbl(c-sem, (auto, 1fr, 1fr), ([对象], [编码值的序], [出处]),
  [原子], [`atomKey`：foR 的保序 code；有符号整数按值，float 经保序位映射（`-0`、NaN 在产生处规范化），`sym` 按 id（插入次序，q 的 sym 只追加）],
    [`Obj.key` 的 atom 各行；`rel-architecture` §4.3],
  [`prod`], [两个分量的 key 相接：先比第一分量], [`Obj.lt_prod`],
  [`sum`], [tag 在前：`inl` 全部先于 `inr`（band 的 null 最先，与 q 相同）], [`Obj.lt_inl_inr`],
  [`arr`、`set`], [逐元素 `1 :: key x`，以 `0` 结束：自定界，所以嵌套（`P(P(A))`、`P([A])`、`[P(A)]`）无须另行规定], [`Obj.lt_cons`、`listKey_prefix`],
  [`fix F`], [preorder 形状行的 key], [`Lang.PF.shKey`],
)

- 为什么不另取序：`Λ` 的结果由 `canon = asc → seen → gather` 产生，`asc` kernel 的序就是 `Obj.key` 的序（`Rel.Canon`）。集合的表示若用别的序，`Λ` 之后还要再排一次。
- `Obj.key_inj`（`Laws/Cylinder.lean:80`）对每个 `Obj` 无前提成立，所以 `Obj.lt` 是严格全序，每个有限集合恰有一个升序 list。给 `Obj.set` 加一行后该定理要补这一情形（证明同 `.arr`）。
- 序在程序里可见：`Λ(R) elems at(0)` 是最小元。这不是新事实，prelude 的 `lt`、`asc` 今天就这样定义（`Prelude.lean:36, 50`）。

= 运算怎样变（S4）

唯一新增的东西是行 `elems`；例：`{0,1} {elems} [0 1]`。

```
elems : P(A) ⟶ [A]          elemsDen s l  :=  l = s.val            // Subtype.val 的图
elems elems° = 𝟙            // 单射、全：每个集合恰有一个升序 list（set_ext）
elems° elems = corefl(升序)  // [A] 上的 coreflexive；它就是今天的 ran(setify)
```

#tbl(c-syn, (auto, 1.1fr, 1.5fr), ([运算], [新的类型与定义], [含义、运行与今天的差别]),
  [`elems`], [`P(A) ⟶ [A]`，native 行（没有其余构造子组成的项与它同 `den`）], [运行：同一组列改读为 `[A]`，零代价。`elems°` 单独出现时（不在 `Λ` 之后）按已有的行运行：`setify` 之后只留格不变的行],
  [`Λ(R)`], [`A ⟶ P(B)`；项是 `lam R ≫ elems°`（`lam : Tm A (.arr B)` 不动）], [`a {Λ(R)} s ↔ ∀ b, b ∈ s ↔ a R b`，不再带 `Pairwise`（它在 `s` 的类型里）。运行：`lam` 的结果已升序，`elems°` 只是改读；
    书写 `Λ(R) elems` 时 `elems° ≫ elems` 在 elaboration 时消去（定理 `lam R ≫ elems° ≫ elems = lam R`），得到与今天逐字相同的项],
  [`∋`], [`P(A) ⟶ A` 上是定义 `elems ≫ mem`；`[A] ⟶ A` 上仍是 `mem`], [`∋` 是 relator 的 membership（AOP 的 `∈_F`）：`[A]` 上是 `list` 的，`P(A)` 上是 `P` 的，由源对象定。运行同一个 `∋` 行（格界 → EXPAND → `gather`）],
  [`E(R)`], [`P(A) ⟶ P(B) ≜ Λ(∋ R)`], [定义不变，类型从 `[A] ⟶ [B]` 变为集合。`absorption` `Eunion` `Ecomp` 的文字不变（其中的 `∋` 都在 `P` 上）；
    `estMap` 成为 `(𝟙÷∋)E(f) elems est(R) = f`（`est` 在 `[B]` 上，见 U4）],
  [`setify`], [`[A] ⟶ P(A) ≜ Λ(∋)`（`∋` 取 `[A]` 上的）], [今天是 `[A] ⟶ [A]` 的幂等元；它分裂为 `setify ≫ elems`（今天的 `setify`）与 `elems ≫ setify = 𝟙`。行与 kernel 路径不变],
  [`union`], [`P(P(A)) ⟶ P(A) ≜ Λ(∋ ∋)`], [文字不变，移入 prelude（今天在 CylinderList 里）。`cup : P(A)×P(A) ⟶ P(A) ≜ (elems×elems) cat setify`],
  [`P(S)`], [prelude 定义 `P(S : A ⟶ B) : P(A) ⟶ P(B) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°`，是内建对象 `P` 的 relator], [文字与今天 CylinderList 25 行相同。它的律是 `powerRelator : Relator Obj.El` 的字段 `map_comp` `map_mono` `map_recip` `map_id`（`Rel/Lang/Laws/Prog.lean`），以及新的 `pMap`（下）。
    程序不再自己声明 `obj P(A)`；`P` 是保留的对象名，声明它报错并说明 `P` 是幂对象],
  [`τ`、`nil`], [`τ : A ⟶ P(A) ≜ Λ(𝟙)`（单元素集）；`nil : A ⟶ [B] ≜ Λ(𝟘) elems`], [要单元素 list 时写 `τ elems`],
  [kernel], [不变], [`scan` `scatter` `gather` `asc` `seen` 都不看 `Obj` 是 `.arr` 还是 `.set`；没有运算解码],
)

两条新的律，都只因为 `set_ext` 才成立：

```
pId  : P(𝟙) = 𝟙                                     // {0,1} {P(𝟙)} t  ⟹  t 与 {0,1} 成员相同  ⟹  t = {0,1}
pMap : f° f ⊑ 𝟙, 𝟙 ⊑ f f°  ⟹  P(f) = E(f)            // f 是函数时，Egli-Milner 的两个条件合起来就是「t 恰是 s 的像」
```

prelude 里把 `Λ` 的结果当 list 用的行，各加一个 `elems`。只对这些「末尾加 `elems`、类型不变」的行（`nil` `front` `lt` `asc` `inits` `positions`），
因为上表的消去，elaborate 出的项、fused 行的绑定定理（`Tm.nilDef_den`、`Tm.frontDef_den`、`Tm.ascDef_den`）与运行的代码不变。
类型改变的三行 `τ` `setify` `cup` 的项多一个 `elems°` 或 `elems`，它们的绑定定理（`Tm.τDef_den`、`Tm.setifyDef_den` 与 `Tm.setifyDef_row`、`Tm.cupDef_den`）要重新陈述：

#tbl(c-syn, (auto, 1fr, 1fr), ([行（`Prelude.lean`）], [今天], [改为]),
  [`nil`（23）], [`Λ(𝟘)`], [`Λ(𝟘) elems`],
  [`τ`（24）], [`A ⟶ [A] ≜ Λ(𝟙)`], [`A ⟶ P(A) ≜ Λ(𝟙)`],
  [`front`（25）], [`[B] ⟶ [B] ≜ Λ(∋ − (∋ (Q − Q°)))`], [`… ≜ Λ(∋ − (∋ (Q − Q°))) elems`，类型不变],
  [`lt`（36）], [`dom(Λ(π₁ ∪ π₂) at(0) ∩ π₁) − …`], [`dom(Λ(π₁ ∪ π₂) elems at(0) ∩ π₁) − …`],
  [`asc`（50）], [`(dom(P) Λ(> dom(P)) length)°`], [`(dom(P) Λ(> dom(P)) elems length)°`],
  [`inits`（75）], [`Λ(prefix)`], [`Λ(prefix) elems`],
  [`setify`（76）], [`[A] ⟶ [A]`], [`[A] ⟶ P(A)`],
  [`cup`（77）], [`[A]×[A] ⟶ [A] ≜ cat setify`], [`P(A)×P(A) ⟶ P(A) ≜ (elems×elems) cat setify`],
  [`positions`（85）], [`… Λ(s len)`], [`… Λ(s len) elems`],
  [`∈` `est` `ordered`（39, 49, 92）], [`∋` 在 `[A]` 上], [不变],
)

- `est(Q)` 本文暂留在 `[B] ⟶ B`：它只读成员，集合上写 `elems est(Q)`，零代价；改到 `P(B)` 上则 list 的使用者要先 `setify`，多一次排序。
  这与「数组不出现在 `rel_program`」的方向有出入（书的 `min R` 在集合上），列为 U4 请裁决。
- 不做隐式转换：`[A]` 与 `P(A)` 之间只有写出来的 `elems` 与 `setify`。隐式转换是第二条读法，并且会把一次排序藏起来。

= 表示与绑定定理（S3、S5、S6）

```
ValsB o (.set b) n  =  ValsB o (.arr b) n  =  (m : USize) × ColB o .i64 n × ColB o .i64 n × ValsB false b m
格 i = payload 的片段 [lo i, hi i)；{0,1} 存为 payload 0 1，与 [0 1] 逐位相同
ValsB.row (.set b) x i  =  Obj.setOf b (片段读成的 list)                  // 同 .fix 的 Obj.treeOf
```

#tbl(c-run, (auto, 1.6fr, 1fr), ([定理], [陈述], [地位]),
  [`row_set`（表示）], [`Vals.WF x → (x.row i).val = 片段 [lo i, hi i) 读成的 list`：WF 的列上，读出的集合的 `elems` 就是存着的数组。
    这是 `Array.toList` 的对应物：`elems` 的运行（把列改读为 `[A]`）因此是 `Tab.Holds` 上的恰好相等],
    [新。`Vals.WF` 的 `.set` 一行加「每个拥有的格严格升序」，与 `.fix` 一行的 `TreeOK`（`RepCanon.lean:572`）同形],
  [`set_ext` `set_of_list`（模型）], [§3], [已有引理的推论],
  [产生处保持 WF], [`.set` 的列只有四个来源，各自保持不变量：`Λ`（`lamDen_iff` 的 `Pairwise`，`Gen.lam_sound`）；字面量（elaborator 先规范化，§7）；
    整格搬运的运算（`gather`、`≫`、`∪`、`⟨,⟩` 等不改格的内容）；`elems°`（检查后才留行）。
    `snoc` `cat` 的类型在 `[A]` 上，类型就挡住了「往集合末尾追加」],
    [`Λ` 的一条已有；其余随 `Obj.set` 的 `match` 行补上],
  [读入的文件], [`input x : A ⟶ P(B) from …` 读成 `[B]` 的列，用已有的行检查每格升序（与它的 `setify` 相等）；有一格不满足即读入失败，
    错误写出文件、列与第一处不升序的行。不丢行、不改值、不信任文件], [不加 kernel；mmap 之后多一次 `setify` 的代价，只在声明了 `P` 的输入上],
)

= 字面量 `{1,2}`（S8，owner 2026-12-01）

```
obj K = {a}                             对象的元素：词的集合                   （已有）
{(a,1),(b,2)} : A ⟶ B                   项：关系 = 序对的集合                  （已有，rLit）
{(a,{1,2})}   : K ⟶ P(ℕ)                格：集合值 {1,2}                       （新，relLit 的一个产生式）
```

#strong[决定：一个记号，读在两层。]`{e₁,…,eₙ}` 处处表示「以这些为元素的有限集合」；它在哪一层由语法范畴定，不由内容定：

- 语法已经把两层分开：项是范畴 `rel`（`rLit`，`Grammar.lean:194`），格的值是范畴 `relLit`（`lWord` `lRow` `lArr` `lStr`，167–171 行）。
  两个范畴没有共同的位置：`{` 出现在项的位置就是关系，出现在一行的一侧里就是集合值。所以不需要按内容或向前看来区分，也就没有冲突。
- 新增一个产生式 `lSet : "{" relLit+,* "}" : relLit`，元素与行的一侧是同一种东西（`relLit+`）；项级的 `rLit` 不动。读元素的仍只有 `litItem` 一处（DRY：不加第二个读者）。
- 为什么不是两个各自的记号：关系 `{(a,1),(b,2)} : A ⟶ B` 的行集合，与格 `{(a,1),(b,2)} : P(A×B)` 的元素集合是同一个集合；两层用两种括号就是把一个概念写成两种。
- 项位置的 `{1,2}`（元素不是序对）继续报错 `expected '('`：项是关系，`1 ⟶ P(ℕ)` 的点写作 `{(∗,{1,2})}`。不把它读成 coreflexive 或点——两种读法都说得通，选任何一个都是第二条规则。

#tbl(c-syn, (auto, 1.6fr), ([规则], [内容]),
  [分隔符], [空格并置 = 序列（次序与重数算数）：`[1 2 3]`、行的一侧 `5 6 7 8`。逗号 = 集合的元素之间（以及序对的两侧 `(a,b)`）。
    这已是今天项级 `{…,…}` 的规则，没有新规则。组合：`{1 2,3 4}` 是两个数组的集合；`{{1,2},{3}}` 是集合的集合；`{5,6,8} {5,6,7}` 是集合的数组],
  [空集], [格位置可写 `{}`（`,*`）；项位置仍不可（`𝟘` 已是它的名字，`rLit` 保持 `,+`）],
  [次序与重复], [输入不限次序、可重复：`{2,1,1}` 与 `{1,2}` 是同一个值；elaborator 存规范形式（升序去重），所以 `row_set` 的 WF 成立],
  [对象不符], [`[1 2]` 写在 `P(ℕ)` 的位置报错「`[1 2]` 是数组，`P(ℕ)` 的值是集合，写作 `{1,2}`」；`{1,2}` 写在 `[ℕ]` 的位置同样报错。不转换：数组字面量带着次序],
  [打印], [集合值打印为 `{…}`，逗号分隔，按规范次序（`Obj.lt` 升序）——即存储次序，打印不排序。集合里的数组元素带方括号：`{[1 5],[1 6]}`。
    `Tup` 加构造子 `.set (ts : List Tup)`，`Tup.render` 加一行；打印的文本能被 `lSet` 读回],
  [已有的字面量与 pin], [项级字面量的语法与含义都不变，它们的 pin 不变。变的只有「格的对象成为 `P(…)`」的值：CylinderList 47、49、50 行
    （如 47 行成为 `{(a,{5,6,8} {5,6,7} {6,7,8} {5,7,8})}`，50 行成为 `{(a,{[1 5],[1 6],[1 8],…})}`）。48、51–54 行的值是序列、路径或数，不变。
    类型仍是 `[B]` 的程序（经 `elems`）pin 不变],
)

= 一般概念：子对象 = 分裂的 coreflexive（S7）

- allegory 里的子对象是一个 coreflexive `c ⊑ 𝟙` 的分裂：对象 `S` 与单射 `m : S ⟶ A`，`m m° = 𝟙`、`m° m = c`。
  这里 `A = [B]`，`c` = 「严格升序」（今天的 `ran(setify)`），`S = P(B)`，`m = elems`。它同时是幂等元 `setify ≫ elems` 的分裂，所以 `P(B)` 也是 `[B]` 按「成员相同」的商。
- 已有的实例是 `Obj.fix F`：`El = {l : List F.Sh.1 // TreeOK F.Sh.2 l}`（`Core.lean:549`），列是 `arr` 形的 `lo` `hi` 加 payload，读格用 `Obj.treeOf`（不满足谓词读成 `Obj.dflt`），
  `Vals.WF` 带着每格的 `TreeOK`。`Obj.set` 是这个概念的第二个实例，四件东西（subtype 的 `El`、`…Of` 读格、`dflt`、WF 的一行）都照 `fix` 做。
- 第三个实例是 2026-12-02 决定的 `Obj.nonEmpty B`。例如 `[5,7]` 经 `toNonEmpty` 得到带非空证明的值，`[]` 经 `toNonEmpty` 没有像。这里 `A = [B]`、`S = L⁺(B)`、`m = toList`、`c = nonEmpty`。于是 `toList toNonEmpty = 𝟙`，`toNonEmpty toList = nonEmpty`。`Obj.nonEmpty` 的 `El` 为 `{l : List B // l ≠ []}`，与 `Obj.set` 一样共用 `arr` 的全部列，`toList` 直接共享这些列。
- 这回答了 P7 = O 当时不取 R 的理由（「`Obj` 多一个构造子，是 `arr` 的孪生布局」）：布局不是孪生的，是同一个（`ValsB` 的 `.set` 一行就是 `.arr` 的类型，运行路径的 `match` 转到 `.arr` 的代码）。
  代价的参照：`Obj.fix` 今天 428 处使用、55 个模块；`Obj.set` 只出现在 `match` 与集合的陈述里，`.arr` 的 3218 处不动。
- 现在不加一般的构造子 `Obj.sub (A : Obj) (p : …)`，缺口有两处：谓词必须是 `Obj` 里可判定相等的数据（编译器按 `Obj` 分派，§0），而 `A.El → Prop` 不是；
  `fix F` 的载体仍带 `d` 列，`Obj.sub` 盖不住它。虽然已有第三个实例，合并仍须解决这两处缺口。
- 中间的选项也不取：把 `.arr` 改成带种类标志的一个构造子 `.arr (k : list | set) b`。它让 `ValsB`、`key`、kernel 分派各只有一行，
  但 `.arr b` 的 3218 处使用（154 个模块）都要改写或经缩写，而新构造子只动 `match`；`El` 仍要按标志分两种，省下的只是每个 `match` 的一行转发。
- 另一个相关写法是对象的 universe（`obj ℕ = 0…40`：`El` 是整个 `Int64`，范围是项 `uni U`）。P7 = O 就是这种写法用在集合上；它让 `𝟙` 比对象宽，正是 `P(𝟙) ≠ 𝟙` 的来源，所以集合不用它。

= 取代 P7 = O 的文字（S9）

#card(c-run, [P7 集合是不是 `Obj` 的一种 —— 已定：是（owner，2026-12-01；取代 2026-11-28 的 O）])[
  `P(A)` 是语言提供的类型构造子（`Obj.set`）。`El(P A)` 是 `A` 的有限集合，Lean 模型是按 `Obj.lt` 严格升序的 list 的 subtype。
  它的表示是升序去重的数组，与 `[A]` 同一组列；行 `elems : P(A) ⟶ [A]` 把集合绑到它的数组，如同 `Array.toList` 把 `Array` 绑到 `List`（`row_set`）。
  `[A]` 只表示序列；程序与类型里不再有「存为 `[B]` 的集合」。撤销 D2 = C 的类型部分（`𝒫B` 的类型是 `[B]`），保留它的存储。
  理由：不变量只写在 `Λ` 的含义里时，`𝟙` 比集合宽，`P(𝟙) ≠ 𝟙`，每条集合律都要带 `setify`。未取：O　维持 `[B]`。]

合入实现时要改写的地方（本次不改）：`rel-architecture` 第 78 行（`Obj.El` 的注释）、189 行（power 一行的类型）、477–491 行（`E` `τ` `setify` 的行）、692 行（D2）、
1030 与 1041–1043 行（P7 一行；P6 的「集合是数组上的不变量」改为「集合是类型 `P(A)`，表示是升序去重的数组」）、1230 行；`lamDen` 的 docstring（`Den.lean:507`）；
CLAUDE.md「What RelRep is」的 `Arr`/`List` 一条加上集合。

= 迁移（S10）

== CylinderList

#tbl(c-syn, (auto, 1.2fr, 1.2fr), ([行], [今天], [改为]),
  [24–25], [`obj P(A) = [A]` 与 `P(S) ≜ …`], [删除：`P` 与它的 relator 由语言与 prelude 提供],
  [28], [`union ≜ Λ(∋ ∋)`], [删除：在 prelude],
  [29 `trans`], [`⦇nil, e ∪ ((𝟙 − dom(e)) zip list(snoc setify))⦈ where e ≜ (nil°×𝟙) π₂ list(τ)`，源是 `P(N(A))`],
    [`elems ⦇nil, e ∪ ((𝟙 − dom(e)) zip list((elems×𝟙) snoc setify))⦈`：fold 读集合的升序 list；`e` 不变（`τ` 现在给单元素集）],
  [33 `gen`], [`… zipF list(cp E(al))`], [`… zipF list(cp P(al))`，如书 p.181 (7.10)],
  [38–39 `Q` `qFold`], [目标声明为 `P(L(ℕ))`], [目标是 `N(L(ℕ))`（体的真实类型，§1）；`est(R)` 在集合上写 `elems est(R)`],
  [72 `transSet`], [`moves P(𝟙) trans = moves trans`], [删除：由 `pId` 与 `𝟙` 的单位律得到],
  [74 `alpha713`], [`NE(𝟙,est(R)) al ⊑ cp E(al) est(R)`], [`… ⊑ cp P(al) elems est(R)`；引理 `Tm.alpha713_den` 的右边经 `pMap` 改写],
  [87–89], [`pCanon` `pEntire` `pClass`], [删除，换成 `theorem pId : P(𝟙) = 𝟙`（prelude 的一行）],
  [84–86], [`pComp` `pMono` `pConv`], [成为 `powerRelator` 的字段 `map_comp` `map_mono` `map_recip`],
  [47, 49, 50], [集合值写作数组], [`{…}`（§7）],
  [68–71, 73, 75–76, 92–143], [`lamLax` `movesLax` `pEst` `transLax` `zipFLax` `nonEmptyLax` `nonEmptyComp` 与三个 calc], [保留；`est(R)` 处加 `elems`，`fusion` 第 12 步的 `E(al)` 成为 `P(al)`],
)

== EstPoly 与相邻文件

#tbl(c-sem, (auto, 1.6fr), ([声明], [变化]),
  [`pDen` `pDen_iff`（19–27）], [类型改为 `Core.Rel (El (.set A)) (El (.set B))`，成员读 `.val`；`pDen_iff` 的右边不变],
  [`pDen_comp`（592）], [中间的见证今天是允许重复的 list；改为由 `set_of_list` 取它的集合，多一步],
  [`pDen_mono` `pDen_recip`], [证明不变],
  [`Tm.pBody` `Tm.pCall` `pBody_den` `pCallAt_den`], [对象从 `.arr` 改为 `.set`；`.mem` 处成为 `elems ≫ mem`],
  [新 `pDen_id`、`Tm.pId_den`、`Tm.pMap_den`], [`pDen 𝟙 = 𝟙`（`set_ext`）；`pMap`（§5）],
  [`Tm.pCanon_den` `Tm.pEntire_den` `Tm.pClass_den`（666–716）、`Tm.transSet_den`（427）], [删除（各只有程序里的一处使用）],
  [`Tm.pEst_den` `Tm.transLax_den` `Tm.movesLaxP_den` `Tm.setifyLaxP_den` `Tm.zipFLax_den` `Tm.nonEmptyLaxFold_den`、`Tm.lamLax_den` `Tm.alpha713_den`（`Laws/Cylinder.lean`）],
    [重新陈述在 `.set` 上；证明经 `elemsDen` 回到现有的 list 论证（`lamDen_iff`、`TransCols`）],
  [`Tm.setify_den`], [`setify` 的含义成为 `lamDen memDen ≫ elemsDen°`],
  [`Rel/Lang/TestFixObj.lean` 的 `objRelator`], [同一个 `obj P(A) = [A]`，一并迁移],
)

== 次序

+ `Obj.set`：`El` `key` `dflt` `setOf` `ValsB` `row` `WF` 与每个 `match` 的一行；`Obj.key_inj` 等对 `Obj` 归纳的定理各补一情形。此步之后没有程序用它，master 的行为不变。
+ 行 `elems`、`elemsDen` 与它的三条律；`set_ext` `set_of_list` `row_set`；消去 `lam ≫ elems° ≫ elems`。
+ 表层：内建对象 `P(A)`，`Λ` `∋` `E` `setify` `τ` 改类型，prelude 各行加 `elems`（§5 的表），`P(S)` `union` 与 `pMap` 进 prelude，`P` 的律是 `powerRelator` 的字段。
+ 字面量 `lSet`、`Tup.set`、打印。
+ 程序：CylinderList、EstPoly、`Laws/Cylinder.lean`、TestFixObj；其余（至少 15 个）用到 `Λ` `∋` `setify` `E` 的程序文件由类型错误逐个指出要加 `elems` 的位置。
+ 文档：§9 列出的各处。

= 风险

#tbl(c-rs, (auto, 1.5fr, 1.2fr), ([风险], [具体], [对策]),
  [`P(f)` 的运行], [一般 `P(S)` 的定义用除法，`[N]` 上没有 universe（lessons「CYL-POLY obj-relator」），今天只能按对测试], [`al` 由 `Prim.map` 接入现有的 `pMap` 融合（U1，2026-12-02 已定）],
  [`Obj` 的新构造子], [每个对 `Obj` 的 `match` 与归纳证明加一情形；参照 `Obj.fix`（55 个模块）], [第 1 步单独落地，证明全部照 `.arr`；`ValsB` 的类型相同，运行路径没有 cast],
  [表层类型改变面大], [至少 16 个程序文件用到 `Λ` `∋` `setify` `E`（只数了 `Rel/Programs/` 顶层；`Aop/` 子目录与内嵌程序的测试文件未数）；fused 行的绑定定理陈述在 prelude 文本 elaborate 出的项上],
    [末尾加 `elems` 的行消去后与今天的项逐字相同，绑定定理与 compile-diff 预期不变；这是要先用一个行（如 `nil`）验证的假设。`τ` `setify` `cup` 的定理重述],
  [`pDen_comp` 等证明重做], [中间见证要是集合；`transLax` 的证明穿过 `elems` 与 fold], [都回到已有的 list 引理，不需要新的数学],
  [`sym` 与 `general` 上的集合], [`asc` kernel 没有 `sym`、`general` 的序（`Rel/Kernel/Asc.lean:24`），所以 `Λ` 到这些对象今天就不能运行；`Obj.key` 在模型里有它们的序], [不变：本设计不扩大也不缩小可运行的范围],
  [集合的 fold 依赖次序], [`elems ⦇…⦈` 按升序读；`trans` 在参差的集合上结果依赖次序（lessons「CYL-POLY trans type」）], [`transLax` 保留 `moves` 这个左因子；次序现在是确定的（升序），不再是「数组的某个排列」],
  [`P` 这个名字], [对象、定义、参数今天共用一个名字空间（lessons「CYL-POLY-T」「TYVAR」）。声明 `obj P(…)` 的只有 CylinderList 与 TestFixObj，
    但 `P` 也是参数名：prelude 的 `asc(P : B ⟶ B)`（50 行）等。内建的 `P` 若占住这个名字空间，这些参数都撞名（未验证参数与内建对象怎样解析）],
    [内建的 `P(A)` 只在对象位置、带实参的写法（`oApp`）里解析，不进共用的名字表；做不到时列为 U5：改用 `𝒫(A)`（architecture 文中已这样写）],
  [读入不变量], [mmap 的列若声明为 `P(B)` 而不升序，`row` 读成空集（`setOf` 的 `dflt`），是错的值而不是错误], [读入处检查（§6）：不升序即读入失败并写出文件、列、行；不丢行],
)

= 未定，请 owner 裁决

#tbl(c-run, (auto, 1.5fr, 1.3fr), ([编号], [问题], [选项与建议]),
  [U1 `P(al)` 怎样运行（2026-12-02 已定）], [`inr(4, [])` 不在 `al : A + A×L⁺(A) ⟶ L⁺(A)` 的源类型里。`α` 是 simple 且 entire 的行，将 `Prim.map` 设为 `true`，由 `Tm.isMap` 识别],
    [`gen` 写 `cp P(al)`，复用 `Tm.pMap_den` 融合为 `E(al)`。已撤回 `isSimple` 方案 `P(f) ↦ E(f) ∩ P(f)`；它把非空留作数组上的约定，并保留了带 `nonEmpty` 的定律],
  [U2 行的名字 `elems`], [q 没有这个函数（q 没有集合），「按 q 的函数命名」的规则在此无答案], [建议 `elems`；也可 `list`（已被 relator 占用）或 `asc`（已是 `asc(P)`）],
  [U3 `∋` 在两个对象上同名], [本文按「relator 的 membership」把 `[A]` 与 `P(A)` 上的 `∋` 作同一个符号、由源对象定（prelude 的 `est` `ordered` `∈` 不必改名）],
    [若要一个符号只有一个类型，则 `[A]` 上的改名（如 `elem`），prelude 与程序里 list 上的 `∋` 全部改写。建议维持同名],
  [U4 `est`（及 `front`）在 `[B]` 上还是 `P(B)` 上], [本文留在 `[B]`，于是 `elems est(R)` 出现在 `pEst`、`alpha713`、`fusion`、`cylLaws`、`estMap`、CylinderList 的 `Q` 与 52–54 行的测试里；
    书的 `min R : A ← PA` 在集合上，owner 的方向是数组不出现在 `rel_program`],
    [#strong[C]（本文）`est : [B] ⟶ B`：list 的使用者零代价，书形的行多一个 `elems`。#strong[D] `est : P(B) ⟶ B`：行与书逐字相同，list 的使用者写 `setify est(R)`，
    多一次 `asc → seen → gather`（除非加融合 `setify ≫ est ↦` 今天的行，定理 `setify elems est(Q) = est(Q)` 在 `[B]` 上成立）。按 owner 的方向应取 D 加这条融合；未自行决定，因为它改每个 list 使用者的文本],
  [U5 内建对象的写法], [仅当 `P` 无法只在对象位置解析时（风险表「`P` 这个名字」）], [`P(A)`（建议，如能避开参数名）或 `𝒫(A)`],
)
