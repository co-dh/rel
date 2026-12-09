#import "tbl.typ": tbl, soft

#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let ink = rgb("#222831")

#set document(title: "rel_program 的证明是 Lean calc")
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

#align(center)[
  #text(18pt, weight: "bold", font: "Noto Sans CJK SC")[rel_program 的证明是 Lean calc（CALC-LEAN）] \
  #text(9pt, fill: gray)[设计 · 2026-12-08 · 实测：`/data/tmp/CALC-LEAN/results.md` §11、§12，`L3.lean`]
]

= 目标

- `rel_program` 是 Lean 的严格子集：证明部分就是 Lean 文本，由 Lean 检查，不经翻译。
- 今天的证明由我们自己写的匹配器检查（`Rel/Run/Lang/Embed.lean`，约 1000 行）：每一步只写依据，匹配器自己找律用在哪里。
  这个匹配器删除。

= 一个例子：CylinderList 的 `fusion`

`fusion` 是 CylinderList 的主定理（B&dM §7.4）：带剪枝的 `Q` 一步不比 `gen` 再剪枝差。下面是它和它引用的两条引理，
共 23 步，都是 CylinderList 里现有的证明改写成 Lean calc。今天的写法每一步只写依据、不写结果是哪里来的：

```
theorem fusion if F(𝟙,R) ⊑ al R al°, R R ⊑ R then F(𝟙, N(elems est(R))) Q ⊑ gen N(elems est(R)) := calc
  F(𝟙, N(elems est(R))) Q
    := ≜ Q
  F(𝟙, N(elems est(R))) F(𝟙, moves trans N(elems est(R))) zipF N(al)
    = := nonEmptyComp(N(elems est(R)), moves trans N(elems est(R)))
  …
```

排版用的简写（不是 Lean 定义）：`E` 是 `elems ≫ est R`，`G` 是 `junc (R ≫ inl) (rprodMap R S ≫ inr)`，即 `F R S` 展开后的形状。

```lean
theorem zipFLax2 (R : Rel α β) (S : Rel γ δ) : F (N R) (N S) ≫ zipF ≤ zipF ≫ N (F R S) := calc
  F (N R) (N S) ≫ zipF
  _ = junc (N R ≫ inl) (rprodMap (N R) (N S) ≫ inr) ≫ junc (N inl) (zip ≫ N inr) := by unfold F zipF
  _ = junc (N R ≫ N inl) (rprodMap (N R) (N S) ≫ zip ≫ N inr)   := by rw [sumMapJunc]
  _ ≤ junc (N R ≫ N inl) (zip ≫ N (rprodMap R S) ≫ N inr)       := by grw [zipLax2 R S]
  _ = junc (N (R ≫ inl)) (zip ≫ N (rprodMap R S ≫ inr))         := by rw [Fcomp R inl, Fcomp (rprodMap R S) inr]
  _ = junc (N (inl ≫ G)) (zip ≫ N (inr ≫ G))                     := by rw [inlJunc, inrJunc]
  _ = junc (N inl ≫ N G) (zip ≫ N inr ≫ N G)                     := by rw [Fcomp inl G, Fcomp inr G]
  _ = junc (N inl) (zip ≫ N inr) ≫ N G                           := by rw [juncComp]
  _ = zipF ≫ N (F R S)                                            := by unfold zipF F

theorem zipFLax (S : Rel β γ) : F 𝟙 (N S) ≫ zipF ≤ zipF ≫ N (F 𝟙 S) := calc
  F 𝟙 (N S) ≫ zipF
  _ = F (N 𝟙) (N S) ≫ zipF := by rw [Lid]
  _ ≤ zipF ≫ N (F 𝟙 S)     := zipFLax2 𝟙 S

theorem fusion (h₁ : F 𝟙 R ≤ al ≫ R ≫ al°) (h₂ : R ≫ R ≤ R) : F 𝟙 (N E) ≫ Q ≤ gen ≫ N E := calc
  F 𝟙 (N E) ≫ Q
  _ = F 𝟙 (N E) ≫ F 𝟙 (moves ≫ trans ≫ N E) ≫ zipF ≫ N al  := by unfold Q
  _ = F 𝟙 (N E ≫ moves ≫ trans ≫ N E) ≫ zipF ≫ N al         := by rw [nonEmptyComp]
  _ ≤ F 𝟙 (moves ≫ P (N E) ≫ trans ≫ N E) ≫ zipF ≫ N al     := by grw [movesLax E]
  _ ≤ F 𝟙 (moves ≫ trans ≫ N (P E) ≫ N E) ≫ zipF ≫ N al     := by grw [transLax E]
  _ = F 𝟙 (moves ≫ trans ≫ N (P E ≫ E)) ≫ zipF ≫ N al       := by rw [Fcomp (P E) E]
  _ ≤ F 𝟙 (moves ≫ trans ≫ N (union ≫ E)) ≫ zipF ≫ N al     := by grw [pEst R h₂]
  _ = F 𝟙 (moves ≫ trans ≫ N union ≫ N E) ≫ zipF ≫ N al     := by rw [Fcomp union E]
  _ = F 𝟙 (moves ≫ trans ≫ N union) ≫ F 𝟙 (N E) ≫ zipF ≫ N al := by rw [nonEmptyComp]
  _ ≤ F 𝟙 (moves ≫ trans ≫ N union) ≫ zipF ≫ N (F 𝟙 E) ≫ N al := by grw [zipFLax E]
  _ = F 𝟙 (moves ≫ trans ≫ N union) ≫ zipF ≫ N (F 𝟙 E ≫ al)   := by rw [Fcomp (F 𝟙 E) al]
  _ ≤ F 𝟙 (moves ≫ trans ≫ N union) ≫ zipF ≫ N (cp ≫ P al ≫ E) := by grw [alpha713 h₁]
  _ = F 𝟙 (moves ≫ trans ≫ N union) ≫ zipF ≫ N (cp ≫ P al) ≫ N E := by rw [Fcomp (cp ≫ P al) E]
  _ = gen ≫ N E                                                 := by unfold gen
```

怎么读：
- `_` 是 Lean calc 的写法，代表上一行的右边；每行写出结果，依据写在 `:=` 后面。
- 名字 `N`、`moves`、`trans`、`gen`、`Q` 是程序里的定义，`h₁`、`h₂` 是定理的前提；式子的值是 `Core.Rel` 上的关系。
- `rw` 改写目标的两边：`zipFLax` 的 `rw [Lid]` 把右边的 `N 𝟙` 改成 `𝟙`，两边就相同。今天的写法要两步，
  因为匹配器只改一处、`F(R,S)` 里 `R` 出现两次。
- 律带参数（`Fcomp union E`）时，`rw` 只改那一处；不带参数时，改第一处能匹配的地方。

这个例子暴露了两处要在 L2–L5 解决的问题（未编译；L6 编译它）：
- 结合律：`≫` 是 Mathlib 的 `∘r`，`(a ≫ b) ≫ c` 和 `a ≫ (b ≫ c)` 只是命题相等，不是定义相等。
  `zipFLax2` 的 `rw [juncComp]` 之后，两边就只差这一个括号，`rfl` 闭合不了。按决定 B，要靠律的表示来解决：
  每条律同时生成右结合的 reassoc 形式（`∀ Z, L₁ ≫ (L₂ ≫ Z) = R ≫ Z`），所有式子都按右结合书写。
- `N` 和 `L`：`zipLax2` 陈述在 `L` 上，程序里 `N(S) ≜ L(S)`；`N` 生成的 `N.rel` 要能被 `rw` 看穿，
  否则引用前要先 `unfold N`。

`movesPreC` 这个三步的例子已在 `/data/tmp/CALC-LEAN/L3.lean` 中编译通过，用的是同一个连接（见“证明怎么连到运行的程序”）。

= 设计（已定）

== 式子与律
- 证明里的式子是 Lean 表达式，值是 `Core.Rel` 上的关系，不是程序项 `Tm`。
- 复合写 `≫`，在 `Rel.Core` 中定义为 Mathlib `∘r` 的记号（不用 `CategoryStruct.comp`）。不写并列。
- 律是 `Core.Rel` 上的 Lean 定理；律的前提是定理的参数，引用写 `law args h`。

== 一步怎么写
步骤的文本写明它用哪一种证明，检查器不替作者选：

#tbl(c-syn, (auto, 1fr, 1fr), ([写法], [含义], [Lean 做什么]),
  [`_ = t := law args`], [律就是这一步], [`law args` 的类型必须正好是这一步],
  [`_ ≤ t := law args`], [同上，`⊑`], [同上],
  [`_ = t := by rw [law args]`], [`=` 律用在子项上], [`rw` 补上下文],
  [`_ ≤ t := by grw [law args]`], [`⊑` 律用在子项上], [`grw` 用单调性补上下文],
  [`_ = t := by unfold d`], [书上的 `≜ d`], [展开定义],
)

- `by` 后面只接受这三个 tactic 和间接相等的 `intro`，方括号里只能是律。今天 `by` 后面能写任意 Lean tactic，这个口子关掉。
- 不追加任何 tactic（决定 B）：改写后的目标必须由 `rw`/`grw` 自己闭合。一步失败，错误就是 Lean 的错误。

== 证明怎么连到运行的程序（决定 F）
程序由 `Tm` 运行（`Tm.gen`），证明在 `Core.Rel` 上。连接：程序里每个定义 `d`，生成器产出两样东西：

```lean
-- 程序：N(S : A ⟶ B) : N A ⟶ N B ≜ L(S)
def N.rel (S : Rel α β) := L S                                  -- 同一定义，Core.Rel 上的 Lean def
theorem N.den : ⟦N(S)⟧ρ = N.rel ⟦S⟧ρ := by simp only [L.den]    -- 程序项的语义 = 这个 def
```

- 定义从下往上生成：`moves ≜ Λ(up ∪ 𝟙 ∪ down)` 的 `moves.den` 用 `up.den`、`down.den`。每条 `den` 是一次 `simp`，只引用原语的律和之前生成的 `den`。
- 程序的定理经 `simp only [*.den]` 化成 `Core.Rel` 上用名字写的命题，再由 calc 证明。`movesPreC`、`movesPre` 已这样连通。
- 要先修一处：原语的律（如 `L.den`）今天陈述在一般对象上，程序里的项代入了具体对象（`Obj.inst σ …`），`simp` 匹配不上；
  所以今天这类 `den` 只能手写，只有 12 条。原语的律改成对任意对象成立，`den` 才能自动生成。

= 删除什么

- `Embed.lean` 的匹配器：`calcMatch`、`lawInContext`、`unifyConv`、`dropCasts`、`siblingValuation` 及其辅助函数。
- 证明里不再出现 `⟦−⟧ρ` 和环境里的类型转换，匹配器为它们做的补救一起消失。
- CylinderList 为匹配器写的包装定理：`upN`、`downN`、`idN`、`upDom`、`downDom`、`upIdDom`、`nonEmptyComp`。

= 还要实测的

- 旧路线（经 `⟦−⟧ρ` 检查）在 CylinderList 的 81 步中失败 8 步，原因都是 `ρ` 和类型转换。新路线不经过它们，
  这 8 步要在新写法下重测；目前只连通了 41 条定理中的 2 条。
- 旧路线的三个遗留问题（DUPVAR、SUFFIX、`pMap` 前提）也来自匹配器，新写法下重测，可能随之消失。
- 今天约 21 个步骤在 `by` 后写了任意 tactic（`A6_7`、`A6_3`、`A7_7_TakeWhile` 等），要改成上表的写法，
  或把手写部分提成一条 Lean 定理再引用。
- `⇐` 步：Mathlib 中 `Prop` 的 `≤` 就是蕴含（`Order/Defs/Prop.lean:29`），`⇐` 链就是 `Prop` 上的 `≥` calc，不需要新实例。

= 顺序

+ `≫` 记号；原语的律改成对任意对象成立。
+ 生成器为每个定义产出 `d.rel` 与 `d.den`。
+ 把 CylinderList 的 41 条定理改成 Lean calc，重测；其余程序跟进。
+ `by` 只接受 `rw`/`grw`/`unfold`/`intro`。
+ 删除匹配器与包装定理。
