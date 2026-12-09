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

= 一个例子：CylinderList 的 `movesPreC`

记 `M` 为 `up ∪ 𝟙 ∪ down`。今天的写法，每一步只写依据，不写结果：

```
theorem movesPreC(S : A ⟶ B) : N(S)° M ⊑ M N(S)°
  = := Lconv(S)
  ⊑ := movesPre(S°)
  = := Lconv(S)
```

改成 Lean calc，已在 `L3.lean` 中编译通过（0.78 秒）：

```lean
calc (N S)° ≫ M = N S° ≫ M := by rw [Lconv]       -- 律用在左边一个因子上
  _ ≤ M ≫ N S°              := movesPre           -- 律正好就是这一步
  _ = M ≫ (N S)°            := by rw [Lconv]
```

- `_` 是 Lean calc 的写法，代表上一行的右边。
- 式子是 `Core.Rel` 上的关系，复合写 `≫`；`N`、`up`、`down` 是 Lean 里的名字，与程序里同名。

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
