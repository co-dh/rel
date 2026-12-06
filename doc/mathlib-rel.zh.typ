#import "tbl.typ": tbl, soft

#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink = rgb("#222831")

#set document(title: "引入 Mathlib：rel 的 Rel 换成什么")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); 引入 Mathlib #h(1fr) master 4a79f5d · 2026-12-06 ],
  footer: context align(center, text(8pt, fill: gray)[#counter(page).display()]))
#set text(font: ("Libertinus Serif", "Noto Serif CJK SC", "Noto Sans CJK SC"), size: 10pt, fill: ink, lang: "zh", region: "cn")
#set par(justify: false, leading: 0.75em)
#show raw: set text(font: ("JuliaMono", "Noto Sans CJK SC"), size: 8.6pt)
#show raw.where(block: false): it => box(fill: luma(240), inset: (x: 2.5pt), outset: (y: 2.5pt), radius: 2pt, it)
#set heading(numbering: "1.1")
#show heading: set text(font: "Noto Sans CJK SC", weight: "bold")
#show heading.where(level: 1): set text(14pt, fill: c-syn)
#show heading.where(level: 2): set text(11pt, fill: c-sem)
#set list(marker: text(fill: c-syn)[▸])
#let card(color, title, body) = block(width: 100%, fill: soft(color), stroke: (left: 3pt + color),
  inset: 9pt, radius: (right: 4pt))[#text(weight: "bold", fill: color, font: "Noto Sans CJK SC", title) \ #body]

#align(center)[
  #text(18pt, weight: "bold", font: "Noto Sans CJK SC")[引入 Mathlib：rel 的 Rel 换成什么（MATHLIB-DEDUP）] \
  #text(9pt, fill: gray)[草稿，待定 · 数据：`/data/tmp/MATHLIB-DEDUP/`（`report.md` 调查、`plan.md` 计划、`probe/` 实测、`setrel.raw` SetRel 实测）]
]

#card(c-syn, [结论])[
  - 关系用函数形式 `α → β → Prop`，不用 `SetRel`：可删的声明一样多，`SetRel` 还要改写 1,071 个逐点证明（实测）。
  - rel 自己的类型 `Rel.Core.Rel` 可以删掉，改用 Mathlib 根级 `abbrev Rel`（两者定义相同）。
  - allegory 定律（modular law、division、Λ、tabulation、fold、hylo）Mathlib 一条都没有，留在 rel。
  - lazy 是运行时 `Rel.Rel` 的构造子，与这个选择无关。
  - 已定：D（Core 可用 `Classical.choice`、`Rel` 作为范畴的 Hom、`Galois` → `GaloisConnection`），A（`⊑ ∩ ∪ 𝟘 ⊤` := `≤ ⊓ ⊔ ⊥ ⊤`），F（复合 := `Relation.Comp`，逆 := `flip`，用 Mathlib 符号）。
]

= 收益与代价

#tbl(c-run, (auto, 1fr, auto), ([项], [内容], [来源]),
  [收益：删除], [约 45 / 185 条被调查的声明；约 57 个 rel 定义的名字；整个 `Order.lean`（14 条）；`IsLub`、`IsLeast` 及 5 条引理], [index + probe],
  [收益：调用处], [`le_iff` 的 515 处转换整条消失（`R ≤ S` 定义上即逐点蕴含）], [probe],
  [收益：证明变短], [`Div.lean` 成为 `GaloisConnection` 的一行推论：`comp_union := (galois_ldiv R).l_sup`、`rdiv_inter := ….u_inf`、`comp_zero := ….l_bot`], [probe],
  [收益：免费的定律], [格定律（`inf_sup_left`、`le_antisymm` …）、`Relation.comp_assoc`、`flip_comp`、`GaloisConnection` 全套、`Monotone`], [probe],
  [收益：总量], [约 −5,500 到 −6,500 语法树节点，约 `Rel.Core` 的四分之一、全仓库的 0.2%], [估算],
  [代价：改写], [约 2,780 处符号、1,770 处具名运算；另有 355 行、713 个运算名在 `unfold`/`simp`/`show` 列表里（`comp` 287、`recip` 151、`id` 133 …）], [index + 文本],
  [代价：工具], [`°` → `flip` 需加括号，要 lean-refactor 做语法树改写（是否支持未查）], [—],
  [代价：公理], [Core 从 `{propext, Quot.sound}` 变为加上 `Classical.choice`（`Relation.comp_assoc` 由 `grind` 证明），`axioms` gate 要放宽], [probe],
  [代价：名字冲突], [117 个模块 `open Rel.Core.Rel`；Mathlib 根级 `le_refl`、`le_antisymm`、`le_trans` 与 rel 同名引理歧义，必须在同一步删掉 rel 的；`linter.dupNamespace` 对 `Rel.Core.Rel.*` 每条都警告], [probe],
  [代价：`abbrev`], [`Rel α β` 不再是 head symbol：写在 `Rel α β` 上的实例会作用到所有 `α → β → Prop`（rel 是否有这种实例待 S1 查）], [分析],
  [代价：依赖], [rel 的 toolchain 跟 Mathlib 的发布绑定；Mathlib 构建产物 6.2 GB（`cache get` 下载）], [实测（du）],
  [代价：编译], [单文件：只 import 工具链 0.28 s、826 MB 峰值；import probe 用的 Mathlib 模块 0.79 s、870 MB 峰值], [实测],
  [无影响], [原生代码：`Kernel`、`KernelSpec`、`Run` 都不 import Core，precompiled 库不链接 Mathlib], [`import_edge`],
)

= fable 审查：对 sonnet 调查的修正

#tbl(c-sem, (auto, 1fr, 1fr), ([调查的说法], [实际], [依据]),
  ['users' 是改名工作量], [只数具名引用；符号用法不在 `use_site`], [`AopA6_7.lean` 有 35 个 `≫`、36 个 `⊑`，`use_site` 只记 2 个 `comp`、1 个 `le`],
  [`le_iff` = `Pi.le_def`，INSTANCE], [直接删掉：定义上相等], [probe],
  [`def` + `inferInstanceAs` 可行], [只有 `abbrev` 不用重新声明每个实例], [`failed to synthesize LE (RelD α β)`],
  [`≫` 与 `Relation.Comp` 方向未核实], [方向相同、定义体相同], [`Logic/Relation.lean:144`],
  [代码可直接用 `∘r`], [`∘r` 是两个 Mathlib 文件里的 `local infixr`，未导出], [`Logic/Relation.lean:148`],
  [`Core.Order` 6 行是改名], [是 `Div.lean` 的改写，结果更小], [probe],
  [`IsLeast` = `IsBot`，`IsLub` = `IsLUB`], [都不需要：所有使用都在 Core 内，随 `Order.lean` 一起删], [index],
  [`mu`/`nu` KEEP], [同意：`mu φ = OrderHom.lfp φ` 对单调 `φ` 成立，但 `mu` 是全函数], [probe],
  [`Monotonic` = `Monotone`], [替换，但应用形式变（`hφ _ _ h` → `hφ h`）], [strict-implicit binder],
  [`Relator` 经 `Rel ≃ SetRel` 桥接], [路径错：`RelCat` 包的是 `SetRel`，对 rel 的 `Rel` 无用], [`RelCat.lean:36-55`],
  [（漏）Mathlib 有自己的 `Rel`], [根级 `abbrev Rel`，与 rel 相同], [`Mathlib/Basic/Rel.lean:635`],
  [（漏）运行路径用到 `⊑`], [`Embed.lean` 403、695、710、759 行构造 `Rel.Core.Rel.le`], [文本],
  [（漏）按名展开运算的证明], [355 行、713 个运算名在 `unfold`/`simp`/`show` 列表], [文本],
  [REMOVE 行有 223 个使用], [index 实为 181 处（`Core.Rel` 171、`Core.Order` 10）], [`use_site`],
)

sonnet 调查未核实的 6 行：`isGLB_pair`、`IsGLB.unique` 不再需要；`Pi.inf_apply` 作 `simp` 改写要两条 Mathlib 引理，rel 的 `inter_apply` 保留（改写在 `⊓` 上）；`inf_sup_left` 与 `inter_union` 完全对应；`ReflTransGen.tail` 要先有 `cstar T = ReflTransGen T` 的桥，`reflTransGen_eq_self` 要实例而 rel 的版本取假设，桥不值得建。

= Mathlib 有什么、没有什么

#tbl(c-syn, (auto, 1fr, auto), ([项], [Mathlib v4.36 里的情况], [rel 怎么做]),
  [格 `≤ ⊓ ⊔ ⊥ ⊤ \`], [函数类型（Pi）上逐点继承，`Prop` 上是 `→ ∧ ∨ False True`], [直接用（需 `abbrev`）],
  [复合], [`Relation.Comp r p a c := ∃ b, r a b ∧ p b c`，顺序同 `≫`；`comp_assoc` 等 8 条；记号 `∘r` 是 `local`，未导出], [rel 自己声明 `∘r` 或保留 `≫`（问题 1）],
  [逆], [`flip`；`Relation.flip_comp`], [用 `flip`],
  [Galois], [`GaloisConnection`：`l_sup`、`u_inf`、`l_bot`、`u_unique`、`compose`], [`Div.lean` 改写到它上面],
  [不动点], [`OrderHom.lfp`（要求单调）], [保留 `mu`/`nu`：全函数，`mu_mono` 不要求单调],
  [范畴], [`RelCat`：建在 `SetRel` 上，单一 universe，Hom 是包装 structure], [自己写 `Category` 实例（S6）],
  [modular law、division、Λ、tabulation、allegory], [没有（"modular" 是 `IsModularLattice`；division 只有单类型的 `Quantale` 剩余）], [留在 rel],
)

= 为什么一定要 abbrev：Pi 上的序

先跟一个例子，`R S : α → β → Prop`：

- `R ≤ S` 展开为 `∀ a, R a ≤ S a`（外层 Pi，对 `a` 逐点）
- `R a ≤ S a` 展开为 `∀ b, R a b ≤ S a b`（内层 Pi，对 `b` 逐点）
- `R a b ≤ S a b` 是 `Prop` 的序，即 `R a b → S a b`
- 所以 `R ≤ S` 在定义上就是 `∀ a b, R a b → S a b`；probe 里 `example (h : ∀ a b, R a b → S a b) : R ≤ S := h` 编译通过（实测）

一般规则：值域有序的函数类型，序和格运算逐点定义。`Rel` 是 `abbrev` 时 Lean 看得到它是函数类型，这些实例和 Mathlib 的格定律直接生效；现在的 `def Rel` 挡住了实例，rel 只好自定义 `le := inter R S = R`（freyd §2.11），与逐点蕴含不是定义相等，于是有 515 处 `le_iff` 转换。`def` + `inferInstanceAs` 的写法 probe 失败：`failed to synthesize LE (RelD α β)`（实测）。

= 函数形式 vs SetRel

`SetRel α β = Set (α × β)`，`Set X = X → Prop`：两者只差一次 curry，所有 allegory 定律都能在 `SetRel` 上证明。差别在代价。

#tbl(c-sem, (auto, 1fr, 1fr), ([项], [函数形式（abbrev Rel）], [SetRel]),
  [Mathlib API], [`Relation.*` 8 条], [约 150 条（`comp_assoc`、`id_comp`、`inv_comp`、`comp_subset_comp`、`image_core_gc` …）；rel 实际会用到的只有 7 条，与 `Relation.*` 给的相同],
  [取一个点], [`R a b`], [`(a, b) ∈ R` / `a ~[R] b`；成员关系按定义展开，不需 `simp`（实测）],
  [需要改写的逐点证明], [0], [1,071 个具名声明（实测上界，见下表）],
  [复合符号], [`∘r` 需自己声明], [`○` 已导出，但 `infixl:62` 低于 `∩`(70)、`∪`(65)：`R ○ S ∪ T` = `R ○ (S ∪ T)`，混写处都要加括号],
  [逆], [`flip R`，后缀改前缀要补括号（至多 +1,200 节点）], [`R.inv`，不用括号],
  [单位], [`𝟙 α` 保留为 `@Eq α` 记号（问题 2）], [`SetRel.id` 无显式类型参数，约 600 处要写类型标注],
  [范畴], [自己写实例], [`RelCat` 不合用：Hom 是 structure（每次包装/拆包），只有一个 universe（rel 的 `Rel.lean`、`Div.lean` 跨 `u v`）],
  [语法树节点（估算）], [−5,500 到 −6,500], [−1,000 到 −4,000],
)

逐点应用的计数（Lean 元程序遍历 376 个非 `Programs` 模块中每个常量的语句和值，统计 `g x y` 且 `g : Rel.Core.Rel _ _`；声明数精确，应用数含证明项的重复，是上界）：

#tbl(c-run, (auto, auto, auto, auto), ([组], [应用了关系的具名声明], [语句中的应用], [值中的应用]),
  [Core], [74], [38], [1,169],
  [Lang.Laws], [562], [839], [22,523],
  [Lang], [317], [536], [12,028],
  [其余], [118], [150], [3,313],
  [Run、Kernel], [0], [0], [0],
  [*合计*], [*1,071*], [*1,563*], [*39,033*],
)

移植到 `SetRel` 的 7 条证明（`galois_rdiv`、`comp_union`、`rdiv_comp`、`modular`、`inl_inr_union`、`rpair_fst_snd`、`graph_recip_graph`）长度基本不变，主要是 `fun a b` 变 `fun (a, b)`、`ext` 变 `Set.ext`（实测）。代价不在单条证明，而在数量。

= 删掉 rel 的 Rel，用 Mathlib 根级 Rel

#tbl(c-rs, (auto, 1fr), ([情形], [probe 结果（实测）]),
  [删掉 `Rel.Core.Rel`], [`namespace Rel.Core` 内、`namespace Rel.Lang` + `open Rel.Core` 内，`Rel α β` 都解析到根级 `Rel`；引理仍可放在 `Rel.Core.Rel.*`],
  [两者并存], [`Ambiguous term Rel`：必须一步换完，没有过渡期],
)

- 代价：`Mathlib.Basic.Rel` 进入 Core 的 import 范围（probe 峰值 RSS 882 MB，对照 859–872 MB）；写成 `Core.Rel α β` 的地方要改名（index 中 1,085 处具名 `Rel`，未区分限定与否）。
- 未验证的风险：运行时类型全名 `Rel.Rel`（见下节）。`Lang` 同时 import Core 与 `Run`，在 `namespace Rel` 内 `Rel A B` 可能有歧义；若是，把运行时类型改名（如 `Rel.Lazy`）。
- 原生代码不受影响：`Rel.Kernel`、`Rel.KernelSpec`、`Rel.Run` 都不 import `Rel.Core`（`import_edge` 实测），precompiled 库不会链接 Mathlib。条件：`Embed.lean`（第 403、695、710、759 行）按名字构造 `LE.le`，不 import Mathlib。

= lazy：实现细节

#tbl(c-run, (auto, auto, 1fr), ([类型], [位置], [是什么]),
  [`Rel.Core.Rel α β`], [`Rel/Core/Rel.lean:15`], [规格：`α → β → Prop`，可以无限],
  [`Rel.Rel A B`], [`Rel/Run/Lang/Lazy.lean:27`], [运行时表示：`tab`（有限表）┃ `lazy (f : Known A B → Rel A B)`（等上下文给出边界再求值，用于 `succ`、`≤`、`⊤`）┃ `bits`（位矩阵）],
)

- 两者靠 `rep` 联系（架构文档 §0）：`rep (lazy f) = R` ⇔ 对任意 `K`、`L`，`rep (f ⟨K, L⟩) = K ≫ R ≫ L`。
- 换成 `SetRel` 只是把 `≫` 写成 `○`；无限关系作为 `Set` 同样成立。函数形式下不变。
- `Run` 不 import Core、不对 Core 关系做逐点应用（实测），所以 lazy、`Known`、kernel 在两种方案下都不动。

= 计划（函数形式，LEAN-FLOAT 已合并 4a79f5d）

每步一个 sonnet worktree，只构建改动的模块，遇到证明失败就停下报告；最后在 main 跑一次 `make check`。节点数为估算（`Rel.Core` 实测 22,429 节点）。

#tbl(c-syn, (auto, 1fr, auto, auto), ([步], [改动], [处数（index）], [节点（估算）]),
  [S0], [`require mathlib`；关 `dupNamespace` linter；axioms gate 允许 `Classical.choice`], [0], [0],
  [S1], [`Rel` 与 9 个运算改为 Mathlib 项的 `abbrev`；删 21 条格/复合引理（风险最大：把 `⊑` 当等式的证明会断）], [171], [−1,500],
  [S2], [`Div.lean` 改到 `GaloisConnection`；删 `Order.lean`、`IsLub`/`IsLeast`], [79], [−3,200],
  [S3], [`Monotonic` → `Monotone`；内联 `lcompLe`], [20], [−100],
  [S4], [删 `le_iff`，三个 worktree 并行], [515], [−2,000],
  [S5a–e], [符号依次换：`⊑`→`≤`；`∩ ∪ 𝟘 ⊤`→`⊓ ⊔ ⊥ ⊤`；`≫`；`°`→`flip`；`𝟙`。串行；`°` 需 lean-refactor 语法树改写（是否已支持未查）], [约 4,550], [0 到 +1,800],
  [S6], [`Rel/Core/Cat.lean`：`Category` 实例], [0], [+150],
  [S7], [文档：CLAUDE.md 记号与代数行、架构文档第 249、352 行及公式、各文件头注释], [—], [—],
  [S8], [`make check`，重建 index], [—], [—],
)

= 拆分与 agent（分支 `mathlib-dedup`，不合并到 master）

- worktree `.claude/worktrees/mathlib-dedup`（手建、locked），从 master 4a79f5d 出发；按推荐答案 R M A E F J 执行。
- 每块一个 agent，串行（每块都改大半文件）；只有 M5 在 lean-refactor 仓库，可并行。
- haiku（`mech`）只跑已定的命令，失败即停；sonnet 可以写证明，证明失败则停下报告。
- 状态截至 2026-12-06：M0 完成 34e5ec6（Mathlib 用本机已编译的 build，未重编，`RelCore` 绿）；M1a、M5 运行中。

#tbl(c-syn, (auto, auto, auto, 1fr, auto), ([块], [模型], [步], [工作], [状态]),
  [M0], [主线程], [S0], [`require mathlib` v4.36.0、`lake update`、关 `dupNamespace`], [完成 34e5ec6],
  [M1a], [sonnet], [S1], [删 `def Rel` 用根级 `Rel`；运算改为 Mathlib 项的 `abbrev`；`le_iff := Iff.rfl`；修断的证明；全量构建], [运行中],
  [M1b], [sonnet], [S1], [写 collapse 表（rel 引理 → Mathlib 引理，逐条 `example` 验证）；列出 `Rel` 上的实例], [等 M1a],
  [M2], [haiku], [S1], [按表逐行 `lean-refactor collapse --apply`], [等 M1b],
  [M3], [sonnet], [S2], [`Div` 改到 `GaloisConnection`；`Along`；删 `Order.lean`], [等 M2],
  [M4], [sonnet], [S3], [`Monotonic` → `Monotone`；内联 `lcompLe`], [等 M3],
  [M5], [sonnet], [工具], [lean-refactor 新命令：删 `Iff.rfl` 引理的 `.1/.2/.mp/.mpr` 包装和 `rw`/`simp` 项（分支 `iff-rfl`）], [运行中],
  [M6], [haiku], [S4], [对 `le_iff` 运行 M5 的命令], [等 M4、M5],
  [M7], [sonnet], [S4], [M6 留下的 `le_iff` 处，然后删 `le_iff`], [等 M6],
  [M8], [haiku], [S5a], [`rename ⊑ ≤`，删 `le`], [等 M7],
  [M9], [haiku], [S5b], [`rename ∩ ⊓`、`∪ ⊔`、`𝟘 ⊥`；具名 `inter/union/zero/top/diff` 换成 Mathlib 名], [等 M8],
  [M10], [haiku], [S5c], [`rename ≫ ∘r`（rel 自己的 `scoped infixr:80`）], [等 M9],
  [M11], [haiku], [S5d], [`notate recip --form "flip $0"`，删 `recip`], [等 M10],
  [M12], [haiku], [S5e], [`𝟙 α` := `@Eq α`，删 `Rel.id`], [等 M11],
  [M13], [haiku], [S6], [`Rel/Core/Cat.lean`：`Category` 实例（Probe.lean 现成文本）], [等 M12],
  [M14], [sonnet], [S7], [CLAUDE.md、架构文档记号说明、文件头注释], [等 M13],
)

- S4 原计划“三个 worktree 并行”改为 M5 + M6 + M7：lean-refactor 没有删 `Iff` 包装的命令，先在工具仓库补上，再由 haiku 运行。
- 分支终点：`lake build RelCore RelKernel RelRun Rel` 绿、`make axioms` 绿；`make check` 和合并由你决定。

= 待定问题（执行中按推荐答案）

#tbl(c-sem, (auto, 1fr, auto), ([问题], [选项], [推荐]),
  [关系的类型], [Q：`SetRel` ┃ R：函数形式], [R],
  [6. rel 的 `Rel`], [L：保留，改 `abbrev` ┃ M：删掉，用根级 `Rel`], [M],
  [1. 复合符号], [A：rel 声明 `scoped infixr " ∘r "` ┃ B：前缀 `Relation.Comp R S` ┃ C：保留 `≫`], [A],
  [2. 单位 `𝟙 α`], [D：`(· = ·)` ┃ E：保留 `𝟙 α` 为 `@Eq α` 记号], [E],
  [3. 换符号范围], [F：只改 Lean 源码 ┃ G：文档与 `.rel` 语法一起改], [F],
  [5. 引入方式], [J：git `v4.36.0` + `cache get` ┃ K：本地路径 `/home/dh/repo/mathlib`], [J],
)

问题 4（`Relator` 是否改写为 `Functor`）已无需回答：`RelCat` 不合用，`Category` 实例自己写。

= 概念层的六块（C1–C6）

上面的块（M0–M14）把 `Rel` 本身换成 Mathlib 的。C1–C6 处理另一层：rel 的 functor、自然变换、bicategory、`List`/`Sum` 上的关系提升，Mathlib 里各有对应概念。分支 `mathlib-dedup` 上每块一个提交。

#card(c-syn, [决定 D：`Relator` / `MonoRelator` 保留])[
  - `Relator`、`MonoRelator` 是 rel 自己的 structure（AOP 书的概念），字段不变，185 处使用点不动。
  - Mathlib 只经桥接 def 到达：`MonoRelator.toPrelax`、`Relator.toStrict`、`laxNat`、`mapAdj`。
  - 桥的方向是 rel → Mathlib：Mathlib 的 `.toFunctor`、`.toOplax`、`.toLax`、`.comp`、`.vcomp` 白拿，rel 的语句不变。
  - 代价：函子定律写两遍（rel 的字段；Mathlib 的经桥得到）。选 B（直接替换）会改 185 处，且 `map_recip` 在 Mathlib 里没有对应。
]

#tbl(c-run, (auto, auto, 1fr, auto), ([块], [提交], [结果], [模块]),
  [C1], [`3d8fae9`], [`RelObj` 是严格 bicategory；`Category RelObj` 由它推出], [`Rel/Core/Cat.lean`（新）],
  [C2], [`ca02a19`], [`MonoRelator.toPrelax`、`Relator.toStrict`；`mapAdj`], [`Rel/Core/RelatorCat.lean`（新）、`Cat.lean`],
  [C3], [`1a167ee`], [`Lang.All2` 删掉，用 `List.Forall₂`], [`Rel/Lang/Den.lean` 及用户],
  [C4], [`12a4ee5`], [simple / entire 的逐点侧写成 `Relator.RightUnique` / `LeftTotal`], [`Laws/Map`、`Laws/AopS2_10`],
  [C5], [`bef7a32`], [三条 lax 定理成为 `Oplax.OplaxTrans`（`laxNat`）], [`RelatorCat.lean`、`Laws/Relator`],
  [C6], [`00e75f3`], [`sumMap` 即 `Sum.LiftRel`；四条应用引理换成 Mathlib 的], [`Core/Relator.lean` 及用户],
)

== C1：`RelObj` 是 bicategory

先跟一个例子。对象取 `ℕ`、`ℤ`，1-cell `R : ℕ ⟶ ℤ` 就是 `Rel ℕ ℤ`：

- 复合 `R ≫ S`（`R : ℕ ⟶ ℤ`，`S : ℤ ⟶ ℚ`）定义上等于 `R ∘r S`，即 `∃ b, R a b ∧ S b c`；文件里的 `example … := rfl` 验证（不是新定义）。
- 2-cell：`h : R ≤ S` 经 `homOfLE h` 成为态射 `R ⟶ S`；反向 `leOfHom`。
- `whiskerLeft R h : R ≫ S ⟶ R ≫ T`：对点 `(a, c)`，见证 `b` 不变，`hS : S b c` 换成 `leOfHom h b c hS : T b c`。
- 其余 12 条一致性（五边形、三角、`whisker_exchange` …）都是 `Subsingleton.elim _ _`：同一对 1-cell 之间至多一个 2-cell。

一般规则：把 `≤` 当作 hom 的态射，范畴论的定律只剩 `Prop`，不再有证明负担。

#tbl(c-sem, (auto, 1fr), ([部分], [内容（`Rel/Core/Cat.lean`）]),
  [对象], [`structure RelObj where of :: carrier : Type u`],
  [`CategoryStruct`], [`Hom X Y := Rel X.carrier Y.carrier`，`id X := @Eq X.carrier`，`comp R S := R ∘r S`],
  [序], [`BooleanAlgebra (X ⟶ Y)` 由 `inferInstanceAs` 搬运一次],
  [`Bicategory`], [`homCategory := Preorder.smallCategory`；`associator`、`leftUnitor`、`rightUnitor` 是 `eqToIso` 套 `Relation.comp_assoc`、`eq_comp`、`comp_eq`],
  [`Bicategory.Strict`], [`id_comp`、`comp_id`、`assoc` 即同三条引理],
  [`Category RelObj`], [`inferInstance`，不另写实例（取代原计划的 M13/S6）],
)

- 为什么对象是 structure，不是 `def RelObj := Type u`：`def` 形式下 `LE (α ⟶ β)` 与 `Category (Rel α β)` 都找不到（实测，probe）。
- 为什么序要搬运一次：实例搜索看 `X ⟶ Y` 的 head `Quiver.Hom`，看不到下面的函数类型；裸 `α → β → Prop` 上会找到 `CategoryTheory.pi`（实测）。所以范畴论的语句一律写在 `X ⟶ Y` 上。
- 为什么不用 `RelCat`：它的 Hom 包一层 structure，没有 `≤`，没有 `Bicategory`。
- 公理：用到 `Classical.choice`（经 `Relation.comp_assoc`），已由决定 D 允许。

== C2：桥接 `MonoRelator`、`Relator`、`mapAdj`

先跟一个例子：`F = listRelator`，`R : ℕ ⟶ ℤ`。

- `obj X := .of (List X.carrier)`，`map R := F.map R`（即 `List.Forall₂ R`）。
- `map₂ h := homOfLE (F.map_mono (leOfHom h))`：`R ≤ S` 推出 `Forall₂ R ≤ Forall₂ S`。
- `map_id`、`map_comp` 是 `Relator` 的字段；Mathlib 的 `map_comp` 方向是 `map (R ≫ S) = map R ≫ map S`，rel 字段是反向，桥里取 `.symm`。
- `map_recip` 没有对应物（Mathlib 没有保逆函子），留在 rel，桥不使用它。

一般规则：

#tbl(c-syn, (auto, auto, 1fr), ([rel], [Mathlib], [桥]),
  [`MonoRelator`（`F`、`map`、`map_mono`）], [`PrelaxFunctor RelObj RelObj`], [`MonoRelator.toPrelax`：`map₂` 是 `map_mono`，两条 `map₂` 定律 `Subsingleton.elim`],
  [`Relator`（再加 `map_id`、`map_comp`、`map_recip`）], [`StrictPseudofunctor RelObj RelObj`], [`Relator.toStrict := .mk'' {toPrelax with map_id, map_comp.symm …}`],
  [`Relator.idR`、`Relator.comp`], [`StrictPseudofunctor.id`、`.comp`], [`F.toStrict.comp G.toStrict`（`example` 验证）],
  [—], [`.toFunctor`、`.toOplax`、`.toLax`], [从 `toStrict` 白拿],
)

`mapAdj`（在 `Cat.lean`）：map = simple + entire，是 bicategory 里的左伴随。

- 例子：`f = graph g`，`g : ℕ → ℤ`。`entire : 𝟙 ≤ f ≫ flip f` 是 `a ↦ (a, g a)` 的见证；`simple : flip f ≫ f ≤ 𝟙` 是：`g a = b`、`g a = b'` 推出 `b = b'`。
- 一般：`mapAdj f entire simple : Bicategory.Adjunction f (flip f)`，`unit := homOfLE entire`，`counit := homOfLE simple`，两个三角 `Subsingleton.elim`。
- 两个半边仍作为假设（不绑成一个 structure）：多数定理只用一半。

== C3：`Lang.All2` → `List.Forall₂`

先跟一个例子：`All2 R [1, 2] [a, b]` 即 `R 1 a ∧ R 2 b`（逐元素关系，等长）。`List.Forall₂ R [1, 2] [a, b]` 是同一个归纳谓词（`nil`、`cons`），199 处使用点改名即可。

#tbl(c-run, (auto, 1fr), ([rel 的], [处理]),
  [`All2`（归纳谓词）], [删，用 `List.Forall₂`],
  [`All2.length_eq`、`.flip`、`.append`、`.append'`、`.of_get`、`.get`], [删，用 Mathlib 的 `Forall₂.length_eq`、`Forall₂.flip`、`List.rel_append`、`forall₂_of_length_eq_of_get`、`Forall₂.get`],
  [`listRelator.map_id`], [`List.forall₂_eq_eq_eq`],
  [`listRelator.map_mono`], [`List.Forall₂.imp`],
  [`All2.comp`], [保留（Mathlib 没有 `Forall₂ (R ∘r S) = Forall₂ R ∘r Forall₂ S`），现名 `List.Forall₂.comp`],
  [`local_iff`、`append_inj`、`snoc_right`、`split_append`、`flatten_map`、`unflatten_trees`、`iff_map`], [保留，现为 `List.Forall₂.*`],
)

- 一般规则：一个归纳谓词与 Mathlib 的同形时，先删定义再看哪些引理 Mathlib 缺；缺的才保留。
- 保留的引理在 `namespace Rel.Lang` 里要写 `_root_.List.Forall₂.x`，否则声明成 `Rel.Lang.List.Forall₂.x`，点记法找不到。
- `Den.lean` 要加 `public import Mathlib.Data.List.Forall2`。
- Mathlib 的 `get` 引理用 `l.get ⟨i, h⟩`，且 `i` 是 strict-implicit；先 `simp` 一次 `List.get_eq_getElem`。

== C4：simple / entire 用 `Relator.RightUnique` / `LeftTotal`

先跟一个例子：`T = graph f`，`T a b ∧ T a b' ⟹ b = b'`。

- 旧：`fun_of_simple (h : T° ≫ T ≤ 𝟙 β) : ∀ a b b', T a b → T a b' → b = b'`，调用 `sf a b b' h h'`。
- 新：`fun_of_simple (h : …) : Relator.RightUnique T`；`RightUnique` 是 `∀ ⦃a b c⦄, r a b → r a c → b = c`，调用 `sf h h'`，三个显式参数消失。
- `LeftTotal r := ∀ a, ∃ b, r a b`，与旧的结论定义上相等，调用处不变。

一般规则：

#tbl(c-sem, (auto, auto, 1fr), ([定理], [Mathlib 侧], [内容]),
  [`fun_of_simple`、`simple_of_fun`], [`Relator.RightUnique`], [`T° ≫ T ≤ 𝟙` ⇔ 右唯一；证明以 `fun ⦃a b b'⦄ …` 开头],
  [`entire_of_dom_eq`、`dom_of_entire`], [`Relator.LeftTotal`], [`𝟙 ∩ R ≫ R° = 𝟙` ⇔ 左全],
)

- 只改这 4 条定理的逐点侧；`simple`、`entire` 的包含式假设（`f° ≫ f ≤ 𝟙`）保持，因为多数定理只用一半，不必绑成 `mapAdj`。
- 名字冲突：rel 有自己的 `Rel.Core.Relator`，在 `Rel.Core` 内写 Mathlib 的要用 `_root_.Relator.RightUnique`。
- 调用点不在 index 列表里的（`MssScan`、`MssShape`、`MssEst`）只在构建时暴露。

== C5：三条 lax 定理即 `OplaxTrans`

先跟一个例子：`listMem X : List X ⟶ X`（"元素属于列表"），`R : α ⟶ β`。

- `listMem_lax` 说 `F(R) ≫ listMem β ≤ listMem α ≫ R`，其中 `F = listRelator`，右边的 `G = idR`。
- 逐点：`F(R) xs ys`、`y ∈ ys` ⟹ 存在 `x ∈ xs` 使 `R x y`（`Forall₂ R` 把每个元素配对）。
- 这正是 Mathlib 的 `Oplax.OplaxTrans.naturality f : F.map f ≫ app b ⟶ app a ≫ G.map f`，方向一致。

一般规则：

- `laxNat F G φ h : Oplax.OplaxTrans F.toStrict.toOplax G.toStrict.toOplax`（`RelatorCat.lean`）。
- 数据 `app X := φ X.carrier`；`naturality R := homOfLE (h R)`；三条一致性 `Subsingleton.elim`。
- 读回：`leOfHom (η.naturality R)`。

#tbl(c-run, (auto, 1fr), ([定理], [现在]),
  [`Lang.listMem_lax`], [`laxNat _ _ (fun X => listMem X) listMem_lax`，手写证明作为 `h`],
  [`Lang.PF.mem_lax`], [`laxNat _ _ (fun X => F.mem X) F.mem_lax`],
  [`Lang.PF.memT_lax`], [`leOfHom ((laxNat (F.relator.comp listRelator) listRelator … ).vcomp listMemTrans).naturality R`：即 `mem` 与 `listMem` 的纵向复合],
)

- 收益：设计文档要的"lax 自然变换的复合"（架构文档第 932 行附近）就是 Mathlib 的 `OplaxTrans.vcomp`；`memT_lax` 成为复合，不再单独证。
- 只有这 3 条是：它们对所有类型、所有关系成立，故是 `RelObj` 上的变换。其余 30 条 lax 命名的定理写在 `Obj.El` 上、只对 `Tm` 可表示的 `R` 成立，不是；`hyloLax` 是 fold 定律。
- 代价：原来的 `Prop` 变成 structure；5 个使用点各加一个 `leOfHom (… .naturality R)`。
- 顺序：在 C3 之后，因为 `listRelator.map` 是 `Forall₂`。

== C6：`sumMap` 即 `Sum.LiftRel`

先跟一个例子：`sumMap R S`，`R : α ⟶ β`，`S : α' ⟶ β'`，对 `inl a`、`inl b`。

- 旧：`sumMap R S = junc (R ≫ inl) (S ≫ inr)`，引理 `sumMap_inl_inl : sumMap R S (inl a) (inl b) ↔ R a b`。
- 新：`Sum.LiftRel R S`，`Sum.liftRel_inl_inl : LiftRel r s (inl a) (inl b) ↔ r a b`，逐字同一个陈述。
- 交叉情形：`sumMap_inl_inr` 即 `Sum.not_liftRel_inl_inr`，`inr_inl` 同。

一般规则：

#tbl(c-sem, (auto, auto, 1fr), ([rel（已删）], [Mathlib], [备注]),
  [`sumMap_inl_inl`、`sumMap_inr_inr`], [`Sum.liftRel_inl_inl`、`liftRel_inr_inr`], [隐式参数名 `r`、`s`：命名参数 `(R := …)` 改 `(r := …)`],
  [`sumMap_inl_inr`、`sumMap_inr_inl`], [`Sum.not_liftRel_inl_inr`、`not_liftRel_inr_inl`], [—],
  [`sumMap` 的单调性], [`Sum.LiftRel.mono`], [`Relator.sum.map_mono`],
  [`Rel.liftRel_id`、`liftRel_comp`、`liftRel_recip`], [（无）], [保留：Mathlib 没有],
)

- `Relator.sum` 的字段证明只改名就过：`map_id` 与 `map_comp` 用保留的三条，`map_mono` 用 `Sum.LiftRel.mono`。
- 没有的：`rprodMap`（75 处）在 Mathlib 只有同类型的 `Prod.RProd`，不换。
- 范围数字（22 + 27 + 19 + 19 处引理、7 个模块、87 处）是计划阶段的 index 计数，合并后未重数。

== 状态与未验证项

#tbl(c-run, (auto, 1fr), ([项], [情况]),
  [构建], [每块在自己的 worktree 里只构建改动的模块；教训记录里 C5、C6 一次构建通过；C3、C4 各记了需要的修补（见各节）],
  [`make check`], [未跑；按流程在分支终点由主线程跑一次],
  [`lake build RelCore` 时间], [C1 前后未测（风险表"import 权重"一行仍开着）],
  [文中的行数、站点数], [来自计划阶段的 index（master 的旧库），不是分支上的重数],
  [`whiskering` 函子 × 变换], [Mathlib `NaturalTransformation/Oplax.lean` 里未找到；`memT_lax` 的第一个因子因此写成显式的 `laxNat (F.relator.comp listRelator) …`],
)
