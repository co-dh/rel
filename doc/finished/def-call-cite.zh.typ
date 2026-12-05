// palette: one colour per layer, as doc/rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "定义的调用与引用")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); 定义的调用与引用 #h(1fr) master f789405 · 2026-12-01 ],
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

#import "../tbl.typ": tbl, soft
#let card(color, title, body) = block(width: 100%, fill: soft(color), stroke: (left: 3pt + color),
  inset: 9pt, radius: (right: 4pt))[#text(weight: "bold", fill: color, font: "Noto Sans CJK SC", title) \ #body]

#align(center)[
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[定义的调用与引用] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[`N(S) ≜ list(S)` 的调用为什么配不上陈述在 `list` 上的引理，以及改哪里] \
  #v(2pt) #text(9pt, fill: gray)[master f789405 · 2026-12-01 · 设计，待审 · TYVAR 第 2 步的前置；不含代码改动]
]
#v(6pt)

全文用同一个例子：`Rel/Programs/CylinderList.lean:22` 的 `N(S : A ⟶ B) : N(A) ⟶ N(B) ≜ list(S)`，用在 `N(R S)` 上。

```
N(R)     ↦  list(var 0)                                  // 实参是变量：今天已经是体本身（callOf，Elab.lean:1891）
N(R S)   ↦  (call [2] `N none [] (list(var 2))) · (R S)   // 实参不是变量：call 节点，体读变量 2，实参绑在 2 上
⟦(call [k] c cv os b) · x⟧ρ = ⟦b⟧(args [k] [⟦x⟧ρ])       // Den.lean:989、1000；c cv os 不进含义
```

第二行是 `#check cylinderList.proof.nComp` 打印出的项（`/data/tmp/defcall/Probe.lean`）。同一个定义的两次使用得到两种项，
引理只能照其中一种陈述。

= 问题：一个原因，四个症状

原因：实参不是变量时，使用处的项是 call 节点，而引理陈述在体（`list` 即行 `mapRow`）上；两者含义相等、语法不同。

#tbl(c-sem, (auto, 1.25fr, 1fr), ([症状], [今天的事实], [位置]),
  [a `by` 引用不成立], [`by lemma` 用 `Term.elabTermEnsuringType`：只有 defeq 与合一，不走 `calcMatch`。
    TYVAR 第 2 步的程序（`/data/tmp/tyvar/CylList.p2wip`）在未改的 master 上第一条错误就是 `Type mismatch`（`/data/tmp/job/lean-CylP2.log`），目标的项里是 `(call [1] N …) · τ`：
    `trans` 的体写了 `N(τ)`，引理手写的体（`transCall`）是 `list(τ)`],
    [`Embed.lean:787–788`],
  [b 无实参的 calc 引用不成立], [整步匹配在 `subst = false` 时只试 defeq；展开 call 的 `denRules` 只在 `subst = true` 时用],
    [`Embed.lean:429`、`709–711`],
  [c `⊑` 不能穿过 call], [`Tm.pol` 对 `.arg f x` 要求 `f.spinePol`，它只认行（`.prim`），call 为 `false`：
    `N(P(est R) est R) ⊑ N(union est R)` 里的洞在 `N(·)` 的实参中，`lawInContext` 以「negative or mixed sign」拒绝；
    写 `list(·)` 时 `mapRow` 是 `mono` 行，通过。p2wip 把 `pEst(R)` 换成了 `nMono(…)`，应是为此（推断，未单独运行）],
    [`Tm.lean:401`、`408–411`；`Embed.lean:598`],
  [d 引理带着含义之外的 binder], [为了配上 call，引理把它原样写出并对 `{k c cv os}` 全称量化（`nComp_den`、`pCall`、`transCall`、
    `upCall B os`，index 里陈述直接含 `Tm.call` 的引理 17 条，另有经 `pCall` 等间接写出的）；这些 binder 只能由语法合一赋值],
    [`EstPoly.lean:563–590`、`34`、`197`；`Cylinder.lean:403`],
)

反例补丁 `/data/tmp/tyvar/part2-sonnet.patch` 逐个症状打补丁，四处做法都源于 d：

- 「同类的第一个未赋值 binder」配对：`by` 路径没有规定引理的 binder 与目标的 binder 谁对谁，只好搜索。
- 给 `Name` `Nat` `List Obj` 的剩余元变量填默认值：按含义匹配后 `c cv os` 不再出现在等式里，没有东西能确定它们。
- `head!`：遍历引理用到的 `Tm` 值定义（`pCall` …）以便展开，是 d 的手写体带来的。
- 重置 heartbeat：`simp` 展开整条陈述的 `Tm.den`，比语法比较贵得多。

= call 节点是做什么用的

#tbl(c-run, (auto, 1.4fr, 1fr), ([用途], [事实], [位置]),
  [实参只算一次], [`Tm.gen` 对带实参的 call 是 `b.code (Code.args η ks xs ds)`：体的代码在每个使用处各生成一次，实参先算好再绑到 `ks`。
    即 call 是 `let`，不是「编译一次的函数」],
    [`TmGen.lean:432–434`、`445`；架构 §1「开项…每次绑定只算一次」],
  [闭值的共享槽], [零元 call `call [] c …` 且 `c.slot?`：整个程序算一次，从表里读],
    [`TmGen.lean:433`；`EmitC.lean:2384–2386`],
  [含义], [无：`⟦call⟧` 就是体的含义，`c cv os` 不参与],
    [`Den.lean:988`、`1000`],
)

所以：带实参的 call 只在「体把某个参数读了不止一次」时才省下计算。`N(S) ≜ list(S)` 把 `S` 读一次，call 什么也没省，
却换来上一节的四个症状。已有的四处同理不留 call：实参全是变量（`Elab.lean:1889–1892`，注释「copying it recomputes nothing」）、
导出的 relator `NE(𝟙,R)`（`pfRelator`，`Elab.lean:1845`，`PF.map` 直接展开成构造子）、有 fused 行的 prelude 定义（`useDef`，
`Expand.lean:72–77`，换成 `.prim`）、`build` 的 `.call` 分支里四种「常量不适用于这次调用」（`Elab.lean:3236–3247`，`return ← build δ q`）。

= 两个设计

#tbl(c-syn, (auto, 1fr, 1fr), ([], [(I) 在 elaboration 时展开], [(II) 匹配时展开]),
  [规则], [使用处的项就是展开（体里的参数换成实参），不建 call 节点],
    [引用成立 ⇔ 引理的结论与目标经 `Tm.den` 的定义等式（`Den.lean:963–1004`，`denRules`）化到同一个 `Core.Rel` 表达式；
     引理的显式 binder 按位置对应目标的 binder（`ρ` 对 `ρ`，第 i 个前提对第 i 个 `if`），不搜索；
     证明项 `Eq.mpr (目标的化简) (Eq.mp (引理的化简) lemma)` 交 `addDecl`，由 kernel 检查],
  [a `by`], [语法相同，`elabTermEnsuringType` 照旧], [`Embed.lean:787–788` 换成按位置配对 + `calcMatch`],
  [b 无实参引用], [语法相同，defeq 照旧], [`Embed.lean:709–711` 补一遍 `subst = true`],
  [c `⊑` 穿过定义], [项里是 `list(·)`，`Tm.pol` 照旧通过],
    [仍是 call，仍被拒绝：要扩 `Tm.pol` `spinePol`（`Tm.lean:386–411`）并重证 `Tm.den_mono`（`Den.lean:1591`），是新的 Lean 证明],
  [d 多余的 binder], [引理陈述在体上，没有 `{k c cv os}`],
    [化简后 `c cv os` 不出现，匹配确定不了它们：要么 call 形状的引理全部改述成无 call，要么填任意值（补丁的做法；证明仍被 kernel 接受，但选值的代码没有依据）],
  [匹配器], [不改], [改三处，另加 `Tm.pol` 的证明],
  [代价], [被展开的定义上、陈述成 call 形状的引理要改述（见 §5 第 3 步）], [每条引用多一次整条陈述的 `simp`],
)

(II) 作为规则是站得住的（`calcMatch` 的 `subst = true` 一支今天就是它），但它只治 a、b；c 要新证明，d 留着。
(I) 一次去掉四个症状，匹配器不动。*推荐 (I)*，范围见下一节。

= 推荐：读参数至多一次的定义，使用处就是展开

#card(c-syn, [规则 L])[带参数的定义、以及 `where x ≜ e` 的名字 `x`（同一个 `callOf`，`Elab.lean:2150–2154`），一次使用建成 call 节点，当且仅当体把某个参数读了不止一次；否则使用处的项是展开。
  「读的次数」在建好的体（`Tm`）上数：参数变量 `k` 的每个 `var k` 记 1，位于 `fold` `foldr` `μ` `ν` `hylo` 之下的记 2
  （这些节点每轮读一次它的部分）。零元定义不受影响（它的 call 是共享槽）。]

- 理由与 `callOf` 已有的那条相同：复制不会重算任何东西。它不是「体是一个 prim 调用」这样的形状判断：
  `M(S) ≜ list(list(S))`（n 元组的 n 元组）同样展开，`P(S) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°` 读 `S` 两次，仍是 call。
- 运行的项与陈述的项仍是同一个 `Tm`（不为陈述另建一份），所以定理说的还是运行的那个项，没有新的缺口。
- 为什么不对「只为含义而建的项」（`St.den`，`Expand.lean:790`）全部展开：所有 call 形状的引理要同时改述；而且运行的项与陈述的项不再相同，
  二者之间要补一条 `⟦展开⟧ = ⟦call⟧` 的定理（需要 `Tm` 上的代换与代换引理，index 里今天没有 `Tm.subst`）。
- 为什么不只做 alias（体恰是一行作用在全部参数上）：改动更小，但它按形状判断，下一个线性的定义（`M`、`_⊕_`）又要改一次。

`N(R S)` 在规则 L 下的项是 `list(R S)`，与今天写 `list(R S)` 得到的项逐字相同，所以 CylinderList 里引用 `transLax_den`
`movesLaxP_den` `zipFLax_den` `setifyLaxP_den` 与 `Fcomp` `pEst` 的各行在把 `list` 改写成 `N` 之后不需要任何别的改动。

== 项里不再有这个 call，失去什么

#tbl(c-run, (auto, 1.6fr), ([方面], [结论]),
  [codegen 的共享], [无：带实参的 call 本来就在每个使用处生成体的代码（`TmGen.lean:445`）；实参按规则 L 只被读一次。少一次 `Code.args` 绑定],
  [plan（`relc plan`）], [少一层 `argB` 的参数绑定（`EmitC.lean:2387`）；有线性定义的程序，`TestCompile` 的 pin 会变，按惯例由 master 的 compile-diff 重新 pin],
  [打印], [`print` `test` 打印的是值，不是项；`certify` 的错误里 `ppExpr` 出的项变短],
  [错误信息], [展开由 `build δ alt` 建，与已有的四种回退同一条路，位置是体自己的位置（引入的定义经 `q.at p` 落在使用处）；没有新的信息路径],
  [项的大小与 elaboration 时间], [体在每个使用处复制一份（今天带实参的 call 也把体内联在项里，见 §0 打印出的 `call [2] N … (list(var 2))`）；
    引入的定义是否以常量引用体未核实，清扫时比较各模块的编译时间，变慢的列进交接（变慢的改动不合并）],
  [项的相等（`Expand.lean:1358–1359`）], [call 按名字比较、不看体；展开后按结构比较，更严格，不会把不同的体判成相同],
  [`relatorLaws`], [不受影响：它按语法读程序的 `Expr`（`Expand.lean:914`），不读 `Tm`],
  [`≜ N` 步], [两边成为同一个项，`Meta.isDefEq` 即 `rfl`（`Embed.lean:656`）],
  [REL-INFO 的名字索引], [`Tm` 从来不是名字的索引：变量实参的使用、导出的 relator、有 fused 行的定义今天就不在项里留名字。
    REL-INFO 必须在名字解析处登记（`Parse.lean:147`、`209`、`246`，`s.used` 已在那里记下解析到的常量），带上 token 的范围；本设计不改变这一点],
)

= 改动点

#tbl(c-syn, (auto, auto, 1.6fr), ([步], [位置], [改动]),
  [1], [`Rel/Run/Lang/Elab.lean:2974–2980`（`Tm.reads` 旁）],
    [新函数 `Tm.uses (k : Nat) : Tm A B → Nat`：`var k` 记 1；`fold` `foldr` `mu` `nu` `hylo` 之下的读数乘 2；绑定同一个 `k` 的节点之下为 0；
     call 的体不进入、它的实参进入（与 `Tm.reads` 相同的遍历）],
  [2a], [`Elab.lean:3268–3278`（`build` 的 `.callE`）],
    [`build δ' od`/`cl` 得到体 `t` 之后：`if ks.all (t.uses · ≤ 1) then return ← build δ alt`，否则照旧 `callNode`],
  [2b], [`Elab.lean:3233–3251`（`build` 的 `.call`）],
    [在已有的四个 `return ← build δ q` 之后加第五个：`xs` 非空，且 `ks` 的最后 `xs.length` 个（`Once.binds`，`Elab.lean:613–614`：先 universe 后参数）
     在 `t.2.2` 中都 `uses ≤ 1`],
  [3], [`Rel/Lang/Laws/EstPoly.lean:563–590`],
    [删 `Tm.fCall_den`；`nComp_den` `nConv_den` `nId_den` 的左边改为 `mapRow.arg (…)`（去掉 `{k c cv os}`），证明去掉 `rw [Tm.fCall_den]` 一步；
     文件头注释 `558–561` 随之改。其它因规则 L 而不再匹配的引理按 §7 第 4 步找出并同样改述],
  [4], [`doc/rel-architecture.zh.typ:99`、`179–182`], [在「定义的实参…经 `call`/`arg` 绑定」处加上规则 L 一句；`Elab.lean:518–531` 两个 `Pre` 构造子的文档同步],
  [不改], [`Rel/Run/Lang/Embed.lean`], [`calcMatch` `certifyCalc` `certify` 一行不动；反例补丁整个不合入],
)

= 测试（`Rel/Lang/TestFixObj.lean`，接在 `objRelator` 之后，第 148 行后）

```
theorem Tm.meetLe_den (ρ : Val) :
    Core.Rel.le (Tm.den ρ ((Tm.var 0 : Tm A B).meet (Tm.var 1))) (Tm.den ρ (Tm.var 0 : Tm A B))

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program defCallCite where
    obj N(A) = [A]
    N(S : A ⟶ B) : N(A) ⟶ N(B) ≜ list(S)
    theorem nComp(R : A ⟶ B, S : B ⟶ D) : N(R S) = N(R) N(S) by Rel.Lang.Tm.nComp_den
    theorem nMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then N(R) ⊑ N(S) by Rel.Lang.Tm.nMono_den
    theorem nConv(R : A ⟶ B) : N(R°) = N(R)° by Rel.Lang.Tm.nConv_den
    theorem nId : N(𝟙) = 𝟙 by Rel.Lang.Tm.nId_den
    theorem nFuse(R : A ⟶ B, S : B ⟶ D) : N(R) N(S) = N(R S) by Rel.Lang.Tm.Fcomp_den   -- a
    theorem meetLe(R : A ⟶ B, S : A ⟶ B) : R ∩ S ⊑ R by Rel.Lang.TestFixObj.Tm.meetLe_den
    theorem nUnder(R : A ⟶ B, S : A ⟶ B) : N(R ∩ S) ⊑ N(R) := calc   -- c
      N(R ∩ S)
        ⊑ := meetLe(R, S)
      N(R)
    theorem nStep(R : A ⟶ B, S : B ⟶ D) : N(R) N(S) = N(R S) := calc   -- b
      N(R) N(S)
        = := Fcomp
      N(R S)
```

- 今天（按 §1 预期，实现者先在未改的树上确认）：`nFuse` 报 `Type mismatch`（`N(R S)` 是 call），`nUnder` 报「negative or mixed sign」，`nStep` 报 defeq 不成立。改后三行都通过。
- 拒绝的一例，带 `#guard_msgs`：`Sq(S : A ⟶ A) : A ⟶ A ≜ S S` 读 `S` 两次，仍是 call；
  `theorem sqUnder(R, S) : Sq(R ∩ S) ⊑ Sq(R) := calc … ⊑ := meetLe(R, S) …` 仍以「negative or mixed sign」被拒绝，pin 住这条消息。
- `Tm.uses` 的三个 `#guard`：`list(var 2)` 中 2 的读数是 1；`pBody (var 2) (var 2)` 是 2；`fold e (var 2)` 是 2。

= 给实现者（opus）的 brief

+ 读本文 §4–§6 与 `Elab.lean:1883–1905`、`3231–3278`。不改 `Embed.lean`。不用 `sorry`、不抬 `maxHeartbeats`。
+ 做 §5 的步 1、2a，建 `Rel.Run.Lang.Elab` 与它的测试；加 §6 的 `Tm.uses` 的 `#guard`。提交。
+ 做步 3 中 `N` 的四条引理，建 `Rel.Lang.Laws.EstPoly`、`Rel.Programs.CylinderList`、`Rel.Lang.TestFixObj`（含 §6 的新程序）。提交。
+ 做步 2b。然后由实现者自己在 worktree 里做一次清扫（`Elab` 的改动使下游全部重编，所以是一个后台 `cap` 任务，不是逐个前台命令；
  步 2a 一项就已经改变每个本程序内的使用，所以清扫不能省）。要建的模块从 index 取，不凭文件名：
  - 全部程序模块（`Rel.Programs.*`）；
  - 用到 `Rel.Lang.Tm.call` 的模块（index 今天 35 个：手写 call 形状的引理、其前提钉住 call 的体的引理如 `corCall_den` 的 `ht`、
    钉住项形状的测试如 `GenSoundTest` `TestFixCata`）；
  - 程序之外引用 `Rel.Programs.%.proof.%` 的 Lean 模块（index 今天 1 个：`Rel.Lang.PrefixCata`，第 23、201–207、230 行）。
  把失败的行列成表。属于「线性定义（含 `where` 名字）的 call 形状陈述」的：
  把引理改述在体上（去掉 call 与 `{k c cv os}`，证明里去掉展开 call 的那一步），不改程序、不改匹配器。
  候选（陈述里含 `Tm.call` 的引理）：`oplusCall_den`（`PreludeOplus.lean:19`）、`corCall_den` 等（`AopA6_6e_Quicksort.lean:34–185`）、
  `cfilterCall_iff` `condCall_iff` 等（`AopA1_7_Pointfree.lean:87–265`）、`allCall_ldiv_den` `anyCall_pullCall_den`（`Along.lean:147–172`）、
  `cutCall_den`（`PreludeTakeDrop.lean:216`）；`permCall_den` `fold1Call_den` 的参数在 `fold` 之下，按规则 L 仍是 call，不应失败。
+ `build δ alt` 报错时错误照原文传出，不回退成 call（展开就是调用的含义，架构 §1）；已有程序因此不能建的，不改程序，列进交接。
  展开后 `test` 行的值变了：停下，把那一行与两个值写进交接。
+ 步 4 的文档两处。每步跑 pointfree、decode、listban、axioms 四个便宜的 gate；`TestCompile` 与 `make check` 留给 master。
+ 交接：各步的 sha、改述的引理清单、pin 变了的程序清单。

= 待 owner 裁定

- 展开的范围，二选一：*A*（推荐）规则 L，读参数至多一次的定义都展开，运行的项也随之变，改述的引理数要到 §7 第 4 步才量得出；
  *B* 只展开 alias（体恰是一行作用在全部参数上），只动 `N` 的四条引理，但下一个线性定义要再改一次。
- 实测与预测：实测的只有两件，`nComp` 的项是 call（`#check`），p2wip 在未改的 master 上第一条错误是 `Type mismatch`。
  症状 b、c 与规则 L 的波及范围是读代码得出的预测。
- 未核实、由 §7 第 4 步的构建回答的两点：规则 L 在别的程序上打断多少条引理；`fold` 之下的读是否真的每轮重算（本文按「是」保守计 2，
  若「否」可以放宽，不影响 `N`）。
