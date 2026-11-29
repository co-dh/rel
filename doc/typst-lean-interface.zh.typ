// palette: one colour per layer, as doc/rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")   // syntax
#let c-sem = rgb("#7a3e9d")   // semantics
#let c-run = rgb("#2e7d4f")   // run-time / compiler
#let c-rs  = rgb("#b5541c")   // Rust
#let ink   = rgb("#222831")

#set document(title: "Typst 与 Lean 的接口")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); Typst 与 Lean 的接口 #h(1fr) base f6e43d3 · 2026-11-29 ],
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
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[Typst 与 Lean 的接口] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[TYPST-IF：图从 Lean 到 typst，引用从 typst 回到 Lean；rel 自己做，不依赖 freyd] \
  #v(2pt) #text(9pt, fill: gray)[base f6e43d3 · 2026-11-29 · 设计，待审；未动代码]
]
#v(6pt)

= 一个例子走完两个方向

```
Lean → typst   theorem cylLaws (Rel/Programs/Cylinder.lean:168, 3 步 calc)
               → #rel_diagram Rel.Programs.cylinder.cylLaws            (test/Diagrams.lean)
               → doc/diag/generated/Rel.Programs.cylinder.cylLaws.json  (4 个 panel 的拓扑 + 3 个 step)
               → #lean-diagram("Rel.Programs.cylinder.cylLaws")          (doc/*.zh.typ，typst 排版并画)

typst → Lean   #lean("Rel.Programs.cylinder.proof.cylLaws", "3f997843")  (doc/*.zh.typ)
               → typst query … "<lean-cite>"                             (typst 自己读出每个引用)
               → 与 decl_info(name, stmt_key) 连接                        (.lake/build/refactor-index.db)
               → key 不同或名字不存在：gate cites 失败，打印当前 key 和当前 statement
```

规则：越过边界的只有两种数据。Lean 写一个 JSON 文件，内容是图的拓扑；typst 写一个 `(name, key)` 引用。
坐标、路径、typst 代码都不越过边界。

= 现状（base f6e43d3）

#tbl(c-rs, (auto, 1fr, auto), ([缺陷], [具体的值], [位置]),
  [路径写在 Lean 里], [生成文件第一行是 `#import "../dpanel.typ": *`；单独渲染要 sed 成 `/doc/diag/dpanel.typ` 并加 `--root`], [`Emit.lean:359-364` `fileHead` `fileOf`],
  [坐标在 Lean 里算], [`dpanel(3.3, 5.6, 3.75, ((2.5, "top", 1.1, …` 的每个数来自 `DX = 0.625`、`DY = 1.1`、`LCW`；`DY` 在 `dpanel.typ:36` 又写了一次。改列距要重建 Lean], [`Panel.lean:18-34`，`Emit.lean:69-146` `columns`、`174-190` `spreadEdge`、`203-357` `panelCode`],
  [页面与版式在 Lean 里], [`#set page(…)`、`#let between(s, r) = …`、`#stack(…)` 是 Lean 字符串], [`Export.lean:48-50`],
  [输出路径是命令的参数], [`#rel_diagram C to "doc/diag/generated/…"`：相对 cwd，elaboration 时写文件], [`Export.lean:29-51`],
  [生成文件不在任何 gate 里], [`test/DiagCylLaws.lean` 不属于任何 lib，`Makefile` 不提它；程序改了，文件不变，`make check` 仍通过], [`test/DiagCylLaws.lean`],
  [没有回到 Lean 的引用], [note 里只有反引号里的名字；rel 的生成文件也没有 `nat:` 行（`Walk` 从不设 `Row.nat`，与任务说明不同）], [`Walk.lean:75-89` `beadOf`],
)

= 问题 1：什么越过边界

== 三个候选，用同一条规则检验

规则（任务给的）：改画法不重建 Lean，改语义不改 typst。

#tbl(c-syn, (auto, auto, auto, auto, 1fr), ([候选], [改 DX 要重建 Lean？], [文件里有路径？], [diff 稳定？], [结论]),
  [A 生成 typst 代码（现状）], [要], [有 `#import`], [浮点数随布局常数变], [不满足],
  [B JSON，带坐标], [要：`x` 仍由 `columns` 算], [无], [同 A], [只解决路径],
  [*C JSON，只有拓扑*], [不要：文件里没有数], [无], [只有名字、下标、标签], [*推荐*],
)

- 推荐 C。理由：A、B 的每个数都由 `DX` `DY` `LCW` 算出，所以画法的改动必然经过 Lean；C 的文件里没有由画法决定的值。
- 代价：`Emit.lean` 的布局（约 290 行）移到 typst。这是移动，不是第二份：移完后 Lean 侧的 `columns` `spreadEdge`
  `panelCode` 和 `Panel.lean:18-57` 的几何常数删除。
- 附带的好处：标签宽度现在是估计（`LCW × 字符数`）；在 typst 里用 `measure` 得到真实宽度。

== 文件格式

一个定理一个文件，文件名是 Lean 全名：`doc/diag/generated/<program>.<theorem>.json`。

```
{ "v": 1,
  "lean":  "Rel.Programs.cylinder.cylLaws",          // rel_program 的定理
  "proof": "Rel.Programs.cylinder.proof.cylLaws",    // kernel 检查过的常量（Embed.lean:716 的命名）
  "panels": [ { "otop": "N", "obot": "N", "top": [0, 1], "bot": [1],
                "lanes": [ { "label": "F", "born": -1, "dies": 1, "conv": [] }, … ],
                "rows":  [ { "shape": {"text": "qFold"}, "arms": [], "legs": [], "obj": "N",
                             "over": [], "unit": false, "nat": null, "natLean": [] }, … ] }, … ],
  "steps":  [ { "rel": "⊑", "why": "thm",    "text": "qfoldLe",      "lean": "Rel.Programs.cylinder.proof.qfoldLe" },
              { "rel": "⊑", "why": "thm",    "text": "estConcat(R)", "lean": "Rel.Programs.cylinder.proof.estConcat" },
              { "rel": "=", "why": "unfold", "text": "paths",        "lean": "Rel.Programs.cylinder.paths" } ] }
```

#tbl(c-syn, (auto, 1fr), ([字段], [内容与来源]),
  [`v`], [格式版本。typst 库读到别的版本就报错，并给出重新生成的命令 `make diagrams-write`],
  [`panels`], [`Diagram`（`Panel.lean:171-182`）的拓扑字段，一个 calc 行一个；`panels.len() = steps.len() + 1`],
  [`lanes[i]`], [`Lane`（`Panel.lean:116-126`）去掉 `x` `pad`；`wire` 写成它的标签 `Wire.label`；`born = -1` 是上边，`dies = rows.len()` 是下边],
  [`rows[i].shape`], [`Lbl` 树（`Panel.lean:68-77`）：`text` `sub` `frac` `seq` `delim` `unit`。typst 决定怎样排（现在的 `Lbl.typst`，`Emit.lean:45-53`）],
  [`rows[i].nat`], [`null` 或 `Mark.key` 的六个词（`Panel.lean:143-146`）；typst 决定每个词画什么（现在的 `Mark.ink`）。`natLean` 是它依据的声明全名。
   两个字段现在总是 `null` 和 `[]`：rel 的 walk 还不找自然性（items.json 的 9.9b follow-up），本设计只留位置],
  [`steps[i]`], [两个 panel 之间的关系与理由：`Why`（`Syntax.lean:648-650`）。`lean` 是全名：`Why.thm` 的 `c`，为 `none` 时是 `<program>.proof.<n>`；写之前用 `env.contains` 检查，不存在就报错],
)

- 生成的文件里的引用只有全名，没有 key：文件每次由环境重新生成，它是否过期由 gate `diagrams` 判定（见 §4）。
  elaboration 时也读不到 key：索引在 build 之后才建。
- JSON 由一个手写的 `Diagram.toJson` 给出，不用 `deriving ToJson`：derive 会把将来加进结构的布局字段一起写出去。

== 两侧各自拥有什么

#tbl(c-run, (auto, 1fr, 1fr), ([], [Lean（Rel/Diag/）], [typst（doc/diag/）]),
  [拥有], [哪些 bead、哪些 lane、谁生谁死、上下边的次序；对象与标签（树）；关系 `⊑` `=`；理由的文字与全名；mark 的词], [列与行的位置、间距、panel 的框；标签的排版与宽度；每个 mark 的墨迹；颜色、字体；panel 之间的排列；页面],
  [文件], [`Panel.lean`（模型）、`Walk.lean`、`Json.lean`（新）、`Export.lean`], [`dpanel.typ`（不变）、`layout.typ`（新：拓扑 → `dpanel` 的参数）、`lean.typ`（新：`lean-diagram`、`lean`）],
  [改动的例子], [新的 `Tm` 节点怎样读成 bead：只改 `Walk.lean`，重新生成 JSON，typst 不动], [列距、mark 的形状、step 的理由放在哪：只改 `.typ`，JSON 不变，Lean 不重建],
)

== note 怎样按名字放一张图

```
#import "diag/lean.typ": lean-diagram, lean          // doc/ 下的 note；没有 --root，没有 sed
#lean-diagram("Rel.Programs.cylinder.cylLaws")
```

- `lean.typ` 里写 `json("generated/" + name + ".json")`。typst 的路径相对于写这个调用的文件（`doc/diag/lean.typ`），
  不相对于 note，所以 note 在哪一层都不用改路径。已用 typst 0.14.2 试过。
- 生成的文件是纯数据，没有 `#import`，所以没有路径要改。
- 名字不存在：`json` 报 file not found 并给出路径；这个错误也使 gate `cites` 失败（它对每个 note 运行 typst）。

= 问题 2：typst 怎样引用 Lean

== 引用的形式与 key

```
#lean("Rel.Programs.cylinder.proof.cylLaws", "3f997843")     // 显示名字，并放下 metadata((name:, key:)) <lean-cite>
```

- key 是索引的 `decl_info.stmt_key` 的低 32 位，8 位十六进制：`printf('%08x', stmt_key & 4294967295)`。
- rel 不自己算 key，只读索引。理由：`statementKey` 是 lean-refactor 的私有函数（`LeanRefactor/OleanRows.lean`），
  在 rel 里再写一份会与索引不一致；`Makefile` 的 `noreduce` `panic` 已经这样读索引。
- key 固定的是什么：定理是它的类型（statement）；定义是类型加值。所以 note 里的断言引用定理
  （`…proof.cylLaws`，或 `Rel.Lang.*` 的律）；引用 `rel_program` 的定义时，生成的 body 一变 key 就变。
  已查：`…proof.cylLaws` 的类型用到 71 个常量，没有一个在 `Rel.Programs.*` 下（没有编号的 `c.tN`），
  所以程序别处的改动不动它的 key。
- 名字改了而 statement 没变：key 不变。gate 用 key 在索引里找到新名字并打印，作者只改名字。
- 引用是结构化的 `(name, key)`，不是 freyd 的 `lean:…@key` 字符串：typst 自己读出来（`typst query`），没有正则。
- 作者怎样得到 key：先写 `#lean("…", "")`，运行 `make cites`，错误信息给出当前 key 和 statement。

== gate `cites`：过期的引用

义务是每个 note 里的每个引用（不是索引的行）：删掉索引里的一行会使它失败。

```
cites: index
  对 doc/ 下每个 .typ：  typst query <note> "<lean-cite>" --field value > $(T)/cites/<note>.json
  sqlite3 -readonly $(DB)：
    select c.value ->> 'name', c.value ->> 'key',
           (select group_concat(printf('%08x', i.stmt_key & 4294967295)) from decl_info i
             where i.name = c.value ->> 'name' and i.internal = 0)
    from json_each(readfile('$(T)/cites/<note>.json')) c
    where not exists (select 1 from decl_info i where i.name = c.value ->> 'name' and i.internal = 0
                        and printf('%08x', i.stmt_key & 4294967295) = c.value ->> 'key')
  有行就失败，每行打印：note、name、引用的 key、当前 key；再各查一次打印当前 statement
  （rel_program 生成的声明在索引里没有源文本，为空）和 stmt_key 相同的声明（改名的去向）。
  not exists 而不是 left join：decl_info 的主键是 (name, module)，同名的行有 7 组（Rel.Lang.junc_inl 两行），
  left join 会把 key 不同的那一行报成失败。这条查询已对现在的索引试过。
```

== gate `diagrams`：生成文件与程序不一致

```
diagrams: build
  rm -rf $(T)/diagrams; mkdir -p $(T)/diagrams                    # 上一次运行留下的文件不能算数
  REL_DIAG_OUT=$(T)/diagrams  lake lean test/Diagrams.lean        # 每个 #rel_diagram 写一个 JSON
  diff -r $(T)/diagrams doc/diag/generated                        # 两个方向：内容不同、缺文件、多文件都失败
  typst compile doc/diag/layout-test.typ                          # 布局的 assert（原 EmitTest.lean 的值）
make diagrams-write：同一次运行，REL_DIAG_OUT=doc/diag/generated
```

- 图的清单是 `test/Diagrams.lean` 里的 `#rel_diagram C` 行（没有路径参数）。删一行，`doc/diag/generated` 多出一个文件，
  `diff -r` 失败；程序改了，内容不同，失败。
- 输出目录只由 `REL_DIAG_OUT` 给，没设就报错并给出 `make diagrams-write`。gate 与真正的导出是同一条命令。
- 在库外用 `lake lean` 运行，与 `allcov`（`test/AllCovered.lean`）相同：写文件是副作用，lake 重放日志时不会重写。

== 放进 `make check`，不变慢

#tbl(c-run, (auto, auto, auto, 1fr), ([gate], [前提], [测得], [说明]),
  [`cites`], [`index`（已有）], [最大的 note `rel-architecture.zh.typ`：`typst query` 0.83 s；`doc/` 下 10 个 `.typ` 全部跑一遍合计 2.9 s，都能编译；sqlite 毫秒级], [放在 `noreduce` 之后。只读索引与 `doc/`，不触发任何 Lean 构建],
  [`diagrams`], [`build`（已有）], [只 import：0.7 s；加 cylLaws 一张图：2.6 s（多出的 1.9 s 是 `Embed.reread` 读一个程序）], [放在 `allcov` 之后。每多一个程序约 2 s],
)

- 预算：两个 gate 各 10 s。`GATE` 已经打印每个 gate 的用时。
- `diagrams` 超过 10 s 时再加 `UNCHANGED`/`PASSED`（`Makefile` 已有的宏），输入是 `test/Diagrams.lean`、它 import 的模块的
  `.trace`、`Rel/Diag` 的 olean 和 `doc/diag/generated`。现在一张图不需要，所以不加。
- worktree 的 agent 不运行这两个 gate（`main-only`）；改了 `Rel/Diag`、`test/Diagrams.lean`
  或清单里某个程序的 calc 的 agent 运行 `make diagrams-write` 并提交 JSON。漏了的，主线的 `diagrams` 失败并打印这条命令。

= 与 `rel-architecture.zh.typ` 的关系

- 架构文档没有提 `Rel/Diag` 和 `doc/diag`。本设计不改它的任何一条，只加：§分层的表加一行
  `Rel/Diag/`（lib `Rel`，模型 + walk + JSON），§Gate 的列表加 `diagrams` 和 `cites`。
- 「depend on nothing outside the Lean toolchain」：图的两侧都在 rel 里。`cites` 读 lean-refactor 的索引，
  与现有的 `index` `noreduce` `panic` gate 相同，不是新的依赖。

= 实施计划

每一项一个 agent，按顺序；P3c、P3d 是仅有的不是机械改动的两项。`Lane.pad` 没有任何地方设它（索引 `use_site`：只有 `columns`
读），所以 JSON 不写它不影响逐字节比较。

#tbl(c-syn, (auto, auto, 1fr, 1fr), ([项], [模型], [文件与锚点], [做什么；完成的判据]),
  [P1 JSON], [sonnet], [新 `Rel/Diag/Json.lean`；读 `Panel.lean:61-182`（`Wire` `Lbl` `Conv` `Lane` `Cut` `Mark` `Row` `Diagram`）], [`Lbl.toJson`、`Diagram.toJson`，字段如 §3.2，不写 `x` `pad` `src` `tgt`；`JsonTest.lean` 里用 `EmitTest.lean:6-9` 的 `step1` 写一个 `#guard`],
  [P2 导出], [sonnet], [`Export.lean:12-51`（`Why.text`、`panelOf`、`#rel_diagram`）；`Embed.lean:716`（proof 常量的命名）；`test/DiagCylLaws.lean` 改名为 `test/Diagrams.lean`], [`#rel_diagram C`：去掉 `to path`，写 `$REL_DIAG_OUT/<C>.json`（`v` `lean` `proof` `panels` `steps`），`unfold n` 的全名是 `sc.progs`（自己的程序在前，再是它读的程序，`Walk.lean:37-48` `declared` 的次序）里第一个有 `.defn n` 的程序名加 `n`；每个 `lean` 名字用 `env.contains` 检查；判据：生成 `Rel.Programs.cylinder.cylLaws.json`，4 个 panel、3 个 step],
  [P3a 固定现有输出], [sonnet], [`EmitTest.lean`（加 `#guard`）；`Emit.lean:203-357` `panelCode`], [cylLaws 没有 `conv`、unit、mark。为这三条路径各手写一个 `Diagram`，把 `panelCode` 现在的输出记进 `#guard`，并同时写出它们的 JSON 与期望的 `dpanel` 文本到 `doc/diag/golden/`；P3c、P3d 对着它比],
  [P3b 标签与入口], [sonnet], [新 `doc/diag/lean.typ`、`doc/diag/layout.typ`；移植 `Emit.lean:17-58`（`Lbl.bare` `norm` `typst`、`Mark.ink`）、`Export.lean:48-50`（`between`、`stack`）], [`lean-diagram(name)` 读 JSON、检查 `v`、排 panel 与 step；标签树 → content。判据：`layout-test.typ` 里每种 `Lbl` 一个 `assert.eq`],
  [P3c 列], [opus], [`doc/diag/layout.typ`；移植 `Panel.lean:18-57`（常数、`roundTo`、`num`）、`Emit.lean:69-146` `columns`、`150-190`（frame、`heldLanes`、`spreadEdge`）], [拓扑 → 每个 lane 的 `x`。判据：对 golden 里每个 JSON，`x` 与期望文本里的列相同（`assert.eq`）],
  [P3d `dpanel` 参数], [opus], [`doc/diag/layout.typ`；移植 `Emit.lean:197-357`（`pairUp`、`panelCode`）], [判据：cylLaws 的 SVG 与现有 `doc/diag/generated/cylinder.cylLaws.typ` 渲染的 SVG 逐字节相同；golden 的三个也相同。不改用 `measure`（那会改变图，另开一项）],
  [P4 删 Lean 布局], [sonnet], [`Emit.lean`、`EmitTest.lean` 整个文件；`Panel.lean:18-57`；`Lane.x` `Lane.pad`（`Panel.lean:123-124`）；`doc/diag/generated/cylinder.cylLaws.typ`], [P3 判据通过后删除；先用索引 `use_site` 查每个名字没有别的使用者；判据：`lake build Rel.Diag.Export Rel.Diag.JsonTest Rel.Diag.WalkTest` 通过],
  [P5 gate `diagrams`], [sonnet], [`Makefile:36` `GATES_LIST`（在 `allcov` 后加 `diagrams`）、`:59` `allcov` 规则之后加两条规则], [`diagrams` 与 `diagrams-write`，如 §4.3；判据：删掉一个 JSON、改一个 JSON、多放一个 JSON、删掉一行 `#rel_diagram`，四次都失败],
  [P6 引用与 gate `cites`], [sonnet], [`doc/diag/lean.typ`（加 `lean(name, key)`）；`Makefile:36`（在 `noreduce` 后加 `cites`）、`:186` `noreduce` 规则之后加规则], [SQL 如 §4.2；判据：key 写错、名字写错各失败一次，信息里有当前 key 与 statement],
  [P7 第一次使用], [sonnet], [`doc/rel-architecture.zh.typ:663-678`（§分层、§Gate）；`doc/rel-aop-companion.zh.typ`], [架构文档加 §5 说的一行和两个 gate 名；companion 里放 `#lean-diagram("Rel.Programs.cylinder.cylLaws")` 和一个 `#lean(…)`，重新编译 PDF],
)

= 没有定的点

- *P3c、P3d 的大小*：布局移到 typst 是这个设计里唯一有风险的部分（290 行 Lean 变成没有类型的 typst 脚本，靠 SVG 逐字节比较与
  `assert` 保证）。如果不接受，退路是候选 B（JSON 带坐标）：路径与 gate 两个缺陷照样解决，但「改画法不重建 Lean」不成立。
- *图的清单*：现在是 `test/Diagrams.lean` 里手写的行。items.json 的 9.9b follow-up 要「每个有 calc 的定理一张图」；
  那时清单应由 `Expand.relRegistry` 枚举，每个程序约 2 s 的 `reread` 需要先分进程或加 `UNCHANGED`，本设计没有做。
- *提交的 PDF 是否过期*（`doc/*.zh.pdf` 对它的 `.typ`）不在这两个 gate 里。
