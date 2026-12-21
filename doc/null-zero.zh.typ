// palette: one colour per layer, as doc/rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink   = rgb("#222831")

#set document(title: "null = 残差 0")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); null = 残差 0 #h(1fr) 2026-12-05 ],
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
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[null = 残差 0] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[`1+atom` 的带内 null：判 null 只与 0 比较，与宽度无关] \
  #v(2pt) #text(9pt, fill: gray)[2026-12-05]
]
#v(6pt)

全文用同一块作例子，记号：块基 `f`、宽度 `w`、残差 `r`、值 `v = f + r`、行掩码 `m = [r ≠ 0]`（0 或 1）。

```
三行：100, null, 105
f = 99, w = 3, 带标志    r = 001  000  110    null = 0
```

= 编码：null = 残差 0

- `1+t` 是一列 `Opt t n`。每个 foR 块是（块基，宽度，残差）；宽度字节第 7 位是块的 null 标志（`Column.nulAt`、Rust `NUL_FLAG`）。
- 读端的定义是 `Column.foRNul`，写出端的定义是 `Coc.nulBlock`。gather、scatter 把标志当第二列带着走。

#tbl(c-run, (auto, 1fr, 1fr), ([问题], [决定], [理由 / 例]),
  [null 码], [带标志的块里残差 `0` 是 null], [判 null 是 `r == 0`，不含 `w`],
  [块基], [带标志的块恒取 `f = min − 1`（`min` 是非 null 值的最小者）；值的残差 `r = v − f ≥ 1`],
    [解码是 `v = f + r`，与无 null 的块同一条。例：`min = 100` → `f = 99`，`105` 存 `110`],
  [`Int64.minValue`], [可空列不含非 null 的字 `2^63`（即 `Int64.minValue`，`Enc.NoMin`）：写出端（`wordsOpt`、`kscan` 的 `noMin`、CSV 读入）遇到它返回错误],
    [块基只有 `min − 1` 一条规则，写出端不需要知道列的类型最小值],
  [宽度], [`w = widthFor(max − f)`],
    [带标志的块即 `widthFor(max − min + 1)`。例：值 `100..163` 加 null：`f = 99`，`r = 1..64`，`w = 7`],
  [null 标志], [每块一位，只有含 null 的块带],
    [去掉标志则每块都要让出残差 0：无 null 的常量块不能是 `w = 0`，同一段字节按 `Arr` 读和按 `Opt` 读得到不同的值。有标志则字节自己说明含义],
  [无 null 的块], [`f = min`、`w = widthFor(max − min)`、无标志，残差 0 是值 `min`], [可空性零代价；`Arr t n` 就是"没有带标志的块"],
  [`w = 0` 的块], [带标志：全 null（没有值）；不带标志：常量 `min`],
    [只有一个不同值加 null 的块是 `w = 1`：`1` 是值、`0` 是 null，就是一张"非 null"位图],
  [缓存], [`maxv` 是非 null 最大值，`bsum` 不计 null；块基是值的下界，带标志时 `min = f + 1`], [按块跳过的谓词只用界],
)

- 这个编码的性质：
  - 清零的残差就是全 null 列（`tot(R)` 的 scatter 目标）。
  - 块内残差的无符号序就是和的次序 `inl < inr`（null 最前）。
  - 同块基加宽 `w → w'` 是零扩展，null 仍是 0。

= 判 null

- 规则：行 `i` 是 null ⇔ 块带标志 ∧ `r == 0`。例：`r = 001 000 110` → `0 1 0`。
- Lean：`Column.foRNul` 是标志与 `r == 0` 的合取。`foRNuls`、`foROpt`、`hasNul`、`Op.null`、`kscan` 的 seed 都经它读。
- Rust：`Coc::is_nul` 是 `nul(b) && res(b, j) == 0`；`scan.rs` 的 `Col::nuls` 与"第一个 null 行"对带标志的块逐残差与 0 比，
  所有宽度走同一支；`Coc::nuls` 随 `is_nul`。

= 编码上的运算

== 语义（先定，再谈 kernel）

- 二元算术 `plus minus times div mod` 在 `1+V` 上是 `V` 上动词的 `1+(−)` 提升：任一操作数是 null，结果是 null。
- 比较与二元 `max` `min` 不传播，按和的次序 `inl < inr`（null 小于每个值）。`max(null, 5) = 5`，`min(null, 5) = null`。见文末。
- fold（分段 `scan` 的 `sums prds mins maxs fills`）跳过 null（q 的 `sum`），不传播。
- 聚合同 q（owner 决定 O，2026-12-21）：`sum = catMaybes ≫ sum`，全 null 得 0；`sums` 把 null 当 0；`avg` `min` `max` 跳过 null，
  全 null 得 null；`count` 不变，计入 null。非 null 值的整数溢出仍报错并指出行（决定 L）。

== "0 × x = 0" 在哪里成立

#card(c-sem, [结论])[
  值是 `v = f + r`，不是 `r`。残差 0 的吸收性只在*不动块基的线性运算*里直接可用；两列相乘时块基不为 0，不成立。\
  - 成立：列乘正常数。`3 × (99 + r) = 297 + 3r`：`f' = 297`，`r' = 3r = 3, 0, 18` → 300, null, 315。null 自动保持。
  - 不成立一：两列相乘。另一列 `f₂ = 9`、`r₂ = 1, 3, 0`（10, 12, null）。`v₁v₂ = f₁f₂ + f₁r₂ + f₂r₁ + r₁r₂`；第 2 行 `r₁ = 0`，
    余下 `f₁r₂ = 297 ≠ 0`，不加掩码就读成一个值。只有 `f₁ = f₂ = 0` 时 `r' = r₁r₂`，才是"0 乘任何数得 0"。
  - 不成立二：乘常数 0。`0 × 105` 是*值* 0，不是 null；残差全乘成 0 会把三行都读成 null。正确结果是 `f' = −1`、`r' = m = 1, 0, 1`。
  - 加法：0 对加法是单位元，不是吸收元。`r₁ + r₂ = 2, 3, 6` 配 `f' = 108` 读成 110, 111, 114；后两行应为 null。必须乘掩码：`2, 0, 0`。
  真正的收益是掩码本身便宜：`m = [r ≠ 0]`，每块同一条比较，不含 `w`，无标志的块整条掩码路径不走。]

== 每个运算的块内规则

两列时下标 1、2；无标志的块 `m` 恒为 1（它的残差 0 是值）。表中的 `f'` 是块内计算用的基，只需小于每个非 null 结果；
写出端按结果重新取块基（带标志的块 `min − 1`）与宽度。
没有残差闭式的运算（`×`、`div`、`mod`）在寄存器里按行算 `f + r`，再乘掩码，不物化解码列。

#tbl(c-sem, (auto, auto, 1fr), ([运算], [null 是否自动], [块内规则 / 例]),
  [`x + c`、`x − c`（标量）], [自动], [`f' = f ± c`，残差不读不写。`+ 5`：`f' = 104`，`r` 不变],
  [`c · x`，`c > 0`], [自动], [`f' = c·f`，`r' = c·r`。溢出规则同 `stepCols`],
  [`c · x`，`c ≤ 0`；取负], [掩码], [`c = 0`：`f' = −1`，`r' = m`。`c < 0`：`f' = c·(f + R) − 1`，`r' = m·(c·(r − R) + 1)`，`R = maxv − f`],
  [`x + y`], [掩码], [`f' = f₁ + f₂`，`r' = m₁m₂·(r₁ + r₂)`。例：`f' = 108`，`r' = 2, 0, 0` → 110, null, null],
  [`x − y`], [掩码], [`f' = f₁ − f₂ − R₂`，`r' = m₁m₂·(r₁ − r₂ + R₂)`，`R₂ = maxv₂ − f₂`（保证 `r' ≥ 1`）],
  [`x · y`], [掩码], [`r' = m₁m₂·((f₁ + r₁)(f₂ + r₂) − f')`。第 1 行：`100·10 − 891 = 109`],
  [`div`、`mod`], [掩码], [同上，掩码再乘 `[v₂ ≠ 0]`（除以 0 得 null，q 的规则）],
  [`x < c`、`x ≤ c`（标量）], [自动], [每块阈值 `t = max(c − f, 1)`，无符号比 `r < t`；null 是 0 所以总成立。`x < 103`：`t = 4` → 是, 是, 否；`x < 50`：`t = 1` → 只有 null],
  [`x = c`（标量）], [自动], [`r == c − f`；`c ≤ f` 的块整块跳过，所以 `c − f ≥ 1`，不会配到 null],
  [`x < y`、`=`（两列）], [掩码], [比 `(m₁, v₁)` 与 `(m₂, v₂)` 的字典序；同块基的两块直接比残差],
  [fold `sum`], [自动], [`Σv = f·k + Σr`，`k = popcount(m)`；null 行给 `Σr` 加 0。例：`Σr = 7`，`k = 2` → `2·99 + 7 = 205`],
  [fold `max`], [自动], [`f + max r`；`max r = 0` ⇔ 全 null ⇔ 结果 null。例：`max r = 6` → 105],
  [fold `min`], [一次减法], [对 `r − 1`（无符号回绕，null 变成最大）取 `min` 再加 1。例：`0, 2^64−1, 5` → `0` → `r = 1` → 100],
  [fold `prd`、`fills`], [掩码], [`m = 0` 的行跳过],
  [二元 `max` `min`], [掩码], [`max`：`(m, v)` 字典序取大；`min` 取小],
  [stream `first`、concat 重定基], [同基自动；换基掩码], [同 `f`：残差零扩展到 `w'`。换成 `f'`：`r' = m·(r + f − f')`。无标志块并入带标志块：`f' ≤ min − 1`，`r' = r + f − f'`],
  [`gather`、`scatter` 的 `last`], [掩码], [按源块 `r' = m·(r + f_src − f_out)`，一遍完成；null 随残差走，Rust 不需要第二遍取标志。`fill` 的格是值],
  [`inl°`、`inr°`、`null`], [—], [带标志的块按 `r ≠ 0` / `r == 0` 取行；无标志的块整块留下 / 整块丢掉],
  [`asc`、`seen`], [—], [用 `nulCodes` 的两列（跨块的块基不同，不能只比残差）],
)

= 二元 `max` `min` 与 null

按和的次序，同 q 的 `|` `&`：`max(null, 5) = 5`，`min(null, 5) = null`。理由：null 小于每个值，`max` `min` 由次序定义。
