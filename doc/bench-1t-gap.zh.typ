#import "tbl.typ": tbl, soft

#let c-syn = rgb("#2f5d9e")
#let c-sem = rgb("#7a3e9d")
#let c-run = rgb("#2e7d4f")
#let c-rs  = rgb("#b5541c")
#let ink = rgb("#222831")

#set document(title: "rel 对 q：单线程差距")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); rel 对 q：单线程差距 #h(1fr) master 81f567a · 2026-12-11 ],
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
  #text(18pt, weight: "bold", font: "Noto Sans CJK SC")[rel 对 q：单线程差距] \
  #text(9pt, fill: gray)[实测，hot，n = 1e8 · 数据：`/data/tmp/KBENCH/logs`、`/data/tmp/KMOVE/handoff.md`]
]

= 比 q 慢的格（HEAD，1 线程）

48 格中 41 格 rel 快于 q；下表是其余 7 格。时间为中位数 ms。

#tbl(c-syn, (auto, auto, auto, auto, 1fr, auto), ([格], [rel], [q], [rel/q], [原因], [修复]),
  [Bid_Size bitrows], [1448], [111], [13.0], [先解码整列，再逐行取位], [KC-BITROWS：136 ms（1.22）],
  [Bid_Price gather_sorted], [249], [59], [4.2], [q 拷原始 long；rel 解码块、取行、再编码], [KMOVE],
  [Bid_Price gather_random], [1211], [329], [3.7], [同上，另加随机访问压缩块], [KMOVE],
  [Bid_Price scatter], [966], [482], [2.0], [每行中间数据 10 B，q 为 8 B；V 遍占 37–40%], [KMOVE],
  [Bid_Price ks_sum], [96], [56], [1.73], [f64 转换不向量化；每值算 base + step·r（读代码推断）], [KSUM：−15%],
  [Time ks_mul3], [91], [53], [1.71], [乘法改变块的 foR 参数，逐行重算（读代码推断）], [KMUL],
  [Time ks_sum], [95], [62], [1.53], [Time 块宽，残差解包开销大（读代码推断）], [KSUM],
)

- q 在这几格也不到带宽：q ks_sum 读 800 MB 用 56 ms，约 14 GB/s；单线程读带宽 57.7 GB/s。差的是每值的计算量，不是读的字节数（rel 读压缩数据，字节更少）。
- 标"读代码推断"的三格待合并后 `perf record -g` 确认。

= 搬移类运算（KMOVE 第 3 轮，1 线程与 10 线程）

时间为中位数 s；q 24T 作上界引用。

#tbl(c-sem, (1fr, auto, auto, auto, auto), ([格], [rel 1T], [rel T=10], [q 1T], [q 24T]),
  [Bid_Size gather_random], [0.361], [0.166], [0.334], [0.146],
  [Bid_Size gather_sorted], [0.123], [0.030], [0.058], [0.055],
  [Bid_Size scatter], [0.677], [0.198], [0.382], [0.393],
  [Time gather_random], [0.441], [0.208], [0.347], [–],
  [Time gather_sorted], [0.220], [0.060], [–], [–],
  [Time scatter], [0.865], [0.251], [–], [–],
  [Bid_Price scatter，n = 2^24], [0.0924], [0.0310], [–], [–],
  [COMP-RANGE 无序 scatter，2^24 格、2^23 行], [0.0582], [0.0192], [–], [–],
)

- 1T 仍超 q 1.5 倍：Bid_Size gather_sorted（2.1）、Bid_Size scatter（1.8）、Bid_Price scatter（约 2）。T=10 下三格都快于 q 24T。
- scatter 的 u32 偏移（每行 10 → 12 B）：1T 只快 4–5%，T=10 无收益，收益来自分组变少而非偏移变宽；不采用。
- gather_sorted 合并 min/max 与打包：perf 显示上限 2.7–3.5%，低于噪声；时间在取行循环（26–36%）和残差解码（20–28%）。
