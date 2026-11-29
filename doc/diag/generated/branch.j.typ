#import "../dpanel.typ": *

#set page(width: auto, height: auto, margin: 12pt)
#let sep(s) = align(horizon, text(size: 14pt, s))
#let between(s, r) = align(horizon, stack(dir: ttb, spacing: 4pt, text(size: 14pt, s), text(size: 6pt, r)))
#stack(dir: ltr, spacing: 10pt,
dpanel(3.3, 5.38, 3.53,
  ((2.762, "top", 2.2, none, none),),
  ((2.2, raw("Rj"), black, 2.762), (1.1, raw("R"))),
  ((2.762, raw("N+−")), (3.53, raw("N"))),
  ((3.53, raw("N")),),
  obj: ((2.2, raw("N")), (1.1, raw("N")))),
between("=", "≜ Rj"),
box(stroke: (dash: "dashed", paint: gray), inset: 4pt, stack(dir: ltr, spacing: 8pt,
dpanel(3.3, 3.73, 1.88,
  (),
  ((2.2, raw("R")), (1.1, raw("R"))),
  ((1.88, raw("N")),),
  ((1.88, raw("N")),),
  obj: ((2.2, raw("N")), (1.1, raw("N")))),
sep("+"),
dpanel(3.3, 3.73, 1.88,
  (),
  ((2.2, raw("S")), (1.1, raw("R"))),
  ((1.88, raw("N")),),
  ((1.88, raw("N")),),
  obj: ((2.2, raw("N")), (1.1, raw("N")))))))
