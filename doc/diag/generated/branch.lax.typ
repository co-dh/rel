#import "../dpanel.typ": *

#set page(width: auto, height: auto, margin: 12pt)
#let sep(s) = align(horizon, text(size: 14pt, s))
#let between(s, r) = align(horizon, stack(dir: ttb, spacing: 4pt, text(size: 14pt, s), text(size: 6pt, r)))
#stack(dir: ltr, spacing: 10pt,
dpanel(3.3, 5.6, 3.75,
  ((2.5, 1.1, "bot", none, none), (3.125, 1.1, "bot", none, none), (2.812, "top", 1.1, none, none)),
  ((2.2, raw("S")), (1.1, raw("moves"), black, 2.812, 2.812, "pass")),
  ((2.812, raw("F")), (3.75, raw("α"))),
  ((2.5, raw("F")), (3.125, raw("F")), (3.75, raw("β"))),
  obj: ((2.2, raw("β")), (1.1, raw("β")))),
between("⊑", "movesLax(S)"),
dpanel(3.3, 5.6, 3.75,
  ((2.5, 2.2, "bot", none, none), (3.125, 2.2, "bot", none, none), (2.812, "top", 2.2, none, none)),
  ((2.2, raw("moves"), black, 2.812, 2.812, "pass"), (1.1, raw("S"))),
  ((2.812, raw("F")), (3.75, raw("α"))),
  ((2.5, raw("F")), (3.125, raw("F")), (3.75, raw("β"))),
  obj: ((2.2, raw("α")), (1.1, raw("β")))))
