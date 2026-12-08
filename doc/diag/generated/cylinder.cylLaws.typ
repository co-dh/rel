#import "../dpanel.typ": *

#set page(width: auto, height: auto, margin: 12pt)
#let sep(s) = align(horizon, text(size: 14pt, s))
#let between(s, r) = align(horizon, stack(dir: ttb, spacing: 4pt, text(size: 14pt, s), text(size: 6pt, r)))
#stack(dir: ltr, spacing: 10pt,
dpanel(3.3, 5.6, 3.75,
  ((2.5, "top", 1.1, none, none), (3.125, "top", "bot", none, none)),
  ((2.2, raw("qFold")), (1.1, raw("est(R)"), black, 2.5)),
  ((2.5, raw("F")), (3.125, raw("F")), (3.75, raw("N"))),
  ((3.125, raw("F")), (3.75, raw("N"))),
  obj: ((2.2, raw("N")), (1.1, raw("N")))),
between("⊑", "qfoldLe"),
dpanel(4.4, 6.23, 4.38,
  ((2.5, 3.3, 1.1, raw("F"), none), (3.125, 3.3, 2.2, raw("F"), none), (3.75, 3.3, "bot", none, none), (2.812, "top", 3.3, none, none), (3.438, "top", 3.3, none, none)),
  ((3.3, raw("genFold"), black, 2.812), (2.2, raw("est(R)"), black, 3.125), (1.1, raw("est(R)"), black, 2.5)),
  ((2.812, raw("F")), (3.438, raw("F")), (4.38, raw("N"))),
  ((3.75, raw("F")), (4.38, raw("N"))),
  obj: ((3.3, raw("N")), (2.2, raw("N")), (1.1, raw("N")))),
between("⊑", "estConcat(R)"),
dpanel(4.4, 6.23, 4.38,
  ((2.812, 2.2, 1.1, raw("F"), none), (2.5, 3.3, 2.2, raw("F"), none), (3.125, 3.3, 2.2, raw("F"), none), (3.75, 3.3, "bot", none, none), (2.812, "top", 3.3, none, none), (3.438, "top", 3.3, none, none)),
  ((3.3, raw("genFold"), black, 2.812), (2.2, raw("concat"), black, 2.5), (1.1, raw("est(R)"), black, 2.812)),
  ((2.812, raw("F")), (3.438, raw("F")), (4.38, raw("N"))),
  ((3.75, raw("F")), (4.38, raw("N"))),
  obj: ((3.3, raw("N")), (2.2, raw("N")), (1.1, raw("N")))),
between("=", "≜ paths"),
dpanel(3.3, 5.6, 3.75,
  ((2.5, 2.2, 1.1, raw("F"), none), (3.125, 2.2, "bot", none, none), (2.5, "top", 2.2, none, none), (3.125, "top", 2.2, none, none)),
  ((2.2, raw("paths"), black, 2.5), (1.1, raw("est(R)"), black, 2.5)),
  ((2.5, raw("F")), (3.125, raw("F")), (3.75, raw("N"))),
  ((3.125, raw("F")), (3.75, raw("N"))),
  obj: ((2.2, raw("N")), (1.1, raw("N")))))
