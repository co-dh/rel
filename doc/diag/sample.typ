#import "dpanel.typ": *

#set page(width: auto, height: auto, margin: 12pt)

#let panels = (dpanel(3.3, 8.17, 6.32,
  ((4.743, 1.1, "bot", none, none), (3.781, "top", 1.1, none, none), (5.055, "top", 1.1, none, none), (5.68, "top", 2.2, none, none)),
  ((2.2, raw("est(R)"), black, 5.68), (1.1, raw("Q"), black, 3.781)),
  ((3.781, raw("F(NA,−)")), (5.055, raw("N")), (5.68, raw("P")), (6.32, raw("TA"))),
  ((4.743, raw("N")), (6.32, raw("TA"))),
  obj: ((2.2, raw("TA")), (1.1, raw("TA")))),)
#let pic = panels.at(0)
#pic
