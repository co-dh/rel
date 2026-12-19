module

public import Rel.Lang.RelCompile
public import Rel.Lang.TestFrameApp
public import Rel.Programs.FrameJoinCalc.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Lang.TestFrameApp
public meta import Rel.Programs.FrameJoinCalc.Compile

@[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
namespace Rel.Lang.TestFrameApp

#rel_compile prog from Rel.Lang.TestFrameApp

-- kept rows 0 2 3 4 6: A 100+200, B 150, C 300+100
#guard (prog.bySym₁.map Tab.toList).toOption == some [(K.A, (300, 2)), (K.B, (150, 1)), (K.C, (400, 2))]
-- prices 21.5 (row 4), 20.25 (row 1)
#guard (prog.top2₁.map Tab.toList).toOption == some [(0, ((((K.B, 19738), 5), 21.5), 150)), (1, ((((K.B, 19737), 2), 20.25), 50))]
-- rows 3–6 are after 2024.01.15; per day 100+50+200, 300+150, 50+100; trades per day 3, 2, 2
#guard (prog.late₁.map Tab.toList).toOption == some [(0, ((((K.C, 19738), 3), 7.75), 300)),
  (1, ((((K.B, 19738), 5), 21.5), 150)), (2, ((((K.A, 19739), 5), 12.5), 50)), (3, ((((K.C, 19739), 6), 8.25), 100))]
#guard (prog.perDay₁.map Tab.toList).toOption == some [(19737, 350), (19738, 450), (19739, 150)]
#guard (prog.perDayN₁.map Tab.toList).toOption == some [(19737, 3), (19738, 2), (19739, 2)]
-- the trades of A and B in position order, each with its sym's one venue
#guard (prog.tradeVenue₁.map fun t => t.toList.map fun (i, kn, v) => (i, kn, String.ofList (v.map fun c => Char.ofNat c.toNat))).toOption ==
  some [(0, (K.A, 1), "NY"), (1, (K.B, 2), "LN, main"), (2, (K.A, 3), "NY"), (3, (K.B, 5), "LN, main"), (4, (K.A, 5), "NY")]
-- A at 1 → q0 (9); B at 2 → q1 (19); A at 3 → q2, q3 tie, the later q3 (11); C none (null, read as 0);
-- B at 5 → q4 (20); A at 5 → q3 (11)
#guard (prog.withBid₁.map Tab.toList).toOption == some [(0, (((K.A, 1), 10.5), 9)), (1, (((K.B, 2), 20.25), 19)),
  (2, (((K.A, 3), 11.5), 11)), (3, (((K.C, 3), 7.75), 0)), (4, (((K.B, 5), 21.5), 20)), (5, (((K.A, 5), 12.5), 11)),
  (6, (((K.C, 6), 8.25), 0))]
#guard (prog.bidNulls₁.map Tab.toList).toOption == some [((), 2)]
-- px · 5 · 7 ·: 3 nulls; fills 5 at row 2, 7 at row 4, the leading null stays (read as 0)
#guard (prog.markNulls₁.map Tab.toList).toOption == some [((), 3)]
#guard (prog.filled₁.map Tab.toList).toOption == some [(0, (K.A, 0)), (1, (K.B, 5)), (2, (K.C, 5)), (3, (K.A, 7)), (4, (K.B, 7))]
-- A rows 0 2 5: 100 300 350; B rows 1 4: 50 200; C rows 3 6: 300 400
#guard (prog.cumSize₁.map Tab.toList).toOption ==
  some [(0, (K.A, 100)), (1, (K.B, 50)), (2, (K.A, 300)), (3, (K.C, 300)), (4, (K.B, 200)), (5, (K.A, 350)), (6, (K.C, 400))]
-- A 3 trades × 4 quotes, B 2 × 2, C 2 once each: 18 rows, 2 of them null (C's rows 3, 6)
#guard (prog.ljCount₁.map Tab.toList).toOption == some [((), 18)]
#guard (prog.unquoted₁.map Tab.toList).toOption == some [((), 2)]
#guard (prog.unquotedRows₁.map Tab.toList).toOption == some [(0, (K.C, 3)), (1, (K.C, 6))]


end Rel.Lang.TestFrameApp
