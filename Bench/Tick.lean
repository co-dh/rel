import Rel.Programs.FrameJoin

/-! REL-TICK-BENCH: seven tick-database queries over a tick table `t : N ⟶ Tick` (key = row index) and a small
    reference table `r : N ⟶ Ref`, one `rel_program` each so `Bench/TickRun.lean` times each `io` alone. Paths are
    relative: the driver (`bench/tick/run.sh`) runs in the data directory (`/data/tmp/rel-tick-bench/<size>`). -/

namespace Bench.Tick

-- the tables: `tick.csv` (exported from the parquet by `bench/tick/export.sh`) written once as the table directory
open Rel.Programs.prelude Rel.Programs.frame in
rel_program tick where
    obj N
    schema Tick = {time : N, sym : N, price : N, size : N}
    schema Ref  = {sym : N, sector : N}
    schema SP   = {sym : N, price : N}
    schema PS   = {price : N, sector : N}
    schema Sums = {sym : N, notional : N, size : N}
    input t : N ⟶ Tick from "tick"
    input r : N ⟶ Ref from "ref"

open Rel.Programs.prelude Rel.Programs.frame in
rel_program tickLoad where
    obj N
    schema Tick = {time : N, sym : N, price : N, size : N}
    schema Ref  = {sym : N, sector : N}
    input c : N ⟶ Tick from csv "tick.csv"
    input d : N ⟶ Ref from csv "ref.csv"
    output c to "tick"
    output d to "ref"

-- projection of two columns
open Rel.Programs.prelude Rel.Programs.frame tick in
rel_program tickProj where
    proj : N ⟶ SP ≜ t ⟨col Tick "sym", col Tick "price"⟩
    test proj = {(0,(0,10)),(1,(1,20)),(2,(0,30))} where t ≜ {(0,(((1,0),10),2)),(1,(((2,1),20),3)),(2,(((3,0),30),4))}
    output proj to "out/proj"

-- where: time in 10:00–11:00 (µs after midnight) and price above 0
open Rel.Programs.prelude Rel.Programs.frame tick in
rel_program tickWhere where
    wh : N ⟶ Tick ≜ filterBy(dom(col Tick "time" dom(<°{(36000000000,∗)}) dom(<{(39600000000,∗)})) dom(col Tick "price" dom(<°{(0,∗)})), t)
    test wh = {(0,(((36000000001,0),10),2)),(1,(((39599999999,0),30),4))} where t ≜ {(0,(((36000000001,0),10),2)),(1,(((1,1),20),3)),(2,(((39599999999,0),30),4)),(3,(((36000000002,1),0),5))}
    output wh to "out/where"

-- pointwise: notional = price × size
open Rel.Programs.prelude Rel.Programs.frame tick in
rel_program tickNotional where
    notional : N ⟶ N ≜ t ⟨col Tick "price", col Tick "size"⟩times
    test notional = {(0,20),(1,60),(2,120)} where t ≜ {(0,(((1,0),10),2)),(1,(((2,1),20),3)),(2,(((3,0),30),4))}
    output notional to "out/notional"

-- last price by sym, groups in first-occurrence order
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup tick in
rel_program tickLast where
    last : N ⟶ SP ≜ aggregate(col Tick "sym", take({(∗,-1)}) at(0) t col Tick "price", t)
    test last = {(0,(0,30)),(1,(1,20))} where t ≜ {(0,(((1,0),10),2)),(1,(((2,1),20),3)),(2,(((3,0),30),4))}
    output last to csv "out/last.csv"

-- by sym: Σ price×size and Σ size (vwap's numerator and denominator)
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup tick in
rel_program tickSums where
    bySym : N ⟶ Sums ≜ aggregate(col Tick "sym", ⟨L(t ⟨col Tick "price", col Tick "size"⟩times) sum, L(t col Tick "size") sum⟩, t) ⟨⟨π₁, π₂ π₁⟩, π₂ π₂⟩
    test bySym = {(0,((0,140),6)),(1,((1,60),3))} where t ≜ {(0,(((1,0),10),2)),(1,(((2,1),20),3)),(2,(((3,0),30),4))}
    output bySym to csv "out/sums.csv"

-- distinct of one column
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup tick in
rel_program tickDistinct where
    dist : N ⟶ N ≜ distinct(t col Tick "sym")
    test dist = {(0,0),(1,1)} where t ≜ {(0,(((1,0),10),2)),(1,(((2,1),20),3)),(2,(((3,0),30),4))}
    output dist to csv "out/distinct.csv"

-- inner join with the reference table on sym
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameJoin tick in
rel_program tickJoin where
    joined : N ⟶ PS ≜ innerJoin(col Tick "sym", col Ref "sym", t, r) ⟨π₁ col Tick "price", π₂ col Ref "sector"⟩
    test joined = {(0,(10,5)),(1,(20,7)),(2,(30,5))} where t ≜ {(0,(((1,0),10),2)),(1,(((2,1),20),3)),(2,(((3,0),30),4))}, r ≜ {(0,(0,5)),(1,(1,7))}
    output joined to "out/join"

-- the answers' row counts and sums, compared against q's (not timed)
open Rel.Programs.prelude Rel.Programs.frame tick tickProj tickWhere tickNotional tickJoin in
rel_program tickCheck where
    schema Chk = {rows : N, total : N}
    cProj : 1 ⟶ Chk ≜ ⟨count(proj), summarize(L(proj col SP "price") sum, proj)⟩
    cWhere : 1 ⟶ Chk ≜ ⟨count(wh), summarize(L(wh col Tick "size") sum, wh)⟩
    cNotional : 1 ⟶ Chk ≜ ⟨count(notional), summarize(L(notional) sum, notional)⟩
    cJoin : 1 ⟶ Chk ≜ ⟨count(joined), summarize(L(joined col PS "sector") sum, joined)⟩
    output cProj to csv "out/proj.chk.csv"
    output cWhere to csv "out/where.chk.csv"
    output cNotional to csv "out/notional.chk.csv"
    output cJoin to csv "out/join.chk.csv"

end Bench.Tick
