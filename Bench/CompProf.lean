import Rel.Run.Comp

open Rel Rel.Kernel Rel.Verify

/-! FUSE-COMP: `≫` at `n` rows a side (FUSED-MEASURE's inputs: P : a → b, Q : b → c, b over n/2 values), and its
stages, timed cold (1st call) and hot (best of the rest). The op is `FC_OP`, `n` is `FC_N`, the block bound `FC_BOUND`. -/

namespace FuseComp

def encBytes : Enc → Nat
  | .foR md pk => md.size + pk.size
  | _ => 0

def gen (n : USize) (d : UInt64) (off : UInt64) : Except String (Arr .i64 n) := do
  colArr .mix n .pos (← shiftCol n off) .i64 .i64 [] [(.and, d - 1)]

def tabOf (n : USize) (dk dv : UInt64) (off : UInt64) : Except String (Tab .long .long) := do
  pure ⟨n, ← gen n dk off, ← gen n dv (off + 1)⟩

def tb (t : Tab .long .long) : Nat := encBytes t.key.enc + encBytes t.val.enc

def ioE {α} (e : Except String α) : IO α := match e with | .ok a => pure a | .error s => throw (IO.userError s)

def timeN (reps : Nat) (act : Nat → IO Nat) : IO (Nat × Nat × Nat) := do
  let mut cold := 0; let mut hot := 1000000000000; let mut out := 0
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    out ← act i
    let t1 ← IO.monoNanosNow
    if i == 0 then cold := t1 - t0 else hot := min hot (t1 - t0)
  pure (cold, hot, out)

/-- `compExpand R S mk x` without its last `canon`: the pairs it expands. -/
def pairsOf (R S : Tab .long .long) (mk : Enc) (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) :
    Except String (Tab .long .long) := do
  let (N, p, g, f, K, cR, cS, _) := x
  let (T, Q, u) ← expand N (← colMap .mul N mk (← kgather N g K cS))
  let s0 ← kgather N g K (← colMap .add K f cR)
  let iR ← kgather T Q N p
  let pq ← kgather T (← colMap .add T (← kgather T Q N s0) u) N p
  let iS ← colMap .first T pq pq .i64 .i64 [] [(.add, 0 - R.n.toUInt64)]
  pure ⟨T, ← ValsB.gather T iR R.key, ← ValsB.gather T iS S.val⟩

def run : IO Unit := do
  let op := (← IO.getEnv "FC_OP").getD "comp"
  let num := fun (v d : String) => do
    let s := (← IO.getEnv v).getD d
    match s.toNat? with | some k => pure k | none => throw (IO.userError s!"{v}={s} is not a natural number")
  -- 2^20 by default so `make bench` stays light; the 2^24 profile passes FC_N=16777216 (/data/tmp/FUSE-COMP/run.sh)
  let nn ← num "FC_N" "1048576"
  let reps ← num "FC_REPS" "4"
  let bound ← num "FC_BOUND" (toString Tab.blockRows)
  let n := nn.toUSize
  let p2 := fun (x : Nat) => (Nat.nextPowerOfTwo x).toUInt64
  let P ← ioE (tabOf n (p2 nn) (p2 (nn / 2)) 7)
  let Q ← ioE (tabOf n (p2 (nn / 2)) (p2 nn) 300)
  let ms := fun (a b : Nat) => (b - a) / 1000000
  let (cold, hot, out) ← match op with
  | "comp" => timeN reps fun _ => do let t ← ioE (Tab.compWith bound P Q); pure (tb t)
  | "one" => timeN reps fun _ => do let t ← ioE (Tab.compOne P Q); pure (tb t)
  | "chk" => do
      -- `compWith bound` against `compOne`, word for word
      let same := fun (e f : Enc) => match e, f with
        | .foR a b, .foR c d => a == c && b == d | .pos, .pos => true | _, _ => false
      let t ← ioE (Tab.compWith bound P Q); let s ← ioE (Tab.compOne P Q)
      IO.println s!"CHK rows {t.n} {s.n} key {same t.key.enc s.key.enc} val {same t.val.enc s.val.enc}"
      pure (0, 0, 0)
  | "groups" => timeN reps fun _ => do let (_, _, _, _, K, _, _, _) ← ioE (Tab.compGroups P Q); pure K.toNat
  | "pairs" => timeN reps fun _ => do
      let x ← ioE (Tab.compGroups P Q); pure (tb (← ioE (pairsOf P Q (← ioE (Tab.compMask P.n x)) x)))
  | "pcanon" | "pasc2" => do
      -- the expansion built once, outside the timing: its `canon`, or the 2-column `kasc` that starts it
      let x ← ioE (Tab.compGroups P Q)
      let X ← ioE (pairsOf P Q (← ioE (Tab.compMask P.n x)) x)
      if op == "pcanon" then timeN reps fun _ => do let t ← ioE X.canon; pure (tb t)
      else timeN reps fun _ => do
        let (_, q) ← ioE (kasc X.n [(.atom .i64, X.key.enc), (.atom .i64, X.val.enc)]); pure (encBytes q)
  | "blk" => do
      -- `comp`'s blocked path step by step, after one warm call: `compGroups`, `compCuts`, per block its mask and
      -- `compExpand`, then `concats` and the last `canon`
      let _ ← ioE (Tab.compWith bound P Q)
      let t0 ← IO.monoNanosNow
      let x ← ioE (Tab.compGroups P Q)
      let t1 ← IO.monoNanosNow
      let some (nb, bid) ← ioE (Tab.compCuts bound P x) | throw (IO.userError "blk: one block")
      let t2 ← IO.monoNanosNow
      let N := x.1
      let c ← ioE (bid.clampShift (nb - 1).toUInt64 0)
      let bq ← ioE (kgather N x.2.1 N (← ioE (kscatter .last P.n .pos c.enc N nb.toUInt64)))
      let t3 ← IO.monoNanosNow
      IO.println s!"BLK groups={ms t0 t1} cuts={ms t1 t2} rowblocks={ms t2 t3} blocks={nb}"
      let mut bs : Array (Tab .long .long) := #[]
      for j in [0:nb] do
        let a ← IO.monoNanosNow
        let Bj ← ioE (Tab.compExpand P Q (← ioE (colMap .first N bq bq .i64 .i64 [] [(.eq, j.toUInt64)])) x)
        let b ← IO.monoNanosNow
        bs := bs.push Bj
        IO.println s!"BLK j={j} expand+canon={ms a b} rows={Bj.n}"
      let a ← IO.monoNanosNow
      let U ← ioE (Tab.concats nb bs.toList)
      let b ← IO.monoNanosNow
      let T ← ioE U.canon
      let c ← IO.monoNanosNow
      IO.println s!"BLK concats={ms a b} canon={ms b c} rows={T.n}"
      pure (0, 0, tb T)
  | "catasc" => timeN reps fun _ => do
      let N ← ioE (catRows n n)
      let es ← ioE (ValsB.cols (← ioE (ValsB.concat N P.val Q.key)))
      let (_, p) ← ioE (kasc N es); pure (encBytes p)
  | "catseen" => timeN reps fun _ => do
      let N ← ioE (catRows n n)
      let es ← ioE (ValsB.cols (← ioE (ValsB.concat N P.val Q.key)))
      let (vs, _) ← ioE (kasc N es)
      let (k, _, _) ← ioE (kseen N ((es.map (·.1)).zip vs)); pure k
  | "sort2" => timeN reps fun _ => do
      -- the core: both sides' middle columns sorted, alone
      let (_, a) ← ioE (kasc n [(.atom .i64, P.val.enc)])
      let (_, b) ← ioE (kasc n [(.atom .i64, Q.key.enc)]); pure (encBytes a + encBytes b)
  | _ => throw (IO.userError s!"unknown op {op}")
  IO.println s!"RESULT op={op} n={n} bound={bound} cold_us={cold / 1000} hot_us={hot / 1000} out={out}"

end FuseComp

#eval FuseComp.run
