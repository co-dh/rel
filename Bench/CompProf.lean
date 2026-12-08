import Rel.Run.Comp

open Rel Rel.Kernel Rel.Verify

/-! FUSE-COMP: `≫` at `n` rows a side (FUSED-MEASURE's inputs: P : a → b, Q : b → c, b over n/2 values), and its
stages, timed cold (1st call) and hot (best of the rest). The op is `FC_OP`, `n` is `FC_N`. -/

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

def run : IO Unit := do
  let op := (← IO.getEnv "FC_OP").getD "comp"
  let num := fun (v d : String) => do
    let s := (← IO.getEnv v).getD d
    match s.toNat? with | some k => pure k | none => throw (IO.userError s!"{v}={s} is not a natural number")
  -- 2^20 by default so `make bench` stays light; the 2^24 profile passes FC_N=16777216 (/data/tmp/FUSE-COMP/run.sh)
  let nn ← num "FC_N" "1048576"
  let reps ← num "FC_REPS" "4"
  let n := nn.toUSize
  let p2 := fun (x : Nat) => (Nat.nextPowerOfTwo x).toUInt64
  let P ← ioE (tabOf n (p2 nn) (p2 (nn / 2)) 7)
  let Q ← ioE (tabOf n (p2 (nn / 2)) (p2 nn) 300)
  let (cold, hot, out) ← match op with
  | "comp" => timeN reps fun _ => do let t ← ioE (P.comp Q); pure (tb t)
  | "one" => timeN reps fun _ => do let t ← ioE (Tab.compOne P Q); pure (tb t)
  | "groups" => timeN reps fun _ => do let (_, _, _, _, K, _, _, _) ← ioE (Tab.compGroups P Q); pure K.toNat
  | "expand" => timeN reps fun _ => do
      let (_, _, _, _, K, _, _, w) ← ioE (Tab.compGroups P Q)
      let (T, _, _) ← ioE (expand K w); pure T.toNat
  | "pairs" => timeN reps fun _ => do
      -- the uncanon'd pairs: `compExpand` without its last `canon`
      let (N, p, _, f, K, cR, cS, w) ← ioE (Tab.compGroups P Q)
      let (T, G, u) ← ioE (expand K w)
      let ft ← ioE (kgather T G K f)
      let ct ← ioE (kgather T G K cS)
      let iR ← ioE (kgather T (← ioE (colMap .add T ft (← ioE (colMap .div T u ct)))) N p)
      let qS ← ioE (colMap .add T (← ioE (colMap .add T ft (← ioE (kgather T G K cR)))) (← ioE (colMap .mod T u ct)))
      let pq ← ioE (kgather T qS N p)
      let iS ← ioE (colMap .first T pq pq .i64 .i64 [] [(.add, 0 - n.toUInt64)])
      let k ← ioE (ValsB.gather T iR P.key); let v ← ioE (ValsB.gather T iS Q.val)
      pure (tb ⟨T, k, v⟩)
  | "pcanon" | "pasc2" => do
      -- the expansion built once, outside the timing: its `canon`, or the 2-column `kasc` that starts it
      let (N, p, _, f, K, cR, cS, w) ← ioE (Tab.compGroups P Q)
      let (T, G, u) ← ioE (expand K w)
      let ft ← ioE (kgather T G K f)
      let ct ← ioE (kgather T G K cS)
      let iR ← ioE (kgather T (← ioE (colMap .add T ft (← ioE (colMap .div T u ct)))) N p)
      let qS ← ioE (colMap .add T (← ioE (colMap .add T ft (← ioE (kgather T G K cR)))) (← ioE (colMap .mod T u ct)))
      let pq ← ioE (kgather T qS N p)
      let iS ← ioE (colMap .first T pq pq .i64 .i64 [] [(.add, 0 - n.toUInt64)])
      let X : Tab .long .long := ⟨T, ← ioE (ValsB.gather T iR P.key), ← ioE (ValsB.gather T iS Q.val)⟩
      if op == "pcanon" then timeN reps fun _ => do let t ← ioE X.canon; pure (tb t)
      else timeN reps fun _ => do
        let (_, q) ← ioE (kasc T [(.atom .i64, X.key.enc), (.atom .i64, X.val.enc)]); pure (encBytes q)
  | "blk" => do
      -- `comp`'s blocked path step by step, after one warm call: `compGroups`, `compCuts`, per block `keep`, the
      -- block's `compGroups` and `compExpand`, and the `pack` + `∪` into the accumulator
      let _ ← ioE (P.comp Q)
      let ms := fun (a b : Nat) => (b - a) / 1000000
      let t0 ← IO.monoNanosNow
      let x ← ioE (Tab.compGroups P Q)
      let t1 ← IO.monoNanosNow
      let some (nb, bid) ← ioE (Tab.compCuts Tab.blockRows P.n x) | throw (IO.userError "blk: one block")
      let t2 ← IO.monoNanosNow
      IO.println s!"BLK groups={ms t0 t1} cuts={ms t1 t2} blocks={nb}"
      let c ← ioE (bid.clampShift (nb - 1).toUInt64 0)
      let mut acc : Option (Tab .long .long) := none
      for j in [0:nb] do
        let a ← IO.monoNanosNow
        let Rj ← ioE (P.keep (← ioE (colMap .first P.n c.enc c.enc .i64 .i64 [] [(.eq, j.toUInt64)])))
        let b ← IO.monoNanosNow
        let y ← ioE (Tab.compGroups Rj Q)
        let d ← IO.monoNanosNow
        let Bj ← ioE (Tab.compExpand Rj Q y)
        let e ← IO.monoNanosNow
        let acc' ← match acc with
          | none => pure Bj
          | some A => ioE ((← ioE A.pack).union Bj)
        let f ← IO.monoNanosNow
        acc := some acc'
        IO.println s!"BLK j={j} keep={ms a b} groups={ms b d} expand+canon={ms d e} pack+union={ms e f} rows R={Rj.n} block={Bj.n} acc={acc'.n}"
      pure (0, 0, acc.elim 0 tb)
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
  IO.println s!"RESULT op={op} n={n} cold_us={cold / 1000} hot_us={hot / 1000} out={out}"

end FuseComp

#eval FuseComp.run
