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

abbrev X := USize × Enc × Enc × Enc × USize × Enc × Enc × Enc

/-- prototype: each sorted row's width, `cS` of its group at an `R` row, `0` at an `S` row -/
def rowW {A B : Obj} (R : Tab A B) (x : X) : Except String Enc := do
  let (N, p, g, _, K, _, cS, _) := x
  colMap .mul N (← colMap .first N p p .i64 .i64 [] [(.gt, R.n.toUInt64)]) (← kgather N g K cS)

/-- prototype: the expansion of the sorted rows by the widths `W` -/
def expRows {A B C : Obj} (R : Tab A B) (S : Tab B C) (x : X) (W : Enc) : Except String (Tab A C) := do
  let (N, p, g, f, K, cR, _, _) := x
  let (T, Q, u) ← expand N W
  let s0 ← kgather N g K (← colMap .add K f cR)
  let iR ← kgather T Q N p
  let pq ← kgather T (← colMap .add T (← kgather T Q N s0) u) N p
  let iS ← colMap .first T pq pq .i64 .i64 [] [(.add, 0 - R.n.toUInt64)]
  Tab.canon ⟨T, ← ValsB.gather T iR R.key, ← ValsB.gather T iS S.val⟩

/-- prototype: compCuts' window logic over `K` widths `w`: each width's block and the count -/
def cutsOf (bound : Nat) (K : USize) (w : Enc) : Except String (Nat × Enc) := do
  let (P, _) ← colPrefixN .add K w
  let dec : List (Op × UInt64) := [(.add, 0 - 1), (.max, 0)]
  let win ← colMap .first K P P .i64 .i64 [] (dec ++ [(.rdiv, (max bound 1).toUInt64)])
  let big ← colMap .first K w w .i64 .i64 [] [(.le, (max bound 1).toUInt64)]
  let prev ← colMap .first K .pos .pos .i64 .i64 [] dec
  let cut ← colMap .or K (← colMap .ne K win (← kgather K prev K win)) (← colMap .or K big (← kgather K prev K big))
  let (I, nb) ← colPrefixN .add K (← colMap .and K cut (← colMap .first K .pos .pos .i64 .i64 [] [(.lt, 0)]))
  pure (nb + 1, I)

/-- prototype: per sorted row its block, by `R`'s key rank -/
def keyBlocks {A B : Obj} (bound : Nat) (R : Tab A B) (x : X) (W : Enc) : Except String (Nat × Enc) := do
  let (N, p, _, _, _, _, _, _) := x
  let n := R.n
  let es ← ValsB.cols R.key
  let (vk, pk) ← kasc n es
  let (kk, gk, _) ← kseen n ((es.map (·.1)).zip vk)
  let cK ← kgather n pk N (← kscatter .last N p W N 0)
  let (nb, I) ← cutsOf bound kk.toUSize (← kscatter .add n gk cK kk.toUSize 0)
  let bR ← kscatter .last n pk (← kgather n gk kk.toUSize I) N 0
  pure (nb, ← kgather N p N bR)

def compNew {A B C : Obj} (bound : Nat) (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := do
  let x ← Tab.compGroups R S
  let W ← rowW R x
  let tot ← colTotal .add x.1 W
  if tot ≤ bound then expRows R S x W else do
  let (nb, bq) ← keyBlocks bound R x W
  let N := x.1
  let bs ← (List.range nb).mapM fun j => do
    expRows R S x (← colMap .mul N W (← colMap .first N bq bq .i64 .i64 [] [(.eq, j.toUInt64)]))
  match bs with
  | [] => throw "no block"
  | b :: rest => (← rest.foldlM (fun acc t => acc.concat t) b).canon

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
  | "chk" => do
      let b ← num "FC_BOUND" "16777216"
      let same := fun (e f : Enc) => match e, f with
        | .foR a b, .foR c d => a == c && b == d | .pos, .pos => true | _, _ => false
      let t ← ioE (compNew b P Q); let s ← ioE (Tab.compOne P Q)
      IO.println s!"CHK rows {t.n} {s.n} key {same t.key.enc s.key.enc} val {same t.val.enc s.val.enc}"
      pure (0, 0, 0)
  | "new" => do
      let b ← num "FC_BOUND" "16777216"
      timeN reps fun _ => do let t ← ioE (compNew b P Q); pure (tb t)
  | "nblk" => do
      let b ← num "FC_BOUND" "16777216"
      let _ ← ioE (compNew b P Q)
      let ms := fun (a b : Nat) => (b - a) / 1000000
      let t0 ← IO.monoNanosNow
      let x ← ioE (Tab.compGroups P Q)
      let W ← ioE (rowW P x)
      let t1 ← IO.monoNanosNow
      let (nb, bq) ← ioE (keyBlocks b P x W)
      let t2 ← IO.monoNanosNow
      IO.println s!"BLK groups+W={ms t0 t1} keyBlocks={ms t1 t2} blocks={nb}"
      let mut bs : Array (Tab .long .long) := #[]
      for j in [0:nb] do
        let a ← IO.monoNanosNow
        let Wj ← ioE (colMap .mul x.1 W (← ioE (colMap .first x.1 bq bq .i64 .i64 [] [(.eq, j.toUInt64)])))
        let c ← IO.monoNanosNow
        let Bj ← ioE (expRows P Q x Wj)
        let d ← IO.monoNanosNow
        bs := bs.push Bj
        IO.println s!"BLK j={j} mask={ms a c} expand+canon={ms c d} rows={Bj.n}"
      let a ← IO.monoNanosNow
      let U ← match bs.toList with | [] => throw (IO.userError "no block") | b0 :: r => ioE (r.foldlM (fun acc t => acc.concat t) b0)
      let c ← IO.monoNanosNow
      let T ← ioE U.canon
      let d ← IO.monoNanosNow
      IO.println s!"BLK concat={ms a c} canon={ms c d} rows={T.n}"
      pure (0, 0, tb T)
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
