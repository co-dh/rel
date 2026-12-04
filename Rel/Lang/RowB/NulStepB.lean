module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.Lang.RowB.StepBI64
public import Rel.Lang.RowB.ArithOvfB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The `1+i64` null-propagating builder block inside `arithOpB` (`EmitC.lean:1941-1952`). -/
def nulStepB (s : String) (k : UInt8) (n a b : Nat) : Bld Nat := do
  let p ← mapB .min n a b .i64 .i64 [] [(.first, 0x7fffffffffffffff)]
  let fill (e : Nat) : Bld Nat := do
    let z ← nth (← callK (kernel% Rel.Kernel.kscan) #[← lit (Reg.put Kernel.Op.null), ← lit (.bit false),
      ← lit (Reg.put QAtomicType.i64), ← lit (Reg.put QAtomicType.i64), n, ← ctorB 0 #[] #[], ← listB [← srcB n e],
      ← lit (Reg.put ([] : List (Kernel.Op × UInt64))), ← lit (Reg.put [(Kernel.Op.first, nulWord)])]) 0 "kscan"
    mapB .max n e z
  let a' ← fill a; let b' ← fill b
  let (w, keep) ← stepB .i64 k n a' b'
  failAtB n (← arithOvfB n a' b' keep) s!"{s}: i64 overflow at {s}(\x02, \x02)" [a', b']
  let d ← mapB .mul n (← mapB .first n w w .i64 .i64 [] [(.sub, nulWord)]) keep .i64 .i64 [] [(.sub, nulWord)]
  mapB .min n d p

/-- **`nulStepB` builds `Tab.nulStepCol`**: `min` carrier `p`, `fill` (`kscan1_builds .null` + `mapB_builds .max`),
    `stepB_i64_builds`, `arithOvfB_builds`, `d` (`mapB_builds`), and final `mapB_builds .min`. -/
theorem nulStepB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {s : String} {k : UInt8} {n a b : Nat}
    {nv : USize} {x y r : Enc} {kk : Nat → Bld (Array Nat)} {out : Array Val}
    (hn : rs[n]? = some (.size nv)) (ha : rs[a]? = some (Reg.put x)) (hb : rs[b]? = some (Reg.put y))
    (hr : Tab.nulStepCol s k nv x y = .ok r)
    (hkk : ∀ p R, R[p]? = some (Reg.put r) → Extends rs R → ∃ fg', Builds abiOf I fg fg' (kk p) R out) :
    ∃ fg', Builds abiOf I fg fg' (nulStepB s k n a b >>= kk) rs out := by
  simp only [Tab.nulStepCol, Bind.bind, Except.bind, Pure.pure, Except.pure] at hr
  split at hr; · cases hr
  rename_i p hp
  split at hr; · cases hr
  rename_i x' hx'
  split at hr; · cases hr
  rename_i y' hy'
  split at hr; · cases hr
  rename_i st hst
  obtain ⟨w, kp⟩ := st
  dsimp only at hr
  split at hr; · cases hr
  rename_i v hovf
  split at hr; · cases hr
  rename_i wsub hwsub
  split at hr; · cases hr
  rename_i d hd
  split at hr; · cases hr
  rename_i mr hmr
  cases hr
  cases v
  have stepFree (a b : Nat) : Free (stepB .i64 k n a b) := by
    unfold stepB
    dsimp only
    repeat' first
      | with_reducible apply Free.wordsB
      | with_reducible apply Free.mapB
      | with_reducible apply Free.pure
      | with_reducible apply Free.throw
      | (with_reducible refine Free.bind ?_ (fun _ => ?_))
      | split
  have bindMap {R : Array Val} {a b : Nat} {x y z : Enc} {op : Kernel.Op}
      {post : List (Kernel.Op × UInt64)} {f : Option UInt64} {next : Nat → Bld (Array Nat)}
      (hn : R[n]? = some (.size nv)) (ha : R[a]? = some (Reg.put x)) (hb : R[b]? = some (Reg.put y))
      (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
      (hpost : (Reg.get? (Reg.put post) : Option (List (Kernel.Op × UInt64))) = some post)
      (hm : kscan op false .i64 .i64 nv none [(nv, x), (nv, y)] [] post = .ok (z, f))
      (hk : ∀ r S, S[r]? = some (Reg.put z) → Extends R S → ∃ fg', Builds abiOf I fg fg' (next r) S out) :
      ∃ fg', Builds abiOf I fg fg' (mapB op n a b .i64 .i64 [] post >>= next) R out :=
    Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
      (mapB_builds hn ha (enc_get_put _) hb (enc_get_put _) hop
        (qtype_get_put _) (qtype_get_put _) reg_nil hpost hm) hk
  let fill (e : Nat) : Bld Nat := do
    let z ← nth (← callK (kernel% Rel.Kernel.kscan) #[← lit (Reg.put Kernel.Op.null), ← lit (.bit false),
      ← lit (Reg.put QAtomicType.i64), ← lit (Reg.put QAtomicType.i64), n, ← ctorB 0 #[] #[], ← listB [← srcB n e],
      ← lit (Reg.put ([] : List (Kernel.Op × UInt64))), ← lit (Reg.put [(Kernel.Op.first, nulWord)])]) 0 "kscan"
    mapB .max n e z
  have fillBuild {R : Array Val} {a : Nat} {c : Enc} {v : Arr .i64 nv} {next : Nat → Bld (Array Nat)}
      (hn : R[n]? = some (.size nv)) (ha : R[a]? = some (Reg.put c))
      (hv : Tab.fillNulCol nv c = .ok v)
      (hk : ∀ r S, S[r]? = some (Reg.put v.enc) → Extends R S → ∃ fg', Builds abiOf I fg fg' (next r) S out) :
      ∃ fg', Builds abiOf I fg fg' (fill a >>= next) R out := by
    unfold Tab.fillNulCol at hv
    obtain ⟨⟨z, fz⟩, hz, hv⟩ := Except.bind_eq_ok'.1 hv
    obtain ⟨⟨m, fm⟩, hm, hv⟩ := Except.bind_eq_ok'.1 hv
    dsimp only at hv
    split at hv
    · cases hv
      have h := kscan1_builds hn hn ha (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _)
        reg_nil (by rop) hz (k := fun rz => mapB .max n a rz >>= next)
        (fun rz S hrz hE => bindMap (hE hn) (hE ha) hrz (by rop) reg_nil hm
          (fun r T hr hE' => hk r T hr (fun h => hE' (hE h))))
      simpa only [fill, bind_assoc] using h
    · cases hv
  change ∃ fg', Builds abiOf I fg fg'
    ((do
      let rp ← mapB .min n a b .i64 .i64 [] [(.first, 0x7fffffffffffffff)]
      let a' ← fill a
      let b' ← fill b
      let (w, keep) ← stepB .i64 k n a' b'
      failAtB n (← arithOvfB n a' b' keep) s!"{s}: i64 overflow at {s}(\x02, \x02)" [a', b']
      let d ← mapB .mul n (← mapB .first n w w .i64 .i64 [] [(.sub, nulWord)]) keep .i64 .i64 [] [(.sub, nulWord)]
      mapB .min n d rp) >>= kk) rs out
  simp only [bind_assoc]
  obtain ⟨p, fp⟩ := p
  obtain ⟨mr, fmr⟩ := mr
  refine bindMap hn ha hb (by rop) (by rop) hp fun rp R1 hrp E1 => ?_
  refine fillBuild (E1 hn) (E1 ha) hx' fun ra R2 hra E2 => ?_
  refine fillBuild (E2 (E1 hn)) (E2 (E1 hb)) hy' fun rb R3 hrb E3 => ?_
  have hn3 := E3 (E2 (E1 hn))
  refine Builds.bind2F (stepFree ra rb) (stepB_i64_builds hn3 (E3 hra) hrb hst)
    fun rw rk R4 hrw hrk E4 => ?_
  simp only
  obtain ⟨fs, hks⟩ := colMap_kscan hwsub
  obtain ⟨fd, hkd⟩ := colMap_kscan hd
  let next (_ : Unit) : Bld (Array Nat) := do
    let wsub ← mapB .first n rw rw .i64 .i64 [] [(.sub, nulWord)]
    let d ← mapB .mul n wsub rk .i64 .i64 [] [(.sub, nulWord)]
    let r ← mapB .min n d rp
    kk r
  have h := arithOvfB_builds (I := I) (X := (x', y')) (E4 hn3) (E4 (E3 hra)) (E4 hrb) hrk hovf
      (kk := next) (fun R5 E5 => by
    have hn5 := E5 (E4 hn3)
    have hrw := E5 hrw
    refine bindMap hn5 hrw hrw (by rop) (by rop) hks fun rwsub R6 hrwsub E6 => ?_
    refine bindMap (E6 hn5) hrwsub (E6 (E5 hrk)) (by rop) (by rop) hkd fun rd R7 hrd E7 => ?_
    refine bindMap (E7 (E6 hn5)) hrd (E7 (E6 (E5 (E4 (E3 (E2 hrp)))))) (by rop) reg_nil hmr
      fun r R8 hr E8 => ?_
    exact hkk r R8 hr (fun h => E8 (E7 (E6 (E5 (E4 (E3 (E2 (E1 h)))))))))
  simpa only [next, bind_assoc] using h

end Rel.Lang.Plan
