module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.RepTabArith
public import Rel.Lang.RowB.WideB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`stepB t` (`t = .f32 ∨ t = .f64`) builds `fstepCols`**: either one `mapB` (`fverbOne k = some (o, c)`)
    or the `fverbBy` `.imod` composition over `wideB`s followed by `mapB (.fto t)` and `nanFlag`. -/
theorem stepB_float_builds {fg : Array Fun × Array Fun} {rs : Array Val} {t : QAtomicType} (ht : t = .f32 ∨ t = .f64)
    {k : UInt8} {n a b : Nat} {nv : USize} {x y w : Arr t nv} {flag : Enc}
    (hn : rs[n]? = some (.size nv)) (ha : rs[a]? = some (Reg.put x.enc))
    (hb : rs[b]? = some (Reg.put y.enc)) (hs : fstepCols t k nv x y = .ok (w, flag)) :
    Builds abiOf I fg fg (do let (wr, fr) ← stepB t k n a b; Pure.pure #[wr, fr]) rs
      #[Reg.put w.enc, Reg.put flag] := by
  have map {R : Array Val} {op : Kernel.Op} {s t : QAtomicType} {pre post : List (Kernel.Op × UInt64)}
      {a b : Nat} {x y z : Enc}
      (hn : R[n]? = some (.size nv)) (ha : R[a]? = some (Reg.put x)) (hb : R[b]? = some (Reg.put y))
      (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
      (hpre : (Reg.get? (Reg.put pre) : Option (List (Kernel.Op × UInt64))) = some pre)
      (hpost : (Reg.get? (Reg.put post) : Option (List (Kernel.Op × UInt64))) = some post)
      (hm : colMap op nv x y t s pre post = .ok z) :
      Builds abiOf I fg fg (do let r ← mapB op n a b t s pre post; pure #[r]) R #[Reg.put z] := by
    obtain ⟨f, hf⟩ := colMap_kscan hm
    exact mapB_builds hn ha (enc_get_put _) hb (enc_get_put _) hop (qtype_get_put _) (qtype_get_put _) hpre hpost hf
  have finish {R : Array Val} {r : Nat} (hn : R[n]? = some (.size nv)) (hr : R[r]? = some (Reg.put w.enc))
      (hf : nanFlag nv w.enc = .ok flag) :
      Builds abiOf I fg fg (do let f ← mapB .first n r r .u1 .i64 [] [(.ne, nulWord)]; pure #[r, f])
        R #[Reg.put w.enc, Reg.put flag] := by
    refine Builds.bind1G (map hn hr hr (by rop) reg_nil (by rop) hf) fun f S hflag hE => ?_
    exact Builds.pure fun who => by simp [reg, hE hr, hflag] <;> rfl
  unfold fstepCols fstepArr at hs
  cases hf1 : fverbOne k with
  | some p =>
    obtain ⟨o, c⟩ := p
    simp only [hf1] at hs
    obtain ⟨result, hw, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨fl, hfl, hs⟩ := Except.bind_eq_ok'.1 hs
    cases hs
    have hop : (Reg.get? (Reg.put o) : Option Kernel.Op) = some o := by
      unfold fverbOne at hf1
      repeat' split at hf1
      all_goals first | (cases hf1; rop) | cases hf1
    have hpost : (Reg.get? (Reg.put (c ++ [(Kernel.Op.fto t, 0)])) :
        Option (List (Kernel.Op × UInt64))) = some (c ++ [(.fto t, 0)]) := by
      unfold fverbOne at hf1
      repeat' split at hf1
      all_goals first | (cases hf1; rcases ht with rfl | rfl <;> with_unfolding_all rfl) | cases hf1
    have hpre : (Reg.get? (Reg.put (widen t)) : Option (List (Kernel.Op × UInt64))) = some (widen t) := by
      rcases ht with rfl | rfl <;> with_unfolding_all rfl
    rcases ht with rfl | rfl <;>
      (unfold stepB
       simp only [hf1, bind_assoc, pure_bind]
       refine Builds.bind1G (map hn ha hb hop hpre hpost (colArr_ok hw)) fun r R hr hE => ?_
       exact finish (hE hn) hr hfl)
  | none =>
    simp only [hf1] at hs
    have hk : (k == Ew.imod) = true := by
      by_cases h : (k == Ew.imod) = true
      · exact h
      · exfalso
        obtain ⟨r, hr, _⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨wa, hwa, hr⟩ := Except.bind_eq_ok'.1 hr
        obtain ⟨wb, hwb, hr⟩ := Except.bind_eq_ok'.1 hr
        simp [fverbBy, hf1, h] at hr
        cases hr
    have hw : (Reg.get? (Reg.put (Kernel.Op.fto t)) : Option Kernel.Op) = some (.fto t) := by
      rcases ht with rfl | rfl <;> with_unfolding_all rfl
    simp only [fverbBy, hf1, if_pos hk, bind_assoc] at hs
    obtain ⟨xa, hxa, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨yb, hyb, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨quo, hquo, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨floor, hfloor, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨mul, hmul, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨sub, hsub, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨result, hr, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨fl, hfl, hs⟩ := Except.bind_eq_ok'.1 hs
    cases hs
    let divB : Bld Nat := do mapB .fdiv n (← wideB t n a) (← wideB t n b)
    have divBuild {R : Array Val} (hE : Extends rs R) :
        Builds abiOf I fg fg (do let r ← divB; pure #[r]) R #[Reg.put quo] := by
      simp only [divB, bind_assoc]
      refine Builds.bind1G (wideB_builds (hE hn) (hE ha) hxa) fun ra R1 hra E1 => ?_
      refine Builds.bind1G (wideB_builds (E1 (hE hn)) (E1 (hE hb)) hyb) fun rb R2 hrb E2 => ?_
      exact map (E2 (E1 (hE hn))) (E2 hra) hrb (by rop) reg_nil reg_nil hquo
    let modB : Bld Nat := do
      let ra ← wideB t n a
      let rb ← wideB t n b
      let q1 ← divB
      let q2 ← divB
      let f ← mapB .ffloor n q1 q2
      let m ← mapB .fmul n rb f
      mapB .fsub n ra m
    have hv : fverbBy (fun o (x y : Bld Nat) => pure do mapB o n (← x) (← y))
        k (wideB t n a) (wideB t n b) = .ok modB := by
      simp only [fverbBy, hf1, if_pos hk, pure_bind, modB, divB, bind_assoc]
      rfl
    have finishMod : Builds abiOf I fg fg (do
          let s ← modB
          let r ← mapB (.fto t) n s s t
          let f ← mapB .first n r r .u1 .i64 [] [(.ne, nulWord)]
          pure #[r, f]) rs #[Reg.put w.enc, Reg.put flag] := by
      simp only [modB, bind_assoc]
      refine Builds.bind1G (wideB_builds hn ha hxa) fun ra R1 hra E1 => ?_
      refine Builds.bind1G (wideB_builds (E1 hn) (E1 hb) hyb) fun rb R2 hrb E2 => ?_
      refine Builds.bind1G (divBuild (fun h => E2 (E1 h))) fun q1 R3 hq1 E3 => ?_
      refine Builds.bind1G (divBuild (fun h => E3 (E2 (E1 h)))) fun q2 R4 hq2 E4 => ?_
      have hn4 := E4 (E3 (E2 (E1 hn)))
      refine Builds.bind1G (map hn4 (E4 hq1) hq2 (by rop) reg_nil reg_nil hfloor) fun f R5 hf E5 => ?_
      refine Builds.bind1G (map (E5 hn4) (E5 (E4 (E3 hrb))) hf (by rop) reg_nil reg_nil hmul) fun m R6 hm E6 => ?_
      refine Builds.bind1G (map (E6 (E5 hn4)) (E6 (E5 (E4 (E3 (E2 hra))))) hm
        (by rop) reg_nil reg_nil hsub) fun s R7 hs E7 => ?_
      refine Builds.bind1G (map (E7 (E6 (E5 hn4))) hs hs hw reg_nil reg_nil (colArr_ok hr)) fun r R8 hr E8 => ?_
      exact finish (E8 (E7 (E6 (E5 hn4)))) hr hfl
    rcases ht with rfl | rfl <;>
      (unfold stepB
       simp only [hf1, hv, ofExc, pure_bind, bind_assoc]
       exact finishMod)

end Rel.Lang.Plan
