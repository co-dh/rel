module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.Lang.RowB.FailAtB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`arithOvfB` + `failAtB` builds `Tab.arithOvf`** at `i64 × i64`: seven `mapB` steps computing the
    overflow mask, then `failAtB_builds`. -/
theorem arithOvfB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {s : String} {n a b keep : Nat}
    {nv : USize} {X : Vals (.prod (.atom .i64) (.atom .i64)) nv} {kp : Enc}
    {kk : Unit → Bld (Array Nat)} {out : Array Val}
    (hn : rs[n]? = some (.size nv)) (ha : rs[a]? = some (Reg.put X.1.enc))
    (hb : rs[b]? = some (Reg.put X.2.enc)) (hf : rs[keep]? = some (Reg.put kp))
    (hovf : Tab.arithOvf s (t := .i64) (t' := .i64) X kp = .ok ())
    (hkk : ∀ R, Extends rs R → ∃ fg', Builds abiOf I fg fg' (kk ()) R out) :
    ∃ fg', Builds abiOf I fg fg'
      (do failAtB n (← arithOvfB n a b keep) s!"{s}: i64 overflow at {s}(\x02, \x02)" [a, b]; kk ()) rs out := by
  simp only [Tab.arithOvf, Bind.bind, Except.bind] at hovf
  split at hovf; · cases hovf
  rename_i z hz
  split at hovf; · cases hovf
  rename_i nna hnna
  split at hovf; · cases hovf
  rename_i nnb hnnb
  split at hovf; · cases hovf
  rename_i nnand hnnand
  split at hovf; · cases hovf
  rename_i nkp hnkp
  split at hovf; · cases hovf
  rename_i nz hnz
  split at hovf; · cases hovf
  rename_i kpnz hkpnz
  split at hovf; · cases hovf
  rename_i fl hfl
  obtain ⟨sel, hwhere⟩ : ∃ sel, whereCol nv fl = .ok (0, sel) := by
    dsimp only [Tab.failAt] at hovf
    unfold Tab.keep at hovf
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hovf
    split at hovf; · cases hovf
    rename_i T0 hT0
    have hT0n : T0.n.toNat = 0 := by
      have hnot : ¬(0 < T0.n.toNat) := by
        intro hpos
        simp [hpos] at hovf
      exact Nat.eq_zero_of_not_pos hnot
    split at hT0; · cases hT0
    rename_i M0 hM0
    split at hT0; · cases hT0
    rename_i x0 hx0
    split at hT0; · cases hT0
    rename_i y0 hy0
    cases hT0
    have hM0f : M0.fst = 0 := by
      apply USize.toNat_inj.1
      simpa using hT0n
    have hPair : M0 = (0, M0.snd) := Prod.ext (by exact hM0f) rfl
    exact ⟨M0.snd, hM0.trans (congrArg Except.ok hPair)⟩
  have andBound {x y : UInt64} (hx : x < 2) : (x &&& y) < 2 := by
    change (x &&& y).toNat < (2 : UInt64).toNat
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left hx
  have hW : WhereAgree nv 0 fl sel := by
    obtain ⟨hsz, hv⟩ := colMap_post hnna
    have hLeft := (colMap_raw hnnand).2.2.2
    obtain ⟨hsize, hall⟩ := (colMap_raw hfl).2.2
    refine whereCol_agree hsize (colMap_closed (by lockstep) hfl).2.2 (fun i hi => ?_) hwhere
    have h0 := hv i hi
    have h1 := hLeft i hi
    have h2 := hall i hi
    simp only [Kernel.Op.eval, Except.ok.injEq] at h0 h1 h2
    rw [← h2, ← h1, ← h0]
    apply andBound
    apply andBound
    cases (nulWord != (X.1.enc.raw .i64 nv)[i]?.getD 0) <;> simp [Kernel.Op.w]
  have bindMap {R : Array Val} {a b : Nat} {x y z : Enc} {op : Kernel.Op} {post : List (Kernel.Op × UInt64)}
      {next : Nat → Bld (Array Nat)}
      (hn : R[n]? = some (.size nv)) (ha : R[a]? = some (Reg.put x)) (hb : R[b]? = some (Reg.put y))
      (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
      (hpost : (Reg.get? (Reg.put post) : Option (List (Kernel.Op × UInt64))) = some post)
      (hm : colMap op nv x y .i64 .i64 [] post = .ok z)
      (hk : ∀ r S, S[r]? = some (Reg.put z) → Extends R S → ∃ fg', Builds abiOf I fg fg' (next r) S out) :
      ∃ fg', Builds abiOf I fg fg' (mapB op n a b .i64 .i64 [] post >>= next) R out := by
    obtain ⟨fold, hscan⟩ := colMap_kscan hm
    exact Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
      (mapB_builds hn ha (enc_get_put _) hb (enc_get_put _) hop (qtype_get_put _) (qtype_get_put _) reg_nil hpost hscan) hk
  unfold arithOvfB
  simp only [bind_assoc]
  refine bindMap hn hb hb (by rop) (by rop) hz fun rz R1 hrz E1 => ?_
  have hn := E1 hn
  have hb := E1 hb
  refine bindMap hn (E1 ha) (E1 ha) (by rop) (by rop) hnna fun rna R2 hrna E2 => ?_
  have hn := E2 hn
  refine bindMap hn (E2 hb) (E2 hb) (by rop) (by rop) hnnb fun rnb R3 hrnb E3 => ?_
  have hn := E3 hn
  refine bindMap hn (E3 hrna) hrnb (by rop) reg_nil hnnand fun rl R4 hrl E4 => ?_
  have hn := E4 hn
  have hf := E4 (E3 (E2 (E1 hf)))
  refine bindMap hn hf hf (by rop) reg_nil hnkp fun rk R5 hrk E5 => ?_
  have hn := E5 hn
  have hrz := E5 (E4 (E3 (E2 hrz)))
  refine bindMap hn hrz hrz (by rop) reg_nil hnz fun rn R6 hrn E6 => ?_
  have hn := E6 hn
  refine bindMap hn (E6 hrk) hrn (by rop) reg_nil hkpnz fun rr R7 hrr E7 => ?_
  have hn := E7 hn
  refine bindMap hn (E7 (E6 (E5 hrl))) hrr (by rop) reg_nil hfl fun rf R8 hrf E8 => ?_
  exact failAtB_builds (E8 hn) hrf hwhere hW fun S E9 =>
    hkk S (fun h => E9 (E8 (E7 (E6 (E5 (E4 (E3 (E2 (E1 h)))))))))

end Rel.Lang.Plan
