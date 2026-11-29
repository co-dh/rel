module

public import Rel.Lang.PlanSpecCompSel

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `ldivSelB` builds `Tab.ldivSel Tab.ldivOf` (PLAN-THM-E12, `LdivSelSpec`)

`ldivSelB d bits` is `funT4` of a body that chooses, as `compSelB` does, between two plan functions of the four
tables: `funT4 ldivBitsB` where `bitsWinB` holds, else `funT4 d`. `funT4_builds` is the step all three share. -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel Rel.Verify

/-- **`funT4 nm b R' S' B' C'` builds what `b` builds** at the four tables renamed to fresh registers
    (`tabsAt_range`), when `b` grows and is typed: `funTab_builds` at four tables, each renamed table holding what its
    original holds. -/
theorem funT4_builds {A C : Obj} {Y : Tab A C} {K V : Cols} {nm : String}
    {b : TabB → TabB → TabB → TabB → Bld TabB} {R' S' B' C' : TabB} {v1 v2 v3 v4 : List Val}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hK : ColsOf A K) (hV : ColsOf C V) (hfo : Ordered fg.1) (hG : ∀ R S B C, Grows (b R S B C))
    (hTy : ∀ {m : Nat} {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (b R S B C))
    (h1 : R'.regs.mapM (fun i => rs[i]?) = some v1) (h2 : S'.regs.mapM (fun i => rs[i]?) = some v2)
    (h3 : B'.regs.mapM (fun i => rs[i]?) = some v3) (h4 : C'.regs.mapM (fun i => rs[i]?) = some v4)
    (hB : ∀ {R1 S1 B1 C1 : TabB} {rs' : Array Val} (kt : TabB → Bld (Array Nat)) (ot : Array Val),
      Cols.shape R1.key = Cols.shape R'.key → Cols.shape R1.val = Cols.shape R'.val →
      Cols.shape S1.key = Cols.shape S'.key → Cols.shape S1.val = Cols.shape S'.val →
      Cols.shape B1.key = Cols.shape B'.key → Cols.shape B1.val = Cols.shape B'.val →
      Cols.shape C1.key = Cols.shape C'.key → Cols.shape C1.val = Cols.shape C'.val →
      R1.regs.mapM (fun i => rs'[i]?) = some v1 → S1.regs.mapM (fun i => rs'[i]?) = some v2 →
      B1.regs.mapM (fun i => rs'[i]?) = some v3 → C1.regs.mapM (fun i => rs'[i]?) = some v4 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs' Rn →
        Cols.shape W.key = Cols.shape K → Cols.shape W.val = Cols.shape V → TabHolds W Y Rn →
        Builds abiOf fg2 fg2 (kt W) Rn ot) →
      ∃ fg', Builds abiOf fg fg' (b R1 S1 B1 C1 >>= kt) rs' ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape K → Cols.shape W.val = Cols.shape V →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (funT4 nm b R' S' B' C' >>= kk) rs out := by
  obtain ⟨Us, hUs, hsh, hrg⟩ := tabsAt_range [R', S', B', C'] rs.size []
  rw [List.append_nil] at hUs
  rcases Us with _ | ⟨U1, _ | ⟨U2, _ | ⟨U3, _ | ⟨U4, _ | ⟨U5, Us⟩⟩⟩⟩⟩ <;> simp at hsh
  obtain ⟨⟨s1k, s1v⟩, ⟨s2k, s2v⟩, ⟨s3k, s3v⟩, s4k, s4v⟩ := hsh
  let pv : List Val := v1 ++ (v2 ++ (v3 ++ v4))
  have hflat : ∀ W X Y Z : TabB, [W, X, Y, Z].flatMap TabB.regs = W.regs ++ (X.regs ++ (Y.regs ++ Z.regs)) := by
    simp
  have hpl : ([R', S', B', C'].flatMap TabB.regs).length = pv.length := by
    simp [pv, mapM_get_length h1, mapM_get_length h2, mapM_get_length h3, mapM_get_length h4]
  have ha : ∀ who, ([R', S', B', C'].flatMap TabB.regs).toArray.mapM (reg rs who) = .ok pv.toArray := fun _ =>
    reads_of (by rw [hflat, List.mapM_append, List.mapM_append, List.mapM_append, h1, h2, h3, h4]; rfl)
  have g : (U1.regs ++ (U2.regs ++ (U3.regs ++ U4.regs))).mapM (fun i => (rs ++ pv.toArray)[i]?) = some pv := by
    rw [← hflat, hrg, hpl]; exact mapM_range_append rs pv
  obtain ⟨g1, g⟩ := mapM_split ((TabB.regs_length_of_shape s1k s1v).trans (mapM_get_length h1)) g
  obtain ⟨g2, g⟩ := mapM_split ((TabB.regs_length_of_shape s2k s2v).trans (mapM_get_length h2)) g
  obtain ⟨g3, g4⟩ := mapM_split ((TabB.regs_length_of_shape s3k s3v).trans (mapM_get_length h3)) g
  have hge : ∀ U ∈ [U1, U2, U3, U4], AllGe rs.size U.regs := fun U hU a ha => by
    have : a ∈ [U1, U2, U3, U4].flatMap TabB.regs := List.mem_flatMap.2 ⟨U, hU, ha⟩
    rw [hrg, List.mem_range'_1] at this; omega
  refine funTab_builds (Us := [U1, U2, U3, U4]) (pv := pv.toArray) hK hV ha hUs hfo ?_
    (hTy (hge U1 (by simp)) (hge U2 (by simp)) (hge U3 (by simp)) (hge U4 (by simp)))
    (fun kt ot hk => hB kt ot s1k s1v s2k s2v s3k s3v s4k s4v g1 g2 g3 g4 hk) hkk
  intro Ts
  rcases Ts with _ | ⟨T1, _ | ⟨T2, _ | ⟨T3, _ | ⟨T4, _ | ⟨T5, Ts⟩⟩⟩⟩⟩ <;> try exact Grows.throw _
  exact hG T1 T2 T3 T4

end Rel.Lang.Plan
