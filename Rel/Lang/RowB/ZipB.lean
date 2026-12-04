module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF
public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.ZipBody

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

private theorem grows_zipArr (cs : Cols) : Grows I (arrCol "zip" cs) := by
  rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩ <;> try exact Grows.throw _
  all_goals cases c <;> first | exact Grows.throw _ | exact Grows.pure _

theorem grows_zipBody (A B : Obj) (U : TabB) : Grows I (zipBody A B U) := by
  unfold zipBody
  refine (grows_zipArr _).bind fun _ => ?_
  refine (grows_zipArr _).bind fun _ => ?_
  refine (Grows.call1 _ _).bind fun _ => ?_
  refine (Grows.cellsBoundB _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.expandB _ _).bind fun _ => ?_
  refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.gatherCols _ _ _ _).bind fun _ => ?_
  refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.gatherCols _ _ _ _).bind fun _ => ?_
  refine (Grows.prefixB _ _ _).bind fun _ => ?_
  refine (Grows.cellsLayB _ _ _).bind fun _ => ?_
  refine (Grows.repath _ _ _).bind fun _ => ?_
  refine (Grows.repath _ _ _).bind fun _ => ?_
  exact Grows.canonT _

theorem typed_zipBody {m : Nat} (A B : Obj) (U : TabB) (hGe : AllGe m U.regs) :
    Typed m (fun U => AllGe m U.regs) (zipBody A B U) := by
  unfold zipBody
  have hn := hGe.tabN
  have ht := hGe.tabV.sub (ds := U.val.take 1) (fun _ h => List.mem_of_mem_take h)
  have hd := hGe.tabV.sub (ds := U.val.drop 1) (fun _ h => List.mem_of_mem_drop h)
  refine (Typed.arrCol "zip" _ ht).bind fun x hx => ?_
  refine (Typed.arrCol "zip" _ hd).bind fun y hy => ?_
  refine (Typed.call1 (k := kernel% USize.add) (args := #[x.1, y.1]) (by
    intro r hr
    simp at hr
    rcases hr with rfl | rfl
    · exact hx.1
    · exact hy.1)).bind fun _ hm => ?_
  refine (Typed.cellsBoundB hn hm).bind fun _ _ => ?_
  refine (Typed.mapB hn hx.2.2.1 hx.2.1).bind fun _ hwx => ?_
  refine (Typed.mapB hn hy.2.2.1 hy.2.1).bind fun _ hwy => ?_
  refine (Typed.mapB hn hwx hwy).bind fun _ hw => ?_
  refine (Typed.expandB hn hw).bind fun t ht => ?_
  refine Typed.gatherB.bind fun _ hgx => ?_
  refine (Typed.mapB ht.1 hgx ht.2.2).bind fun ix _ => ?_
  refine (Typed.gatherCols (ix := ix) ht.1 x.1 x.2.2.2 hx.1 hx.2.2.2).bind fun xs hxs => ?_
  refine Typed.gatherB.bind fun _ hgy => ?_
  refine (Typed.mapB ht.1 hgy ht.2.2).bind fun iy _ => ?_
  refine (Typed.gatherCols (ix := iy) ht.1 y.1 y.2.2.2 hy.1 hy.2.2.2).bind fun ys hys => ?_
  refine (Typed.prefixB hn hw).bind fun pl hpl => ?_
  refine (Typed.cellsLayB hn hw hpl.1).bind fun _ _ => ?_
  refine (Typed.repath A ".e.1" xs hxs).bind fun _ _ => ?_
  refine (Typed.repath B ".e.2" ys hys).bind fun _ _ => ?_
  exact Typed.canonTAny _

theorem grows_zipB (A B : Obj) (P : TabB) : Grows I (zipB A B P) := by
  unfold zipB
  refine Grows.funT fun Ps => ?_
  rcases Ps with _ | ⟨U, _ | ⟨V, Ts⟩⟩ <;> try exact Grows.throw _
  exact grows_zipBody A B U

theorem typed_zipBAny {m : Nat} (A B : Obj) (P : TabB) : Typed m (fun U => AllGe m U.regs) (zipB A B P) := by
  rw [zipB]
  refine Typed.funTNS (fun Us hU => ?_) (fun Us n fg U s' hr => ?_)
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩ <;> try exact Typed.throw _
    exact (typed_zipBody A B P1 fun a ha => hU a (by simp [ha])).mono fun _ _ => trivial
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩
    · exact Pushes.ns (Pushes.throw _) hr
    · have z : ∀ k : Nat, 0 ≤ k := Nat.zero_le
      have zg : ∀ cs, AllGe 0 (Cols.regs cs) := fun _ _ _ => Nat.zero_le _
      have hp : Pushes 2 (zipBody A B P1) := by
        unfold zipBody
        refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol "zip" _ (zg _))) fun x => ?_
        refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol "zip" _ (zg _))) fun y => ?_
        refine Pushes.bind (k := 1) (l := 1) (Pushes.call1 _ _) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.cellsBoundB (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.expandB (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed Typed.gatherB) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1)
          (Pushes.typed (Typed.gatherCols (z _) _ _ (z _) (zg _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed Typed.gatherB) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1)
          (Pushes.typed (Typed.gatherCols (z _) _ _ (z _) (zg _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.prefixB (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.cellsLayB (z _) (z _) (z _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.repath _ _ _ (zg _))) fun _ => ?_
        refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.repath _ _ _ (zg _))) fun _ => ?_
        exact Pushes.canonT _
      exact Pushes.ns hp hr
    · exact Pushes.ns (Pushes.throw _) hr

-- Upstream definition & theorem from piece 21-zipBody
/-- **`zipB` builds `Tab.zip`**: wraps `zipBody_builds` in `funT_builds` with `Grows` and `Typed`. -/
theorem zipB_builds (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {K A B : Obj}
    {Pv : Tab K (.prod (.arr A) (.arr B))} {Pu : Tab K (.arr (.prod A B))} {P : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hzip : Tab.zip Pv = .ok Pu) (hw : Pv.WF)
    (hPk : ColsOf K P.key) (hPv : ColsOf (.prod (.arr A) (.arr B)) P.val) (hP : TabHolds P Pv rs)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K U.key → ColsOf (.arr (.prod A B)) U.val →
      TabHolds U Pu (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (zipB A B P >>= kk) rs out := by
  let body : List TabB → Bld TabB := fun
    | [U] => zipBody A B U
    | _ => throw "zip: not one table"
  have hGrow (Ts : List TabB) : Grows I (body Ts) := by
    rcases Ts with _ | ⟨U, _ | ⟨V, Ts⟩⟩ <;> try exact Grows.throw _
    exact grows_zipBody A B U
  have hInput : ([P].flatMap TabB.regs).mapM (fun i => rs[i]?) = some (tabVals Pv) := by
    simpa [TabHolds] using hP
  obtain ⟨Us, hUs, hShape, hRegs⟩ := tabsAt_range [P] rs.size []
  rw [List.append_nil] at hUs
  have hRead := mapM_range_append rs (tabVals Pv)
  rw [← mapM_get_length hInput, ← hRegs] at hRead
  have hGe : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hRegs] at ha
    exact (List.mem_range'_1.1 ha).1
  obtain ⟨U, rfl⟩ : ∃ U, Us = [U] := by
    have hl : Us.length = 1 := by simpa using congrArg List.length hShape
    rcases Us with _ | ⟨U, _ | ⟨V, Us⟩⟩ <;> simp at hl
    exact ⟨U, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hShape
  obtain ⟨hUk, hUv⟩ := hShape
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hRead hGe
  have hUk' := ColsOf.shape _ hPk hUk
  have hUv' := ColsOf.shape _ hPv hUv
  have hTyped : Typed rs.size (fun _ => True) (body [U]) :=
    (typed_zipBody A B U (by simpa using hGe)).mono fun _ _ => trivial
  let Q : TabB → Prop := fun W => ColsOf K W.key ∧ ColsOf (.arr (.prod A B)) W.val
  let o := (tabVals Pu).toArray
  have hBuild : ∃ fg', Builds abiOf I fg fg' (body [U] >>= answerRegs Q) (rs ++ (tabVals Pv).toArray) o := by
    refine zipBody_builds h63 hzip hw hUk' hUv' hRead hfo ?_
    intro fg2 W ys _ _ _ hWk hWv hW
    exact ⟨fg2, Builds.answerRegs (P := Q) ⟨hWk, hWv⟩ (tabsRegs_eq _)
      (fun _ => by simpa [o] using reads_of hW)⟩
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hBuild
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := ([P].flatMap TabB.regs).length) hTyped
  change ∃ fg', Builds abiOf I fg fg' (funT [P] body >>= kk) rs out
  refine funT_builds (P := Q) (Us := [U]) (ctys := ctys) (o := o) (pv := (tabVals Pv).toArray)
    (tabsRegs_eq [P]) (fun _ => reads_of hInput) hUs (hB1 #[]) hfo hGrow
    (fun W b xs R rtys h _ hR hy is => hcl W b _ R rtys h hR hy is) ?_
  intro W ⟨hWk, hWv⟩ fg2 rr V ys he hf ho hRR hV
  obtain ⟨A, Y, hA, _, _, hSpec⟩ := tab_spec W
  rw [tabsRegs_eq] at hA
  obtain rfl := (pure_inj hA).symm
  have hLen : rr.toList.length = ([W].flatMap TabB.regs).length := by
    have hSize := mapM_ok_size (hRR "")
    simp only [o, List.size_toArray] at hSize
    simp [hSize, TabB.regs_length hWk hWv Pu]
  obtain ⟨V', hV', hRegs', _, hSk, hSv⟩ := hSpec rr.toList [] hLen
  rw [List.append_nil] at hV'
  have heq := pure_inj (hV.symm.trans hV')
  obtain rfl : V = V' := by simpa only [Prod.mk.injEq, List.cons.injEq, and_true] using heq
  rw [tabsRegs_eq] at hRegs'
  have hRegEq := pure_inj hRegs'
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hRegEq
  have hRead' := holds_of_reg (hRR "")
  rw [← hRegEq] at hRead'
  exact hkk fg2 V ys (FExt.trans ⟨a1, ha1⟩ he) (hb1.trans (GExt.funs he hf)) ho
    (ColsOf.shape _ hWk hSk) (ColsOf.shape _ hWv hSv) (by simpa [o] using hRead')

end Rel.Lang.Plan
