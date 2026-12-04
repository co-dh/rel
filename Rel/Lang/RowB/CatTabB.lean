module

public import Rel.Lang.RowB.MapFoldB

@[expose] public section

/-! # `catTabB` builds `Tab.cat` -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

theorem grows_catTabBody (B : Obj) (Ps : List TabB) : Grows I (match Ps with
    | [P] => do
      canonT ⟨P.n, P.key, [← cellCatB B P.n (← arrCol "cat" (P.val.take 1)) (← arrCol "cat" (P.val.drop 1))]⟩
    | _ => throw "cat: not one table" : Bld TabB) := by
  rcases Ps with _ | ⟨T1, _ | ⟨T2, Ps⟩⟩ <;> try exact Grows.throw _
  have ha : ∀ s cs, Grows I (arrCol s cs) := fun s cs => by
    unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _
  exact (ha _ _).bind fun _ => (ha _ _).bind fun _ => (grows_cellCatB _ _ _ _).bind fun _ => Grows.canonT _

theorem grows_catTabB (B : Obj) (P : TabB) : Grows I (catTabB B P) := by
  unfold catTabB
  exact Grows.funT fun Ps => grows_catTabBody B Ps

/-- **`catTabB` runs** on a table of pairs of arrays: what a fold round's `FoldElseRuns` asks of its step. -/
theorem runs_catTabB {K : Obj} (B : Obj) {P : TabB} (hPk : ColsOf K P.key)
    (hPv : ColsOf (.prod (.arr B) (.arr B)) P.val) :
    Runs I (fun U => ColsOf K U.key ∧ ColsOf (.arr B) U.val) (catTabB B P) := by
  unfold catTabB
  refine (Runs.funT (Q := fun U => ColsOf K U.key ∧ ColsOf (.arr B) U.val) ?_ ?_).mono
    fun V ⟨U, ⟨hk, hv⟩, h1, h2⟩ => ⟨ColsOf.shape _ hk h1, ColsOf.shape _ hv h2⟩
  · intro Us hUs
    rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩
    · simp at hUs
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hUs
      have hP1k : ColsOf K P1.key := ColsOf.shape _ hPk hUs.1
      have hP1v : ColsOf (.prod (.arr B) (.arr B)) P1.val := ColsOf.shape _ hPv hUs.2
      obtain ⟨k1, k2, hk_eq, hk1, hk2⟩ := hP1v
      obtain ⟨p1, m1, lo1, hi1, f1, rfl, hf1⟩ := hk1
      obtain ⟨p2, m2, lo2, hi2, f2, rfl, hf2⟩ := hk2
      dsimp only
      rw [hk_eq]
      simp only [List.take_left' (by simp : [Col.arr p1 m1 lo1 hi1 f1].length = 1),
        List.drop_left' (by simp : [Col.arr p1 m1 lo1 hi1 f1].length = 1), arrCol, pure_bind]
      refine (runs_cellCatB (I := I) B P1.n hf1 hf2 m1 lo1 hi1 m2 lo2 hi2).bind fun cc hcc => ?_
      exact (Runs.canonT _).mono fun U ⟨hUk, hUv⟩ => ⟨ColsOf.shape _ hP1k hUk, ColsOf.shape _ hcc hUv⟩
    · simp at hUs
  · intro lv Us hU
    rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩ <;> try exact Typed.throw _
    have hP1 : AllGe lv P1.regs := fun a ha => hU a (by simp [ha])
    have hn1 : lv ≤ P1.n := hP1 _ (by simp [TabB.regs])
    have hv : AllGe lv (Cols.regs P1.val) := fun a ha => hP1 a (by simp [TabB.regs, Cols.regs_append, ha])
    exact (Typed.arrCol _ _ (fun a ha => hv a (by
        rw [← List.take_append_drop 1 P1.val, Cols.regs_append]; exact List.mem_append_left _ ha))).bind fun x hx =>
      (Typed.arrCol _ _ (fun a ha => hv a (by
        rw [← List.take_append_drop 1 P1.val, Cols.regs_append]; exact List.mem_append_right _ ha))).bind fun y hy =>
      (typed_cellCatB B hn1 hx hy).bind fun cc _ => (Typed.canonTAny _).mono fun _ _ => trivial

/-- **`catTabB` builds `Tab.cat`**: `funT` over `[P]`, `cellCatB_builds` on the two array columns, `canonT_builds`. -/
theorem catTabB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {K B : Obj}
    {Pv : Tab K (.prod (.arr B) (.arr B))} {Pu : Tab K (.arr B)} {P : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hcat : Tab.cat Pv = .ok Pu) (hw : Pv.WF)
    (hPk : ColsOf K P.key) (hPv : ColsOf (.prod (.arr B) (.arr B)) P.val) (hP : TabHolds P Pv rs)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K U.key → ColsOf (.arr B) U.val →
      TabHolds U Pu (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (catTabB B P >>= kk) rs out := by
  simp only [Tab.cat, Bind.bind, Except.bind] at hcat
  split at hcat; · cases hcat
  rename_i Z hZ
  have hRc : Tab.canon ⟨Pv.n, Pv.key, Z⟩ = .ok Pu := hcat
  obtain ⟨zc, hzc, hsc⟩ := canOK_total (⟨Pv.n, Pv.key, Z⟩ : Tab K (.arr B))
  have hpv_regs : ([P].flatMap TabB.regs).mapM (fun i => rs[i]?) = some (tabVals Pv) := by
    simpa [TabHolds] using hP
  obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [P] rs.size []
  rw [List.append_nil] at hUs
  have hall := mapM_range_append rs (tabVals Pv)
  rw [← mapM_get_length hpv_regs, ← hreg] at hall
  have hge : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
  obtain ⟨U, rfl⟩ : ∃ U, Us = [U] := by
    have hl : Us.length = 1 := by simpa using congrArg List.length hsh
    rcases Us with _ | ⟨U, _ | ⟨U2, Us⟩⟩ <;> simp at hl
    exact ⟨U, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
  obtain ⟨hsk, hsv⟩ := hsh
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall hge
  have hUk : ColsOf K U.key := ColsOf.shape K hPk hsk
  have hUv : ColsOf (.prod (.arr B) (.arr B)) U.val := ColsOf.shape (.prod (.arr B) (.arr B)) hPv hsv
  obtain ⟨u1, u2, hu_eq, hu1, hu2⟩ := hUv
  obtain ⟨p1, m1r, lo1r, hi1r, fx, rfl, hfx⟩ := hu1
  obtain ⟨p2, m2r, lo2r, hi2r, fy, rfl, hfy⟩ := hu2
  have hA : tabsRegs [P] = Pure.pure ([P].flatMap TabB.regs) := tabsRegs_eq [P]
  have hUge : AllGe rs.size (Cols.regs ([Col.arr p1 m1r lo1r hi1r fx] ++ [Col.arr p2 m2r lo2r hi2r fy])) :=
    fun a ha => hge a (by rw [TabB.regs_eq, hu_eq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ ha))
  have hUn : rs.size ≤ U.n := hge _ (by rw [TabB.regs_eq]; simp)
  have hUkey : AllGe rs.size (Cols.regs U.key) := fun a ha =>
    hge a (by rw [TabB.regs_eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ ha))
  have hb_typed : Typed rs.size (fun _ => True) (match [U] with
      | [P] => do
        canonT ⟨P.n, P.key, [← cellCatB B P.n (← arrCol "cat" (P.val.take 1)) (← arrCol "cat" (P.val.drop 1))]⟩
      | _ => throw "cat: not one table" : Bld TabB) := by
    dsimp only
    rw [hu_eq]
    simp only [List.take_left' (by simp : [Col.arr p1 m1r lo1r hi1r fx].length = 1),
      List.drop_left' (by simp : [Col.arr p1 m1r lo1r hi1r fx].length = 1), arrCol, pure_bind]
    have g1 : rs.size ≤ m1r := hUge _ (by simp [Cols.regs, Col.regs])
    have g2 : rs.size ≤ lo1r := hUge _ (by simp [Cols.regs, Col.regs])
    have g3 : rs.size ≤ hi1r := hUge _ (by simp [Cols.regs, Col.regs])
    have g4 : AllGe rs.size (Cols.regs fx) := fun a ha => hUge a (by simp [Cols.regs, Col.regs, ha])
    have g5 : rs.size ≤ m2r := hUge _ (by simp [Cols.regs, Col.regs])
    have g6 : rs.size ≤ lo2r := hUge _ (by simp [Cols.regs, Col.regs])
    have g7 : rs.size ≤ hi2r := hUge _ (by simp [Cols.regs, Col.regs])
    have g8 : AllGe rs.size (Cols.regs fy) := fun a ha => hUge a (by simp [Cols.regs, Col.regs, ha])
    refine (typed_cellCatB B hUn ⟨g1, g2, g3, g4⟩ ⟨g5, g6, g7, g8⟩).bind fun cc hcc => ?_
    refine (Typed.canonT _ (fun a ha => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, Cols.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | ha | ha
    · exact hUn
    · exact hUkey a ha
    · exact hcc a ha
  have hb_builds : ∃ fg1, Builds abiOf I fg fg1 ((match [U] with
      | [P] => do
        canonT ⟨P.n, P.key, [← cellCatB B P.n (← arrCol "cat" (P.val.take 1)) (← arrCol "cat" (P.val.drop 1))]⟩
      | _ => throw "cat: not one table" : Bld TabB)
        >>= answerRegs (fun W => ColsOf K W.key ∧ ColsOf (.arr B) W.val))
      (rs ++ (tabVals Pv).toArray) (tabVals Pu).toArray := by
    dsimp only
    rw [hu_eq]
    simp only [List.take_left' (by simp : [Col.arr p1 m1r lo1r hi1r fx].length = 1),
      List.drop_left' (by simp : [Col.arr p1 m1r lo1r hi1r fx].length = 1), arrCol, pure_bind, bind_assoc]
    have hall' : U.regs.mapM (fun i => (rs ++ (tabVals Pv).toArray)[i]?) = some (tabVals Pv) := hall
    obtain ⟨hnU, hxU⟩ := mapM_get_cons hall'
    simp only [Cols.regs_append] at hxU
    obtain ⟨hxU_k, hxU_v⟩ := mapM_split (ColsOf.regs_length hUk Pv.key) hxU
    rcases hv1 : Pv.val.1 with ⟨m1, lo1, hi1, f1⟩
    rcases hv2 : Pv.val.2 with ⟨m2, lo2, hi2, f2⟩
    have hpv : Pv.val = (⟨m1, (lo1, hi1, f1)⟩, ⟨m2, (lo2, hi2, f2)⟩) := Prod.ext hv1 hv2
    have hxv : (Cols.regs [Col.arr p1 m1r lo1r hi1r fx] ++ Cols.regs [Col.arr p2 m2r lo2r hi2r fy]).mapM
        (fun i => (rs ++ (tabVals Pv).toArray)[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := Pv.n) ⟨m1, (lo1, hi1, f1)⟩ ++
          ValsB.regVals (o := false) (A := .arr B) (n := Pv.n) ⟨m2, (lo2, hi2, f2)⟩) := by
      rw [← Cols.regs_append, ← hu_eq]
      have hreg_eq : ValsB.regVals Pv.val =
          ValsB.regVals (o := false) (A := .arr B) (n := Pv.n) ⟨m1, (lo1, hi1, f1)⟩ ++
            ValsB.regVals (o := false) (A := .arr B) (n := Pv.n) ⟨m2, (lo2, hi2, f2)⟩ := by
        rw [hpv]; rfl
      rw [← hreg_eq]
      exact hxU_v
    have hX1 : ColsOf (.arr B) [Col.arr p1 m1r lo1r hi1r fx] := ⟨p1, m1r, lo1r, hi1r, fx, rfl, hfx⟩
    obtain ⟨hx1, hx2⟩ := mapM_split (ColsOf.regs_length hX1 ⟨m1, (lo1, hi1, f1)⟩) hxv
    have hx1c : (m1r :: lo1r :: hi1r :: Cols.regs fx).mapM (fun i => (rs ++ (tabVals Pv).toArray)[i]?) =
        some (Val.size m1 :: Reg.put lo1.enc :: Reg.put hi1.enc :: f1.regVals) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hx1
    have hx2c : (m2r :: lo2r :: hi2r :: Cols.regs fy).mapM (fun i => (rs ++ (tabVals Pv).toArray)[i]?) =
        some (Val.size m2 :: Reg.put lo2.enc :: Reg.put hi2.enc :: f2.regVals) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hx2
    obtain ⟨hm1, h1a⟩ := mapM_get_cons hx1c
    obtain ⟨hlo1, h1b⟩ := mapM_get_cons h1a
    obtain ⟨hhi1, hf1⟩ := mapM_get_cons h1b
    obtain ⟨hm2, h2a⟩ := mapM_get_cons hx2c
    obtain ⟨hlo2, h2b⟩ := mapM_get_cons h2a
    obtain ⟨hhi2, hf2⟩ := mapM_get_cons h2b
    have hZ' : Vals.cat ⟨m1, lo1, hi1, f1⟩ ⟨m2, lo2, hi2, f2⟩ = .ok Z := by rw [← hv1, ← hv2]; exact hZ
    have hw1 : Vals.WF (A := .arr B) ⟨m1, (lo1, hi1, f1)⟩ := by rw [← hv1]; exact hw.2.1
    have hw2 : Vals.WF (A := .arr B) ⟨m2, (lo2, hi2, f2)⟩ := by rw [← hv2]; exact hw.2.2
    refine cellCatB_builds (px := "") (py := "") hc h63 hZ' hw1 hw2 hfx hfy hnU hm1 hlo1 hhi1 hf1 hm2 hlo2 hhi2
      hf2 hfo ?_
    intro fg2 c' ys4 he4 hf4 ho4 hc' hr_c'
    have hE4 : Extends (rs ++ (tabVals Pv).toArray) (rs ++ (tabVals Pv).toArray ++ ys4) := fun h => get_app h
    have hnU4 := hE4 hnU
    have hxU_k_4 := mapM_extends hE4 hxU_k
    refine canonT_builds (a := K) (b := .arr B) (R := ⟨Pv.n, Pv.key, Z⟩) (R' := Pu)
      (T := ⟨U.n, U.key, [c']⟩) h63 hUk hc' ?_ hRc hzc hsc ho4 ?_
    · simp only [TabB.regs, Cols.regs_append, Cols.regs, List.append_nil]
      refine omapM_cons.mpr ⟨_, _, hnU4, ?_, rfl⟩
      rw [List.mapM_append, hxU_k_4, hr_c']
      rfl
    · intro fg3 W ys5 he5 hf5 ho5 hs1 hs2 hrW
      refine ⟨fg3, Builds.answerRegs ⟨ColsOf.shape _ hUk hs1, ColsOf.shape _ hc' hs2⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hrW)⟩
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hb_builds
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := ([P].flatMap TabB.regs).length) (rs := rs)
    (by simpa [← hreg] using hb_typed)
  unfold catTabB
  refine funT_builds (P := fun W => ColsOf K W.key ∧ ColsOf (.arr B) W.val) (fg1 := fg1)
    (Us := [U]) (A := [P].flatMap TabB.regs) (pv := (tabVals Pv).toArray) (o := (tabVals Pu).toArray) (ctys := ctys)
    hA (fun _ => reads_of (by simpa using hpv_regs)) hUs (hB1 #[]) hfo (grows_catTabBody B)
    (fun U' body xs R rtys h _ hR hy is => hcl U' body _ R rtys (by simpa [← hreg] using h) hR hy is) ?_
  intro U' ⟨hU'k, hU'v⟩ fg2 R' V ys he hf ho' hR' hV'
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : R'.toList.length = U'.regs.length := by
    have h1 := mapM_ok_size (hR' "")
    have h2 := ColsOf.regs_length hU'k Pu.key
    have h3 := ColsOf.regs_length hU'v Pu.val
    simp only [TabB.regs, Cols.regs_append, List.length_cons, List.length_append]
    simp only [tabVals] at h1
    simp at h1 ⊢
    omega
  obtain ⟨V', f1, f2, -, f4, f5⟩ := u4 R'.toList [] (by simpa using hl)
  rw [List.append_nil] at f1
  obtain rfl : V = V' := by
    have := pure_inj (hV'.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hR' "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e2, he2⟩ := he
  exact hkk fg2 V ys ⟨a1 ++ e2, by rw [he2, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e2, he2⟩ hf)) ho'
    (ColsOf.shape _ hU'k f4) (ColsOf.shape _ hU'v f5) (by unfold TabHolds tabVals; simpa using hread)

end Rel.Lang.Plan
