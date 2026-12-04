module

public import Rel.Lang.PlanSound
public import Rel.Lang.PreludeRows

@[expose] public section

/-! # Q5.1: `rowB`'s `dom`/`ran` arm (`RowSound`)

The relation run on the keys in demand, then its key (value) side as a coreflexive (`coreflB`, `Tab.dom`/`Tab.ran`). -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel

/-- `rowB` at a row `kernRows` sends to `GenK.dom`, given one relation. -/
theorem rowB_dom {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``GenK.dom, l)) (A B : Obj)
    (D : Dom) (x : Dom → Bld TabB) :
    rowB r A B D [x] = (x { dom := D.dom <|> D.ran } >>= fun R => coreflB R.n R.key) := by
  unfold rowB; simp only [hl]
  iterate 21 rw [if_neg (by simp)]
  rw [if_pos (by simp)]
  simp

/-- … and to `GenK.ran`. -/
theorem rowB_ran {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``GenK.ran, l)) (A B : Obj)
    (D : Dom) (x : Dom → Bld TabB) :
    rowB r A B D [x] = (x { ran := D.dom <|> D.ran } >>= fun R => coreflB R.n R.val) := by
  unfold rowB; simp only [hl]
  iterate 21 rw [if_neg (by simp)]
  rw [if_pos (by simp)]
  simp

/-- … and given any other number of relations either throws. -/
theorem rowB_corefl_throw {r : Prim} {c : Lean.Name} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (c, l))
    (hc : c = ``GenK.dom ∨ c = ``GenK.ran) (A B : Obj) (D : Dom) (xs : List (Dom → Bld TabB)) (h : xs.length ≠ 1)
    (st) : ∃ e, (rowB r A B D xs).run st = .error e := by
  unfold rowB; simp only [hl]
  rcases hc with rfl | rfl <;>
  · iterate 21 rw [if_neg (by simp)]
    rw [if_pos (by simp)]
    split
    · exact absurd rfl h
    · exact ⟨_, rfl⟩

/-- **The coreflexive arm's node grows the state and is typed** where its relation's is. -/
theorem argB_corefl_grows {r : Prim} {A B : Obj} {at' : Dom → Dom} {side : TabB → Cols}
    (hrow : ∀ D x, rowB r A B D [x] = (x (at' D) >>= fun R => coreflB R.n (side R)))
    (hthr : ∀ D (xs : List (Dom → Bld TabB)), xs.length ≠ 1 → ∀ st, ∃ e, (rowB r A B D xs).run st = .error e)
    (xs : List Res) (hxs : ∀ x ∈ xs, NodeSound x.2.2) (Γ : Slots)
    (hs : ((Tm.prim r : Tm A B).args xs).SlotsOk Γ) (σ : Vars) (hg : VarsGrow Γ σ) :
    (∀ D, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧ ∀ m D, Typed m (fun _ => True) (argB σ D A B (.prim r) xs) := by
  by_cases h : xs.length = 1
  · obtain ⟨⟨C, E, x⟩, rfl⟩ := List.length_eq_one_iff.1 h
    have gx := (hxs _ (List.mem_singleton_self _)).1 Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ hg
    have e : ∀ D, argB σ D A B (.prim r) [⟨C, E, x⟩] =
        (tabB σ (at' D) x >>= fun R => coreflB R.n (side R)) := fun D => by
      rw [argB.eq_4]; exact hrow D _
    refine ⟨fun D => ?_, fun m D => ?_⟩ <;> rw [e]
    · refine Grows.bind ?_ fun R => Grows.coreflB _ _
      rw [tabB]; exact Grows.funT fun _ => gx.1 _
    · exact (Typed.tabB (gx.2 _ _)).bind fun R _ => Typed.coreflBAny _ _
  · have e : ∀ D st, ∃ e, (argB σ D A B (.prim r) xs).run st = .error e := fun D st => by
      rw [argB.eq_4]; exact hthr D _ (by simpa using h) st
    refine ⟨fun D s x s' hr => ?_, fun m D is n fs gs pre x s' _ hr => ?_⟩
    · obtain ⟨_, he⟩ := e D s; rw [he] at hr; cases hr
    · obtain ⟨_, he⟩ := e D _; rw [he] at hr; cases hr

/-- One side known from either of two, as the plan and the code pick it alike. -/
theorem SideHolds.orElse {A : Obj} {rs : Array Val} {d e : Option (Nat × Cols)} {k j : Option ((n : USize) × Vals A n)}
    (h : SideHolds A rs d k) (h' : SideHolds A rs e j) : SideHolds A rs (d <|> e) (k <|> j) := by
  cases d <;> cases k <;> first | exact h' | exact h | exact h.elim

/-- **The `dom` arm**: the relation on the keys in demand, `Tab.dom` of it (`Tab.dom_holds`). Elsewhere than at one
    relation from the row's object the table claimed is an error. -/
theorem rowSound_dom {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``GenK.dom, l))
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : RowSound r := by
  intro A B xs hxs
  have gr := argB_corefl_grows (rowB_dom hl A B)
    (fun D xs h st => rowB_corefl_throw hl (.inl rfl) A B D xs h st) xs hxs
  by_cases h : ∃ (E : Obj) (x : Tm A E), B = A ∧ xs = [⟨A, E, x⟩]
  case neg =>
    refine ⟨gr, fun _ _ _ => .error "dom: not one relation from the object", fun _ _ _ _ _ _ _ _ _ => ?_⟩
    intro K _ _ _ _ _ hU
    cases hU
  obtain ⟨E, x, hBA, rfl⟩ := h
  subst B
  obtain ⟨Tx, bTx⟩ := (hxs _ (List.mem_singleton_self _)).2
  refine ⟨gr, fun dem θ K => Tx dem θ ⟨K.dom <|> K.ran, none, none⟩ >>= Tab.dom, ?_⟩
  intro Γ hs σ ω ρ θ R0 hg hσ K hok hA _ hK u hu
  have bx : BldSound Γ R0 (PlanOk σ ω · x) (fun D => tabB σ D x) (x.den ρ) (Tx σ.dem θ) :=
    bTx Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ ω ρ θ R0 hg hσ
  rw [planOk_args σ _ _ (List.cons_ne_nil _ _), List.map_cons, List.map_nil, SpineOk] at hok
  obtain ⟨hr, ⟨-, hcols⟩, hx⟩ := hok
  have hrs : rowShapes r K.shape = [(K.dom.isSome || K.ran.isSome, false, false)] := by
    unfold rowShapes; rw [hl]; simp [Rel.Known.shape]
  have hox : PlanOk σ ω (Rel.Known.shape (A := A) (B := E) ⟨K.dom <|> K.ran, none, none⟩) x := by
    refine hx _ (List.mem_singleton_self _) _ ?_
    rw [hrs, List.mem_singleton]
    simp only [Rel.Known.shape]
    cases K.dom <;> simp
  have hsym : r.sym = "dom" := by
    have : (r.sym, (``GenK.dom, l)) ∈ kernRows := by
      obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.1 hl
      simp [he]
    simp [kernRows, List.mem_map, List.mem_append] at this
    grind
  have hrow : r = domRow := by
    have e : prims.filter (fun p => p.sym == "dom") = [domRow] := rfl
    have : r ∈ prims.filter (fun p => p.sym == "dom") := List.mem_filter.2 ⟨hr, by simp [hsym]⟩
    rw [e] at this
    exact List.mem_singleton.1 this
  obtain ⟨Rv, hRv, hdom⟩ := GenK.bind_ok hu
  have kK : (⟨K.dom <|> K.ran, none, none⟩ : Known A E).WF := by
    refine ⟨?_, trivial, trivial⟩
    have h1 := hK.1
    have h2 := hK.2.1
    show (K.dom <|> K.ran).elim True _
    revert h1 h2
    cases K.dom
    · exact fun _ h2 => h2
    · exact fun h1 _ => h1
  obtain ⟨wR, rR, bR⟩ := bx (K := ⟨K.dom <|> K.ran, none, none⟩) hox hA (hcols _ (List.mem_singleton_self _)).2 kK Rv hRv
  refine ⟨Tab.dom_wf hdom wR, ?_, ?_⟩
  · intro a b ha hb _
    have hx' := (GenK.reps_iff _ _ _).1 rR Rv rfl
    have e : (((Tm.prim r : Tm A A).args [⟨A, E, x⟩]).den ρ) = 𝟙 _ ∩ x.den ρ ≫ (x.den ρ)° := by
      subst hrow
      refine Eq.trans ?_ (Prim.den_domRow (x.den ρ))
      simp [Tm.args, Tm.den, Tm.argDen]
    rw [e]
    refine (Tab.dom_holds hdom wR.1 a b).trans (and_congr_right fun hab => ?_)
    subst hab
    refine exists_congr fun y => ?_
    exact (hx' a y (GenK.side_or ha hb) rfl trivial).trans ⟨fun h => ⟨h, h⟩, And.left⟩
  intro D rs fg kk out hR0 hD hfo hI hkk
  have eb : argB σ D A A (.prim r) [⟨A, E, x⟩] =
      (tabB σ { dom := D.dom <|> D.ran } x >>= fun R => coreflB R.n R.key) := by
    rw [argB.eq_4]; exact rowB_dom hl A A D _
  show ∃ fg', Builds abiOf _ fg fg' (argB σ D _ _ (.prim r) [⟨A, E, x⟩] >>= kk) rs out
  rw [eb, bind_assoc]
  refine bR (D := { dom := D.dom <|> D.ran }) (rs := rs) hR0 ⟨hD.1.orElse hD.2.1, trivial, trivial⟩ hfo hI
    fun fg1 W ys1 he1 hE1 ho1 w1 _ hW => ?_
  have e1 : W.regs = W.n :: (Cols.regs W.key ++ Cols.regs W.val) := by simp [TabB.regs, Cols.regs_append]
  unfold TabHolds tabVals at hW
  rw [e1] at hW
  obtain ⟨hn, hkv⟩ := mapM_get_cons hW
  obtain ⟨hk, -⟩ := mapM_split (ColsOf.regs_length w1 Rv.key) hkv
  obtain ⟨z, hz, hzs⟩ := zMax_ok Rv.n
  refine coreflB_dom_builds h63 w1 hk hn hdom hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) ho1
    fun fg2 U ys2 he2 hE2 ho2 s1 s2 hU => ?_
  obtain ⟨e1', he1⟩ := he1
  obtain ⟨e2', he2⟩ := he2
  have ea : rs ++ ys1 ++ ys2 = rs ++ (ys1 ++ ys2) := by simp [Array.append_assoc]
  rw [ea]
  exact hkk fg2 U _ ⟨e1' ++ e2', by rw [he2, he1]; simp [Array.append_assoc]⟩ (hE1.trans hE2) ho2
    (ColsOf.shape _ w1 s1) (ColsOf.shape _ w1 s2) (ea ▸ hU)

/-- **The `ran` arm**: `rowSound_dom` mirrored, the relation on the values in demand, `Tab.ran` of it. -/
theorem rowSound_ran {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``GenK.ran, l))
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : RowSound r := by
  intro A B xs hxs
  have gr := argB_corefl_grows (rowB_ran hl A B)
    (fun D xs h st => rowB_corefl_throw hl (.inr rfl) A B D xs h st) xs hxs
  by_cases h : ∃ (E : Obj) (x : Tm E A), B = A ∧ xs = [⟨E, A, x⟩]
  case neg =>
    refine ⟨gr, fun _ _ _ => .error "ran: not one relation into the object", fun _ _ _ _ _ _ _ _ _ => ?_⟩
    intro K _ _ _ _ _ hU
    cases hU
  obtain ⟨E, x, hBA, rfl⟩ := h
  subst B
  obtain ⟨Tx, bTx⟩ := (hxs _ (List.mem_singleton_self _)).2
  refine ⟨gr, fun dem θ K => Tx dem θ ⟨none, K.dom <|> K.ran, none⟩ >>= Tab.ran, ?_⟩
  intro Γ hs σ ω ρ θ R0 hg hσ K hok hA _ hK u hu
  have bx : BldSound Γ R0 (PlanOk σ ω · x) (fun D => tabB σ D x) (x.den ρ) (Tx σ.dem θ) :=
    bTx Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ ω ρ θ R0 hg hσ
  rw [planOk_args σ _ _ (List.cons_ne_nil _ _), List.map_cons, List.map_nil, SpineOk] at hok
  obtain ⟨hr, ⟨-, hcols⟩, hx⟩ := hok
  have hrs : rowShapes r K.shape = [(false, K.dom.isSome || K.ran.isSome, false)] := by
    unfold rowShapes; rw [hl]; simp [Rel.Known.shape]
  have hox : PlanOk σ ω (Rel.Known.shape (A := E) (B := A) ⟨none, K.dom <|> K.ran, none⟩) x := by
    refine hx _ (List.mem_singleton_self _) _ ?_
    rw [hrs, List.mem_singleton]
    simp only [Rel.Known.shape]
    cases K.dom <;> simp
  have hsym : r.sym = "ran" := by
    have : (r.sym, (``GenK.ran, l)) ∈ kernRows := by
      obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.1 hl
      simp [he]
    simp [kernRows, List.mem_map, List.mem_append] at this
    grind
  have hrow : r = ranRow := by
    have e : prims.filter (fun p => p.sym == "ran") = [ranRow] := rfl
    have : r ∈ prims.filter (fun p => p.sym == "ran") := List.mem_filter.2 ⟨hr, by simp [hsym]⟩
    rw [e] at this
    exact List.mem_singleton.1 this
  obtain ⟨Rv, hRv, hran⟩ := GenK.bind_ok hu
  have kK : (⟨none, K.dom <|> K.ran, none⟩ : Known E A).WF := by
    refine ⟨trivial, ?_, trivial⟩
    have h1 := hK.1
    have h2 := hK.2.1
    show (K.dom <|> K.ran).elim True _
    revert h1 h2
    cases K.dom
    · exact fun _ h2 => h2
    · exact fun h1 _ => h1
  obtain ⟨wR, rR, bR⟩ := bx (K := ⟨none, K.dom <|> K.ran, none⟩) hox (hcols _ (List.mem_singleton_self _)).1 hA kK Rv hRv
  refine ⟨Tab.ran_wf hran wR, ?_, ?_⟩
  · intro a b ha hb _
    have hx' := (GenK.reps_iff _ _ _).1 rR Rv rfl
    have e : (((Tm.prim r : Tm A A).args [⟨E, A, x⟩]).den ρ) = 𝟙 _ ∩ (x.den ρ)° ≫ (x.den ρ)°° := by
      subst hrow
      refine Eq.trans ?_ (Prim.den_ranRow (x.den ρ))
      simp [Tm.args, Tm.den, Tm.argDen]
    rw [e]
    refine (Tab.ran_holds hran wR.2 a b).trans (and_congr_right fun hab => ?_)
    subst hab
    refine exists_congr fun y => ?_
    exact (hx' y a rfl (GenK.side_or ha hb) trivial).trans ⟨fun h => ⟨h, h⟩, And.left⟩
  intro D rs fg kk out hR0 hD hfo hI hkk
  have eb : argB σ D A A (.prim r) [⟨E, A, x⟩] =
      (tabB σ { ran := D.dom <|> D.ran } x >>= fun R => coreflB R.n R.val) := by
    rw [argB.eq_4]; exact rowB_ran hl A A D _
  show ∃ fg', Builds abiOf _ fg fg' (argB σ D _ _ (.prim r) [⟨E, A, x⟩] >>= kk) rs out
  rw [eb, bind_assoc]
  refine bR (D := { ran := D.dom <|> D.ran }) (rs := rs) hR0 ⟨trivial, hD.1.orElse hD.2.1, trivial⟩ hfo hI
    fun fg1 W ys1 he1 hE1 ho1 w1 w2 hW => ?_
  have e1 : W.regs = W.n :: (Cols.regs W.key ++ Cols.regs W.val) := by simp [TabB.regs, Cols.regs_append]
  unfold TabHolds tabVals at hW
  rw [e1] at hW
  obtain ⟨hn, hkv⟩ := mapM_get_cons hW
  obtain ⟨-, hv⟩ := mapM_split (ColsOf.regs_length w1 Rv.key) hkv
  obtain ⟨z, hz, hzs⟩ := zMax_ok Rv.n
  refine coreflB_ran_builds h63 w2 hv hn hran hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) ho1
    fun fg2 U ys2 he2 hE2 ho2 s1 s2 hU => ?_
  obtain ⟨e1', he1⟩ := he1
  obtain ⟨e2', he2⟩ := he2
  have ea : rs ++ ys1 ++ ys2 = rs ++ (ys1 ++ ys2) := by simp [Array.append_assoc]
  rw [ea]
  exact hkk fg2 U _ ⟨e1' ++ e2', by rw [he2, he1]; simp [Array.append_assoc]⟩ (hE1.trans hE2) ho2
    (ColsOf.shape _ w2 s1) (ColsOf.shape _ w2 s2) (ea ▸ hU)

end Rel.Lang.Plan
