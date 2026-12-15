import Rel.Programs.ListFixCalc

/-! # Laws of `N` (B&dM's fixed-length vectors, `vecRelator`) on the prelude's vector rows

`setifyN`, `trans` and `moves` are lax natural (`Core.laxNat` instances `setifyT`, `transT`, `movesT`), B&dM §7.4
p.182. Stated on the prelude rows, so they sit above `Rel.Programs.ListFixCalc` instead of in `Laws/Prog.lean`. -/

open CategoryTheory Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.ListFix
variable {A B C D : Obj} {n : ℕ}

theorem f2get {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ {i : ℕ} {a : α}, xs[i]? = some a → ∃ b, ys[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hr _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hr⟩
  | _, _, .cons _ ht, _ + 1, _, h => by simpa using f2get ht (by simpa using h)

theorem f2ex {α β : Type} {R : α → β → Prop} : ∀ (xs : List α), (∀ x ∈ xs, ∃ y, R x y) → ∃ ys, List.Forall₂ R xs ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := f2ex xs fun z hz => h z (by simp [hz])
    exact ⟨y :: ys, .cons hy hys⟩

theorem vecMap_iff (S : A ⟶ B) (v : (A.vec n).El) (w : (B.vec n).El) : N S v w ↔ List.Forall₂ S v.1 w.1 :=
  ⟨by rintro ⟨_, rfl, m, hm, rfl⟩; exact hm, fun h => ⟨_, rfl, _, h, rfl⟩⟩

theorem tau_iff (a : A.El) (s : A.P.El) : (τ : A ⟶ A.P) a s ↔ ∀ b, b ∈ s.1 ↔ a = b := Rel.Lang.lamSet_iff _ a s

theorem setInsert_iff (x : A.El) (s s' : A.P.El) : (setInsert : A × A.P ⟶ A.P) (x, s) s' ↔ ∀ b, b ∈ s'.1 ↔ b = x ∨ b ∈ s.1 := by
  refine (Rel.Lang.lamSet_iff _ _ _).trans (forall_congr' fun b => iff_congr Iff.rfl ?_)
  show (b = x ∨ ∃ w, w = s ∧ (elems ≫ «∋») w b) ↔ _
  exact or_congr Iff.rfl (exists_eq_left.trans (Rel.Lang.elemsDen_memDen s b))

theorem zipN_iff (a : (A.vec n).El) (c : (B.vec n).El) (z : ((A × B).vec n).El) : (zipN : A.vec n × B.vec n ⟶ _) (a, c) z ↔ z.1 = a.1.zip c.1 := by
  constructor
  · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩, _, rfl, h⟩; exact h.symm
  · intro h; exact ⟨(a.1, c.1), ⟨rfl, rfl⟩, _, rfl, h.symm⟩

@[rel law] theorem setifyNLax (S : A ⟶ B) : N S ≫ setifyN ≤ (setifyN : A.vec n ⟶ A.P) ≫ P S := by
  have h : L S ≫ setify ≤ setify ≫ P S := lamLax lamListMemDom (memLax S) (by
    have := memLax S°; rw [L, Rel.Lang.listRelator.map_recip] at this; exact this)
  unfold setifyN
  rintro v s ⟨w, hw, l, rfl, hs⟩
  obtain ⟨t, ht, hp⟩ := h v.1 s ⟨w.1, (vecMap_iff _ _ _).1 hw, hs⟩
  exact ⟨t, ⟨v.1, rfl, ht⟩, hp⟩

/-- the sets of `trans(l)`: the one at index `i` holds the members at `i` of the tuples of `l` -/
abbrev TSpec (l : List (A.vec n).El) (t : (A.P.vec n).El) : Prop :=
  ∀ (i : ℕ) (s : A.P.El), t.1[i]? = some s → ∀ b, b ∈ s.1 ↔ ∃ v ∈ l, v.1[i]? = some b

theorem transSpec : ∀ (l : List (A.vec n).El) (t : (A.P.vec n).El),
    Rel.Lang.fold1Den (N τ) (zipN ≫ N setInsert) l t → TSpec l t
  | [], t, h => absurd h (Rel.Lang.fold1Den_nil _ _ t)
  | a :: ys, t, h => by
    rcases (Rel.Lang.fold1Den_cons _ _ a ys t).1 h with ⟨rfl, hw⟩ | ⟨c, hc, z, hz, hs⟩
    · intro i s hi b
      obtain ⟨x, hx, hxs⟩ := f2get ((vecMap_iff _ _ _).1 hw).flip hi
      rw [(tau_iff x s).1 hxs b]; simp [hx, eq_comm]
    · have ih := transSpec ys c hc
      intro i s hi b
      obtain ⟨p, hp, hps⟩ := f2get ((vecMap_iff _ _ _).1 hs).flip hi
      rw [(zipN_iff a c z).1 hz, List.getElem?_zip_eq_some] at hp
      obtain ⟨x, s0⟩ := p
      obtain ⟨hx, hs0⟩ := hp
      rw [(setInsert_iff x s0 s).1 hps b, ih i s0 hs0 b]
      simp [hx, eq_comm]

theorem transTotal : ∀ (l : List (A.vec n).El), l ≠ [] → ∃ t, Rel.Lang.fold1Den (N τ) (zipN ≫ N setInsert) l t
  | [], h => absurd rfl h
  | [a], _ => by
    obtain ⟨m, hm⟩ := f2ex (R := (τ : A ⟶ A.P)) a.1 fun x _ => by
      obtain ⟨s, hs⟩ := Rel.Lang.set_of_list [x]
      exact ⟨s, (tau_iff x s).2 fun b => by rw [hs b]; simp [eq_comm]⟩
    exact ⟨⟨m, (List.Forall₂.length_eq hm).symm.trans a.2⟩,
      (Rel.Lang.fold1Den_cons _ _ a [] _).2 (.inl ⟨rfl, (vecMap_iff _ _ _).2 hm⟩)⟩
  | a :: y :: ys, _ => by
    obtain ⟨c, hc⟩ := transTotal (y :: ys) (by simp)
    let z : ((A × A.P).vec n).El := ⟨a.1.zip c.1, by simp [a.2, c.2]⟩
    obtain ⟨m, hm⟩ := f2ex (R := (setInsert : A × A.P ⟶ A.P)) z.1 fun p _ => by
      obtain ⟨s, hs⟩ := Rel.Lang.set_of_list (p.1 :: p.2.1)
      exact ⟨s, (setInsert_iff p.1 p.2 s).2 fun b => by rw [hs b]; simp⟩
    exact ⟨⟨m, (List.Forall₂.length_eq hm).symm.trans z.2⟩, (Rel.Lang.fold1Den_cons _ _ a _ _).2
      (.inr ⟨c, hc, z, (zipN_iff a c z).2 rfl, (vecMap_iff _ _ _).2 hm⟩)⟩

theorem transDen : (Prelude.trans : (A.vec n).P ⟶ A.P.vec n) = elems ≫ Rel.Lang.fold1Den (N τ) (zipN ≫ N setInsert) := by
  unfold Prelude.trans fold1 snoc cat; rw [snocRow, fold1Row]

@[rel law] theorem transLax (S : A ⟶ B) : P (N S) ≫ Prelude.trans ≤ (Prelude.trans : (A.vec n).P ⟶ A.P.vec n) ≫ N (P S) := by
  rw [transDen, transDen]
  rintro xs t ⟨ys, hp, l, rfl, hf⟩
  have hne : ys.1 ≠ [] := fun h => Rel.Lang.fold1Den_nil _ _ t (h ▸ hf)
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
  have hpm := (powerMap_iff _ _ _).1 hp
  obtain ⟨v, hv, -⟩ := hpm.1 y hy
  obtain ⟨u, hu⟩ := transTotal xs.1 (List.ne_nil_of_mem hv)
  refine ⟨u, ⟨xs.1, rfl, hu⟩, (vecMap_iff _ _ _).2 ?_⟩
  have su := transSpec _ _ hu
  have st := transSpec _ _ hf
  rw [← Rel.Lang.mapDen_all2, Rel.Lang.mapDen_iff]
  refine ⟨by rw [u.2, t.2], fun i h1 h2 => (powerMap_iff _ _ _).2 ⟨fun c hc => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨w, hw, hwi⟩ := (st i _ (List.getElem?_eq_getElem h2) c).1 hc
    obtain ⟨v, hv, hvw⟩ := hpm.1 w hw
    obtain ⟨a, hva, hs⟩ := f2get ((vecMap_iff _ _ _).1 hvw).flip hwi
    exact ⟨a, (su i _ (List.getElem?_eq_getElem h1) a).2 ⟨v, hv, hva⟩, hs⟩
  · obtain ⟨v, hv, hvi⟩ := (su i _ (List.getElem?_eq_getElem h1) a).1 ha
    obtain ⟨w, hw, hvw⟩ := hpm.2 v hv
    obtain ⟨c, hwc, hs⟩ := f2get ((vecMap_iff _ _ _).1 hvw) hvi
    exact ⟨c, (st i _ (List.getElem?_eq_getElem h2) c).2 ⟨w, hw, hwc⟩, hs⟩



def toListNT (n : ℕ) : Oplax.OplaxTrans (vecRelator n).toStrict.toOplax arrRelator.toStrict.toOplax :=
  Core.laxNat (vecRelator n) arrRelator (fun _ => toListN) fun R => le_of_eq (toListNNat R)
def toListNConvT (n : ℕ) : Oplax.OplaxTrans arrRelator.toStrict.toOplax (vecRelator n).toStrict.toOplax :=
  Core.laxNat arrRelator (vecRelator n) (fun _ => toListN°) fun R => le_of_eq (toListNConvNat R)
def upT : Oplax.OplaxTrans arrRelator.toStrict.toOplax arrRelator.toStrict.toOplax :=
  Core.laxNat arrRelator arrRelator (fun _ => up) fun R => upLax R
def downT : Oplax.OplaxTrans arrRelator.toStrict.toOplax arrRelator.toStrict.toOplax :=
  Core.laxNat arrRelator arrRelator (fun _ => down) fun R => downLax R

@[rel law] theorem upNLax (S : A ⟶ B) : N S ≫ upN ≤ (upN : A.vec n ⟶ A.vec n) ≫ N S :=
  leOfHom (((toListNT n).vcomp (upT.vcomp (toListNConvT n))).naturality (a := A) (b := B)
    (Bicategory.InducedBicategory.mkHom S)).hom
@[rel law] theorem downNLax (S : A ⟶ B) : N S ≫ downN ≤ (downN : A.vec n ⟶ A.vec n) ≫ N S :=
  leOfHom (((toListNT n).vcomp (downT.vcomp (toListNConvT n))).naturality (a := A) (b := B)
    (Bicategory.InducedBicategory.mkHom S)).hom

theorem lamIdDom : dom (Λ (𝟙 : A ⟶ A)) = 𝟙 := lamBoundEntire fun a => ⟨[a], fun _ h => List.mem_singleton.2 h.symm⟩
theorem toListNDom : dom (Λ (toListN : A.vec n ⟶ A.L)) = 𝟙 := lamBoundEntire fun v => ⟨[v.1], fun _ h => List.mem_singleton.2 h⟩
theorem toListNConvDom : dom (Λ (toListN° : A.L ⟶ A.vec n)) = 𝟙 :=
  lamBoundEntire fun l => ⟨if h : l.length = n then [⟨l, h⟩] else [], fun v hv => by
    subst hv; simp [v.2]⟩

theorem upDom : dom (Λ (up : A.L ⟶ A.L)) = 𝟙 := lamBoundEntire fun xs => ⟨[xs.tail ++ xs.take 1], fun ys h => by
  obtain ⟨⟨a, b⟩, ⟨ha, x, hx, hxb⟩, hc⟩ := h
  have ha' := (tailRP_iff _ _).1 ha
  have hb : b = [x] := by rw [tauRow] at hxb; exact hxb
  have hc' := (catRP_iff _ _ _).1 hc
  cases xs with
  | nil => simp [«at»] at hx
  | cons y t =>
    simp only [«at», List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx; simp_all⟩

theorem downDom : dom (Λ (down : A.L ⟶ A.L)) = 𝟙 := lamBoundEntire fun xs => ⟨[xs.getLast?.toList ++ xs.dropLast], fun ys h => by
  obtain ⟨⟨a, b⟩, ⟨⟨c, ⟨q, hq, hqc⟩, hca⟩, ⟨q', hq', hqb⟩⟩, hc⟩ := h
  have hs := (congrFun (congrFun (snocRow (A := A)) q) xs).mp hq
  have hs' := (congrFun (congrFun (snocRow (A := A)) q') xs).mp hq'
  change xs = q.1 ++ [q.2] at hs
  change xs = q'.1 ++ [q'.2] at hs'
  change c = q.2 at hqc
  change b = q'.1 at hqb
  have ha : a = [c] := by rw [tauRow] at hca; exact hca
  have hc' := (catRP_iff _ _ _).1 hc
  have e : q'.1 = xs.dropLast := by rw [hs']; simp
  subst hs hqc hqb ha hc'
  simp [e]⟩

theorem movesDom : dom (Λ (upN ⊔ 𝟙 ⊔ downN : A.vec n ⟶ A.vec n)) = 𝟙 :=
  lamUnionDom (lamUnionDom (lamCompDom toListNDom (lamCompDom upDom toListNConvDom)) lamIdDom)
    (lamCompDom toListNDom (lamCompDom downDom toListNConvDom))

theorem movesStep (S : A ⟶ B) : N S ≫ (upN ⊔ 𝟙 ⊔ downN) ≤ (upN ⊔ 𝟙 ⊔ downN : A.vec n ⟶ A.vec n) ≫ N S := by
  rintro v w ⟨u, hu, (h | h) | h⟩
  · obtain ⟨x, hx, hs⟩ := upNLax S v w ⟨u, hu, h⟩; exact ⟨x, Or.inl (Or.inl hx), hs⟩
  · exact ⟨v, Or.inl (Or.inr rfl), h ▸ hu⟩
  · obtain ⟨x, hx, hs⟩ := downNLax S v w ⟨u, hu, h⟩; exact ⟨x, Or.inr hx, hs⟩

@[rel law] theorem movesLax (S : A ⟶ B) : N S ≫ moves ≤ (moves : A.vec n ⟶ (A.vec n).P) ≫ P (N S) :=
  lamLax movesDom (movesStep S) (by have h := movesStep (n := n) S°; rw [N, (vecRelator n).map_recip] at h; exact h)

@[rel law] def setifyT (n : ℕ) : Oplax.OplaxTrans (vecRelator n).toStrict.toOplax powerRelator.toStrict.toOplax :=
  Core.laxNat (vecRelator n) powerRelator (fun _ => setifyN) fun R => setifyNLax R
@[rel law] def transT (n : ℕ) : Oplax.OplaxTrans (Core.Relator.comp powerRelator (vecRelator n)).toStrict.toOplax
    (Core.Relator.comp (vecRelator n) powerRelator).toStrict.toOplax :=
  Core.laxNat _ _ (fun _ => Prelude.trans) fun R => transLax R
@[rel law] def movesT (n : ℕ) : Oplax.OplaxTrans (vecRelator n).toStrict.toOplax
    (Core.Relator.comp powerRelator (vecRelator n)).toStrict.toOplax :=
  Core.laxNat _ _ (fun _ => moves) fun R => movesLax R

/-- `F(𝟙, -)` is a functor: `F(𝟙, X) F(𝟙, Y) = F(𝟙, X Y)` for `F(𝟙, X) = [inl, (𝟙 × X) inr]`. -/
@[rel law] theorem sectComp (X : B ⟶ C) (Y : C ⟶ D) :
    ([inl, (𝟙 × X) ≫ inr] : Obj.F A B ⟶ Obj.F A C) ≫ [inl, (𝟙 × Y) ≫ inr] =
      ([inl, (𝟙 × (X ≫ Y)) ≫ inr] : Obj.F A B ⟶ Obj.F A D) := by
  refine Core.Rel.ext fun x z => ⟨?_, ?_⟩
  · rintro ⟨y, (⟨a, hx, hy⟩ | ⟨⟨a, b⟩, hx, ⟨a', c⟩, ⟨h1, h2⟩, hy⟩), hz⟩
    · change y = Sum.inl a at hy
      subst hy
      obtain (⟨a2, e, hz⟩ | ⟨_, e, _⟩) := hz
      · change Sum.inl a = Sum.inl a2 at e
        cases e
        exact Or.inl ⟨a, hx, hz⟩
      · cases e
    · change y = Sum.inr (a', c) at hy
      subst hy
      obtain (⟨_, e, _⟩ | ⟨p, e, ⟨a3, d⟩, ⟨h3, h4⟩, hz⟩) := hz
      · cases e
      · change Sum.inr (a', c) = Sum.inr p at e
        cases e
        exact Or.inr ⟨(a, b), hx, (a3, d), ⟨h1.trans h3, c, h2, h4⟩, hz⟩
  · rintro (⟨a, hx, hz⟩ | ⟨⟨a, b⟩, hx, ⟨a', d⟩, ⟨h1, c, h2, h3⟩, hz⟩)
    · exact ⟨Sum.inl a, Or.inl ⟨a, hx, rfl⟩, Or.inl ⟨a, rfl, hz⟩⟩
    · exact ⟨Sum.inr (a, c), Or.inr ⟨(a, b), hx, (a, c), ⟨rfl, h2⟩, rfl⟩, Or.inr ⟨(a, c), rfl, (a', d), ⟨h1, h3⟩, hz⟩⟩

@[rel law] theorem zipNLax (S : A ⟶ B) (T : C ⟶ D) : (N S × N T) ≫ zipN ≤ (zipN : A.vec n × C.vec n ⟶ _) ≫ N (S × T) := by
  rintro ⟨v1, v2⟩ z ⟨⟨w1, w2⟩, ⟨h1, h2⟩, hz⟩
  have hz' := (zipN_iff _ _ _).1 hz
  obtain ⟨ws, hws, hL⟩ := zipLax S T (v1.1, v2.1) (w1.1.zip w2.1)
    ⟨(w1.1, w2.1), ⟨(vecMap_iff _ _ _).1 h1, (vecMap_iff _ _ _).1 h2⟩, rfl⟩
  change ws = v1.1.zip v2.1 at hws
  refine ⟨⟨v1.1.zip v2.1, by simp [v1.2, v2.2]⟩, (zipN_iff _ _ _).2 rfl, (vecMap_iff _ _ _).2 ?_⟩
  rw [hz']; rw [hws] at hL; exact hL


/-- the `F(A, -)` section `F(𝟙, T) = [inl, (𝟙 × T) inr]` -/
@[rel law] theorem zipFLax (T : B ⟶ C) : ([inl, (𝟙 × N T) ≫ inr] : (A.vec n).sum (A.vec n × B.vec n) ⟶ _) ≫ zipF ≤
    zipF ≫ N ([inl, (𝟙 × T) ≫ inr] : A.sum (A × B) ⟶ A.sum (A × C)) := by
  have hl : N (n := n) (inl : A ⟶ A.sum (A × C)) = N inl ≫ N ([inl, (𝟙 × T) ≫ inr] : A.sum (A × B) ⟶ _) := by
    exact (congrArg (vecRelator n).map (by exact (Core.Rel.inl_junc _ _).symm :
      (inl : A ⟶ A.sum (A × C)) = inl ≫ ([inl, (𝟙 × T) ≫ inr] : A.sum (A × B) ⟶ _))).trans ((vecRelator n).map_comp _ _).symm
  have hr : N (n := n) ((𝟙 × T) ≫ inr : A × B ⟶ A.sum (A × C)) = N inr ≫ N ([inl, (𝟙 × T) ≫ inr] : A.sum (A × B) ⟶ _) := by
    exact (congrArg (vecRelator n).map (by exact (Core.Rel.inr_junc _ _).symm :
      ((𝟙 × T) ≫ inr : A × B ⟶ A.sum (A × C)) = inr ≫ ([inl, (𝟙 × T) ≫ inr] : A.sum (A × B) ⟶ _))).trans
      ((vecRelator n).map_comp _ _).symm
  rintro x z ⟨y, (⟨v, hx, hy⟩ | ⟨⟨v, w⟩, hx, ⟨v', w'⟩, ⟨h1, h2⟩, hy⟩), hz⟩
  · change x = Sum.inl v at hx
    change y = Sum.inl v at hy
    subst hx hy
    obtain (⟨v', hv, hz⟩ | ⟨_, hv, _⟩) := hz
    · change Sum.inl v = Sum.inl v' at hv
      cases hv
      obtain ⟨z', hz', hF⟩ := (congrFun (congrFun hl _) z).mp hz
      exact ⟨z', Or.inl ⟨v, rfl, hz'⟩, hF⟩
    · cases hv
  · change x = Sum.inr (v, w) at hx
    change y = Sum.inr (v', w') at hy
    change v = v' at h1
    subst hx hy h1
    obtain (⟨_, hv, _⟩ | ⟨p, hv, u, hu, hz⟩) := hz
    · cases hv
    · change Sum.inr (v, w') = Sum.inr p at hv
      cases hv
      have hI : N (𝟙 : A ⟶ A) v v := by rw [N, (vecRelator n).map_id]
      obtain ⟨u0, hu0, hT⟩ := zipNLax 𝟙 T (v, w) u ⟨(v, w'), ⟨hI, h2⟩, hu⟩
      obtain ⟨z', hz', hF⟩ := (congrFun (congrFun hr u0) z).mp
        ((congrFun (congrFun ((vecRelator n).map_comp (𝟙 × T) inr) u0) z).mp ⟨u, hT, hz⟩)
      exact ⟨z', Or.inr ⟨(v, w), rfl, u0, hu0, hz'⟩, hF⟩

theorem estMem (R : B ⟶ B) (s : B.P.El) (b : B.El) :
    (elems ≫ est R) s b ↔ b ∈ s.1 ∧ ∀ c ∈ s.1, R b c ∨ b = c := by
  unfold est
  constructor
  · rintro ⟨l, rfl, hm, hd⟩
    exact ⟨hm, fun c hc => hd c hc⟩
  · rintro ⟨hm, hd⟩
    exact ⟨s.1, rfl, hm, fun c hc => hd c hc⟩

/-- B&dM (7.13) on `L⁺`: `α` monotone on `R` (`F(𝟙, R) α ⊑ α R`) gives `F(𝟙, min R) α ⊑ cp P(α) min R`. -/
@[rel law] theorem alpha713 {R : A.nonEmpty ⟶ A.nonEmpty} (h : [inl, (𝟙 × R) ≫ inr] ≫ Row.α ≤ Row.α ≫ R) :
    ([inl, (𝟙 × (elems ≫ est R)) ≫ inr] : Obj.F A A.nonEmpty.P ⟶ Obj.F A A.nonEmpty) ≫ Row.α ≤
      cp ≫ P Row.α ≫ elems ≫ est R := by
  rintro x b ⟨y, (⟨a, hx, hy⟩ | ⟨⟨a, s⟩, hx, ⟨a', p⟩, ⟨h1, h2⟩, hy⟩), hb⟩
  · change x = Sum.inl a at hx
    change y = Sum.inl a at hy
    change b = Rel.Lang.alphaNonEmptyEl y at hb
    subst hx hy hb
    obtain ⟨s1, hs1⟩ := Rel.Lang.set_of_list (B := Obj.F A A.nonEmpty) [Sum.inl a]
    obtain ⟨s2, hs2⟩ := Rel.Lang.set_of_list (B := A.nonEmpty) [Rel.Lang.alphaNonEmptyEl (Sum.inl a)]
    refine ⟨s1, (Rel.Lang.lamSet_iff _ _ _).2 fun z => (hs1 z).trans ?_, s2, (powerMap_iff _ _ _).2 ⟨?_, ?_⟩,
      (estMem _ _ _).2 ⟨(hs2 _).2 (List.mem_singleton.2 rfl), fun c hc => Or.inr ((List.mem_singleton.1 ((hs2 c).1 hc)).symm)⟩⟩
    · constructor
      · intro hz; rw [List.mem_singleton.1 hz]; exact Or.inl ⟨a, rfl, rfl⟩
      · rintro (⟨a', hx, hz⟩ | ⟨_, hx, _⟩)
        · change Sum.inl a = Sum.inl a' at hx; cases hx; change z = Sum.inl a at hz; exact List.mem_singleton.2 hz
        · cases hx
    · intro c hc; exact ⟨Sum.inl a, (hs1 _).2 (List.mem_singleton.2 rfl), List.mem_singleton.1 ((hs2 c).1 hc)⟩
    · intro z hz; rw [List.mem_singleton.1 ((hs1 z).1 hz)]; exact ⟨_, (hs2 _).2 (List.mem_singleton.2 rfl), rfl⟩
  · change x = Sum.inr (a, s) at hx
    change y = Sum.inr (a', p) at hy
    change a = a' at h1
    change b = Rel.Lang.alphaNonEmptyEl y at hb
    subst hx hy h1 hb
    obtain ⟨hp, hmin⟩ := (estMem _ _ _).1 h2
    obtain ⟨s1, hs1⟩ := Rel.Lang.set_of_list (B := Obj.F A A.nonEmpty) (s.1.map fun q => Sum.inr (a, q))
    obtain ⟨s2, hs2⟩ := Rel.Lang.set_of_list (B := A.nonEmpty)
      (s.1.map fun q => Rel.Lang.alphaNonEmptyEl (Sum.inr (a, q)))
    refine ⟨s1, (Rel.Lang.lamSet_iff _ _ _).2 fun z => (hs1 z).trans ?_, s2, (powerMap_iff _ _ _).2 ⟨?_, ?_⟩,
      (estMem _ _ _).2 ⟨(hs2 _).2 (List.mem_map.2 ⟨p, hp, rfl⟩), fun c hc => ?_⟩⟩
    · constructor
      · intro hz
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
        exact Or.inr ⟨(a, s), rfl, (a, q), ⟨rfl, s.1, rfl, hq⟩, rfl⟩
      · rintro (⟨_, hx, _⟩ | ⟨⟨a2, s2'⟩, hx, ⟨a3, q⟩, ⟨e1, l, hl, hq⟩, hz⟩)
        · cases hx
        · change Sum.inr (a, s) = Sum.inr (a2, s2') at hx
          cases hx
          change a = a3 at e1
          change z = Sum.inr (a3, q) at hz
          subst e1 hz
          change l = s.1 at hl
          subst hl
          exact List.mem_map.2 ⟨q, hq, rfl⟩
    · intro c hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ((hs2 c).1 hc)
      exact ⟨Sum.inr (a, q), (hs1 _).2 (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ((hs1 z).1 hz)
      exact ⟨_, (hs2 _).2 (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ((hs2 c).1 hc)
      rcases hmin q hq with hR | rfl
      · obtain ⟨b', hb', hRb⟩ := h (Sum.inr (a, p)) _
          ⟨Sum.inr (a, q), Or.inr ⟨(a, p), rfl, (a, q), ⟨rfl, hR⟩, rfl⟩, rfl⟩
        change b' = Rel.Lang.alphaNonEmptyEl (Sum.inr (a, p)) at hb'
        subst hb'
        exact Or.inl hRb
      · exact Or.inr rfl

attribute [rel law] Rel.Core.laxNat_whisker

end Rel.Programs.ListFix
