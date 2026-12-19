module

public import Rel.Programs.ListFixCalc
public import Rel.Programs.Aop.A7_1

@[expose] public section

/-! # Laws of `N` (B&dM's fixed-length vectors, `vecRelator`) on the prelude's vector rows

`setifyN`, `trans`, `moves` and `zipF` are lax natural (`Core.laxNat` instances `setifyT`, `transT`, `movesT`, `zipFT`),
B&dM §7.4 p.182. Stated on the prelude rows, so they sit above `Rel.Programs.ListFixCalc` instead of in `Laws/Prog.lean`. -/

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

theorem vecMap_iff (S : A ⟶ B) (v : (A.N n).El) (w : (B.N n).El) : N S v w ↔ List.Forall₂ S v.1 w.1 :=
  ⟨by rintro ⟨_, rfl, m, hm, rfl⟩; exact hm, fun h => ⟨_, rfl, _, h, rfl⟩⟩

theorem tau_iff (a : A.El) (s : A.P.El) : (τ : A ⟶ A.P) a s ↔ ∀ b, b ∈ s ↔ a = b := Rel.Lang.lamSet_iff _ a s

theorem setInsert_iff (x : A.El) (s s' : A.P.El) : (setInsert : A × A.P ⟶ A.P) (x, s) s' ↔ ∀ b, b ∈ s' ↔ b = x ∨ b ∈ s := by
  refine (Rel.Lang.lamSet_iff _ _ _).trans (forall_congr' fun b => iff_congr Iff.rfl ?_)
  show (b = x ∨ ∃ w, w = s ∧ (elems ≫ «∋») w b) ↔ _
  exact or_congr Iff.rfl (exists_eq_left.trans (Rel.Lang.elemsDen_memDen s b))

theorem zipN_iff (a : (A.N n).El) (c : (B.N n).El) (z : ((A × B).N n).El) : (zipN : A.N n × B.N n ⟶ _) (a, c) z ↔ z.1 = a.1.zip c.1 := by
  constructor
  · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩, _, rfl, h⟩; exact h.symm
  · intro h; exact ⟨(a.1, c.1), ⟨rfl, rfl⟩, _, rfl, h.symm⟩

@[rel law] theorem setifyNLax (S : A ⟶ B) : N S ≫ setifyN ≤ (setifyN : A.N n ⟶ A.P) ≫ P S := by
  have h : L S ≫ setify ≤ setify ≫ P S := lamLax lamListMemDom (memLax S) (by
    have := memLax S°; rw [L, Core.listRelator.map_recip] at this; exact this)
  unfold setifyN
  rintro v s ⟨w, hw, l, rfl, hs⟩
  obtain ⟨t, ht, hp⟩ := h v.1 s ⟨w.1, (vecMap_iff _ _ _).1 hw, hs⟩
  exact ⟨t, ⟨v.1, rfl, ht⟩, hp⟩

/-- the sets of `trans(l)`: the one at index `i` holds the members at `i` of the tuples of `l` -/
abbrev TSpec (l : List (A.N n).El) (t : (A.P.N n).El) : Prop :=
  ∀ (i : ℕ) (s : A.P.El), t.1[i]? = some s → ∀ b, b ∈ s ↔ ∃ v ∈ l, v.1[i]? = some b

theorem transSpec : ∀ (l : List (A.N n).El) (t : (A.P.N n).El),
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

theorem transTotal : ∀ (l : List (A.N n).El), l ≠ [] → ∃ t, Rel.Lang.fold1Den (N τ) (zipN ≫ N setInsert) l t
  | [], h => absurd rfl h
  | [a], _ => by
    obtain ⟨m, hm⟩ := f2ex (R := (τ : A ⟶ A.P)) a.1 fun x _ => by
      obtain ⟨s, hs⟩ := Rel.Lang.set_of_list [x]
      exact ⟨s, (tau_iff x s).2 fun b => by rw [hs b]; simp [eq_comm]⟩
    exact ⟨⟨m, (List.Forall₂.length_eq hm).symm.trans a.2⟩,
      (Rel.Lang.fold1Den_cons _ _ a [] _).2 (.inl ⟨rfl, (vecMap_iff _ _ _).2 hm⟩)⟩
  | a :: y :: ys, _ => by
    obtain ⟨c, hc⟩ := transTotal (y :: ys) (by simp)
    let z : ((A × A.P).N n).El := ⟨a.1.zip c.1, by simp [a.2, c.2]⟩
    obtain ⟨m, hm⟩ := f2ex (R := (setInsert : A × A.P ⟶ A.P)) z.1 fun p _ => by
      obtain ⟨s, hs⟩ := Rel.Lang.set_of_list (p.1 :: Obj.elems p.2)
      exact ⟨s, (setInsert_iff p.1 p.2 s).2 fun b => by rw [hs b]; simp [Obj.mem_elems]⟩
    exact ⟨⟨m, (List.Forall₂.length_eq hm).symm.trans z.2⟩, (Rel.Lang.fold1Den_cons _ _ a _ _).2
      (.inr ⟨c, hc, z, (zipN_iff a c z).2 rfl, (vecMap_iff _ _ _).2 hm⟩)⟩

theorem transDen : (trans : (A.N n).P ⟶ A.P.N n) = elems ≫ Rel.Lang.fold1Den (N τ) (zipN ≫ N setInsert) := by
  unfold trans fold1; rw [fold1Tag]

@[rel law] theorem transLax (S : A ⟶ B) : P (N S) ≫ trans ≤ (trans : (A.N n).P ⟶ A.P.N n) ≫ N (P S) := by
  rw [transDen, transDen]
  rintro xs t ⟨ys, hp, l, rfl, hf⟩
  have hne : Obj.elems ys ≠ [] := fun h => Rel.Lang.fold1Den_nil _ _ t (h ▸ hf)
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
  replace hy := (Obj.mem_elems _ _).1 hy
  have hpm := (powerMap_iff _ _ _).1 hp
  obtain ⟨v, hv, -⟩ := hpm.1 y hy
  obtain ⟨u, hu⟩ := transTotal (Obj.elems xs) (List.ne_nil_of_mem ((Obj.mem_elems _ _).2 hv))
  refine ⟨u, ⟨Obj.elems xs, rfl, hu⟩, (vecMap_iff _ _ _).2 ?_⟩
  have su := transSpec _ _ hu
  have st := transSpec _ _ hf
  rw [← Rel.Lang.mapDen_all2, Rel.Lang.mapDen_iff]
  refine ⟨by rw [u.2, t.2], fun i h1 h2 => (powerMap_iff _ _ _).2 ⟨fun c hc => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨w, hw, hwi⟩ := (st i _ (List.getElem?_eq_getElem h2) c).1 hc
    obtain ⟨v, hv, hvw⟩ := hpm.1 w ((Obj.mem_elems _ _).1 hw)
    obtain ⟨a, hva, hs⟩ := f2get ((vecMap_iff _ _ _).1 hvw).flip hwi
    exact ⟨a, (su i _ (List.getElem?_eq_getElem h1) a).2 ⟨v, (Obj.mem_elems _ _).2 hv, hva⟩, hs⟩
  · obtain ⟨v, hv, hvi⟩ := (su i _ (List.getElem?_eq_getElem h1) a).1 ha
    obtain ⟨w, hw, hvw⟩ := hpm.2 v ((Obj.mem_elems _ _).1 hv)
    obtain ⟨c, hwc, hs⟩ := f2get ((vecMap_iff _ _ _).1 hvw) hvi
    exact ⟨c, (st i _ (List.getElem?_eq_getElem h2) c).2 ⟨w, (Obj.mem_elems _ _).2 hw, hwc⟩, hs⟩



def toListNT (n : ℕ) : Oplax.OplaxTrans (vecRelator n).toStrict.toOplax arrRelator.toStrict.toOplax :=
  Core.laxNat (vecRelator n) arrRelator (fun _ => toListN) fun R => le_of_eq (toListNNat R)
def toListNConvT (n : ℕ) : Oplax.OplaxTrans arrRelator.toStrict.toOplax (vecRelator n).toStrict.toOplax :=
  Core.laxNat arrRelator (vecRelator n) (fun _ => toListN°) fun R => le_of_eq (toListNConvNat R)
def upT : Oplax.OplaxTrans arrRelator.toStrict.toOplax arrRelator.toStrict.toOplax :=
  Core.laxNat arrRelator arrRelator (fun _ => up) fun R => upLax R
def downT : Oplax.OplaxTrans arrRelator.toStrict.toOplax arrRelator.toStrict.toOplax :=
  Core.laxNat arrRelator arrRelator (fun _ => down) fun R => downLax R

@[rel law] theorem upNLax (S : A ⟶ B) : N S ≫ upN ≤ (upN : A.N n ⟶ A.N n) ≫ N S :=
  leOfHom (((toListNT n).vcomp (upT.vcomp (toListNConvT n))).naturality (a := A) (b := B)
    (Bicategory.InducedBicategory.mkHom S)).hom
@[rel law] theorem downNLax (S : A ⟶ B) : N S ≫ downN ≤ (downN : A.N n ⟶ A.N n) ≫ N S :=
  leOfHom (((toListNT n).vcomp (downT.vcomp (toListNConvT n))).naturality (a := A) (b := B)
    (Bicategory.InducedBicategory.mkHom S)).hom

theorem lamIdDom : dom (Λ (𝟙 : A ⟶ A)) = 𝟙 := lamBoundEntire fun a => ⟨[a], fun _ h => List.mem_singleton.2 h.symm⟩
theorem toListNDom : dom (Λ (toListN : A.N n ⟶ A.L)) = 𝟙 := lamBoundEntire fun v => ⟨[v.1], fun _ h => List.mem_singleton.2 h⟩
theorem toListNConvDom : dom (Λ (toListN° : A.L ⟶ A.N n)) = 𝟙 :=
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

theorem movesDom : dom (Λ (upN ⊔ 𝟙 ⊔ downN : A.N n ⟶ A.N n)) = 𝟙 :=
  lamUnionDom (lamUnionDom (lamCompDom toListNDom (lamCompDom upDom toListNConvDom)) lamIdDom)
    (lamCompDom toListNDom (lamCompDom downDom toListNConvDom))

theorem movesStep (S : A ⟶ B) : N S ≫ (upN ⊔ 𝟙 ⊔ downN) ≤ (upN ⊔ 𝟙 ⊔ downN : A.N n ⟶ A.N n) ≫ N S := by
  rintro v w ⟨u, hu, (h | h) | h⟩
  · obtain ⟨x, hx, hs⟩ := upNLax S v w ⟨u, hu, h⟩; exact ⟨x, Or.inl (Or.inl hx), hs⟩
  · exact ⟨v, Or.inl (Or.inr rfl), h ▸ hu⟩
  · obtain ⟨x, hx, hs⟩ := downNLax S v w ⟨u, hu, h⟩; exact ⟨x, Or.inr hx, hs⟩

@[rel law] theorem movesLax (S : A ⟶ B) : N S ≫ moves ≤ (moves : A.N n ⟶ (A.N n).P) ≫ P (N S) :=
  lamLax movesDom (movesStep S) (by have h := movesStep (n := n) S°; rw [N, (vecRelator n).map_recip] at h; exact h)

@[rel law] def setifyT (n : ℕ) : Oplax.OplaxTrans (vecRelator n).toStrict.toOplax powerRelator.toStrict.toOplax :=
  Core.laxNat (vecRelator n) powerRelator (fun _ => setifyN) fun R => setifyNLax R
@[rel law] def transT (n : ℕ) : Oplax.OplaxTrans (Core.Relator.comp powerRelator (vecRelator n)).toStrict.toOplax
    (Core.Relator.comp (vecRelator n) powerRelator).toStrict.toOplax :=
  Core.laxNat _ _ (fun _ => trans) fun R => transLax R
@[rel law] def movesT (n : ℕ) : Oplax.OplaxTrans (vecRelator n).toStrict.toOplax
    (Core.Relator.comp powerRelator (vecRelator n)).toStrict.toOplax :=
  Core.laxNat _ _ (fun _ => moves) fun R => movesLax R

@[rel law] theorem zipNLax (S : A ⟶ B) (T : C ⟶ D) : (N S × N T) ≫ zipN ≤ (zipN : A.N n × C.N n ⟶ _) ≫ N (S × T) := by
  rintro ⟨v1, v2⟩ z ⟨⟨w1, w2⟩, ⟨h1, h2⟩, hz⟩
  have hz' := (zipN_iff _ _ _).1 hz
  obtain ⟨ws, hws, hL⟩ := zipLax S T (v1.1, v2.1) (w1.1.zip w2.1)
    ⟨(w1.1, w2.1), ⟨(vecMap_iff _ _ _).1 h1, (vecMap_iff _ _ _).1 h2⟩, rfl⟩
  change ws = v1.1.zip v2.1 at hws
  refine ⟨⟨v1.1.zip v2.1, by simp [v1.2, v2.2]⟩, (zipN_iff _ _ _).2 rfl, (vecMap_iff _ _ _).2 ?_⟩
  rw [hz']; rw [hws] at hL; exact hL


/-- the `F(A, -)` section `F(𝟙, T) = [inl, (𝟙 × T) inr]` -/
@[rel law] theorem zipFLax (T : B ⟶ C) : ([inl, (𝟙 × N T) ≫ inr] : (A.N n).sum (A.N n × B.N n) ⟶ _) ≫ zipF ≤
    zipF ≫ N ([inl, (𝟙 × T) ≫ inr] : A.sum (A × B) ⟶ A.sum (A × C)) := by
  have e : ∀ {X Y Z : Obj} (R : X ⟶ Y) (S : Y ⟶ Z), N (n := n) R ≫ N S = N (R ≫ S) := (vecRelator n).map_comp
  have hI : ((𝟙 : A.N n ⟶ A.N n) × N (n := n) T) = (N (𝟙 : A ⟶ A) × N T) :=
    congrArg (· × N T) ((vecRelator n).map_id A).symm
  unfold zipF
  simp only [junc, inl, inr, Core.Rel.junc_comp, Relation.comp_assoc, e, Core.Rel.inl_junc, Core.Rel.inr_junc]
  rw [← e, ← Relation.comp_assoc, ← Relation.comp_assoc, hI]
  exact Core.Rel.junc_mono le_rfl (Core.Rel.comp_mono (zipNLax 𝟙 T) le_rfl)

@[rel law] def zipFT (A : Obj) (n : ℕ) :
    Oplax.OplaxTrans (Core.Relator.comp (sectRelator (A.N n)) (vecRelator n)).toStrict.toOplax
      (Core.Relator.comp (vecRelator n) (sectRelator A)).toStrict.toOplax :=
  Core.laxNat _ _ (fun _ => zipF) fun T => zipFLax T

theorem estMem (R : B ⟶ B) (s : B.P.El) (b : B.El) :
    (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) s b ↔ b ∈ Obj.elems s ∧ ∀ c ∈ Obj.elems s, R b c ∨ b = c := by
  constructor
  · rintro ⟨l, rfl, hm, hd⟩
    exact ⟨hm, fun c hc => hd c hc⟩
  · rintro ⟨hm, hd⟩
    exact ⟨Obj.elems s, rfl, hm, fun c hc => hd c hc⟩

/-- AOP (7.10)'s two halves: `P(S)` lax natural for membership, `P(S) ∈ ⊑ ∈ S`: `powerRel_comp_le_comp` at `elems ∋`. -/
@[rel law] theorem pMemLax (S : A ⟶ B) : P S ≫ elems ≫ ∋ ≤ elems ≫ ∋ ≫ S :=
  calc (P S ≫ elems ≫ ∋ : A.P ⟶ B)
      ≤ (elems ≫ ∋) ≫ S := by
        rel_step [P, powerRelator, Core.Relator.powerOf]
          (Core.DivisionAllegory.powerRel_comp_le_comp (C := Core.RelObj) (A := .of A.P.El) (X := .of A.El) (B := .of B.P.El)
            (Y := .of B.El) (m := (elems ≫ ∋ : A.P ⟶ A)) (n := (elems ≫ ∋ : B.P ⟶ B)) S)
    _ = elems ≫ ∋ ≫ S := by rel_step [] (Relation.comp_assoc (elems : A.P ⟶ A.L) ∋ S)

/-- The converse half, `∈° P(S) ⊑ S ∈°`: `recip_comp_powerRel_le` at `elems ∋`. -/
@[rel law] theorem pMemLaxRecip (S : A ⟶ B) : ∋° ≫ elems° ≫ P S ≤ S ≫ ∋° ≫ elems° :=
  calc (∋° ≫ elems° ≫ P S : A ⟶ B.P)
      = (∋° ≫ elems°) ≫ P S := by rel_step [] (Relation.comp_assoc ∋° (elems : A.P ⟶ A.L)° (P S)).symm
    _ ≤ S ≫ (elems ≫ ∋)° := by
        rel_step [P, powerRelator, Core.Relator.powerOf]
          (Core.DivisionAllegory.recip_comp_powerRel_le (C := Core.RelObj) (A := .of A.P.El) (X := .of A.El) (B := .of B.P.El)
            (Y := .of B.El) (m := (elems ≫ ∋ : A.P ⟶ A)) (n := (elems ≫ ∋ : B.P ⟶ B)) S)
    _ = S ≫ ∋° ≫ elems° := by rel_step [] rfl

/-- AOP (7.10): `P(S)` carries a minimum `∈ ⊓ ∈° \ R` into `∈ S ⊓ ∈° \ (S R)`, split by `⊓`'s universal property;
    the second half shunts `∈°` through left division. -/
@[rel law] theorem pMin (S : A ⟶ B) (R : B ⟶ B) :
    P S ≫ (elems ≫ ∋ ⊓ ((∋° ≫ elems°) \ R)) ≤ (elems ≫ ∋ ≫ S) ⊓ ((∋° ≫ elems°) \ (S ≫ R)) :=
  le_inf
    (calc (P S ≫ (elems ≫ ∋ ⊓ ((∋° ≫ elems°) \ R)) : A.P ⟶ B)
        ≤ (P S ≫ elems ≫ ∋ : A.P ⟶ B) := by
            rel_step [] (inf_le_left (a := (elems ≫ ∋ : B.P ⟶ B)) (b := (∋° ≫ elems°) \ R))
      _ ≤ elems ≫ ∋ ≫ S := by rel_step [] (pMemLax S))
    ((Core.Rel.galois_ldiv (∋° ≫ elems° : A ⟶ A.P)).le_u
      (calc ((∋° ≫ elems°) ≫ P S ≫ (elems ≫ ∋ ⊓ ((∋° ≫ elems°) \ R)) : A ⟶ B)
          ≤ (∋° ≫ elems° ≫ P S ≫ ((∋° ≫ elems°) \ R) : A ⟶ B) := by
              rel_step [] (inf_le_right (a := (elems ≫ ∋ : B.P ⟶ B)) (b := (∋° ≫ elems°) \ R))
        _ ≤ S ≫ ∋° ≫ elems° ≫ ((∋° ≫ elems°) \ R) := by rel_step [] (pMemLaxRecip S)
        _ ≤ S ≫ R := by rel_step [] (ldivCancel (∋° ≫ elems° : B ⟶ B.P) R)))

/-- B&dM (7.11): with `S` transitive, a minimum of the minima of the sets is a minimum of their union,
    `P(est(S)) est(S) ⊑ union est(S)`: (7.10), `min ⊑ ∈` and `min ⊑ ∈° \ R`, Ex 7.5 on the transitive `(S ⊔ 𝟙)°`, then (7.5)
    read backwards at `Λ(∈ ∈) = union`. -/
@[rel law] theorem pEst {S : B ⟶ B} (h : S ≫ S ≤ S) : P (est S) ≫ est S ≤ union ≫ est S :=
  calc (P (est S) ≫ est S : B.P.P ⟶ B)
      = P (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)°) ≫ (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)°) := by
        rel_step [] (Rel.Programs.Aop.estLdiv S)
    _ ≤ (elems ≫ ∋ ≫ (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)°)) ⊓
          (∋° ≫ elems°) \ ((elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)°) ≫ (S ⊔ 𝟙)°) := by
        rel_step [] (pMin (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)°) (S ⊔ 𝟙)°)
    _ ≤ (elems ≫ ∋ ≫ elems ≫ ∋) ⊓ (∋° ≫ elems°) \ ((elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)°) ≫ (S ⊔ 𝟙)°) := by
        rel_step [] (inf_le_left (a := (elems ≫ ∋ : B.P ⟶ B)) (b := (∋° ≫ elems°) \ (S ⊔ 𝟙)°))
    _ ≤ (elems ≫ ∋ ≫ elems ≫ ∋) ⊓ (∋° ≫ elems°) \ (((∋° ≫ elems°) \ (S ⊔ 𝟙)°) ≫ (S ⊔ 𝟙)°) := by
        rel_step [] (inf_le_right (a := (elems ≫ ∋ : B.P ⟶ B)) (b := (∋° ≫ elems°) \ (S ⊔ 𝟙)°))
    _ ≤ (elems ≫ ∋ ≫ elems ≫ ∋) ⊓ (∋° ≫ elems°) \ ((∋° ≫ elems°) \ (S ⊔ 𝟙)°) := by
        rel_step [] (ldivTrans (by rel_step [] (supIdTrans h) : (S ⊔ 𝟙)° ≫ (S ⊔ 𝟙)° ≤ (S ⊔ 𝟙)°) (∋° ≫ elems° : B ⟶ B.P))
    _ = (elems ≫ ∋ ≫ elems ≫ ∋) ⊓ (elems ≫ ∋ ≫ elems ≫ ∋)° \ (S ⊔ 𝟙)° := by
        rel_step [] (Core.DivisionAllegory.ldiv_comp (C := Core.RelObj) (∋° ≫ elems° : B ⟶ B.P) (∋° ≫ elems° : B.P ⟶ B.P.P) (S ⊔ 𝟙)°)
    _ = Λ (elems ≫ ∋ ≫ elems ≫ ∋) ≫ est S := by
        rel_step [] (Rel.Programs.Aop.lamCompEst (elems ≫ ∋ ≫ elems ≫ ∋) S
          (lamCompDom (lamSimpleEntire elemsSimple) (lamCompDom lamListMemDom
            (lamCompDom (lamSimpleEntire elemsSimple) lamListMemDom))))
    _ = union ≫ est S := by rel_step [union] rfl

/-- B&dM (7.13) on `L⁺`: `α` monotone on `R` (`F(𝟙, R) α ⊑ α R`) gives `F(𝟙, min R) α ⊑ cp P(α) min R`. -/
@[rel law] theorem alpha713 {R : A.L⁺ ⟶ A.L⁺} (h : ([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) ≫ Row.α ≤ Row.α ≫ R) :
    ([inl, (𝟙 × (est R)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α ≤ cp ≫ P Row.α ≫ est R :=
  calc (([inl, (𝟙 × (est R)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α : Obj.F A A.L⁺.P ⟶ A.L⁺)
      ≤ (([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α) ⊓ (Row.α° ≫ ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺)°) \ (R ⊔ 𝟙)° := le_inf
        (calc (([inl, (𝟙 × (est R)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α : Obj.F A A.L⁺.P ⟶ A.L⁺)
            = ([inl, (𝟙 × (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (R ⊔ 𝟙)°)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α := by rel_step [] (Rel.Programs.Aop.estLdiv R)
          _ ≤ ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α := by
              rel_step [] (inf_le_left (a := (elems ≫ ∋ : A.L⁺.P ⟶ A.L⁺)) (b := (∋° ≫ elems°) \ (R ⊔ 𝟙)°)))
        ((Core.Rel.galois_ldiv ((Row.α° ≫ ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺)°) : A.L⁺ ⟶ Obj.F A A.L⁺.P)).le_u
          (calc ((Row.α° ≫ ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺)°) ≫ ([inl, (𝟙 × (est R)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α : A.L⁺ ⟶ A.L⁺)
              = Row.α° ≫ ([inl, (𝟙 × (∋° ≫ elems°)) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺.P) ≫ ([inl, (𝟙 × (est R)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α := by
                  rel_step [] (((sectRelator A).map_recip (elems ≫ ∋) : ([inl, (𝟙 × (elems ≫ ∋)°) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺.P) = ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺)°))
            _ = Row.α° ≫ ([inl, (𝟙 × ((∋° ≫ elems°) ≫ est R)) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) ≫ Row.α := by
                  rel_step [] (((sectRelator A).map_comp (∋° ≫ elems°) (est R) : ([inl, (𝟙 × (∋° ≫ elems°)) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺.P) ≫ ([inl, (𝟙 × (est R)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) = ([inl, (𝟙 × ((∋° ≫ elems°) ≫ est R)) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)))
            _ ≤ Row.α° ≫ ([inl, (𝟙 × ((R ⊔ 𝟙)°)) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) ≫ Row.α := by rel_step [] (Rel.Programs.Aop.estLb R)
            _ = Row.α° ≫ (([inl, (𝟙 × R°) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) ⊔ [inl, (𝟙 × 𝟙) ≫ inr]) ≫ Row.α := by rel_step [] (sectSup (A := A) R° 𝟙)
            _ = Row.α° ≫ (([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)° ⊔ [inl, (𝟙 × 𝟙) ≫ inr]) ≫ Row.α := by
                rel_step [] (((sectRelator A).map_recip R : ([inl, (𝟙 × R°) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) = ([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)°))
            _ = Row.α° ≫ (([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)° ⊔ 𝟙) ≫ Row.α := by rel_step [] ((sectRelator A).map_id A.L⁺)
            _ = Row.α° ≫ ((([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)° ≫ Row.α) ⊔ Row.α) := by
                rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)°) 𝟙 Row.α)
            _ = (Row.α° ≫ ([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)° ≫ Row.α) ⊔ Row.α° ≫ Row.α := by
                rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) Row.α° ((([inl, (𝟙 × R) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺)° ≫ Row.α : Obj.F A A.L⁺ ⟶ A.L⁺)) Row.α)
            _ ≤ (R° ≫ Row.α° ≫ Row.α) ⊔ Row.α° ≫ Row.α := by rel_step [] (Core.Rel.recip_mono h)
            _ = R° ⊔ 𝟙 := by rel_step [] (alConvAl (A := A))
            _ = (R ⊔ 𝟙)° := by rel_step [] rfl))
    _ = Λ (([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α) ≫ est R := by rel_step [] (Rel.Programs.Aop.lamCompEst (([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α) R (lamCompDom (lamSectDom (lamCompDom (lamSimpleEntire elemsSimple) lamListMemDom)) (lamSimpleEntire alConvAl.le)))
    _ ≤ cp ≫ P Row.α ≫ est R := by
        rel_step [cp, P, powerRelator, Core.Relator.powerOf]
          (lamLax (G := (𝟙 : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺.P)) (φ := ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α) (ψ := ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺)) (S := Row.α)
          (lamSectDom (lamCompDom (lamSimpleEntire elemsSimple) lamListMemDom)) (by rel_step [] (le_refl (([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] : Obj.F A A.L⁺.P ⟶ Obj.F A A.L⁺) ≫ Row.α)))
          (by rel_step [] (alAlConv (A := A)).ge))

/-- `N` maps an inclusion between composites, `N(S) N(T) ⊑ N(U) N(V)` from `S T ⊑ U V` (`map_comp` on each side,
    `map_mono` between): stated at `N`'s head, so that a step applies a law under `N` with no `map_comp` step. -/
@[rel law] theorem nLe {S : A ⟶ B} {T : B ⟶ C} {U : A ⟶ D} {V : D ⟶ C} (h : S ≫ T ≤ U ≫ V) :
    N (n := n) S ≫ N T ≤ N U ≫ N V := by
  have e : ∀ {X Y Z : Obj} (R : X ⟶ Y) (S : Y ⟶ Z), N (n := n) R ≫ N S = N (R ≫ S) := (vecRelator n).map_comp
  rw [e, e]; exact (vecRelator n).toMonoRelator.map_mono h

/-- `zipFLax` whiskered by the section `F(𝟙, X)`: `F(𝟙, X N(T)) zip ⊑ F(𝟙, X) zip N(F(𝟙, T))`, so that a step applies
    it to `F(𝟙, X N(T))` with no `map_comp` step splitting the section first. -/
@[rel law] theorem zipFLaxSect (X : D ⟶ B.N n) (T : B ⟶ C) :
    ([inl, (𝟙 × (X ≫ N T)) ≫ inr] : Obj.F (A.N n) D ⟶ _) ≫ zipF ≤
      [inl, (𝟙 × X) ≫ inr] ≫ zipF ≫ N ([inl, (𝟙 × T) ≫ inr] : Obj.F A B ⟶ Obj.F A C) := by
  have e : ([inl, (𝟙 × (X ≫ N T)) ≫ inr] : Obj.F (A.N n) D ⟶ _) =
      [inl, (𝟙 × X) ≫ inr] ≫ [inl, (𝟙 × N (n := n) T) ≫ inr] := by
    rel_step [sectRelator] (Core.Relator.map_comp (sectRelator (A.N n)) X (N (n := n) T))
  rw [e, Relation.comp_assoc]; exact Core.Rel.comp_mono le_rfl (zipFLax T)

attribute [rel law] Rel.Core.laxNat_whisker

end Rel.Programs.ListFix
