module
public import Rel.Lang.Laws.Elems



public import Rel.Lang.PreludeRows
public import Rel.Run.Lang.Elab public import Rel.Core.Allegory
@[expose] public section

/-! The relator of the finite power object and its prelude laws. -/
namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc
variable {A B C : Obj}

/-- The Egli-Milner relator on finite sets. -/
def pDen (S : _root_.Rel (Obj.El A) (Obj.El B)) : _root_.Rel (Obj.El (.set A)) (Obj.El (.set B)) :=
  (elemsDen ≫ memDen) ≫ S / elemsDen ≫ memDen ⊓
    ((elemsDen ≫ memDen) ≫ S° / elemsDen ≫ memDen)°

theorem pDen_iff (S : _root_.Rel (Obj.El A) (Obj.El B)) (xs ys) :
    pDen S xs ys ↔ (∀ c ∈ ys, ∃ a ∈ xs, S a c) ∧ ∀ a ∈ xs, ∃ c ∈ ys, S a c := by
  simp only [pDen, Core.Rel.inter_apply, Core.Rel.recip_apply, Core.Rel.rdiv_apply, Core.Rel.comp_apply (elemsDen ≫ memDen),
    elemsDen_memDen xs, elemsDen_memDen ys]

def Tm.setMem (A : Obj) : Tm (.set A) A := .comp (.prim elemsRow) .mem

def Tm.pBody (S T : Tm A B) : Tm (.set A) (.set B) :=
  .meet (.rdiv (.comp .id (.comp (Tm.setMem A) S)) (.comp .id (Tm.setMem B)) .id .id)
    (.conv (.rdiv (.comp .id (.comp (Tm.setMem B) (.conv T))) (.comp .id (Tm.setMem A)) .id .id))

def Tm.pCall (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (S : Tm A B) : Tm (.set A) (.set B) :=
  .arg (.call [k] c cv os (Tm.pBody (.var k : Tm A B) (.comp .id (.var k)))) S

theorem Tm.pBody_den (ρ : Val) (S T : Tm A B) (hT : T.den ρ = S.den ρ) :
    (Tm.pBody S T).den ρ = pDen (S.den ρ) := by
  funext xs ys
  apply propext
  rw [pDen_iff]
  simp only [Tm.pBody, Tm.den, Tm.setMem, Prim.den_elemsRow, hT]
  constructor
  · rintro ⟨h1, h2⟩
    have hA := (rdivDen_iff.1 h1).1
    have hB := (rdivDen_iff.1 h2).1
    refine ⟨fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨_, rfl, a, ha, hS⟩ := hA c ⟨ys, rfl, (elemsDen_memDen _ _).2 hc⟩
      exact ⟨a, (elemsDen_memDen _ _).1 ha, hS⟩
    · obtain ⟨_, rfl, c, hc, hS⟩ := hB a ⟨xs, rfl, (elemsDen_memDen _ _).2 ha⟩
      exact ⟨c, (elemsDen_memDen _ _).1 hc, hS⟩
  · rintro ⟨hA, hB⟩
    refine ⟨rdivDen_iff.2 ⟨fun c ⟨_, hm, hc⟩ => ?_, .inr ⟨⟨xs, rfl⟩, ⟨ys, rfl⟩⟩⟩,
      rdivDen_iff.2 ⟨fun a ⟨_, hm, ha⟩ => ?_, .inr ⟨⟨ys, rfl⟩, ⟨xs, rfl⟩⟩⟩⟩
    · subst hm
      obtain ⟨a, ha, hS⟩ := hA c ((elemsDen_memDen _ _).1 hc)
      exact ⟨xs, rfl, a, (elemsDen_memDen _ _).2 ha, hS⟩
    · subst hm
      obtain ⟨c, hc, hS⟩ := hB a ((elemsDen_memDen _ _).1 ha)
      exact ⟨ys, rfl, c, (elemsDen_memDen _ _).2 hc, hS⟩

/-- A call of the program's `P(S)` whose body names its parameter `var k` through any `T` meaning `var k`: the call is
    `𝟙 S` (`Tm.pCall`) where `P(S)` is called, `S` where its argument is itself a call's parameter. -/
theorem Tm.pCallAt_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (T : Tm A B)
    (hT : ∀ ρ, T.den ρ = (Tm.var k : Tm A B).den ρ) (S : Tm A B)
    [hc : Callee.Holds ρ.δ ⟨c, os, [k], _, _, Tm.pBody (.var k : Tm A B) T⟩] :
    (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm A B) T)) S).den ρ = pDen (S.den ρ) := by
  simp only [Tm.den, Tm.argDen]; rw [hc.has]; simp only [Val.args]
  rw [Tm.pBody_den _ _ _ (hT _)]
  simp [Tm.den, Val.bind_apply]

theorem Tm.pCall_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (S : Tm A B)
    [hc : Callee.Holds ρ.δ ⟨c, os, [k], _, _, Tm.pBody (.var k : Tm A B) (.comp .id (.var k))⟩] :
    (Tm.pCall k c cv os S).den ρ = pDen (S.den ρ) :=
  Tm.pCallAt_den ρ _ (fun _ => by simp [Tm.den, Relation.eq_comp]) S

/-- `P(R S) = P(R) P(S)` on finite sets. `≥` is `DivisionAllegory.powerRel_comp_le`; `≤` picks the middle set
    from finitely many witnesses (`set_of_list`), which `PowerAllegory.powerRel_comp`'s `Λ` of a tabulation cannot:
    `Obj`'s `P` holds only finite sets. -/
theorem pDen_comp (R : _root_.Rel (Obj.El A) (Obj.El B)) (S : _root_.Rel (Obj.El B) (Obj.El C)) :
    pDen (R ≫ S) = pDen R ≫ pDen S := by
  classical
  refine le_antisymm (fun xs zs h => ?_)
    (Core.DivisionAllegory.powerRel_comp_le (C := Core.RelObj) (A := .of _) (B := .of _) (D := .of _) (X := .of _)
      (Y := .of _) (Z := .of _) R S)
  obtain ⟨h1, h2⟩ := (pDen_iff _ _ _).1 h
  have f : ∀ a : {a // a ∈ xs}, ∃ b, R a.1 b ∧ ∃ c ∈ zs, S b c := fun ⟨a, ha⟩ => by
    obtain ⟨c, hc, b, hab, hbc⟩ := h2 a ha; exact ⟨b, hab, c, hc, hbc⟩
  have g : ∀ c : {c // c ∈ zs}, ∃ b, S b c.1 ∧ ∃ a ∈ xs, R a b := fun ⟨c, hc⟩ => by
    obtain ⟨a, ha, b, hab, hbc⟩ := h1 c hc; exact ⟨b, hbc, a, ha, hab⟩
  let ys := xs.attach.toList.map (fun a => Classical.choose (f a)) ++
    zs.attach.toList.map (fun c => Classical.choose (g c))
  have hys : ∀ b ∈ ys, (∃ a ∈ xs, R a b) ∧ ∃ c ∈ zs, S b c := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨hab, hc⟩ := Classical.choose_spec (f a)
      exact ⟨⟨a.1, a.2, hab⟩, hc⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨hbc, ha⟩ := Classical.choose_spec (g c)
      exact ⟨ha, c.1, c.2, hbc⟩
  obtain ⟨mid, hm⟩ := set_of_list (B := B) ys
  refine ⟨mid, (pDen_iff _ _ _).2 ⟨fun b hb => (hys b ((hm b).1 hb)).1, fun a ha => ?_⟩,
    (pDen_iff _ _ _).2 ⟨fun c hc => ?_, fun b hb => (hys b ((hm b).1 hb)).2⟩⟩
  · exact ⟨_, (hm _).2 (List.mem_append_left _
      (List.mem_map.2 ⟨⟨a, ha⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩)),
      (Classical.choose_spec (f ⟨a, ha⟩)).1⟩
  · exact ⟨_, (hm _).2 (List.mem_append_right _
      (List.mem_map.2 ⟨⟨c, hc⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩)),
      (Classical.choose_spec (g ⟨c, hc⟩)).1⟩

/-- `P(𝟙) = 𝟙`: `DivisionAllegory.powerRel_id_of_ext` at `elems ∋`, which tells sets apart by their members
    (`set_ext`). -/
theorem pDen_id : pDen (@Eq (Obj.El A)) = @Eq (Obj.El (.set A)) :=
  Core.DivisionAllegory.powerRel_id_of_ext (C := Core.RelObj) (A := .of _) (X := .of _) fun hfE hfS hgE hgS h =>
    Core.RelObj.map_cancel (fun s t e => set_ext.2 fun b => by rw [← elemsDen_memDen, ← elemsDen_memDen, e])
      hfE hfS hgE hgS h

def Tm.toSet (R : Tm A (.arr B)) : Tm A (.set B) :=
  .comp R (.prim setifyRow)

def Tm.fromSet (R : Tm (.arr A) B) : Tm (.set A) B :=
  .comp (.prim elemsRow) R

/-- `R setify` reads an `R` whose arrays ascend as the set (`setify_of_asc`). -/
theorem Tm.toSet_iff_of_asc (ρ : Val) (R : Tm A (.arr B)) (hR : ∀ a l, R.den ρ a l → l.Pairwise B.lt) (a : A.El)
    (s : (Obj.set B).El) : R.toSet.den ρ a s ↔ R.den ρ a (Obj.elems s) := by
  simp only [Tm.toSet, Tm.den]
  rw [Prim.den_setify]
  exact ⟨fun ⟨l, h, hx⟩ => (setify_of_asc (hR a l h) s).1 hx ▸ h, fun h => ⟨_, h, (setify_of_asc (hR a _ h) s).2 rfl⟩⟩

/-- `toSet_iff_of_asc` at `Λ(R)`, whose arrays ascend (`lamDen_iff`). -/
theorem Tm.toSet_iff (ρ : Val) (R : Tm A B) (a : A.El) (s : (Obj.set B).El) :
    (R.lam.toSet).den ρ a s ↔ R.lam.den ρ a (Obj.elems s) :=
  Tm.toSet_iff_of_asc ρ R.lam (fun a l (h : lamDen (R.den ρ) a l) => ((lamDen_iff _ a l).1 h).1) a s

/-- `Λ(R)` at the set object, `lam R ≫ setify`, read on the term before `Tm.den` unfolds; `lamDen_setifyRow_assoc`
    reads it where a hole's context re-brackets the chain `lam R ≫ (setify ≫ …)`. Each alone leaves programs red. -/
theorem Tm.lam_setify_den {d : Prim} (hd : d = setifyRow) (ρ : Val) (R : Tm A B) :
    (Tm.comp R.lam (.prim d)).den ρ = lamDen (R.den ρ) ≫ elemsDen° := by
  subst hd; simp only [Tm.den, Prim.den_setify]; exact lamDen_setify _

/-- `Λ(R)` at the set object, elaborated `lam R ≫ setify`, is Hom's `Λ R` = `lamDen R ≫ elems°` (`lamDen_setify`); `d` is
    the row as `toExpr` rebuilds it, as in `Prim.den_domRow_id`. Stated on relations, for `denRules`. -/
theorem lamDen_setifyRow {d : Prim} (hd : d = setifyRow) (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    @Relation.Comp (no_index A.El) (no_index (Obj.arr B).El) (no_index (Obj.set B).El) (lamDen T) (d.den (.arr B) (.set B) []) =
      lamDen T ≫ elemsDen° := by
  subst hd; rw [Prim.den_setify]; exact lamDen_setify T

/-- `lamDen_setifyRow` inside a chain: `denRules` nests every chain rightward (`comp_assoc`), so a step that brackets
    `Λ(R) ∋` as `lam R ≫ (setify ≫ …)` meets the law's `(lam R ≫ setify) ≫ …` in one form. -/
theorem lamDen_setifyRow_assoc {d : Prim} (hd : d = setifyRow) (T : _root_.Rel (Obj.El A) (Obj.El B)) {γ : Type}
    (X : _root_.Rel (Obj.set B).El γ) :
    @Relation.Comp (no_index A.El) (no_index (Obj.arr B).El) γ (lamDen T)
      (@Relation.Comp _ (no_index (Obj.set B).El) _ (d.den (.arr B) (.set B) []) X) = lamDen T ≫ (elemsDen° ≫ X) := by
  rw [← Relation.comp_assoc, lamDen_setifyRow hd, Relation.comp_assoc]
/-- `dom(Λ(R))` is one whether `Λ(R)` gives the set or its ascending list (`lamDen_iff`): what lets a premise
    `dom(Λ(R)) = 𝟙`, now on the set, discharge a list argument. -/
theorem Tm.dom_lam_toSet (ρ : Val) (R : Tm A B) : (Tm.dom R.lam.toSet).den ρ = (Tm.dom R.lam).den ρ := by
  rw [Tm.dom_den, Tm.dom_den]
  apply Core.Rel.ext; intro a a'
  simp only [Core.Rel.inter_apply, Core.Rel.comp_apply, Core.Rel.recip_apply, Tm.toSet_iff]
  exact and_congr_right fun _ => ⟨fun ⟨s, h, h'⟩ => ⟨Obj.elems s, h, h'⟩,
    fun ⟨ys, h, h'⟩ => ⟨B.setOf ys ((lamDen_iff _ _ _).1 h).1, by rwa [Obj.elems_setOf], by rwa [Obj.elems_setOf]⟩⟩

theorem Tm.fromSet_iff (ρ : Val) (R : Tm (.arr A) B) (s : (Obj.set A).El) (b : B.El) :
    (R.fromSet).den ρ s b ↔ R.den ρ (Obj.elems s) b := by
  simp only [Tm.fromSet, Tm.den, Prim.den_elemsRow]
  exact ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem Tm.setMem_iff (ρ : Val) (s : (Obj.set B).El) (b : B.El) :
    (Tm.setMem B).den ρ s b ↔ b ∈ s := by
  simp only [Tm.setMem, Tm.den, Prim.den_elemsRow]
  exact elemsDen_memDen s b

/-- The abstraction and existential image on finite sets, as elaborated. -/
def Tm.setLam (R : Tm A B) := R.lam.toSet

theorem Tm.setLam_iff (ρ : Val) (R : Tm A B) (a : A.El) (s : (Obj.set B).El) :
    R.setLam.den ρ a s ↔ ∀ b, b ∈ s ↔ R.den ρ a b := by
  rw [setLam, toSet_iff]
  exact ((lamDen_iff _ _ _).trans (and_iff_right (Obj.set_sorted s))).trans (forall_congr' fun b => by rw [Obj.mem_elems])

/-- `dom(Λ(T)) = 𝟙`, `Λ` into sets and `dom` spelt `⟨𝟙, −⟩π₁`, holds exactly when every image of `T` lies in a list. -/
theorem lamSet_dom {X Y : Obj} (T : _root_.Rel X.El Y.El) :
    rpair (𝟙 _) (lamDen T ≫ elemsDen°) ≫ graph Prod.fst = 𝟙 X.El ↔ ∀ x, ∃ l : List Y.El, ∀ y, T x y → y ∈ l := by
  refine ⟨fun h x => ?_, fun hb => Core.Rel.ext fun x x' => ⟨fun ⟨_, ⟨h1, _⟩, h2⟩ => h1.trans h2.symm, fun e => ?_⟩⟩
  · obtain ⟨⟨_, s⟩, ⟨_, hs⟩, _⟩ : (rpair (𝟙 _) (lamDen T ≫ elemsDen°) ≫ graph Prod.fst) x x := by rw [h]
    exact ⟨Obj.elems s, fun y hy => (Obj.mem_elems _ _).2 (((lamSet_iff T x s).1 hs y).2 hy)⟩
  · obtain ⟨l, hl⟩ := hb x
    obtain ⟨ys, hy⟩ := lamDen_total T x l hl fun b c _ _ => Obj.key_inj _ b c
    exact ⟨(x, Y.setOf ys ((lamDen_iff _ _ _).1 hy).1), ⟨rfl, _, hy, (Obj.elems_setOf Y ys ((lamDen_iff _ _ _).1 hy).1).symm⟩, e.symm⟩

/-- `dom(Λ(𝟙)) = 𝟙`: every point has a singleton set. -/
theorem Tm.dom_lam_id_den {A : Obj} (ρ : Val) :
    (Tm.dom (Tm.id (A := A)).setLam).den ρ = (Tm.id (A := A)).den ρ := by
  rw [Tm.dom_den]
  apply Core.Rel.ext
  intro a b
  simp only [Core.Rel.inter_apply, Core.Rel.comp_apply, Core.Rel.recip_apply, Tm.den, Tm.setLam_iff]
  exact ⟨And.left, fun e => ⟨e, A.setOf [a] (List.pairwise_singleton _ _),
    fun c => by simp [Obj.setOf, eq_comm], fun c => by simp [Obj.setOf, e, eq_comm]⟩⟩

/-- `Λ` on arrays is Core's `Λ X` enumerated: the sorted array of `Λ X a` is the one sorted array whose members are
    the set `Λ X a`, `lamDen X = Λ X (Λ ∋)° ⌈sorted⌉`. -/
theorem lamDen_eq_lam {A B : Obj} (X : _root_.Rel A.El B.El) :
    lamDen X = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X ≫
      (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of B.El) memDen)° ≫
        corefl (List.Pairwise B.lt) :=
  Core.Rel.ext fun a ys => (lamDen_iff X a ys).trans
    ⟨fun ⟨hs, h⟩ => ⟨_, rfl, ys, Set.ext fun b => (h b).symm, rfl, hs⟩,
     fun ⟨_, e, _, h, e', hs⟩ => by subst e e'; exact ⟨hs, fun b => (Set.ext_iff.1 h b).symm⟩⟩

/-- `est` on arrays is Core's `est` after `Λ(∋)`, the pair test `TQ` read back as `qtDen TQ`: both are
    `∋ ⊓ ((Q ⊔ 𝟙) / ∋)°` (`Λ_comp_est`), `estDen` writing the division on the left of `∋°`. -/
theorem estDen_eq_est {B : Obj} (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) :
    estDen TQ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of B.El) memDen ≫
      Core.PowerAllegory.est (C := Core.RelObj) (qtDen TQ) := by
  refine Eq.trans ?_
    (Core.PowerAllegory.Λ_comp_est (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of B.El) memDen (qtDen TQ)).symm
  exact Core.Rel.ext fun _ _ => and_congr Iff.rfl (forall_congr' fun _ => imp_congr_right fun _ =>
    Or.comm.trans (or_congr Iff.rfl eq_comm))


/-- `dom(Λ(ψ)) = 𝟙` where every `ψ`-image of `x` is in the list `f x`. -/
theorem Tm.lamDom_of_bound (ρ : Val) {C D : Obj} (ψ : Tm C D) (f : C.El → List D.El)
    (hf : ∀ x b, ψ.den ρ x b → b ∈ f x) : (Tm.dom (.lam ψ)).den ρ = (Tm.id (A := C)).den ρ := by
  rw [Tm.dom_den]
  funext xs ys
  refine propext ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨zs, hz⟩ := lamDen_total _ xs (f xs) (hf xs) (fun b d _ _ => Obj.key_inj _ b d)
  exact ⟨zs, hz, (show ys = xs from h.symm) ▸ hz⟩

/-- `dom(Λ(elems ∋)) = 𝟙`: the members of `s` are an image. -/
theorem Tm.setLamMemDom_den (ρ : Val) :
    (Tm.dom (Tm.setMem B).lam.toSet).den ρ = (Tm.id (A := .set B)).den ρ := by
  rw [Tm.dom_lam_toSet]
  exact Tm.lamDom_of_bound ρ _ (fun s => Obj.elems s) fun s b h => (Obj.mem_elems _ _).2 ((Tm.setMem_iff ρ s b).1 h)

/-- `F(R, S) = R + (R×S)` on `F(A, X) = A + A×X`, as the program elaborates the two-place relator. -/
abbrev Tm.lpMap {A A' B B' : Obj} (R : Tm A A') (S : Tm B B') : Tm (.sum A (.prod A B)) (.sum A' (.prod A' B')) :=
  .join (.comp (.conv .inl) (.comp R .inl)) (.comp (.conv .inr) (.comp (.pair (.comp .outl R) (.comp .outr S)) .inr))

theorem Tm.lpMap_inl (ρ : Val) {A A' B B' : Obj} (R : Tm A A') (S : Tm B B') (a : A.El)
    (z : (Obj.sum A' (.prod A' B')).El) : (Tm.lpMap R S).den ρ (Sum.inl a) z ↔ ∃ a', R.den ρ a a' ∧ z = Sum.inl a' := by
  simp only [Tm.den, Relation.Comp, Pi.sup_apply, sup_Prop_eq, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
    Core.Rel.graph, Core.Rel.rpair]
  simp

theorem Tm.lpMap_inr (ρ : Val) {A A' B B' : Obj} (R : Tm A A') (S : Tm B B') (a : A.El) (b : B.El)
    (z : (Obj.sum A' (.prod A' B')).El) :
    (Tm.lpMap R S).den ρ (Sum.inr (a, b)) z ↔ ∃ a' b', R.den ρ a a' ∧ S.den ρ b b' ∧ z = Sum.inr (a', b') := by
  simp only [Tm.den, Relation.Comp, Pi.sup_apply, sup_Prop_eq, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
    Core.Rel.graph, Core.Rel.rpair]
  simp [eq_comm]
  constructor
  · rintro ⟨a', b', ⟨h1, h2⟩, rfl⟩; exact ⟨a', h1, b', h2, rfl⟩
  · rintro ⟨a', h1, b', h2, rfl⟩; exact ⟨a', b', ⟨h1, h2⟩, rfl⟩

/-- `dom(Λ(F(R,S))) = 𝟙` from `dom(Λ(R)) = 𝟙` and `dom(Λ(S)) = 𝟙`: an image of `inl a` is an `R`-image of `a`, an
    image of `inr (a,b)` pairs an `R`-image of `a` with an `S`-image of `b`. -/
theorem Tm.lpMapLamDom_den {A A' B B' : Obj} {R : Tm A A'} {S : Tm B B'} (ρ : Val)
    (hR : (Tm.dom R.lam.toSet).den ρ = (Tm.id (A := A)).den ρ)
    (hS : (Tm.dom S.lam.toSet).den ρ = (Tm.id (A := B)).den ρ) :
    (Tm.dom (Tm.lpMap R S).lam.toSet).den ρ = (Tm.id (A := .sum A (.prod A B))).den ρ := by
  have set : ∀ {X Y : Obj} {T : Tm X Y}, (Tm.dom T.lam.toSet).den ρ = (Tm.id (A := X)).den ρ →
      ∀ x, ∃ s : (Obj.set Y).El, ∀ y, T.den ρ x y → y ∈ s := fun h x =>
    let ⟨s, hs⟩ := Tm.entire_of_dom h x
    ⟨s, fun y hy => ((Tm.setLam_iff ρ _ x s).1 hs y).2 hy⟩
  rw [Tm.dom_lam_toSet]
  choose f hf using set hR
  choose g hg using set hS
  exact Tm.lamDom_of_bound ρ _
    (fun x => match x with
      | .inl a => (Obj.elems (f a)).map Sum.inl
      | .inr (a, b) => (Obj.elems (f a)).flatMap fun a' => (Obj.elems (g b)).map fun b' => Sum.inr (a', b'))
    (fun x z h => by
      rcases x with a | ⟨a, b⟩
      · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a z).1 h
        exact List.mem_map.2 ⟨a', (Obj.mem_elems _ _).2 (hf a a' ha), rfl⟩
      · obtain ⟨a', b', ha, hb, rfl⟩ := (Tm.lpMap_inr ρ _ _ a b z).1 h
        exact List.mem_flatMap.2 ⟨a', (Obj.mem_elems _ _).2 (hf a a' ha), List.mem_map.2 ⟨b', (Obj.mem_elems _ _).2 (hg b b' hb), rfl⟩⟩)

/-- A pair test `τ(Q)` holds on the diagonal point `(a, b)` exactly when `a Q b`. -/
theorem Tm.pairTest_den (ρ : Val) {A B : Obj} (Q : Tm A B) (a : A.El) (b : B.El) :
    (pairTest Q).den ρ (a, b) (a, b) ↔ Q.den ρ a b := by
  simp [pairTest, Tm.dom_den, Tm.den, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, Core.Rel.graph]

def Tm.collect (B : Obj) : Tm (.arr B) (.set B) :=
  Tm.prim setifyRow

theorem Tm.collect_iff (ρ : Val) (xs : (Obj.arr B).El) (s : (Obj.set B).El) :
    (Tm.collect B).den ρ xs s ↔ ∀ b, b ∈ s ↔ b ∈ xs := by
  rw [Tm.collect]
  simp only [Tm.den]
  rw [Prim.den_setify]
  exact lamSet_iff _ _ _

end Rel.Lang
