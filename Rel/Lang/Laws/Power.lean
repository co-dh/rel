module
public import Rel.Lang.Laws.Elems
public import Rel.Lang.Laws.PMap
public import Rel.Lang.Laws.Eunion
public import Rel.Lang.Laws.EstUnion
public import Rel.Lang.PreludeRows
public import Rel.Run.Lang.Elab
@[expose] public section

/-! The relator of the finite power object and its prelude laws. -/
namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc
variable {A B C : Obj}

/-- The Egli-Milner relator on finite sets. -/
def pDen (S : _root_.Rel (Obj.El A) (Obj.El B)) : _root_.Rel (Obj.El (.set A)) (Obj.El (.set B)) :=
  Core.Rel.rdiv ((elemsDen ≫ memDen) ≫ S) (elemsDen ≫ memDen) ⊓
    (Core.Rel.rdiv ((elemsDen ≫ memDen) ≫ S°) (elemsDen ≫ memDen))°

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
    (hT : ∀ ρ, T.den ρ = (Tm.var k : Tm A B).den ρ) (S : Tm A B) :
    (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm A B) T)) S).den ρ = pDen (S.den ρ) := by
  simp only [Tm.den, Tm.argDen, Val.args]
  rw [Tm.pBody_den _ _ _ (hT _)]
  simp [Tm.den, Val.bind_apply]

theorem Tm.pCall_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (S : Tm A B) :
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

theorem Tm.pComp_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm A C) (.var k)))
      ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) =
    Tm.den ρ ((Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)).comp (Tm.pBody (Tm.var 1 : Tm B C) (Tm.var 1))) := by
  rw [Tm.pCallAt_den ρ _ (fun _ => rfl), Tm.den_comp_eq, Tm.den_comp_eq, Tm.pBody_den _ _ _ rfl, Tm.pBody_den _ _ _ rfl]
  exact pDen_comp _ _

theorem Tm.pMono_den (ρ : Val) (h : LE.le (Tm.den ρ (Tm.var 0 : Tm A B)) (Tm.den ρ (Tm.var 1 : Tm A B))) :
    LE.le (Tm.den ρ (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)))
      (Tm.den ρ (Tm.pBody (Tm.var 1 : Tm A B) (Tm.var 1))) := by
  rw [Tm.pBody_den _ _ _ rfl, Tm.pBody_den _ _ _ rfl]
  exact Core.DivisionAllegory.powerRel_mono (C := Core.RelObj) (A := .of _) (B := .of _) (X := .of _) (Y := .of _) h

theorem Tm.pConv_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm B A) (.var k))) (Tm.var 0 : Tm A B).conv) =
    Tm.den ρ (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)).conv := by
  rw [Tm.pCallAt_den ρ _ (fun _ => rfl)]
  show pDen (Tm.den ρ (Tm.var 0 : Tm A B))° = (Tm.den ρ (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)))°
  rw [Tm.pBody_den _ _ _ rfl]
  exact Core.DivisionAllegory.powerRel_recip (C := Core.RelObj) (A := .of _) (B := .of _) (X := .of _) (Y := .of _) _

/-- `P(𝟙) = 𝟙`: `DivisionAllegory.powerRel_id_of_ext` at `elems ∋`, which tells sets apart by their members
    (`set_ext`). -/
theorem pDen_id : pDen (@Eq (Obj.El A)) = @Eq (Obj.El (.set A)) :=
  Core.DivisionAllegory.powerRel_id_of_ext (C := Core.RelObj) (A := .of _) (X := .of _) fun hfE hfS hgE hgS h =>
    Core.RelObj.map_cancel (fun s t e => set_ext.2 fun b => by rw [← elemsDen_memDen, ← elemsDen_memDen, e])
      hfE hfS hgE hgS h

theorem Tm.pId_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    (Tm.pCall k c cv os (Tm.id : Tm A A)).den ρ = Tm.id.den ρ := by
  rw [Tm.pCall_den]
  exact pDen_id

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
def Tm.setImage (R : Tm A B) := ((Tm.setMem A).comp R).setLam

theorem Tm.setLam_iff (ρ : Val) (R : Tm A B) (a : A.El) (s : (Obj.set B).El) :
    R.setLam.den ρ a s ↔ ∀ b, b ∈ s ↔ R.den ρ a b := by
  rw [setLam, toSet_iff]
  exact ((lamDen_iff _ _ _).trans (and_iff_right (Obj.set_sorted s))).trans (forall_congr' fun b => by rw [Obj.mem_elems])

/-- `Λ(R)∋ = R` where `Λ(R)` has a set at every point (`Λ_eps_eq'`). -/
theorem Tm.lam_eps_eq_den {A B : Obj} {R : Tm A B} (ρ : Val)
    (h : (Tm.dom R.setLam).den ρ = (Tm.id (A := A)).den ρ) :
    (Tm.comp R.setLam (Tm.setMem B)).den ρ = R.den ρ :=
  Core.Rel.ext fun a b => ⟨fun ⟨s, hs, hb⟩ => ((Tm.setLam_iff ρ R a s).1 hs b).1 ((Tm.setMem_iff ρ s b).1 hb),
    fun hr => let ⟨s, hs⟩ := Tm.entire_of_dom h a
      ⟨s, hs, (Tm.setMem_iff ρ s b).2 (((Tm.setLam_iff ρ R a s).1 hs b).2 hr)⟩⟩

/-- Union concatenates the two enumerations and takes the set of their members. -/
def Tm.cupBody (B : Obj) : Tm (.prod (.set B) (.set B)) (.set B) :=
  .comp (.comp (.pair (.comp .outl (.prim elemsRow : Tm (.set B) (.arr B))) (.comp .outr (.prim elemsRow)))
    (.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) (Tm.prim setifyRow : Tm (.arr B) (.set B))

theorem Tm.cupBody_den {B : Obj} (ρ : Val) (p : (Obj.prod (.set B) (.set B)).El) (zs : (Obj.set B).El) :
    (Tm.cupBody B).den ρ p zs ↔ lamDen memDen (Obj.elems p.1 ++ Obj.elems p.2) (Obj.elems zs) := by
  simp only [Tm.cupBody, Tm.den, Relation.Comp, Prim.den_elemsRow, Prim.den_cat, Prim.den_setify,
    Core.Rel.rpair, Core.Rel.graph, elemsDen]
  constructor
  · rintro ⟨_, ⟨⟨l, r⟩, ⟨⟨_, rfl, h1⟩, _, rfl, h2⟩, rfl⟩, _, h, rfl⟩
    simp only at h1 h2; subst h1 h2; exact h
  · intro h
    exact ⟨_, ⟨(Obj.elems p.1, Obj.elems p.2), ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩, rfl⟩, _, h, rfl⟩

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

/-- The one bridge from arrays to Core's `Λ`: `Λ` into finite sets, `lamDen X ≫ elemsDen°`, is Core's `Λ X` read back
    through the injection `Finset ↪ Set` (`toSet°`), where the set `Λ X a` is finite; no set where it is not. -/
theorem lamSet_eq_lam {A B : Obj} (X : _root_.Rel A.El B.El) :
    lamDen X ≫ elemsDen° = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X ≫
      (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))° :=
  Core.Rel.ext fun a s => (lamSet_iff X a s).trans
    ⟨fun h => ⟨_, rfl, Set.ext fun b => (h b).symm⟩, fun ⟨_, e, h⟩ b => by subst e; exact (Set.ext_iff.1 h b).symm⟩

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


/-- `Λ X ≫ toSet° ≫ toSet = Λ X` where every set of `X` is finite (`Λ X ≫ toSet°` entire): the finite sets are a
    retract of `Λ X`'s image, so the bridge `lamSet_eq_lam` loses no point of `Λ X` there. -/
theorem lam_toSet {A B : Obj} (X : _root_.Rel A.El B.El) (h : Relator.LeftTotal (lamDen X ≫ elemsDen°)) :
    Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X ≫
      (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))° ≫
        graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)) =
      Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X := by
  rw [lamSet_eq_lam] at h
  refine le_antisymm (fun a S ⟨S', hS', s, (e1 : S' = (s : Set B.El)), (e2 : S = (s : Set B.El))⟩ =>
    (e1.trans e2.symm) ▸ hS') fun a S hS => ?_
  obtain ⟨s, S', hS', (e : S' = (s : Set B.El))⟩ := h a
  have e' : S' = S := by first | exact (show S' = _ from hS').trans (show S = _ from hS).symm | exact (show _ = S' from hS').symm.trans (show _ = S from hS)
  exact ⟨S', hS', s, e, e'.symm.trans e⟩

/-- `Λ(X ∪ Y) = ⟨ΛX, ΛY⟩ ∪` on finite sets (B&dM p.93, (8.3.2c)): Core's `lam_sup` read through the bridge
    `lamSet_eq_lam`; `∪` of finite sets is `∪` of sets under the injection `toSet`. -/
theorem lamSet_sup {A B : Obj} (X Y : _root_.Rel A.El B.El) (hX : Relator.LeftTotal (lamDen X ≫ elemsDen°))
    (hY : Relator.LeftTotal (lamDen Y ≫ elemsDen°)) :
    lamDen (X ⊔ Y) ≫ elemsDen° = rpair (lamDen X ≫ elemsDen°) (lamDen Y ≫ elemsDen°) ≫
      graph (fun p : (Obj.set B).El × (Obj.set B).El => ((p.1 : Finset B.El) ∪ p.2 : Finset B.El)) :=
  calc lamDen (X ⊔ Y) ≫ elemsDen°
    _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) (X ⊔ Y) ≫
          (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))° := lamSet_eq_lam _
    -- (8.3.2c) Λ(X ∪ Y) = ⟨ΛX, ΛY⟩ ∪
    _ = (rpair (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X)
          (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) Y) ≫
          graph (fun p : Set B.El × Set B.El => p.1 ∪ p.2)) ≫
          (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))° := by rw [Core.Rel.lam_sup]
    -- finite sets are a retract of ΛX's and ΛY's image
    _ = (rpair (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X ≫
            (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))°)
          (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) Y ≫
            (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))°) ≫
          Core.Rel.rprodMap (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))
            (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El))) ≫
          graph (fun p : Set B.El × Set B.El => p.1 ∪ p.2)) ≫
          (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))° := by
        conv_rhs => rw [← Relation.comp_assoc (r := rpair _ _), Core.Rel.rpair_rprodMap]
        simp only [Relation.comp_assoc, lam_toSet X hX, lam_toSet Y hY]
    -- toSet (s ∪ t) = toSet s ∪ toSet t
    _ = (rpair (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) X ≫
            (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))°)
          (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) Y ≫
            (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))°) ≫
          graph (fun p : (Obj.set B).El × (Obj.set B).El => ((p.1 : Finset B.El) ∪ p.2 : Finset B.El)) ≫
          graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El))) ≫
          (graph (fun s : (Obj.set B).El => ((s : Finset B.El) : Set B.El)))° := by
        congr 2
        exact Core.Rel.ext fun p S => ⟨fun ⟨q, ⟨(e1 : q.1 = (p.1 : Set B.El)), (e2 : q.2 = (p.2 : Set B.El))⟩,
          (e : S = q.1 ∪ q.2)⟩ => ⟨_, rfl, show S = ((p.1 ∪ p.2 : Finset B.El) : Set B.El) by
            rw [e, e1, e2, Finset.coe_union]⟩,
          fun ⟨_, rfl, (e : S = ((p.1 ∪ p.2 : Finset B.El) : Set B.El))⟩ =>
            ⟨((p.1 : Set B.El), (p.2 : Set B.El)), ⟨rfl, rfl⟩, show S = _ ∪ _ by rw [e, Finset.coe_union]⟩⟩
    -- toSet is injective: toSet ≫ toSet° = 𝟙
    _ = rpair (lamDen X ≫ elemsDen°) (lamDen Y ≫ elemsDen°) ≫
          graph (fun p : (Obj.set B).El × (Obj.set B).El => ((p.1 : Finset B.El) ∪ p.2 : Finset B.El)) := by
        rw [Relation.comp_assoc, Relation.comp_assoc, Core.Rel.graph_comp_recip_of_injective Finset.coe_injective,
          Relation.comp_eq, lamSet_eq_lam, lamSet_eq_lam]

/-- `Λ` into sets is `Λ` into sorted lists read back as sets: the `Tm` row `setLam` at the den bridge. -/
theorem Tm.setLam_den {A B : Obj} (ρ : Val) (R : Tm A B) : R.setLam.den ρ = lamDen (R.den ρ) ≫ elemsDen° :=
  Core.Rel.ext fun a s => (Tm.toSet_iff ρ R a s).trans ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩

/-- `cup` is the graph of `∪` on finite sets: the `cupBody` den bridge, joined lists read back as sets. -/
theorem Tm.cupBody_eq {B : Obj} (ρ : Val) :
    (Tm.cupBody B).den ρ = graph (fun p : (Obj.set B).El × (Obj.set B).El => ((p.1 : Finset B.El) ∪ p.2 : Finset B.El)) :=
  Core.Rel.ext fun p zs => (Tm.cupBody_den ρ p zs).trans <|
    (show lamDen memDen (Obj.elems p.1 ++ Obj.elems p.2) (Obj.elems zs) ↔
        (lamDen memDen ≫ elemsDen°) (Obj.elems p.1 ++ Obj.elems p.2) zs from ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩).trans <|
    (lamSet_iff _ _ zs).trans <| by
      simp only [memDen, listMem, List.mem_append, Obj.mem_elems]
      exact ⟨fun h => Finset.ext fun b => (h b).trans Finset.mem_union.symm, fun h b => h ▸ Finset.mem_union⟩

/-- `Λ(R ∪ S) = ⟨Λ(R), Λ(S)⟩ cup` (B&dM (8.3.2c)): `lamSet_sup` at the `Tm` rows, where both sets exist. -/
theorem Tm.lam_union_den {A B : Obj} {R S : Tm A B} (ρ : Val)
    (hR : (Tm.dom R.setLam).den ρ = (Tm.id (A := A)).den ρ)
    (hS : (Tm.dom S.setLam).den ρ = (Tm.id (A := A)).den ρ) :
    (R.join S).setLam.den ρ =
      ((Tm.pair R.setLam S.setLam).comp (Tm.cupBody B)).den ρ :=
  calc (R.join S).setLam.den ρ
    _ = lamDen (R.den ρ ⊔ S.den ρ) ≫ elemsDen° := Tm.setLam_den ρ _
    -- (8.3.2c) on finite sets
    _ = rpair (lamDen (R.den ρ) ≫ elemsDen°) (lamDen (S.den ρ) ≫ elemsDen°) ≫
          graph (fun p : (Obj.set B).El × (Obj.set B).El => ((p.1 : Finset B.El) ∪ p.2 : Finset B.El)) :=
        lamSet_sup _ _ (Tm.setLam_den ρ R ▸ Tm.entire_of_dom hR) (Tm.setLam_den ρ S ▸ Tm.entire_of_dom hS)
    _ = ((Tm.pair R.setLam S.setLam).comp (Tm.cupBody B)).den ρ := by
        rw [Tm.den_comp_eq, Tm.cupBody_eq, ← Tm.setLam_den, ← Tm.setLam_den]; rfl

theorem Tm.setImage_iff (ρ : Val) (R : Tm A B) (s : (Obj.set A).El) (t : (Obj.set B).El) :
    R.setImage.den ρ s t ↔ ∀ b, b ∈ t ↔ ∃ a ∈ s, R.den ρ a b := by
  rw [setImage, setLam_iff]
  simp only [Tm.den_comp_eq, Core.Rel.comp_apply, setMem_iff]

theorem Tm.setPMap_den {f : Tm A B} (ρ : Val)
    (hs : (f.conv.comp f).den ρ ≤ (Tm.id (A := B)).den ρ)
    (he : (Tm.id (A := A)).den ρ ≤ (f.comp f.conv).den ρ) :
    (Tm.pBody f f).den ρ = f.setImage.den ρ := by
  rw [Tm.pBody_den _ _ _ rfl, pDen, pMapDen (f.den ρ) hs he]
  apply Core.Rel.ext
  intro s t
  rw [Tm.setImage_iff]
  have h : (elemsDen ≫ EDen (f.den ρ) ≫ elemsDen°) s t ↔ EDen (f.den ρ) (Obj.elems s) (Obj.elems t) :=
    ⟨fun ⟨_, e, _, h, e'⟩ => by cases e; cases e'; exact h, fun h => ⟨_, rfl, _, h, rfl⟩⟩
  rw [h, EDen_iff, and_iff_right (Obj.set_sorted t)]; simp only [Obj.mem_elems]

theorem Tm.setAbsorption_den {S : Tm A B} {R : Tm B C} (ρ : Val)
    (h : (Tm.dom S.setLam).den ρ = Tm.id.den ρ) :
    (S.setLam.comp R.setImage).den ρ = (S.comp R).setLam.den ρ := by
  apply Core.Rel.ext
  intro a t
  obtain ⟨s, hs⟩ := Tm.entire_of_dom h a
  simp only [Tm.den_comp_eq, Core.Rel.comp_apply, setLam_iff, setImage_iff] at *
  exact ⟨fun ⟨u, hu, ht⟩ c => (ht c).trans (exists_congr fun b => and_congr_left fun _ => hu b),
    fun ht => ⟨s, hs, fun c => (ht c).trans (exists_congr fun b => and_congr_left fun _ => (hs b).symm)⟩⟩

theorem Tm.setEcomp_den {R : Tm A B} {S : Tm B C} (ρ : Val)
    (h : (Tm.dom R.setImage).den ρ = Tm.id.den ρ) :
    (R.comp S).setImage.den ρ = (R.setImage.comp S.setImage).den ρ := by
  apply Core.Rel.ext
  intro xs zs
  obtain ⟨ys, hy⟩ := Tm.entire_of_dom h xs
  simp only [Tm.den_comp_eq, Core.Rel.comp_apply, setImage_iff] at *
  constructor
  · intro hz
    refine ⟨ys, hy, fun c => (hz c).trans ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, b, hab, hbc⟩
      exact ⟨b, (hy b).2 ⟨a, ha, hab⟩, hbc⟩
    · rintro ⟨b, hb, hbc⟩
      obtain ⟨a, ha, hab⟩ := (hy b).1 hb
      exact ⟨a, ha, b, hab, hbc⟩
  · rintro ⟨u, hu, hz⟩ c
    refine (hz c).trans ⟨?_, ?_⟩
    · rintro ⟨b, hb, hbc⟩
      obtain ⟨a, ha, hab⟩ := (hu b).1 hb
      exact ⟨a, ha, b, hab, hbc⟩
    · rintro ⟨a, ha, b, hab, hbc⟩
      exact ⟨b, (hu b).2 ⟨a, ha, hab⟩, hbc⟩

theorem Tm.setEunion_den {R : Tm A B} (ρ : Val)
    (h : (Tm.dom R.setLam).den ρ = Tm.id.den ρ) :
    R.setImage.den ρ = (R.setLam.setImage.comp (Tm.setMem B).setImage).den ρ := by
  classical
  have total := Tm.entire_of_dom h
  let image a := Classical.choose (total a)
  have him a := (Tm.setLam_iff ρ R a _).1 (Classical.choose_spec (total a))
  apply Core.Rel.ext
  intro xs t
  obtain ⟨u, hu⟩ := set_of_list (B := .set B) ((Obj.elems xs).map image)
  have members (g : (Obj.set B).El) : g ∈ u ↔ ∃ a ∈ xs, R.setLam.den ρ a g := by
    rw [hu, List.mem_map]; simp only [Obj.mem_elems]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [set_ext, setLam_iff]
    exact ⟨fun eq b => (eq b).symm.trans (him a b), fun hg b => (him a b).trans (hg b).symm⟩
  constructor
  · intro ht
    refine ⟨u, (setImage_iff ..).2 members, (setImage_iff ..).2 fun c => ((setImage_iff ..).1 ht c).trans ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, hr⟩
      exact ⟨image a, (members _).2 ⟨a, ha, Classical.choose_spec (total a)⟩, (setMem_iff ..).2 ((him a c).2 hr)⟩
    · rintro ⟨g, hg, hc⟩
      obtain ⟨a, ha, hr⟩ := (members _).1 hg
      exact ⟨a, ha, ((setLam_iff ..).1 hr c).1 ((setMem_iff ..).1 hc)⟩
  · rintro ⟨v, hv, ht⟩
    refine (setImage_iff ..).2 fun c => ((setImage_iff ..).1 ht c).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg, hc⟩
      obtain ⟨a, ha, hr⟩ := (setImage_iff ..).1 hv g |>.1 hg
      exact ⟨a, ha, ((setLam_iff ..).1 hr c).1 ((setMem_iff ..).1 hc)⟩
    · rintro ⟨a, ha, hr⟩
      exact ⟨image a, ((setImage_iff ..).1 hv _).2 ⟨a, ha, Classical.choose_spec (total a)⟩, (setMem_iff ..).2 ((him a c).2 hr)⟩

/-- `dom(Λ(ψ)) = 𝟙` where every `ψ`-image of `x` is in the list `f x`. -/
theorem Tm.lamDom_of_bound (ρ : Val) {C D : Obj} (ψ : Tm C D) (f : C.El → List D.El)
    (hf : ∀ x b, ψ.den ρ x b → b ∈ f x) : (Tm.dom (.lam ψ)).den ρ = (Tm.id (A := C)).den ρ := by
  rw [Tm.dom_den]
  funext xs ys
  refine propext ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨zs, hz⟩ := lamDen_total _ xs (f xs) (hf xs) (fun b d _ _ => Obj.key_inj _ b d)
  exact ⟨zs, hz, (show ys = xs from h.symm) ▸ hz⟩

/-- `dom(Λ(T)) = 𝟙` gives each source a set containing every `T`-image. -/
theorem Tm.lamDom_bound {X Y : Obj} {T : Tm X Y} (ρ : Val)
    (h : (Tm.dom T.lam.toSet).den ρ = (Tm.id (A := X)).den ρ) :
    ∀ x, ∃ s : (Obj.set Y).El, ∀ y, T.den ρ x y → y ∈ s := fun x =>
  let ⟨s, hs⟩ := Tm.entire_of_dom h x
  ⟨s, fun y hy => ((Tm.setLam_iff ρ _ x s).1 hs y).2 hy⟩

/-- `dom(Λ(R S)) = 𝟙` from `dom(Λ(R)) = 𝟙` and `dom(Λ(S)) = 𝟙`: an image of `R S` lies in the union of the
    `S`-images of the members of an `R`-image. -/
theorem Tm.setLamTotalComp_den {R : Tm A B} {S : Tm B C} (ρ : Val)
    (hR : (Tm.dom R.lam.toSet).den ρ = (Tm.id (A := A)).den ρ)
    (hS : (Tm.dom S.lam.toSet).den ρ = (Tm.id (A := B)).den ρ) :
    (Tm.dom (R.comp S).lam.toSet).den ρ = (Tm.id (A := A)).den ρ := by
  rw [Tm.dom_lam_toSet]
  choose f hf using Tm.lamDom_bound ρ hS
  choose g hg using Tm.lamDom_bound ρ hR
  exact Tm.lamDom_of_bound ρ _ (fun a => (Obj.elems (g a)).flatMap fun b => Obj.elems (f b)) fun a c h => by
    obtain ⟨b, hb, hc⟩ := h
    exact List.mem_flatMap.2 ⟨b, (Obj.mem_elems _ _).2 (hg a b hb), (Obj.mem_elems _ _).2 (hf b c hc)⟩

/-- `dom(Λ(elems ∋)) = 𝟙`: the members of `s` are an image. -/
theorem Tm.setLamMemDom_den (ρ : Val) :
    (Tm.dom (Tm.setMem B).lam.toSet).den ρ = (Tm.id (A := .set B)).den ρ := by
  rw [Tm.dom_lam_toSet]
  exact Tm.lamDom_of_bound ρ _ (fun s => Obj.elems s) fun s b h => (Obj.mem_elems _ _).2 ((Tm.setMem_iff ρ s b).1 h)

/-- `dom(Λ(∋)) = 𝟙` at lists: the members of `xs` are an image. -/
theorem Tm.lamListMemDom_den (ρ : Val) :
    (Tm.dom (Tm.mem : Tm (.arr B) B).lam.toSet).den ρ = (Tm.id (A := .arr B)).den ρ := by
  rw [Tm.dom_lam_toSet]
  exact Tm.lamDom_of_bound ρ _ (fun xs => xs) fun xs b h => h

/-- `N(R) ∋ ⊑ ∋ R`: a member of the mapped list is the `R`-image of a member of the list. -/
theorem Tm.memLax_den {R : Tm A B} (ρ : Val) :
    LE.le ((((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R).comp Tm.mem).den ρ) ((Tm.mem.comp R).den ρ) := by
  rw [Tm.den_comp_eq, Tm.den_comp_eq]
  refine fun xs b ⟨ys, hmap, hb⟩ => ?_
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow] at hmap
  obtain ⟨hl, hm⟩ := (mapDen_iff _ _ _).1 hmap
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  exact ⟨xs[i]'(by omega), List.getElem_mem _, hm i (by omega) hi⟩

/-- `N(R)° ∋ ⊑ ∋ R°`: the converse reading of `memLax_den`. -/
theorem Tm.memLaxConv_den {R : Tm A B} (ρ : Val) :
    LE.le (((Tm.id.comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R)).conv.comp Tm.mem).den ρ)
      ((Tm.mem.comp R.conv).den ρ) := by
  simp only [Tm.den_comp_eq]
  refine fun ys a ⟨xs, ⟨z, hz, hmap⟩, ha⟩ => ?_
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow] at hmap hz
  subst hz
  obtain ⟨hl, hm⟩ := (mapDen_iff _ _ _).1 hmap
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨ys[i]'(by omega), List.getElem_mem _, hm i hi (by omega)⟩
/-- `dom(Λ(R ∪ S)) = 𝟙` from `dom(Λ(R)) = 𝟙` and `dom(Λ(S)) = 𝟙`: an image of `R ∪ S` is in one of the two sets. -/
theorem Tm.setLamTotalUnion_den {R S : Tm A B} (ρ : Val)
    (hR : (Tm.dom R.lam.toSet).den ρ = (Tm.id (A := A)).den ρ)
    (hS : (Tm.dom S.lam.toSet).den ρ = (Tm.id (A := A)).den ρ) :
    (Tm.dom (R.join S).lam.toSet).den ρ = (Tm.id (A := A)).den ρ := by
  rw [Tm.dom_lam_toSet]
  choose f hf using Tm.lamDom_bound ρ hR
  choose g hg using Tm.lamDom_bound ρ hS
  exact Tm.lamDom_of_bound ρ _ (fun a => Obj.elems (f a) ++ Obj.elems (g a)) fun a b h =>
    List.mem_append.2 (h.imp (fun h => (Obj.mem_elems _ _).2 (hf a b h)) (fun h => (Obj.mem_elems _ _).2 (hg a b h)))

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

/-- `Λ` is lax natural for the power relator (B&dM p.181): `G φ ⊑ ψ S` and `G° ψ ⊑ φ S°` give `G Λ(φ) ⊑ Λ(ψ) P(S)`, `Λ(ψ)` total. -/
theorem Tm.lamSetLax_den {G : Tm C A} {φ : Tm A B} {D : Obj} {ψ : Tm C D} {S : Tm D B} (ρ : Val)
    (h : (Tm.dom ψ.lam.toSet).den ρ = (Tm.id (A := C)).den ρ)
    (h1 : LE.le (G.comp φ |>.den ρ) (ψ.comp S |>.den ρ))
    (h2 : LE.le (G.conv.comp ψ |>.den ρ) (φ.comp S.conv |>.den ρ)) :
    LE.le (G.comp φ.lam.toSet |>.den ρ) (ψ.lam.toSet.comp (Tm.pBody S S) |>.den ρ) := by
  have hp := Tm.pBody_den ρ S S rfl
  refine fun c bs ⟨a, hg, hb⟩ => ?_
  obtain ⟨ds, hd⟩ := Tm.entire_of_dom h c
  have hdm := ((lamDen_iff _ _ _).1 ((Tm.toSet_iff ρ _ _ _).1 hd)).2
  have hbm := ((lamDen_iff _ _ _).1 ((Tm.toSet_iff ρ _ _ _).1 hb)).2
  exact ⟨ds, hd, hp.symm ▸ (pDen_iff _ _ _).2 ⟨fun b hmem => by
    obtain ⟨d, hm, hs⟩ := h1 c b ⟨a, hg, (hbm b).1 ((Obj.mem_elems _ _).2 hmem)⟩
    exact ⟨d, (Obj.mem_elems _ _).1 ((hdm d).2 hm), hs⟩, fun d hmem => by
    obtain ⟨b, hm, hs⟩ := h2 a d ⟨c, hg, (hdm d).1 ((Obj.mem_elems _ _).2 hmem)⟩
    exact ⟨b, (Obj.mem_elems _ _).1 ((hbm b).2 hm), hs⟩⟩⟩

/-- A pair test `τ(Q)` holds on the diagonal point `(a, b)` exactly when `a Q b`. -/
theorem Tm.pairTest_den (ρ : Val) {B : Obj} (Q : Tm B B) (a b : B.El) :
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

def Tm.setUnion (B : Obj) : Tm (.set (.set B)) (.set B) :=
  ((Tm.setMem (.set B)).comp (Tm.setMem B)).lam.toSet

theorem Tm.setUnion_iff (ρ : Val) (ss : (Obj.set (.set B)).El) (s : (Obj.set B).El) :
    (Tm.setUnion B).den ρ ss s ↔ ∀ b, b ∈ s ↔ ∃ t ∈ ss, b ∈ t := by
  rw [Tm.setUnion, Tm.toSet_iff]
  change lamDen _ ss (Obj.elems s) ↔ _
  rw [lamDen_iff]
  simp only [and_iff_right (Obj.set_sorted s), Tm.den_comp_eq, Core.Rel.comp_apply, Tm.setMem_iff, Obj.mem_elems]

/-- B&dM (7.11): the cheapest of the rows' cheapest paths is cheapest in the union, `R` transitive. -/
theorem Tm.pEst_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val)
    (h : LE.le (Tm.den ρ ((Tm.var 0 : Tm B B).comp (Tm.var 0))) (Tm.den ρ (Tm.var 0 : Tm B B))) :
    LE.le
      ((Tm.pCall k c cv os (Tm.est (pairTest (Tm.var 0 : Tm B B))).fromSet).comp
        (Tm.est (pairTest (Tm.var 0 : Tm B B))).fromSet |>.den ρ)
      ((Tm.setUnion B).comp (Tm.est (pairTest (Tm.var 0 : Tm B B))).fromSet |>.den ρ) := by
  let TQ := (pairTest (Tm.var 0 : Tm B B)).den ρ
  have htr : ∀ b c d, TQ (b, c) (b, c) → TQ (c, d) (c, d) → TQ (b, d) (b, d) :=
    fun b c d h1 h2 => (Tm.pairTest_den ρ _ b d).2 (h b d
      ⟨c, (Tm.pairTest_den ρ _ b c).1 h1, (Tm.pairTest_den ρ _ c d).1 h2⟩)
  rw [Tm.den_comp_eq, Tm.den_comp_eq, Tm.pCall_den]
  refine fun xss b ⟨ys, hP, hb⟩ => ?_
  have he : ∀ s t, ((Tm.est (pairTest (Tm.var 0 : Tm B B))).fromSet).den ρ s t ↔ estDen TQ (Obj.elems s) t :=
    fun s t => by rw [Tm.fromSet_iff, Tm.est_den]
  obtain ⟨hP1, hP2⟩ := (pDen_iff _ _ _).1 hP
  obtain ⟨hby, hbmax⟩ := (estDen_iff' TQ (Obj.elems ys) b).1 ((he _ _).1 hb)
  obtain ⟨z, hz⟩ := set_of_list (B := B) ((Obj.elems xss).flatMap Obj.elems)
  have hzm : ∀ b, b ∈ z ↔ ∃ xs ∈ xss, b ∈ xs := fun b => (hz b).trans (List.mem_flatMap.trans (exists_congr fun a => and_congr (Obj.mem_elems _ _) (Obj.mem_elems _ _)))
  refine ⟨z, (Tm.setUnion_iff ρ _ _).2 hzm, (he _ _).2 ((estDen_iff' _ _ _).2 ⟨?_, fun c hc hcb => ?_⟩)⟩
  · obtain ⟨xs, hxs, hest⟩ := hP1 b ((Obj.mem_elems _ _).1 hby)
    exact (Obj.mem_elems _ _).2 ((hzm b).2 ⟨xs, hxs, (Obj.mem_elems _ _).1 ((estDen_iff' _ _ _).1 ((he _ _).1 hest)).1⟩)
  · obtain ⟨xs, hxs, hcx⟩ := (hzm c).1 ((Obj.mem_elems _ _).1 hc)
    obtain ⟨y, hy, hest⟩ := hP2 xs hxs
    obtain ⟨-, hymax⟩ := (estDen_iff' _ _ _).1 ((he _ _).1 hest)
    by_cases hcy : c = y
    · subst hcy; exact hbmax c ((Obj.mem_elems _ _).2 hy) hcb
    · by_cases hyb : y = b
      · subst hyb; exact hymax c ((Obj.mem_elems _ _).2 hcx) hcy
      · exact htr b y c (hbmax y ((Obj.mem_elems _ _).2 hy) hyb) (hymax c ((Obj.mem_elems _ _).2 hcx) hcy)

/-- **`estUniv`**, the universal property of `est` (B&dM (7.2) `R ⊆ min Q · ΛS ⟸ R ⊆ S ∧ R°S ⊆ Q`), `⊑` half: an
    `H`-image of `d` is an `S`-image, and `R ∪ 𝟙`-below every other one, so it is an extreme of `d`'s `S`-set. -/
theorem Tm.estUniv_den {A B : Obj} {H S : Tm A B} {R : Tm B B} (ρ : Val)
    (h : (Tm.dom S.lam.toSet).den ρ = (Tm.id (A := A)).den ρ) (hle : H.den ρ ≤ S.den ρ)
    (hR : (Tm.comp (Tm.conv H) S).den ρ ≤ (Tm.join R Tm.id).den ρ) :
    H.den ρ ≤ (Tm.comp S.lam (Tm.est (.dom (.meet .outr (.comp .outl R))))).den ρ := by
  refine fun d b hb => ?_
  obtain ⟨s, hs⟩ := Tm.entire_of_dom h d
  have hm := (Tm.setLam_iff ρ S d s).1 hs; have hl := (Tm.toSet_iff ρ _ d s).1 hs
  simp only [Core.Rel.comp_apply, Tm.den, Tm.est_den] at hR ⊢
  refine ⟨Obj.elems s, hl, (estDen_iff _ _ _).2 ⟨(Obj.mem_elems _ _).2 ((hm b).2 (hle d b hb)), fun ⟨c, hc, hne, hq⟩ => hq ?_⟩⟩
  simp only [Tm.dom_den, Tm.den, Relation.Comp, Pi.inf_apply, inf_Prop_eq, Function.flip_def, Core.Rel.graph]
  rcases hR b c ⟨d, hb, (hm c).1 ((Obj.mem_elems _ _).1 hc)⟩ with h | h
  · exact ⟨trivial, c, ⟨rfl, b, rfl, h⟩, rfl, b, rfl, h⟩
  · exact absurd h.symm hne

end Rel.Lang
