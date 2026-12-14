module
public import Rel.Lang.Laws.LamTotal
@[expose] public section

/-! The row `elems : P(B) ⟶ [B]` (`doc/set-type.zh.typ` §3–§4): `set_ext` and `set_of_list` make `El (P B)` the finite
    sets of `B`; `elems` splits the coreflexive of the strictly ascending lists (`elems elems° = 𝟙`,
    `elems° elems = corefl(ascending)`), so `Λ(R) elems = lam R`: the elimination of `elems° ≫ elems` after `lam`. -/

namespace Rel.Lang
open Rel Rel.Core Rel.Core.Rel

variable {A B : Obj}

/-- Two sets with the same members are one: their ascending lists are one list (`pw_eq`). -/
theorem set_ext {s t : (Obj.set B).El} : s = t ↔ ∀ b, b ∈ s.1 ↔ b ∈ t.1 :=
  ⟨fun h _ => h ▸ Iff.rfl, fun h => Subtype.ext (pw_eq (Obj.set_sorted s) (Obj.set_sorted t) h)⟩

/-- Every list's members are a set: its members sorted, each once (`sort_pw`, keys injective by `Obj.key_inj`). -/
theorem set_of_list (l : List B.El) : ∃ s : (Obj.set B).El, ∀ b, b ∈ s.1 ↔ b ∈ l := by
  obtain ⟨L, hL, hm⟩ := sort_pw (B := B) l fun x _ y _ e => Obj.key_inj B x y e
  exact ⟨B.setOf L hL, hm⟩

/-- `∋` on `P(B)` is `elems ∋` (§5): `{1,2} {elems} [1 2] {∋} 2`, so a set is related to exactly its members, `P`'s
    membership as the array's `∋` is `[B]`'s. The elaborator builds `elems ≫ mem` for a `∋` whose source is a set. -/
theorem elemsDen_memDen (s : (Obj.set B).El) (b : B.El) : (elemsDen ≫ memDen) s b ↔ b ∈ s.1 :=
  ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩

/-- `elems elems° = 𝟙`: one set has one ascending list. -/
theorem elemsDen_comp_conv : elemsDen (B := B) ≫ elemsDen° = 𝟙 _ :=
  ext fun s t => (graph_recip_graph _ _ s t).trans ⟨Subtype.ext, fun h => h ▸ rfl⟩

/-- `elems° elems = corefl(ascending)`: the lists that are a set's are the strictly ascending ones. -/
theorem elemsDen_conv_comp : elemsDen° ≫ elemsDen (B := B) = corefl (List.Pairwise B.lt) :=
  ext fun l l' => ⟨fun ⟨s, h1, h2⟩ => ⟨h1.trans h2.symm, h1 ▸ Obj.set_sorted s⟩,
    fun ⟨e, hp⟩ => ⟨B.setOf l hp, rfl, e ▸ rfl⟩⟩

/-- `Λ(T) elems° elems = Λ(T)`: `Λ`'s lists ascend (`lamDen_iff`), where `elems° elems` is the identity. What lets
    the elaborator drop `elems° ≫ elems` after `lam`, so `Λ(R) elems` is today's `lam R`. -/
theorem lamDen_elems (T : _root_.Rel (Obj.El A) (Obj.El B)) : lamDen T ≫ elemsDen° ≫ elemsDen = lamDen T := by
  rw [elemsDen_conv_comp]
  exact ext fun a l => ⟨fun ⟨_, h, e, _⟩ => e ▸ h, fun h => ⟨l, h, rfl, ((lamDen_iff T a l).1 h).1⟩⟩

theorem lamDen_elems_assoc {γ : Type} (T : _root_.Rel (Obj.El A) (Obj.El B)) (X : _root_.Rel (Obj.El (.arr B)) γ) :
    lamDen T ≫ elemsDen° ≫ elemsDen ≫ X = lamDen T ≫ X := by
  simpa only [Relation.comp_assoc] using congrArg (· ≫ X) (lamDen_elems T)

open Lean Meta in
/-- `lamDen_elems` for the den simp, also before a further `≫ X` (`lamDen_elems_assoc`): the run term has no `elems`
    after `Λ` (a set is its ascending array). A simproc, since a simp theorem keys on the implicit types (`B.P.El`);
    `#rel_compile` adds it, not `rel_den`, whose old `XLean` proofs keep `elems° ≫ elems`. -/
simproc_decl lamElems (Relation.Comp _ _) := fun e => do
  let_expr Relation.Comp α β γ r s := e | return .continue
  unless r.isAppOfArity ``lamDen 3 do return .continue
  let_expr Relation.Comp _ _ _ c s₁ := s | return .continue
  unless c.isAppOfArity ``flip 4 && c.appArg!.isAppOfArity ``elemsDen 1 do return .continue
  if s₁.isAppOfArity ``elemsDen 1 then
    return .visit { expr := r, proof? := some (← mkExpectedTypeHint (mkAppN (mkConst ``lamDen_elems) r.getAppArgs) (← mkEq e r)) }
  let_expr Relation.Comp _ _ _ s₂ X := s₁ | return .continue
  unless s₂.isAppOfArity ``elemsDen 1 do return .continue
  let rhs := mkApp5 e.getAppFn α β γ r X
  let pf := mkAppN (mkConst ``lamDen_elems_assoc) #[r.getArg! 0, r.getArg! 1, γ, r.appArg!, X]
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }
/-- `elems setify = 𝟙`: the members of a set's ascending array are that set (`setify = Λ(∋)` is a retraction of
    `elems`). -/
theorem elemsDen_setify : elemsDen (B := B) ≫ (lamDen memDen ≫ elemsDen°) = 𝟙 _ := by
  funext s t
  refine propext ⟨fun ⟨l, e, h⟩ => set_ext.2 fun b => ?_, fun e => e ▸ ⟨s.1, rfl, (lamSet_iff _ _ _).2 fun _ => Iff.rfl⟩⟩
  rw [(lamSet_iff _ _ _).1 h b, ← e]

/-- On an ascending array `setify` is `elems°`: the one set whose array it is (`elemsDen_setify`). -/
theorem setify_of_asc {l : List B.El} (hp : l.Pairwise B.lt) (s : (Obj.set B).El) :
    (lamDen memDen ≫ elemsDen°) l s ↔ l = s.1 := by
  have e := Iff.of_eq (congrFun (congrFun (elemsDen_setify (B := B)) (B.setOf l hp)) s)
  refine ⟨fun h => congrArg Subtype.val (e.1 ⟨l, rfl, h⟩), fun h => ?_⟩
  obtain ⟨m, hm, hx⟩ := e.2 (Subtype.ext h)
  exact (show m = l from hm) ▸ hx

/-- `Λ(T) setify = Λ(T) elems°`: `Λ(T)`'s array ascends, so `setify` after it only reads it as the set
    (`lamDen_elems`, `elemsDen_setify`). -/
theorem lamDen_setify (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen T ≫ (lamDen memDen ≫ elemsDen°) = lamDen T ≫ elemsDen° := by
  conv_lhs => rw [← lamDen_elems T]
  rw [Relation.comp_assoc, Relation.comp_assoc, elemsDen_setify, Relation.comp_eq]

/-- `lamDen_elems` on terms: `lam R ≫ elems° ≫ elems` means `lam R`. -/
theorem Tm.lam_elems_den (ρ : Val) (R : Tm A B) :
    (Tm.comp (.lam R) (.comp (.conv (.prim elemsRow : Tm (.set B) (.arr B))) (.prim elemsRow))).den ρ =
      (Tm.lam R).den ρ := by
  simp only [Tm.den, Prim.den_elemsRow]; exact lamDen_elems _

end Rel.Lang
