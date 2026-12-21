module

public import Rel.RepTreeMap
public import Rel.Lang.CataOfDen

@[expose] public section

/-! `GenK.treeMap`, the code `Tm.gen` emits for a `Tm.treeMapOf?` hylo, represents the hylo's meaning: `Tab.treeMap`
    on the stored shape rows is `⦇F(σ_Q, 𝟙) α'⦈` (`Tab.treeMap_holds_rel`), and the body's `mu` is that fold
    (`Tm.TreeMapBody.mu_den`). -/

namespace Rel
open Rel.Kernel Rel.Lang
open Rel.Lang.GenK (bind_ok reps_iff side_some)
open scoped Rel.Core.Rel

/-- **The `mu` of a `Tm.TreeMapBody` is `T(Q) = ⦇F(σ_Q, 𝟙) α'⦈`**, `Q` the meaning of the shape-row map `g` of `m`
    (`Tm.CMap`): `TreeMapBody.den` makes it the fold of `m ≫ α'`, which at each `F.toEl y` is `treeMapAlg σ_Q`
    (`Tm.CMap.den`, `PF.treeMapAlg_toEl`). -/
theorem Lang.Tm.TreeMapBody.mu_den {k : Nat} {F F' : PF Obj true}
    {m : Tm (F.app fun _ => .fix F') (F'.app fun _ => .fix F')} {g : Tm (F.app fun _ => .one) (F'.app fun _ => .one)}
    {D : Defs} {b : Tm (.fix F) (.fix F')} (e : Tm.TreeMapBody D k F F' m b) (c : Tm.CMap (.fix F') D F F' m g)
    (ρ : Val) (hl : Callee.Tab ρ.δ D) :
    (Core.Rel.mu fun X => b.den (ρ.bind k X)) =
      foldRel (PF.treeMapAlg ((Core.Rel.graph (PF.shOf F))° ≫ g.den ρ ≫ Core.Rel.graph (PF.shOf F'))) := by
  have hH : (fun y w => (Tm.comp m (.alpha F' rfl)).den ρ (F.toEl y) w) = fun y w =>
      PF.treeMapAlg ((Core.Rel.graph (PF.shOf F))° ≫ g.den ρ ≫ Core.Rel.graph (PF.shOf F')) (F.toEl y) w := by
    funext y w
    apply propext
    rw [PF.treeMapAlg_toEl]
    simp only [Tm.den, PF.alphaDen, flip, Function.flip_def, Core.Rel.graph]
    constructor
    · rintro ⟨v', hm, u, hu, hw⟩
      subst hu
      obtain ⟨h1, h2⟩ := (c.den ρ hl y u).1 hm
      exact ⟨u, h1, h2, hw⟩
    · rintro ⟨v, h1, h2, rfl⟩
      exact ⟨F'.toEl v, (c.den ρ hl y v).2 ⟨h1, h2⟩, v, rfl, rfl⟩
  rw [foldRel_iff]
  exact congrArg Core.Rel.mu (funext fun X => (e.den ρ X hl).trans (by rw [hH]))

/-- **`GenK.treeMap` reads back `WF`**: `Tab.treeMap_wf` on a passed run, `other`'s where it falls back. -/
theorem GenK.treeMap_wf {F F' : PF Obj true} {r : Rel (F.app fun _ => .one) (F'.app fun _ => .one)}
    {other : Rel (.fix F) (.fix F')} (wr : r.Wf) (wo : other.Wf) : (GenK.treeMap F F' r other).Wf := by
  intro K hK
  cases hd : K.dom with
  | none => simp only [hd]; exact wo
  | some c =>
    obtain ⟨n, X⟩ := c
    have wX : Vals.WF X := by have h1 := hK.1; rw [hd] at h1; exact h1
    obtain ⟨m, lo, hi, d, f⟩ := X
    have wK : (⟨some ⟨m, PF.toV f⟩, none, none⟩ : Known (F.app fun _ => .one) (F'.app fun _ => .one)).WF :=
      ⟨PF.toV_wf f _ wX.2.2.2.1, trivial, trivial⟩
    cases hrun : r.runE ⟨some ⟨m, PF.toV f⟩, none, none⟩ with
    | error e => simp only [hd, hrun, Bind.bind, Except.bind]; exact trivial
    | ok R =>
      cases htm : Tab.treeMap R ⟨m, lo, hi, d, f⟩ with
      | error e => simp only [hd, hrun, htm, Bind.bind, Except.bind]; exact trivial
      | ok o => cases o with
        | none => simp only [hd, hrun, htm, Bind.bind, Except.bind]; exact wo
        | some T => simp only [hd, hrun, htm, Bind.bind, Except.bind]; exact Tab.treeMap_wf wX (wr.runE wK hrun) htm

/-- **`GenK.treeMap` represents `T(Q)`** where its shape-row code `r` represents `Q` and its fallback `other` represents
    the same meaning: a passed run is `X ≫ ⦇F(σ_Q, 𝟙) α'⦈` on the cells in demand (`Tab.treeMap_holds_rel`, `r` run on
    exactly the stored shape rows, so it agrees with `Q` there). -/
theorem GenK.treeMap_sound {F F' : PF Obj true} {r : Rel (F.app fun _ => .one) (F'.app fun _ => .one)}
    {other : Rel (.fix F) (.fix F')} {Q : _root_.Rel (F.app fun _ => Obj.one).El (F'.app fun _ => Obj.one).El}
    {Y : _root_.Rel (Obj.fix F).El (Obj.fix F').El} (hr : ∀ K, K.WF → r.Reps K Q) (wr : r.Wf)
    (hY : Y = foldRel (PF.treeMapAlg ((Core.Rel.graph (PF.shOf F))° ≫ Q ≫ Core.Rel.graph (PF.shOf F'))))
    (ho : ∀ K, K.WF → other.Reps K Y) : ∀ K, K.WF → (GenK.treeMap F F' r other).Reps K Y := by
  intro K hK
  simp only [GenK.treeMap, Rel.Rel.Reps]
  cases hd : K.dom with
  | none => exact ho K hK
  | some c =>
    obtain ⟨n, X⟩ := c
    have wX : Vals.WF X := by have h1 := hK.1; rw [hd] at h1; exact h1
    obtain ⟨m, lo, hi, d, f⟩ := X
    have hf : PF.WFOn f (fun _ => True) := wX.2.2.2.1
    have wK : (⟨some ⟨m, PF.toV f⟩, none, none⟩ : Known (F.app fun _ => .one) (F'.app fun _ => .one)).WF :=
      ⟨PF.toV_wf f _ hf, trivial, trivial⟩
    cases hrun : r.runE ⟨some ⟨m, PF.toV f⟩, none, none⟩ with
    | error e => simp only [hrun, Bind.bind, Except.bind]; exact trivial
    | ok R =>
      have he : ∀ j y, R.Holds (ValsB.row (PF.toV f) j) y ↔ Q (ValsB.row (PF.toV f) j) y := fun j y =>
        (reps_iff _ _ _).1 (hr _ wK) R hrun _ y ((side_some rfl _).2 ⟨j, rfl⟩) rfl trivial
      cases htm : Tab.treeMap R ⟨m, lo, hi, d, f⟩ with
      | error e => simp only [hrun, htm, Bind.bind, Except.bind]; exact trivial
      | ok o => cases o with
        | none => simp only [hrun, htm, Bind.bind, Except.bind]; exact ho K hK
        | some T =>
          simp only [hrun, htm, Bind.bind, Except.bind]
          intro x y hx _ _
          show T.Holds x y ↔ Y x y
          rw [Tab.treeMap_holds_rel hf (wr.runE wK hrun) htm Q he, hY]
          obtain ⟨i, rfl⟩ := (side_some hd x).1 hx
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i, rfl, h⟩⟩

/-- **`Tm.treeMapGen` reads back `WF`** where `code` and `other` do (`GenK.treeMap_wf`). -/
theorem Lang.Tm.treeMapGen_wf {D : Defs} {hw : Defs.wf D = true} {k : Nat} {A B : Obj} {b : Tm A B}
    {code : {C E : Obj} → (s : Tm C E) → s.sizeW (Defs.size D) < b.sizeW (Defs.size D) → Rel C E} {other : Rel A B}
    (hc : ∀ {C E : Obj} (s : Tm C E) hs, (code s hs).Wf) (wo : other.Wf) : (Tm.treeMapGen D hw k b code other).Wf := by
  unfold Tm.treeMapGen
  split
  · next F F' hA hB _ g c t _ => subst hA hB; exact GenK.treeMap_wf (hc _ _) wo
  · exact wo

end Rel
