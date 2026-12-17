import Rel.Lang.Laws.PartySetSem
import Rel.Lang.Laws.PartyCost
import Rel.Lang.Laws.StarLinear
import Rel.Lang.Laws.AopA5_6_ListCombinators
import Rel.Lang.Laws.LamTotal
import Rel.Lang.Laws.Cylinder
import Rel.Lang.PreludeSetify
import Rel.Lang.Laws.EstPoly

/-! # `party(B) setify = Λ(under(B)) subseq (𝟙 − dom(∋ ∩ (∋ B))) setify` (B&dM §7.3, the company party)

`Rel/Programs/Party.lean` claims the parties of `e`, as sets, are exactly the sets of employees under `e` with no one
beside his boss. Premises: `B°B ≤ 𝟙` (each employee has at most one boss, so two children's subtrees are disjoint) and
`dom(party(B)) = 𝟙` (every employee has a party, so no cycle lies below him; the right side is never empty). -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc


/-! ### The terms of `partySet` -/

/-- `party(B) = hylo(⟨𝟙, kids(B)⟩, S) choose`, the hylo at index `k`, as the elaborator writes it. -/
abbrev Tm.partyT (k : Nat) (w : String) : Tm .long (.arr .long) := Tm.comp (Tm.forestHylo k w Tm.partyS) Tm.chooseT

/-- **`party(B) setify = Λ(under(B)) subseq (𝟙 − dom(∋ ∩ (∋ B))) setify`** (`partySet` of `Party.lean`): the parties
    of an employee, as sets, are the sets of employees under him with no one beside his boss. `B` is variable 0, `U` the
    universe of `E`. Premises: `B°B ≤ 𝟙` (each employee has at most one boss, so the subtrees of two children are
    disjoint and a party built from them stays independent); `dom(party(B)) = 𝟙` (each employee has a party, so no
    cycle lies below him; the right side always holds the empty set, so this is needed). The hylo indices `k*` are the
    elaborator's, one per occurrence. -/
theorem Tm.partySet_den {n12 : USize} {ws12 : List Nat} {hw12 : QAtomicType.i64.width.isSome = true}
    {k1 k17 : Nat} {w1 w17 : String} (hk1 : k1 ≠ 0 := by decide) (hk17 : k17 ≠ 0 := by decide) (ρ : Val) :
    let U := (Gen.atom .i64 n12 ws12 hw12).1
    Tm.den ρ (Tm.comp (Tm.conv (Tm.var 0 : Tm .long .long)) (Tm.var 0 : Tm .long .long)) ≤
      Tm.den ρ (Tm.comp (Tm.uni U) Tm.id) →
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.dom (Tm.partyT k17 w17))) = Tm.den ρ (Tm.comp (Tm.uni U) Tm.id) →
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp (Tm.partyT k1 w1) (Tm.collect .long))) =
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp (Tm.comp (Tm.comp
        (Tm.lam (Tm.arg (Tm.prim (rowOf "star") : Tm .long .long) (Tm.conv (Tm.var 0 : Tm .long .long))))
        (Tm.call [] `Rel.Programs.prelude.subseq (some `Rel.Programs.prelude.subseq.conv) [.long] (Tm.subseqSnoc .long)))
        (Tm.diff Tm.id (Tm.dom (Tm.meet Tm.mem (Tm.comp Tm.mem (Tm.var 0 : Tm .long .long))))))
        (Tm.collect .long))) := by
  intro U h1 h2
  have hF : ∀ k w, k ≠ 0 →
      (Tm.forestHylo k w Tm.partyS).den ρ = Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF) :=
    fun k w hk => Tm.forestHylo_den w _ SF ρ hk (fun _ => by rw [Tm.partyX_den, Tm.chooseT_den])
  have hPC : ∀ k w, k ≠ 0 → (Tm.partyT k w).den ρ =
      Relation.Comp (Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF)) CH :=
    fun k w hk => by show Relation.Comp _ _ = _; rw [hF k w hk]; rfl
  have hD : ∀ {A B : Obj} (R : Tm A B), (Tm.dom R).den ρ = 𝟙 _ ⊓ R.den ρ ≫ (R.den ρ)° :=
    fun R => Prim.den_domRow _
  have hs : SimpleR (ρ 0 .long .long) := fun y x z hx hz =>
    ((uniComp_den U ρ Tm.id x z).1 (h1 x z
      (show Relation.Comp ((ρ 0 .long .long)°) (ρ 0 .long .long) x z from ⟨y, hx, hz⟩))).2
  have hP : ∀ e, InU U e → ∃ w, Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF) e w := fun e he => by
    have h := (uniComp_den U ρ Tm.id e e).2 ⟨he, show (Tm.id : Tm .long .long).den ρ e e from rfl⟩
    rw [← h2] at h
    obtain ⟨-, h⟩ := (uniComp_den U ρ (Tm.dom (Tm.partyT k17 w17)) e e).1 h
    rw [hD] at h
    obtain ⟨-, p, hp, -⟩ := h
    rw [hPC k17 w17 hk17] at hp
    obtain ⟨w, hw, -⟩ := hp
    exact ⟨w, hw⟩
  have hstar : (Tm.arg (Tm.prim (rowOf "star") : Tm .long .long) (Tm.conv (Tm.var 0 : Tm .long .long))).den ρ =
      UnderR (ρ 0 .long .long) := by
    show Prim.den (rowOf "star") .long .long [⟨.long, .long, (ρ 0 .long .long)°⟩] = _
    rw [Prim.den_star]; rfl
  have hdiff : ∀ c b, (Tm.diff Tm.id (Tm.dom (Tm.meet Tm.mem (Tm.comp Tm.mem (Tm.var 0 : Tm .long .long))))).den ρ c b ↔
      c = b ∧ IndepL (ρ 0 .long .long) c := by
    intro c b
    show (c = b ∧ ¬ (Tm.dom (Tm.meet Tm.mem (Tm.comp Tm.mem (Tm.var 0 : Tm .long .long)))).den ρ c b) ↔ _
    rw [hD]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, fun x hx z hz hb => h ⟨rfl, x, ⟨hx, z, hz, hb⟩, hx, z, hz, hb⟩⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, fun ⟨_, x, ⟨hx, z, hz, hb⟩, _⟩ => h x hx z hz hb⟩
  -- `setify` is `Λ(∋) elems°`: the set `s` is read back as its list `Obj.elems s`
  have hcol : ∀ p (s : (Obj.set .long).El), (Tm.collect .long).den ρ p s ↔ lamDen (memDen (A := .long)) p (Obj.elems s) :=
    fun p s => by
      simp only [Tm.collect, Tm.den, Prim.den_setify]
      exact ⟨fun ⟨_, h, e⟩ => (show _ = Obj.elems s from e) ▸ h, fun h => ⟨_, h, rfl⟩⟩
  funext a s; apply propext
  rw [uniComp_den U ρ, uniComp_den U ρ]
  refine and_congr_right fun he => ?_
  show (∃ p, (Tm.partyT k1 w1).den ρ a p ∧ (Tm.collect .long).den ρ p s) ↔
    ∃ b, (∃ c, (∃ L, lamDen ((Tm.arg (Tm.prim (rowOf "star") : Tm .long .long)
        (Tm.conv (Tm.var 0 : Tm .long .long))).den ρ) a L ∧ (Tm.subseqSnoc .long).den (Val.args [] []) L c) ∧
      (Tm.diff Tm.id (Tm.dom (Tm.meet Tm.mem (Tm.comp Tm.mem (Tm.var 0 : Tm .long .long))))).den ρ c b) ∧
      (Tm.collect .long).den ρ b s
  simp only [hcol]
  rw [hPC k1 w1 hk1, hstar]
  simp only [Tm.subseqSnoc_iff, hdiff]
  rw [partySet_sem hs a (hP a he) (Obj.elems s)]
  constructor
  · rintro ⟨L, hL, c, hsub, hi, hys⟩; exact ⟨c, ⟨c, ⟨L, hL, hsub⟩, rfl, hi⟩, hys⟩
  · rintro ⟨b, ⟨c, ⟨L, hL, hsub⟩, rfl, hi⟩, hys⟩; exact ⟨L, hL, c, hsub, hi, hys⟩

end Rel.Lang
