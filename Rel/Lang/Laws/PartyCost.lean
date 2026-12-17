import Rel.Lang.Laws.PartyCostSem
import Rel.Lang.Laws.AopA7_3_Party
import Rel.Core.Initial
import Rel.Lang.Laws.Relator
import Rel.Lang.Laws.AopA6_2
import Rel.Lang.Laws.MssFused
import Rel.Lang.Laws.MssGreedy
import Rel.Lang.Laws.Eunion
import Rel.Lang.PreludeConcat
import Rel.Lang.PreludeRows

/-! # `c(B, r) max = best(B, r) cost(r)` (B&dM §7.3, the company party), on the concrete core

`Rel/Programs/Party.lean` computes the best party's cost two ways: `best(B, r) cost(r)` folds every party and keeps one
of greatest cost, `c(B, r) max` carries the pair (best cost with the employee, best cost without) up the forest. Both are
`hylo(⟨𝟙, kids(B)⟩, −)`, the least fixed point `Tm.hylo` means, so both are empty at an employee below a cycle and no
acyclicity is assumed. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc
open Rel.Core (hyloStep hyloInd)


/-! ### The terms of `Party.lean` read as the semantics above -/

/-- `hylo(⟨𝟙, kids(B)⟩, S)`, `B` at variable 0 and the recursive call at `k`, as the elaborator writes it. -/
abbrev Tm.forestHylo {V : Obj} (k : Nat) (w : String) (S : Tm (.prod .long (.arr V)) V) : Tm .long V :=
  Tm.hylo k w (Tm.comp (Tm.comp (Tm.pair Tm.id (Tm.lam (Tm.conv (Tm.var (A := .long) 0)))) (Tm.crossId (Tm.fmapT (Tm.var k)))) S)

theorem Tm.forestHylo_den {V : Obj} {k : Nat} (w : String) (S : Tm (.prod .long (.arr V)) V)
    (SD : _root_.Rel (Obj.El (.prod .long (.arr V))) V.El) (ρ : Val) (hk : k ≠ 0)
    (hS : ∀ X : _root_.Rel (Obj.El .long) V.El, S.den (ρ.bind k X) = SD) :
    (Tm.forestHylo k w S).den ρ = Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SD) := by
  show Core.Rel.mu _ = _
  congr 1; funext X e v
  have h0 : ρ.bind k X 0 = ρ 0 := Val.bind_ne (Ne.symm hk)
  have h1 : ρ.bind k X k .long V = X := by simp [Val.bind]
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, hS, h0, h1, Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph,
    forestStep_iff]
  apply propext; constructor
  · rintro ⟨⟨a, vs⟩, ⟨⟨e', ks⟩, ⟨he, hk⟩, ⟨_, rfl, ha⟩, _, rfl, hm⟩, hs⟩
    obtain rfl : _ = _ := he
    obtain rfl : _ = _ := ha
    exact ⟨_, _, hk, hm, hs⟩
  · rintro ⟨ks, vs, hk, hm, hs⟩
    exact ⟨(e, vs), ⟨(e, ks), ⟨rfl, hk⟩, ⟨e, rfl, rfl⟩, ks, rfl, hm⟩, hs⟩

/-- `⟨(𝟙×(F(π₂)concat))cons, π₂F(C)concat⟩`, exclude choosing by `C`. -/
abbrev Tm.partyX (C : Tm (.prod (.arr .long) (.arr .long)) (.arr .long)) :
    Tm (.prod .long (.arr (.prod (.arr .long) (.arr .long)))) (.prod (.arr .long) (.arr .long)) :=
  Tm.pair (Tm.comp (Tm.crossId (Tm.comp (Tm.fmapT Tm.outr) (Tm.prim (rowOf "concat") : Tm (.arr (.arr .long)) (.arr .long)))) (Tm.prim (rowOf "cons")))
    (Tm.comp (Tm.comp Tm.outr (Tm.fmapT C)) (Tm.prim (rowOf "concat")))

/-- `S = ⟨(𝟙×(F(π₂)concat))cons, π₂F(choose)concat⟩`. -/
abbrev Tm.partyS := Tm.partyX Tm.chooseT

theorem Tm.partyX_den (C : Tm (.prod (.arr .long) (.arr .long)) (.arr .long)) (ρ : Val) :
    (Tm.partyX C).den ρ = SX (C.den ρ) := by
  funext q w
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_cons, Prim.den_concat, Core.Rel.comp_apply, Core.Rel.rpair,
    Core.Rel.graph, SX_iff]
  have hg : ∀ m w, mapDen (graph Prod.snd : _root_.Rel (Obj.El (.prod (.arr .long) (.arr .long))) (Obj.El (.arr .long))) m w ↔
    w = m.map Prod.snd := mapDen_graph (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) Prod.snd
  apply propext; constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨⟨_, rfl, ha⟩, _, rfl, ys, hys, rfl⟩, h1⟩, qs, ⟨_, rfl, hq⟩, h2⟩
    obtain rfl : _ = _ := ha
    rw [(hg _ _).1 hys] at h1
    exact ⟨h1, qs, hq, h2⟩
  · rintro ⟨h1, qs, hq, h2⟩
    exact ⟨⟨(q.1, (q.2.map Prod.snd).flatten), ⟨⟨_, rfl, rfl⟩, _, rfl, _, (hg _ _).2 rfl, rfl⟩, h1⟩, qs, ⟨_, rfl, hq⟩, h2⟩

theorem Tm.chooseT_den (ρ : Val) :
    (Tm.chooseT : Tm (.prod (.arr .long) (.arr .long)) (.arr .long)).den ρ = CH := by
  simp only [Tm.chooseT, Tm.den]; rfl

/-- `arithRow "max"` at the atom `t` is `stepAt t greater`, as `Prim.den_plusRow`. -/
theorem Prim.den_maxRow {t : QAtomicType} :
    Prim.den (arithRow "max") (.prod (.atom t) (.atom t)) (.atom t) [] = stepAt t Rel.Kernel.Ew.greater := by
  have ho : ∀ ps, (arithRow "max").objs (.prod (.atom t) (.atom t)) (.atom t) ps = some [.atom t] := by
    simp [Prim.objs, Option.orElse, arithRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (arithRow "max").sym) =
      some ⟨⟨"max", fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩, fun σ _ => stepOn Rel.Kernel.Ew.greater (σ₁ σ)⟩ := rfl
  unfold Prim.den; rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Tm.cut2_max_den (ρ : Val) {t : QAtomicType} (U : Tm (.atom t) (.atom t)) (hU : ∀ x y, U.den ρ x y → x = y) :
    (Tm.cut2 (arithRow "max") U).den ρ = arithDen t Rel.Kernel.Ew.greater (U.den ρ) := by
  funext p w; obtain ⟨a, b⟩ := p; apply propext; rw [arithDen_iff]
  simp only [Tm.cut2, Tm.prod, Tm.den, Tm.argDen, Prim.den_maxRow, Core.Rel.rpair, Core.Rel.graph]
  constructor
  · rintro ⟨⟨qa, qb⟩, ⟨⟨a', e1, h1⟩, ⟨b', e2, h2⟩⟩, v, hs, hv⟩
    subst e1 e2
    obtain rfl := hU _ _ h1; obtain rfl := hU _ _ h2
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, v, hs, hv⟩
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩, v, hs, hv⟩
    obtain rfl := hU _ _ h1; obtain rfl := hU _ _ h2
    exact ⟨(a, b), ⟨⟨a, rfl, h1⟩, ⟨b, rfl, h2⟩⟩, v, hs, hv⟩

section Bridge
variable {n : USize} (U : Vals .long n)

/-- Membership in the universe `U`. -/
def InU (x : Int64) : Prop := ∃ i, x = U.row i

theorem uni_den' (ρ : Val) : (Tm.uni U).den ρ = fun a b => a = b ∧ InU U a := by
  funext a b; apply propext; rw [Tm.uni_iff]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨h1.trans h2.symm, i, h1⟩, fun ⟨h, i, h1⟩ => ⟨i, h1, h ▸ h1⟩⟩

theorem uni_graph : ((graph U.row)° ≫ graph U.row : _root_.Rel (Obj.El .long) (Obj.El .long)) =
    fun a b => a = b ∧ InU U a := uni_den' U Val.empty

variable (hnn : ∀ i, 0 ≤ (U.row i).toInt)

theorem inU_nonneg (hnn : ∀ i, 0 ≤ (U.row i).toInt) {x : Int64} (h : InU U x) : 0 ≤ x.toInt := by
  obtain ⟨i, rfl⟩ := h; exact hnn i

theorem inU_ne_nul (hnn : ∀ i, 0 ≤ (U.row i).toInt) {x : Int64} (h : InU U x) : x ≠ Alg.nul := by
  rintro rfl; have := inU_nonneg U hnn h; have : Alg.nul.toInt = -2 ^ 63 := by decide
  omega

theorem intStep_greater (a b : Int64) :
    Rel.Kernel.Ew.intStep Rel.Kernel.Ew.greater Alg.nul a b = if b < a then a else b := by
  unfold Rel.Kernel.Ew.intStep; rfl

/-- `F(U) sum U`, the sum cut to `U`, as the elaborator writes it; a `def`, so `simp` reads it by `Tm.sumU_den`. -/
def Tm.sumU : Tm (.arr .long) .long :=
  Tm.comp (Tm.comp (Tm.fmapT (Tm.uni U)) (Tm.prim sumRow)) (Tm.uni U)

variable (hnn : ∀ i, 0 ≤ (U.row i).toInt)

include hnn in
theorem Tm.sumU_den (ρ : Val) :
    (Tm.sumU U).den ρ = fun ys s => (∀ y ∈ ys, InU U y) ∧ InU U s ∧ s.toInt = ysum ys := by
  funext ys s; apply propext
  unfold Tm.sumU
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_sumRow]
  rw [uni_graph]; simp only [Core.Rel.comp_apply, mapDen_corefl]
  constructor
  · rintro ⟨b, ⟨b1, hm, hs⟩, rfl, hb⟩
    obtain ⟨rfl, hall⟩ := hm
    exact ⟨hall, hb, ((sumDen_nn (fun y hy => inU_nonneg U hnn (hall y hy)) b).1 hs).2⟩
  · rintro ⟨hall, hs, he⟩
    have := Int64.toInt_lt s
    exact ⟨s, ⟨ys, ⟨rfl, hall⟩, (sumDen_nn (fun y hy => inU_nonneg U hnn (hall y hy)) s).2 ⟨by omega, he⟩⟩, rfl, hs⟩

include hnn in
/-- `cost(r) = F(r) F(U) sum U`. -/
theorem Tm.costU_den (ρ : Val) (X : Tm .long .long) :
    (Tm.comp (Tm.fmapT X) (Tm.sumU U)).den ρ = Cost (X.den ρ) (InU U) := by
  funext p z; apply propext
  show (∃ ys, (Tm.fmapT X).den ρ p ys ∧ (Tm.sumU U).den ρ ys z) ↔ _
  rw [Tm.fmap_den, Tm.sumU_den U hnn]; unfold Cost CostI
  constructor
  · rintro ⟨ys, hm, ha, hz, he⟩; exact ⟨hz, ys, hm, ha, he.symm⟩
  · rintro ⟨hz, ys, hm, ha, he⟩; exact ⟨ys, hm, ha, hz, he.symm⟩

include hnn in
theorem Tm.cutMax_den (ρ : Val) : (Tm.cut2 (arithRow "max") (Tm.uni U)).den ρ = MX (InU U) := by
  rw [Tm.cut2_max_den ρ _ (fun x y h => by rw [uni_den'] at h; exact h.1), uni_den']
  funext p m; obtain ⟨a, b⟩ := p; apply propext; rw [arithDen_iff]
  rw [MX_iff]; show _ ↔ InU U a ∧ InU U b ∧ m = if b < a then a else b
  constructor
  · rintro ⟨⟨_, -, ha⟩, ⟨_, -, hb⟩, v, hs, rfl, -⟩
    exact ⟨ha, hb, ((stepDen_iff _ _ _).1 hs).1.trans (intStep_greater a b)⟩
  · rintro ⟨ha, hb, rfl⟩
    have hi : InU U (if b < a then a else b) := by split <;> assumption
    refine ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩, _, (stepDen_iff _ _ _).2 ⟨(intStep_greater a b).symm, inU_ne_nul U hnn hi, ?_⟩,
      rfl, hi⟩
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; trivial

include hnn in
theorem Tm.cutPlus_den (ρ : Val) : (Tm.cut2 (arithRow "plus") (Tm.uni U)).den ρ =
    fun p w => InU U p.1 ∧ InU U p.2 ∧ InU U w ∧ w.toInt = p.1.toInt + p.2.toInt := by
  rw [Tm.cut2_plus_den ρ _ (fun x y h => by rw [uni_den'] at h; exact h.1), uni_den']
  funext p w; obtain ⟨a, b⟩ := p; apply propext; rw [arithDen_iff]
  show _ ↔ InU U a ∧ InU U b ∧ InU U w ∧ w.toInt = a.toInt + b.toInt
  constructor
  · rintro ⟨⟨_, -, ha⟩, ⟨_, -, hb⟩, v, hs, rfl, hv⟩
    obtain ⟨-, -, h1, h2, rfl⟩ := (stepDen_add_iff _ _ _).1 hs
    exact ⟨ha, hb, hv, by rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]⟩
  · rintro ⟨ha, hb, hw, he⟩
    have := Int64.toInt_lt w; have := inU_nonneg U hnn ha; have := inU_nonneg U hnn hb
    have hs : a + b = w := by rw [← Int64.toInt_inj, Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega), he]
    exact ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩, w, (stepDen_add_iff _ _ _).2
      ⟨inU_ne_nul U hnn ha, inU_ne_nul U hnn hb, by omega, by omega, hs.symm⟩, rfl, hw⟩

/-- `tally(r) = ⟨(π₁r) + (π₂F(π₂)sum), π₂F(max)sum⟩`, `r` at variable 1, as the elaborator writes it:
    the prelude `+` reads each argument once, so it is its expansion `⟨x,y⟩ plus` (rule L). -/
abbrev Tm.tallyT : Tm (.prod .long (.arr (.prod .long .long))) (.prod .long .long) :=
  Tm.pair (Tm.comp (Tm.pair (Tm.comp Tm.outl (Tm.var 1) : Tm (.prod .long (.arr (.prod .long .long))) .long)
      (Tm.comp (Tm.comp Tm.outr (Tm.fmapT (Tm.outr (A := .long)))) (Tm.sumU U) : Tm (.prod .long (.arr (.prod .long .long))) .long))
      (Tm.cut2 (arithRow "plus") (Tm.uni U)))
    (Tm.comp (Tm.comp Tm.outr (Tm.fmapT (Tm.cut2 (arithRow "max") (Tm.uni U)))) (Tm.sumU U))

include hnn in
theorem Tm.tallyT_den (ρ : Val) : (Tm.tallyT U).den ρ = ST (ρ 1 .long .long) (InU U) := by
  funext q w; obtain ⟨e, vs⟩ := q; obtain ⟨w1, w2⟩ := w; apply propext
  simp (config := {decide := true}) only [Tm.tallyT, Tm.den, Tm.argDen, Val.args, Val.bind, Tm.cutPlus_den U hnn,
    Tm.cutMax_den U hnn, Tm.sumU_den U hnn, Prim.den_mapRow, Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph,
    ite_true, dite_true, and_self, ↓reduceIte]
  have hg : ∀ m w, mapDen (graph Prod.snd : _root_.Rel (Obj.El (.prod .long .long)) (Obj.El .long)) m w ↔
    w = m.map Prod.snd := mapDen_graph (A := .prod .long .long) (B := .long) Prod.snd
  rw [ST_iff]
  constructor
  · rintro ⟨⟨⟨y, s⟩, ⟨⟨_, rfl, hy⟩, ys, ⟨_, rfl, hm⟩, hall, hs, hse⟩, hyu, hsu, hw1, hwe⟩, ms, ⟨_, rfl, hms⟩, -, hw2,
      hw2e⟩
    obtain rfl := (hg _ _).1 hm
    exact ⟨⟨y, s, hy, hyu, fun x hx => hall _ (List.mem_map_of_mem hx), hsu, hse, hw1, hwe⟩, ms, hms, hw2, hw2e⟩
  · rintro ⟨⟨y, s, hy, hyu, hall, hsu, hse, hw1, hwe⟩, ms, hms, hw2, hw2e⟩
    refine ⟨⟨(y, s), ⟨⟨e, rfl, hy⟩, vs.map Prod.snd, ⟨vs, rfl, (hg _ _).2 rfl⟩, ?_, hsu, hse⟩, hyu, hsu, hw1, hwe⟩,
      ms, ⟨vs, rfl, hms⟩, ?_, hw2, hw2e⟩
    · intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact hall x hx
    · intro m hm; obtain ⟨x, -, hx⟩ := mapDen_mem hms m hm; obtain ⟨ha, hb, rfl⟩ := (MX_iff _ _ _).1 hx; split <;> assumption

theorem uniComp_den {B : Obj} (ρ : Val) (S : Tm .long B) (a : Int64) (b : B.El) :
    (Tm.comp (Tm.uni U) S).den ρ a b ↔ InU U a ∧ S.den ρ a b := by
  show (∃ z, (Tm.uni U).den ρ a z ∧ S.den ρ z b) ↔ _
  rw [uni_den']
  exact ⟨fun ⟨_, ⟨rfl, h⟩, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨a, ⟨rfl, h⟩, hs⟩⟩

theorem conv4 {α β γ δ ε : Type} (R1 : _root_.Rel α β) (R2 : _root_.Rel β γ) (R3 : _root_.Rel γ δ) (R4 : _root_.Rel δ ε) :
    ((R4° ≫ (R3° ≫ R2°)) ≫ R1°) = (R1 ≫ ((R2 ≫ R3) ≫ R4))° := by
  funext a b; apply propext; simp only [Core.Rel.comp_apply, Core.Rel.recip_apply]
  constructor
  · rintro ⟨y, ⟨s, h4, z, h3, h2⟩, h1⟩; exact ⟨y, h1, s, ⟨z, h2, h3⟩, h4⟩
  · rintro ⟨y, h1, s, ⟨z, h2, h3⟩, h4⟩; exact ⟨y, ⟨s, h4, z, h3, h2⟩, h1⟩

/-- `cost(r)°`, its converses pushed to the leaves, as the elaborator writes it. -/
abbrev Tm.costC (X : Tm .long .long) : Tm .long (.arr .long) :=
  Tm.comp (Tm.comp (Tm.conv (Tm.uni U)) (Tm.comp (Tm.conv (Tm.prim sumRow)) (Tm.conv (Tm.fmapT (Tm.uni U)))))
    (Tm.conv (Tm.fmapT X))

/-- `R(r)° = cost(r) ≥ cost(r)°`. -/
abbrev Tm.costQ (X : Tm .long .long) : Tm (.arr .long) (.arr .long) :=
  Tm.comp (Tm.conv (Tm.costC U X))
    (Tm.comp (Tm.conv (Tm.arg (Tm.prim (cmpRelRow false)) (Tm.uni U) : Tm .long .long)) (Tm.costC U X))

include hnn in
theorem Tm.costC_den (ρ : Val) (X : Tm .long .long) : (Tm.costC U X).den ρ = (Cost (X.den ρ) (InU U))° := by
  rw [← Tm.costU_den U hnn ρ X]; exact conv4 _ _ _ _

include hnn in
/-- `est(R(r)°)` picks a list member whose cost no other member's exceeds. -/
theorem Tm.estCost_den (ρ : Val) (X : Tm .long .long) (xs : List (List Int64)) (p : List Int64) :
    (Tm.est (pairTest (Tm.costQ U X))).den ρ xs p ↔
      p ∈ xs ∧ ∀ c ∈ xs, c = p ∨ ∃ a b, Cost (X.den ρ) (InU U) p a ∧ Cost (X.den ρ) (InU U) c b ∧ b ≤ a := by
  have hleq : (Tm.arg (Tm.prim (cmpRelRow false)) (Tm.uni U) : Tm .long .long).den ρ = leqDen .i64 ((Tm.uni U).den ρ) := by
    simp only [Tm.den, Tm.argDen, Prim.den_cmpRelRow]
  have hQ : ∀ b c, (Tm.costQ U X).den ρ b c ↔ ∃ a b', Cost (X.den ρ) (InU U) b a ∧ Cost (X.den ρ) (InU U) c b' ∧ b' ≤ a := by
    intro b c
    show (∃ m, ((Tm.costC U X).den ρ)° b m ∧ ∃ n', ((Tm.arg (Tm.prim (cmpRelRow false)) (Tm.uni U) : Tm .long .long).den ρ)° m n' ∧
      (Tm.costC U X).den ρ n' c) ↔ _
    rw [Tm.costC_den U hnn, hleq, uni_den']
    simp only [Core.Rel.recip_apply]
    constructor
    · rintro ⟨m, hm, n', hl, hn⟩
      obtain ⟨-, -, hle⟩ := (leqDen_iff _ _ _ _).1 hl
      exact ⟨m, n', hm, hn, hle⟩
    · rintro ⟨m, n', hm, hn, hle⟩
      exact ⟨m, hm, n', (leqDen_iff _ _ _ _).2 ⟨⟨n', rfl, hn.1⟩, ⟨m, rfl, hm.1⟩, hle⟩, hn⟩
  rw [Tm.estPairTest_den]
  simp only [Core.Rel.inter_apply, Core.Rel.ldiv_apply, Core.Rel.recip_apply, Core.Rel.union_apply, memDen]
  refine and_congr_right fun _ => forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [hQ]; constructor
  · rintro (h | h)
    · exact .inr h
    · exact .inl (show p = c from h).symm
  · rintro (h | h)
    · exact .inr (show p = c from h.symm)
    · exact .inl h

end Bridge

/-- `hnn`: every row of a literal universe is non-negative, read from the words of its text (`Gen.atom_get_bound`).
`refine` with the two facts as goals: as nested `by` blocks under `exact` the unifier reaches the text first. -/
macro "atom_nonneg" : tactic =>
  `(tactic| (intro U hU i; rewrite [hU, Rel.Vals.row_atom]
             refine (Rel.Lang.Gen.atom_get_bound ?_ 0 (2 ^ 62 - 1) ?_ i).1
             · bnd_size
             · bnd_size))

/-- **`c(B, r) max = best(B, r) cost(r)`** (`cMax` of `Party.lean`): the larger of the best include/exclude costs is
    the cost of a best party. `B` is variable 0, `r` variable 1, `U` the universe of `E`, `N` of `N` (non-negative
    words). Premises: `r°r ≤ 𝟙` (`r` simple); `B ≤ 𝟙B` (every employee of `B` is in `E`, so the recursion stays in
    `E`); `dom(Λ(party(B))) = 𝟙` (each node's parties form a list); `party(B) ≤ party(B) dom(cost(r))` (every party
    has a cost in `N`, so no sum overflows). The hylo indices `k*` are the elaborator's, one per occurrence. -/
theorem Tm.cMax_den {n12 n41 : USize} {ws12 ws41 : List Nat}
    {hw12 hw41 : QAtomicType.i64.width.isSome = true} {k8 k9 k22 k24 k25 : Nat} {w8 w9 w22 w24 w25 : String}
    (hk8 : k8 ≠ 0 := by decide) (hk81 : 1 ≠ k8 := by decide) (hk9 : k9 ≠ 0 := by decide)
    (hk22 : k22 ≠ 0 := by decide) (hk24 : k24 ≠ 0 := by decide) (hk25 : k25 ≠ 0 := by decide)
    (hnn : ∀ U : Vals .long n41, U = (Gen.atom .i64 n41 ws41 hw41).1 → ∀ i, 0 ≤ (U.row i).toInt := by atom_nonneg)
    (ρ : Val) :
    let U := (Gen.atom .i64 n12 ws12 hw12).1
    let N := (Gen.atom .i64 n41 ws41 hw41).1
    Tm.den ρ (Tm.comp (Tm.conv (Tm.var 1 : Tm .long .long)) (Tm.var 1 : Tm .long .long)) ≤
      Tm.den ρ (Tm.comp (Tm.uni N) Tm.id) →
    Tm.den ρ (Tm.var 0 : Tm .long .long) ≤ Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp Tm.id (Tm.var 0 : Tm .long .long))) →
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.dom (Tm.lam (Tm.comp (Tm.forestHylo k22 w22 Tm.partyS) Tm.chooseT)).toSet)) =
      Tm.den ρ (Tm.comp (Tm.uni U) Tm.id) →
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp (Tm.forestHylo k24 w24 Tm.partyS) Tm.chooseT)) ≤
      Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp (Tm.comp (Tm.forestHylo k25 w25 Tm.partyS) Tm.chooseT)
        (Tm.dom (Tm.comp (Tm.fmapT (Tm.var 1 : Tm .long .long)) (Tm.sumU N))))) →
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp (Tm.forestHylo k8 w8 (Tm.tallyT N)) (Tm.cut2 (arithRow "max") (Tm.uni N)))) =
    Tm.den ρ (Tm.comp (Tm.uni U) (Tm.comp (Tm.comp (Tm.lam (Tm.comp (Tm.forestHylo k9 w9 Tm.partyS) Tm.chooseT))
        (Tm.est (pairTest (Tm.costQ N (Tm.var 1))))) (Tm.comp (Tm.fmapT (Tm.var 1 : Tm .long .long)) (Tm.sumU N)))) := by
  intro U N h1 h4 h2 h3
  rw [Tm.den_comp_eq, Tm.dom_lam_toSet, ← Tm.den_comp_eq] at h2
  have hN := hnn N rfl
  have hF : ∀ k w, k ≠ 0 →
      (Tm.forestHylo k w Tm.partyS).den ρ = Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF) :=
    fun k w hk => Tm.forestHylo_den w _ SF ρ hk (fun _ => by rw [Tm.partyX_den, Tm.chooseT_den])
  have hPC : ∀ k w, k ≠ 0 → (Tm.comp (Tm.forestHylo k w Tm.partyS) Tm.chooseT).den ρ =
      Relation.Comp (Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF)) CH :=
    fun k w hk => by show Relation.Comp _ _ = _; rw [hF k w hk]; rfl
  have hT : (Tm.forestHylo k8 w8 (Tm.tallyT N)).den ρ =
      Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) (ST (ρ 1 .long .long) (InU N))) :=
    Tm.forestHylo_den w8 _ _ ρ hk8 (fun X => by rw [Tm.tallyT_den N hN _, Val.bind_ne hk81])
  have hcost : (Tm.comp (Tm.fmapT (Tm.var 1 : Tm .long .long)) (Tm.sumU N)).den ρ = Cost (ρ 1 .long .long) (InU N) :=
    Tm.costU_den N hN ρ _
  have hD : ∀ {A B : Obj} (R : Tm A B), (Tm.dom R).den ρ = 𝟙 _ ⊓ R.den ρ ≫ (R.den ρ)° :=
    fun R => Prim.den_domRow _
  have hr : ∀ e y y', ρ 1 .long .long e y → ρ 1 .long .long e y' → y = y' := fun e y y' h h' =>
    ((uniComp_den N ρ _ y y').1 (h1 y y'
      (show Relation.Comp ((ρ 1 .long .long)°) (ρ 1 .long .long) y y' from ⟨e, h, h'⟩))).2
  have hK : ∀ e ks ks', lamDen ((ρ 0 .long .long)°) e ks → lamDen ((ρ 0 .long .long)°) e ks' → ks = ks' :=
    fun _ _ _ h h' => lamDen_unique _ h h'
  have hKE : ∀ e ks, InU U e → lamDen ((ρ 0 .long .long)°) e ks → ∀ k ∈ ks, InU U k := fun e ks _ hk k hk' => by
    have h0 : ρ 0 .long .long k e := (((lamDen_iff _ _ _).1 hk).2 k).1 hk'
    exact ((uniComp_den U ρ (Tm.comp Tm.id (Tm.var 0 : Tm .long .long)) k e).1 (h4 k e h0)).1
  have hP : ∀ e p q, InU U e → Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF) e p → CH p q →
      ∃ n, InU N n ∧ CostI (ρ 1 .long .long) (InU N) q n.toInt := fun e p q he hp hq => by
    have h := h3 e q ((uniComp_den U ρ _ e q).2 ⟨he, by rw [hPC k24 w24 hk24]; exact ⟨p, hp, hq⟩⟩)
    obtain ⟨-, h⟩ := (uniComp_den U ρ _ e q).1 h
    obtain ⟨q', -, hd⟩ := h
    rw [hD, hcost] at hd
    obtain ⟨h0, n, hn, -⟩ := hd
    obtain rfl : q' = q := h0
    exact ⟨n, hn.1, hn.2⟩
  funext a n; apply propext
  rw [uniComp_den U ρ, uniComp_den U ρ]
  refine and_congr_right fun he => ?_
  show (∃ w, (Tm.forestHylo k8 w8 (Tm.tallyT N)).den ρ a w ∧ (Tm.cut2 (arithRow "max") (Tm.uni N)).den ρ w n) ↔
    (∃ p, (∃ Lp, lamDen ((Tm.comp (Tm.forestHylo k9 w9 Tm.partyS) Tm.chooseT).den ρ) a Lp ∧
      (Tm.est (pairTest (Tm.costQ N (Tm.var 1)))).den ρ Lp p) ∧
      (Tm.comp (Tm.fmapT (Tm.var 1 : Tm .long .long)) (Tm.sumU N)).den ρ p n)
  rw [hT, Tm.cutMax_den N hN, hPC k9 w9 hk9, hcost]
  simp only [Tm.estCost_den N hN]
  have hL : ∃ Lp, lamDen (Relation.Comp (Core.Rel.mu (forestStep (lamDen (ρ 0 .long .long)°) SF)) CH) a Lp := by
    have h := (uniComp_den U ρ Tm.id a a).2 ⟨he, show (Tm.id : Tm .long .long).den ρ a a from rfl⟩
    rw [← h2] at h
    obtain ⟨-, h⟩ := (uniComp_den U ρ _ a a).1 h
    rw [hD] at h
    obtain ⟨-, Lp, hLp, -⟩ := h
    change lamDen ((Tm.comp (Tm.forestHylo k22 w22 Tm.partyS) Tm.chooseT).den ρ) a Lp at hLp
    rw [hPC k22 w22 hk22] at hLp
    exact ⟨Lp, hLp⟩
  obtain ⟨Lp, hLp⟩ := hL
  rw [cMax_sem hK hr hKE hP a he n Lp fun q => ((lamDen_iff _ _ _).1 hLp).2 q]
  constructor
  · rintro ⟨p, hp, hmax, hc⟩; exact ⟨p, ⟨Lp, hLp, hp, hmax⟩, hc⟩
  · rintro ⟨p, ⟨Lp', hLp', hp, hmax⟩, hc⟩
    obtain rfl := lamDen_unique _ hLp hLp'
    exact ⟨p, hp, hmax, hc⟩

end Rel.Lang
