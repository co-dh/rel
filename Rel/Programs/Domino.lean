import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean
import Rel.Programs.Aop.A4_2
import Rel.Programs.Aop.A5_1
import Rel.Programs.Aop.A5_2
import Rel.Lang.PreludeLeanDen

/-! # Minimum domino rotations for equal row (LeetCode 1007)

Each domino is (top, bottom); turning one swaps its faces. The least number of turns that makes all tops equal or all
bottoms equal, `inl ()` (q's -1) when no turning does. The owner's q program:
`dom:{[t;b] c:(inter/) t,'b; $[0=count c; -1; count[t] - max sum each c[0] =/: (t;b)]}`. -/

rel_module

namespace Rel.Programs.Domino
open Rel Rel.Prog Rel.Prelude

/-- a face value and a count -/
abbrev Num : Obj := Obj.long
/-- the universe the run enumerates a face over (`⊤`, `Λ`); no term below reads it, so no count is bounded by it -/
def Num.U : Num ⟶ Num := range 0 20
/-- a count of turns or of matching faces: an Int64 with no universe, so the run bounds no count -/
abbrev Cnt : Obj := Obj.long
/-- a domino (top, bottom) -/
abbrev Dom : Obj := Num × Num

def zero : Obj.one ⟶ Cnt := {((), 0)}
def one : Obj.one ⟶ Cnt := {((), 1)}
/-- a domino turned over -/
def swap : Dom ⟶ Dom := ⟨π₂, π₁⟩
/-- the faces of a domino -/
def face : Dom ⟶ Num := π₁ ⊔ π₂
/-- a domino left as it is, tagged with no turn: (d, 0) -/
def stay : Dom ⟶ Dom × Cnt := ⟨𝟙, ⊤ ≫ zero⟩
/-- a domino turned over, tagged with one turn: (swap d, 1) -/
def turn : Dom ⟶ Dom × Cnt := ⟨swap, ⊤ ≫ one⟩
/-- rot ≜ 𝟙 ⊔ swap, each choice tagged with its turn count -/
def rot : Dom ⟶ Dom × Cnt := stay ⊔ turn
/-- the least turns that bring v on top of one domino: 0 where its top is v, 1 where only its bottom is, none where
    neither face is v (the least over its choices rot whose top is v) -/
def up : Dom × Num ⟶ Cnt := Λ ((rot × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·)
/-- the least turns that make every top v: each domino's, summed -/
def tops : Dom.L × Num ⟶ Cnt := cpl ≫ L up ≫ sum
/-- the least turns that make every top, or every bottom, one value v, over the faces v of the row -/
def least : Dom.L ⟶ Cnt := Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·)
/-- The specification: the least turns, inl when no value can be made every top or every bottom. -/
def spec : Dom.L ⟶ Obj.one + Cnt := least ≫ inr ⊔ (𝟙 - dom least) ≫ ⊤ ≫ inl

/-- step 3's base: turning a domino twice is no turn -/
theorem swapSwap : swap ≫ swap = 𝟙 := calc
  swap ≫ swap = ⟨π₂, π₁⟩ ≫ ⟨π₂, π₁⟩ := by rel_step [swap] rfl
  _ = ⟨π₁, π₂⟩ := by rel_step [] (Core.Rel.rpair_swap (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = 𝟙 := by rel_step [] pairFstSnd

/-- a turn is its own converse: `⟨π₂, π₁⟩° = π₁ π₂° ⊓ π₂ π₁° = ⟨π₂, π₁⟩` -/
theorem swapConv : swap° = swap := calc
  swap° = ⟨π₁, π₂⟩ ≫ ⟨π₂, π₁⟩° := by rel_step [swap] pairFstSnd
  _ = π₁ ≫ π₂° ⊓ π₂ ≫ π₁° := by rel_step [] (pairRecipPair (π₁ (A := Num) (B := Num)) (π₂ (A := Num) (B := Num)) (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = π₂ ≫ π₁° ⊓ π₁ ≫ π₂° := by rel_step [] (inf_comm (π₁ ≫ (π₂ (A := Num) (B := Num))°) (π₂ ≫ (π₁ (A := Num) (B := Num))°))
  _ = ⟨π₂, π₁⟩ ≫ ⟨π₁, π₂⟩° := by rel_step [] (pairRecipPair (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)) (π₂ (A := Num) (B := Num)))
  _ = swap := by rel_step [swap] pairFstSnd

/-- a turn is simple: `swap° swap = swap swap = 𝟙` -/
theorem swapSimple : swap° ≫ swap ≤ 𝟙 := calc
  swap° ≫ swap = swap ≫ swap := by rel_step [] swapConv
  _ ≤ 𝟙 := by rel_step [] swapSwap

/-- rot commutes with a turn: turning the faces of each choice is choosing for the turned domino -/
theorem rotSwap : rot ≫ (swap × 𝟙) = swap ≫ rot := calc
  rot ≫ (swap × 𝟙) = (stay ⊔ turn) ≫ (swap × 𝟙) := by rel_step [rot] rfl
  _ = stay ≫ (swap × 𝟙) ⊔ turn ≫ (swap × 𝟙) := by
      rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) stay turn (swap × 𝟙))
  _ = ⟨swap, ⊤ ≫ zero⟩ ⊔ turn ≫ (swap × 𝟙) := by rel_step [stay] (Rel.Programs.Aop.pairProdMap 𝟙 (⊤ ≫ zero) swap 𝟙)
  _ = ⟨swap, ⊤ ≫ zero⟩ ⊔ ⟨swap ≫ swap, ⊤ ≫ one⟩ := by rel_step [turn] (Rel.Programs.Aop.pairProdMap swap (⊤ ≫ one) swap 𝟙)
  _ = ⟨swap, ⊤ ≫ zero⟩ ⊔ ⟨𝟙, ⊤ ≫ one⟩ := by rel_step [] swapSwap
  _ = ⟨swap, swap ≫ ⊤ ≫ zero⟩ ⊔ ⟨𝟙, ⊤ ≫ one⟩ := by
      rel_step [] (compTopEntire (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge) zero)
  _ = ⟨swap, swap ≫ ⊤ ≫ zero⟩ ⊔ ⟨𝟙, swap ≫ ⊤ ≫ one⟩ := by
      rel_step [] (compTopEntire (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge) one)
  _ = ⟨swap, swap ≫ ⊤ ≫ zero⟩ ⊔ ⟨swap ≫ swap, swap ≫ ⊤ ≫ one⟩ := by rel_step [] swapSwap
  _ = swap ≫ stay ⊔ ⟨swap ≫ swap, swap ≫ ⊤ ≫ one⟩ := by
      rel_step [stay] (Rel.Programs.Aop.mapCompPair (f := swap) 𝟙 (⊤ ≫ zero) swapSimple)
  _ = swap ≫ stay ⊔ swap ≫ turn := by rel_step [turn] (Rel.Programs.Aop.mapCompPair swap (⊤ ≫ one) swapSimple)
  _ = swap ≫ rot := by rel_step [rot] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) swap stay turn)

/-- the values a `common` set holds: every value for `inl` (no domino yet) -/
def has : Obj.one + Num.P ⟶ Num := [⊤, elems ≫ ∋]
/-- q's (inter/) t,'b as a plain fold: `inl` before the first domino, then the faces every domino so far has. The
    coproduct seed tells "no domino yet" from an empty intersection; `[⊤, ∈]` reads `inl` as every value. -/
def common : Dom.L ⟶ Obj.one + Num.P := ⦇inl, Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ inr⦈

/-- step 1, one domino: a value stays common iff it is a face of the domino and was common before -/
theorem commonStep : (Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ inr) ≫ has = (has × 𝟙) ≫ (π₁ ⊓ π₂ ≫ face) := calc
  _ = Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ elems ≫ ∋ := by
      rel_step [has] (Core.Rel.inr_junc (α := Obj.El Obj.one) (β := Obj.El Num.P) ⊤ (elems ≫ ∋))
  _ = π₂ ≫ face ⊓ π₁ ≫ has := by
      rel_step [] (lamEps (π₂ ≫ face ⊓ π₁ ≫ has) (lamLongEntire (π₂ ≫ face ⊓ π₁ ≫ has)))
  _ = π₁ ≫ has ⊓ π₂ ≫ face := by rel_step [] (inf_comm (π₂ ≫ face) (π₁ ≫ has))
  _ = ⟨π₁ ≫ has, π₂⟩ ≫ ⟨𝟙, face°⟩° := by rel_step [] (pairRecipPair (π₁ ≫ has) (π₂ (A := Obj.one + Num.P) (B := Dom)) 𝟙 (face°))
  _ = ⟨π₁, π₂⟩ ≫ (has × 𝟙) ≫ ⟨𝟙, face°⟩° := by
      rel_step [] (Rel.Programs.Aop.pairProdMap (π₁ (A := Obj.one + Num.P) (B := Dom)) (π₂ (A := Obj.one + Num.P) (B := Dom)) has 𝟙)
  _ = (has × 𝟙) ≫ ⟨π₁, π₂⟩ ≫ ⟨𝟙, face°⟩° := by rel_step [] pairFstSnd
  _ = (has × 𝟙) ≫ (π₁ ⊓ π₂ ≫ face) := by
      rel_step [] (pairRecipPair (π₁ (A := Num) (B := Dom)) (π₂ (A := Num) (B := Dom)) 𝟙 (face°))

/-- step 1: `common` holds exactly the values that are a face of every domino -/
theorem commonFeasible : common ≫ has = ⦇⊤, π₁ ⊓ π₂ ≫ face⦈ := calc
  common ≫ has = ⦇inl, Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ inr⦈ ≫ has := by rel_step [common] rfl
  _ = ⦇⊤, π₁ ⊓ π₂ ≫ face⦈ := by
      rel_step [] (foldFusion (B := Obj.one + Num.P) (Core.Rel.inl_junc ⊤ (elems ≫ ∋)) commonStep)

/-- one match: 1 where the face equals v, 0 where it does not (a test on two faces, whose universe the run enumerates) -/
def hit1 : Num × Num ⟶ Cnt := dom (π₁ ⊓ π₂) ≫ ⊤ ≫ one ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ zero
/-- q's sum v =/: f each: the f-faces equal to v, a 0/1 per domino summed at Cnt -/
def count (f : Dom ⟶ Num) : Dom.L × Num ⟶ Cnt := (L f × 𝟙) ≫ cpl ≫ L hit1 ≫ sum
/-- step 3 on the program: the bottoms of the dominoes are the tops of the turned ones -/
theorem countSwap : (L swap × 𝟙) ≫ count π₁ = count π₂ := calc
  (L swap × 𝟙) ≫ count π₁ = (L swap × 𝟙) ≫ (L π₁ × 𝟙) ≫ cpl ≫ L hit1 ≫ sum := by rel_step [count] rfl
  _ = ((L swap ≫ L π₁) × (𝟙 ≫ 𝟙)) ≫ cpl ≫ L hit1 ≫ sum := by
      rel_step [] (prodComp (E := Num) (P := Num) (Q := Num) (L swap) (L π₁) 𝟙 𝟙)
  _ = (L (swap ≫ π₁) × 𝟙) ≫ cpl ≫ L hit1 ≫ sum := by rel_step [] (Core.listRelator.map_comp swap π₁)
  _ = (L (dom π₁ ≫ π₂) × 𝟙) ≫ cpl ≫ L hit1 ≫ sum := by rel_step [swap] (pairOutl (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = (L π₂ × 𝟙) ≫ cpl ≫ L hit1 ≫ sum := by rel_step [] (outlEntire (A := Num) (B := Num))
  _ = count π₂ := by rel_step [count] rfl

/-- q's c[0] -/
def first : Dom.L ⟶ Num := common ≫ inr° ≫ elems ≫ «at» 0
/-- q's count[t] - max sum each c[0] =/: (t;b) -/
def turnsAt : Dom.L × Num ⟶ Cnt := ⟨π₁ ≫ Row.length, Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)⟩ ≫ minus
/-- The program, the owner's q `dom`. -/
def domino : Dom.L ⟶ Obj.one + Cnt := ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ (𝟙 - dom first) ≫ ⊤ ≫ inl

/-- a simple arrow commutes with a domain: `f dom(R) = f ⊓ f R R° = dom(f R) f`, the middle equality the modular law
    one way and `Core.Allegory.inf_comp_simple_le` the other -/
theorem simpleDomComp {A B C : Obj} {f : A ⟶ B} (R : B ⟶ C) (hf : f° ≫ f ≤ 𝟙) : f ≫ dom R = dom (f ≫ R) ≫ f := calc
    f ≫ dom R = f ≫ dom (R ⊓ R) := by rel_step [] (inf_idem R)
    _ = f ≫ (𝟙 ⊓ R ≫ R°) := by rel_step [] (domInter R R)
    _ = f ≫ 𝟙 ⊓ f ≫ R ≫ R° := by rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) hf 𝟙 (R ≫ R°))
    _ = (𝟙 ⊓ (f ≫ R ≫ R°) ≫ f°) ≫ f := le_antisymm (by rel_step [] (Core.Rel.modular 𝟙 f (f ≫ R ≫ R°))) (by rel_step [] (Core.Allegory.inf_comp_simple_le (C := Core.RelObj) hf 𝟙 (f ≫ R ≫ R°)))
    _ = (𝟙 ⊓ (f ≫ R) ≫ (f ≫ R)°) ≫ f := by rel_step [] rfl
    _ = dom ((f ≫ R) ⊓ (f ≫ R)) ≫ f := by rel_step [] (domInter (f ≫ R) (f ≫ R))
    _ = dom (f ≫ R) ≫ f := by rel_step [] (inf_idem (f ≫ R))

/-- turning every domino over is entire: `dom(L swap) = L(dom swap) = L 𝟙` -/
theorem lswapEntire : dom (L swap) = 𝟙 := calc
  dom (L swap) = L (dom swap) := by rel_step [] (Rel.Programs.Aop.mapDom swap)
  _ = L 𝟙 := by rel_step [] (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge)
  _ = 𝟙 := by rel_step [] (Core.listRelator.map_id Dom.El)

/-- leaving a domino as it is keeps its faces: `stay π₁ = dom(⊤ 0) 𝟙 = 𝟙` -/
theorem stayFst : stay ≫ π₁ = 𝟙 := calc
  stay ≫ π₁ = dom (⊤ ≫ zero) ≫ 𝟙 := by rel_step [stay] (pairOutl (C := Dom) (A := Dom) 𝟙 (⊤ ≫ zero))
  _ = 𝟙 ≫ 𝟙 := by rel_step [] (topCompEntire (C := Dom) zero (by rel_step [zero] (litOneEntire (B := Num) 0)))
  _ = 𝟙 := by rel_step [] rfl

/-- the tag of a choice is one value: `(⊤ e)° ⊤ e = e° (⊤° ⊤) e ≤ e° e ≤ 𝟙` -/
theorem topSimple {e : Obj.one ⟶ Num} (he : e° ≫ e ≤ 𝟙) : ((⊤ : Dom ⟶ Obj.one) ≫ e)° ≫ ((⊤ : Dom ⟶ Obj.one) ≫ e) ≤ 𝟙 := calc
  ((⊤ : Dom ⟶ Obj.one) ≫ e)° ≫ ((⊤ : Dom ⟶ Obj.one) ≫ e) = e° ≫ ((⊤ : Dom ⟶ Obj.one)° ≫ ⊤) ≫ e := by rel_step [] rfl
  _ ≤ e° ≫ 𝟙 ≫ e := by rel_step [] (topOneSimple (A := Dom))
  _ ≤ 𝟙 := by rel_step [] he

/-- leaving a domino as it is, tagged 0, is simple -/
theorem staySimple : stay° ≫ stay ≤ 𝟙 := calc
  stay° ≫ stay ≤ ⟨π₁ ≫ (𝟙° ≫ 𝟙), π₂ ≫ ((⊤ ≫ zero)° ≫ (⊤ ≫ zero))⟩ := by
      rel_step [stay] (recipPairPairLe (C := Dom) (A := Dom) (D := Dom) 𝟙 (⊤ ≫ zero) 𝟙 (⊤ ≫ zero))
  _ ≤ ⟨π₁ ≫ 𝟙, π₂ ≫ 𝟙⟩ := by rel_step [] (topSimple (e := zero) (by rel_step [zero] (litOneSimple (B := Num) 0)))
  _ = 𝟙 := by rel_step [] pairFstSnd

/-- turning a domino gives its turned faces: `turn π₁ = dom(⊤ 1) swap = swap` -/
theorem turnFst : turn ≫ π₁ = swap := calc
  turn ≫ π₁ = dom (⊤ ≫ one) ≫ swap := by rel_step [turn] (pairOutl (C := Dom) (A := Dom) swap (⊤ ≫ one))
  _ = 𝟙 ≫ swap := by rel_step [] (topCompEntire (C := Dom) one (by rel_step [one] (litOneEntire (B := Num) 1)))
  _ = swap := by rel_step [] rfl

/-- turning a domino, tagged 1, is simple -/
theorem turnSimple : turn° ≫ turn ≤ 𝟙 := calc
  turn° ≫ turn ≤ ⟨π₁ ≫ (swap° ≫ swap), π₂ ≫ ((⊤ ≫ one)° ≫ (⊤ ≫ one))⟩ := by
      rel_step [turn] (recipPairPairLe (C := Dom) (A := Dom) (D := Dom) swap (⊤ ≫ one) swap (⊤ ≫ one))
  _ ≤ ⟨π₁ ≫ 𝟙, π₂ ≫ ((⊤ ≫ one)° ≫ (⊤ ≫ one))⟩ := by rel_step [] swapSimple
  _ ≤ ⟨π₁ ≫ 𝟙, π₂ ≫ 𝟙⟩ := by rel_step [] (topSimple (e := one) (by rel_step [one] (litOneSimple (B := Num) 1)))
  _ = 𝟙 := by rel_step [] pairFstSnd

/-- turning back undoes a turn: `turn π₁ swap = swap swap = 𝟙` -/
theorem turnBack : turn ≫ π₁ ≫ swap = 𝟙 := calc
  turn ≫ π₁ ≫ swap = swap ≫ swap := by rel_step [] turnFst
  _ = 𝟙 := by rel_step [] swapSwap

/-- the top-v test after leaving a domino: its top is v, tagged 0 -/
theorem stayTop : (stay × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂ = dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero := calc
  (stay × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂
      = dom ((stay × 𝟙) ≫ (π₁ ≫ π₁ ≫ π₁ ⊓ π₂)) ≫ (stay × 𝟙) ≫ π₁ ≫ π₂ := by
      rel_step [] (simpleDomComp (f := stay × 𝟙) (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) (prodSimple staySimple (by rel_step [] rfl)))
  _ = dom ((stay × 𝟙) ≫ π₁ ≫ π₁ ≫ π₁ ⊓ (stay × 𝟙) ≫ π₂) ≫ (stay × 𝟙) ≫ π₁ ≫ π₂ := by
      rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (C := Num) (D := Num) (S := 𝟙) staySimple (by rel_step [] rfl)) (π₁ ≫ π₁ ≫ π₁) π₂)
  _ = dom (π₁ ≫ stay ≫ π₁ ≫ π₁ ⊓ (stay × 𝟙) ≫ π₂) ≫ π₁ ≫ stay ≫ π₂ := by
      rel_step [] (prodCompFstEntire stay (domId (A := Num)))
  _ = dom (π₁ ≫ π₁ ⊓ (stay × 𝟙) ≫ π₂) ≫ π₁ ≫ stay ≫ π₂ := by rel_step [] stayFst
  _ = dom (π₁ ≫ π₁ ⊓ π₂ ≫ 𝟙) ≫ π₁ ≫ stay ≫ π₂ := by
      rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (Rel.Programs.Aop.entireOfCompId (R := stay) (S := π₁) stayFst.ge))
  _ = dom (π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ dom 𝟙 ≫ ⊤ ≫ zero := by rel_step [stay] (pairOutr (C := Dom) (A := Dom) 𝟙 (⊤ ≫ zero))
  _ = dom (π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ ⊤ ≫ zero := by rel_step [] (domId (A := Dom))
  _ = dom (π₁ ≫ π₁ ⊓ π₂) ≫ ⊤ ≫ zero := by rel_step [] (compTopEntire (outlEntire (A := Dom) (B := Num)) zero)

/-- the top-v test after turning a domino: its bottom is v, tagged 1 -/
theorem turnTop : (turn × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := calc
  (turn × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂
      = dom ((turn × 𝟙) ≫ (π₁ ≫ π₁ ≫ π₁ ⊓ π₂)) ≫ (turn × 𝟙) ≫ π₁ ≫ π₂ := by
      rel_step [] (simpleDomComp (f := turn × 𝟙) (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) (prodSimple turnSimple (by rel_step [] rfl)))
  _ = dom ((turn × 𝟙) ≫ π₁ ≫ π₁ ≫ π₁ ⊓ (turn × 𝟙) ≫ π₂) ≫ (turn × 𝟙) ≫ π₁ ≫ π₂ := by
      rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (C := Num) (D := Num) (S := 𝟙) turnSimple (by rel_step [] rfl)) (π₁ ≫ π₁ ≫ π₁) π₂)
  _ = dom (π₁ ≫ turn ≫ π₁ ≫ π₁ ⊓ (turn × 𝟙) ≫ π₂) ≫ π₁ ≫ turn ≫ π₂ := by
      rel_step [] (prodCompFstEntire turn (domId (A := Num)))
  _ = dom (π₁ ≫ swap ≫ π₁ ⊓ (turn × 𝟙) ≫ π₂) ≫ π₁ ≫ turn ≫ π₂ := by rel_step [] turnFst
  _ = dom (π₁ ≫ dom π₁ ≫ π₂ ⊓ (turn × 𝟙) ≫ π₂) ≫ π₁ ≫ turn ≫ π₂ := by
      rel_step [swap] (pairOutl (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = dom (π₁ ≫ π₂ ⊓ (turn × 𝟙) ≫ π₂) ≫ π₁ ≫ turn ≫ π₂ := by rel_step [] (outlEntire (A := Num) (B := Num))
  _ = dom (π₁ ≫ π₂ ⊓ π₂ ≫ 𝟙) ≫ π₁ ≫ turn ≫ π₂ := by
      rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (Rel.Programs.Aop.entireOfCompId (R := turn) (S := π₁ ≫ swap) turnBack.ge))
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ π₁ ≫ dom swap ≫ ⊤ ≫ one := by rel_step [turn] (pairOutr (C := Dom) (A := Dom) swap (⊤ ≫ one))
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ π₁ ≫ ⊤ ≫ one := by
      rel_step [] (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge)
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by rel_step [] (compTopEntire (outlEntire (A := Dom) (B := Num)) one)

/-- the least turns bringing v on top of one domino: 0 where its top is v, else 1 where its bottom is -/
theorem upEq : up = dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := calc
  up = Λ (((stay × 𝟙) ⊔ (turn × 𝟙)) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·) := by
      rel_step [up, rot] (prodSupLeft (B := Num) (D := Num) stay turn 𝟙)
  _ = Λ ((stay × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂ ⊔ (turn × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·) := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (stay × 𝟙) (turn × 𝟙) (dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂))
  _ = Λ (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (turn × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·) := by rel_step [] stayTop
  _ = Λ (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one) ≫ est (· ≤ ·) := by rel_step [] turnTop
  _ = dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := by
      rel_step [zero, one, est] (lamIndicatorEst (X := Dom × Num) (Y := Num) (Z := Num) (π₁ ≫ π₁ ⊓ π₂) (π₁ ≫ π₂ ⊓ π₂))

/-- LeetCode's two examples, two equal dominoes and no domino -/
def x : Obj.long ⟶ Dom.L := {(0, [(2, 5), (1, 2), (2, 6), (4, 2), (2, 3), (2, 2)]),
  (1, [(3, 3), (5, 6), (1, 3), (2, 3), (3, 4)]), (2, [(1, 1), (1, 1)]), (3, [])}
def xSpec : Obj.long ⟶ Obj.one + Cnt := x ≫ spec
def xDomino : Obj.long ⟶ Obj.one + Cnt := x ≫ domino
/-- the 80 rows of 2 and 3 dominoes over the faces {1,2}, keyed 0…79, in four literals (one is too large to elaborate) -/
def small0 : Obj.long ⟶ Dom.L := {(0, [(1, 1), (1, 1)]), (1, [(1, 1), (1, 2)]), (2, [(1, 1), (2, 1)]),
  (3, [(1, 1), (2, 2)]), (4, [(1, 2), (1, 1)]), (5, [(1, 2), (1, 2)]), (6, [(1, 2), (2, 1)]),
  (7, [(1, 2), (2, 2)]), (8, [(2, 1), (1, 1)]), (9, [(2, 1), (1, 2)]), (10, [(2, 1), (2, 1)]),
  (11, [(2, 1), (2, 2)]), (12, [(2, 2), (1, 1)]), (13, [(2, 2), (1, 2)]), (14, [(2, 2), (2, 1)]),
  (15, [(2, 2), (2, 2)]), (16, [(1, 1), (1, 1), (1, 1)]), (17, [(1, 1), (1, 1), (1, 2)]),
  (18, [(1, 1), (1, 1), (2, 1)]), (19, [(1, 1), (1, 1), (2, 2)])}
def small1 : Obj.long ⟶ Dom.L := {(20, [(1, 1), (1, 2), (1, 1)]), (21, [(1, 1), (1, 2), (1, 2)]),
  (22, [(1, 1), (1, 2), (2, 1)]), (23, [(1, 1), (1, 2), (2, 2)]), (24, [(1, 1), (2, 1), (1, 1)]),
  (25, [(1, 1), (2, 1), (1, 2)]), (26, [(1, 1), (2, 1), (2, 1)]), (27, [(1, 1), (2, 1), (2, 2)]),
  (28, [(1, 1), (2, 2), (1, 1)]), (29, [(1, 1), (2, 2), (1, 2)]), (30, [(1, 1), (2, 2), (2, 1)]),
  (31, [(1, 1), (2, 2), (2, 2)]), (32, [(1, 2), (1, 1), (1, 1)]), (33, [(1, 2), (1, 1), (1, 2)]),
  (34, [(1, 2), (1, 1), (2, 1)]), (35, [(1, 2), (1, 1), (2, 2)]), (36, [(1, 2), (1, 2), (1, 1)]),
  (37, [(1, 2), (1, 2), (1, 2)]), (38, [(1, 2), (1, 2), (2, 1)]), (39, [(1, 2), (1, 2), (2, 2)])}
def small2 : Obj.long ⟶ Dom.L := {(40, [(1, 2), (2, 1), (1, 1)]), (41, [(1, 2), (2, 1), (1, 2)]),
  (42, [(1, 2), (2, 1), (2, 1)]), (43, [(1, 2), (2, 1), (2, 2)]), (44, [(1, 2), (2, 2), (1, 1)]),
  (45, [(1, 2), (2, 2), (1, 2)]), (46, [(1, 2), (2, 2), (2, 1)]), (47, [(1, 2), (2, 2), (2, 2)]),
  (48, [(2, 1), (1, 1), (1, 1)]), (49, [(2, 1), (1, 1), (1, 2)]), (50, [(2, 1), (1, 1), (2, 1)]),
  (51, [(2, 1), (1, 1), (2, 2)]), (52, [(2, 1), (1, 2), (1, 1)]), (53, [(2, 1), (1, 2), (1, 2)]),
  (54, [(2, 1), (1, 2), (2, 1)]), (55, [(2, 1), (1, 2), (2, 2)]), (56, [(2, 1), (2, 1), (1, 1)]),
  (57, [(2, 1), (2, 1), (1, 2)]), (58, [(2, 1), (2, 1), (2, 1)]), (59, [(2, 1), (2, 1), (2, 2)])}
def small3 : Obj.long ⟶ Dom.L := {(60, [(2, 1), (2, 2), (1, 1)]), (61, [(2, 1), (2, 2), (1, 2)]),
  (62, [(2, 1), (2, 2), (2, 1)]), (63, [(2, 1), (2, 2), (2, 2)]), (64, [(2, 2), (1, 1), (1, 1)]),
  (65, [(2, 2), (1, 1), (1, 2)]), (66, [(2, 2), (1, 1), (2, 1)]), (67, [(2, 2), (1, 1), (2, 2)]),
  (68, [(2, 2), (1, 2), (1, 1)]), (69, [(2, 2), (1, 2), (1, 2)]), (70, [(2, 2), (1, 2), (2, 1)]),
  (71, [(2, 2), (1, 2), (2, 2)]), (72, [(2, 2), (2, 1), (1, 1)]), (73, [(2, 2), (2, 1), (1, 2)]),
  (74, [(2, 2), (2, 1), (2, 1)]), (75, [(2, 2), (2, 1), (2, 2)]), (76, [(2, 2), (2, 2), (1, 1)]),
  (77, [(2, 2), (2, 2), (1, 2)]), (78, [(2, 2), (2, 2), (2, 1)]), (79, [(2, 2), (2, 2), (2, 2)])}
def small : Obj.long ⟶ Dom.L := small0 ⊔ small1 ⊔ small2 ⊔ small3
def smallSpec : Obj.long ⟶ Obj.one + Cnt := small ≫ spec
def smallDomino : Obj.long ⟶ Obj.one + Cnt := small ≫ domino
/-- the rows on which no count or sum wraps: fewer than 2^63 dominoes, where `Row.length` has a value -/
def safe : Dom.L ⟶ Dom.L := dom Row.length
/-- 20 and 21 equal dominoes: the program counts 20 matches and has no value at 21 -/
def y : Obj.long ⟶ Dom.L := {(0, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]),
  (1, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)])}
/-- 30 dominoes, five turned: the program counts past 20 -/
def z : Obj.long ⟶ Dom.L := {(0, [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)])}
def zDomino : Obj.long ⟶ Obj.one + Cnt := z ≫ domino
def zSpec : Obj.long ⟶ Obj.one + Cnt := z ≫ spec
def yDomino : Obj.long ⟶ Obj.one + Cnt := y ≫ domino
def ySpec : Obj.long ⟶ Obj.one + Cnt := y ≫ spec
def ySafe : Obj.long ⟶ Dom.L := y ≫ safe

-- the den simp set closes neither the sum, the folds nor the set rows these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.Domino.swap.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.face.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.stay.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.turn.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.rot.den`: simp leaves the run term's side with [Rel.Obj.atom, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.up.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.tops.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.least.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.spec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.has.den`: simp leaves the run term's side with [Rel.Obj.sum, Rel.Obj.set, CompleteLattice.toLattice, Prop.instCompleteLattice, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.common.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.hit1.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.count.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.first.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt, Rel.Obj.arr, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.Domino.turnsAt.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.long, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.domino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Obj.long, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.zDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Obj.long, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.zSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.yDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.ySpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog

-- f[2 1 2 4 2 2;5 2 6 2 3 2]=2, f[3 5 1 2 3;3 6 3 3 4]=-1, f[1 1;1 1]=0, on the specification and the program
#guard prog.xSpec.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0), (3, .inl ())]
#guard prog.xDomino.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0), (3, .inl ())]
-- the program against the specification on every small row
-- the count is unbounded: 20 and 21 equal dominoes need no turn, 30 dominoes with five turned need five; safe keeps
-- every row
#guard prog.yDomino.map Tab.toList == .ok [(0, .inr 0), (1, .inr 0)]
#guard prog.ySpec.map Tab.toList == .ok [(0, .inr 0), (1, .inr 0)]
#guard prog.zDomino.map Tab.toList == .ok [(0, .inr 5)]
#guard prog.zSpec.map Tab.toList == .ok [(0, .inr 5)]
#guard (prog.ySafe.map fun t => t.toList.map Prod.fst) == .ok [0, 1]
#guard (do let a ← prog.smallSpec; let b ← prog.smallDomino; pure (a.toList == b.toList && a.toList.length == 80)) == .ok true

/-- a map before `hit1`: the test of its image -/
theorem hitMap {f : Dom ⟶ Num} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    (f × 𝟙) ≫ hit1 = dom ((f × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom ((f × 𝟙) ≫ (π₁ ⊓ π₂))) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero := calc
  (f × 𝟙) ≫ hit1 = (f × 𝟙) ≫ dom (π₁ ⊓ π₂) ≫ ⊤ ≫ one ⊔ (f × 𝟙) ≫ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ zero := by
      rel_step [hit1] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (f × 𝟙) (dom (π₁ ⊓ π₂ (A := Num) (B := Num)) ≫ ⊤ ≫ one) ((𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ zero))
  _ = dom ((f × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (f × 𝟙) ≫ ⊤ ≫ one ⊔ (f × 𝟙) ≫ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ zero := by
      rel_step [] (simpleDomComp (f := f × 𝟙) (π₁ ⊓ π₂) (prodSimple hs (by rel_step [] rfl)))
  _ = dom ((f × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (f × 𝟙) ≫ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ zero := by
      rel_step [] (compTopEntire (prodEntire he (domId (A := Num))) one)
  _ = dom ((f × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom ((f × 𝟙) ≫ (π₁ ⊓ π₂))) ≫ (f × 𝟙) ≫ ⊤ ≫ zero := by
      rel_step [] (mapComplDom (π₁ ⊓ π₂) (prodSimple hs (by rel_step [] rfl)) (prodEntire he (domId (A := Num))))
  _ = dom ((f × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom ((f × 𝟙) ≫ (π₁ ⊓ π₂))) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero := by
      rel_step [] (compTopEntire (prodEntire he (domId (A := Num))) zero)

/-- the top test under the first projection: the top is v -/
theorem fstHit : (π₁ × 𝟙 : Dom × Num ⟶ Num × Num) ≫ (π₁ ⊓ π₂) = (π₁ ≫ π₁ ⊓ π₂) := calc
  (π₁ × 𝟙 : Dom × Num ⟶ Num × Num) ≫ (π₁ ⊓ π₂) = (π₁ × 𝟙) ≫ π₁ ⊓ (π₁ × 𝟙) ≫ π₂ := by
      rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (C := Num) (D := Num) (S := 𝟙) (outlSimple (A := Num) (B := Num)) (by rel_step [] rfl)) π₁ π₂)
  _ = π₁ ≫ π₁ ⊓ (π₁ × 𝟙) ≫ π₂ := by rel_step [] (prodCompFstEntire (π₁ (A := Num) (B := Num)) (domId (A := Num)))
  _ = (π₁ ≫ π₁ ⊓ π₂) := by rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (outlEntire (A := Num) (B := Num)))

/-- the bottom test under the second projection: the bottom is v -/
theorem sndHit : (π₂ × 𝟙 : Dom × Num ⟶ Num × Num) ≫ (π₁ ⊓ π₂) = (π₁ ≫ π₂ ⊓ π₂) := calc
  (π₂ × 𝟙 : Dom × Num ⟶ Num × Num) ≫ (π₁ ⊓ π₂) = (π₂ × 𝟙) ≫ π₁ ⊓ (π₂ × 𝟙) ≫ π₂ := by
      rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (C := Num) (D := Num) (S := 𝟙) (outrSimple (A := Num) (B := Num)) (by rel_step [] rfl)) π₁ π₂)
  _ = π₁ ≫ π₂ ⊓ (π₂ × 𝟙) ≫ π₂ := by rel_step [] (prodCompFstEntire (π₂ (A := Num) (B := Num)) (domId (A := Num)))
  _ = (π₁ ≫ π₂ ⊓ π₂) := by rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (outrEntire (A := Num) (B := Num)))

/-- a count is the sum of one 0/1 test per domino of the broadcast row -/
theorem countMap (f : Dom ⟶ Num) : count f = cpl ≫ L ((f × 𝟙) ≫ hit1) ≫ sum := calc
  count f = cpl ≫ L (f × 𝟙) ≫ L hit1 ≫ sum := by rel_step [count] (cplNat f (by rel_step [] rfl) (domId (A := Num)))
  _ = cpl ≫ L ((f × 𝟙) ≫ hit1) ≫ sum := by rel_step [] (Core.listRelator.map_comp (f × 𝟙) hit1)

/-- the count of tops equal to v -/
theorem countFst : count π₁ = cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := calc
  count π₁ = cpl ≫ L ((π₁ × 𝟙) ≫ hit1) ≫ sum := countMap π₁
  _ = cpl ≫ L (dom ((π₁ × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom ((π₁ × 𝟙) ≫ (π₁ ⊓ π₂))) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := by
      rel_step [] (hitMap (f := π₁) outlSimple outlEntire)
  _ = cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := by rel_step [] fstHit

/-- turning a domino over turns its top test into its bottom test -/
theorem swapHitTop : (swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₁ ⊓ π₂) = (π₁ ≫ π₂ ⊓ π₂) := calc
  (swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₁ ⊓ π₂) = (swap × 𝟙) ≫ π₁ ≫ π₁ ⊓ (swap × 𝟙) ≫ π₂ := by
      rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (C := Num) (D := Num) (S := 𝟙) swapSimple (by rel_step [] rfl)) (π₁ ≫ π₁) π₂)
  _ = π₁ ≫ swap ≫ π₁ ⊓ (swap × 𝟙) ≫ π₂ := by rel_step [] (prodCompFstEntire swap (domId (A := Num)))
  _ = π₁ ≫ dom π₁ ≫ π₂ ⊓ (swap × 𝟙) ≫ π₂ := by rel_step [swap] (pairOutl (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = π₁ ≫ π₂ ⊓ (swap × 𝟙) ≫ π₂ := by rel_step [] (outlEntire (A := Num) (B := Num))
  _ = (π₁ ≫ π₂ ⊓ π₂) := by rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge))

/-- turning a domino over turns its bottom test into its top test -/
theorem swapHitBottom : (swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₂ ⊓ π₂) = (π₁ ≫ π₁ ⊓ π₂) := calc
  (swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₂ ⊓ π₂) = (swap × 𝟙) ≫ π₁ ≫ π₂ ⊓ (swap × 𝟙) ≫ π₂ := by
      rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (C := Num) (D := Num) (S := 𝟙) swapSimple (by rel_step [] rfl)) (π₁ ≫ π₂) π₂)
  _ = π₁ ≫ swap ≫ π₂ ⊓ (swap × 𝟙) ≫ π₂ := by rel_step [] (prodCompFstEntire swap (domId (A := Num)))
  _ = π₁ ≫ dom π₂ ≫ π₁ ⊓ (swap × 𝟙) ≫ π₂ := by rel_step [swap] (pairOutr (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = π₁ ≫ π₁ ⊓ (swap × 𝟙) ≫ π₂ := by rel_step [] (outrEntire (A := Num) (B := Num))
  _ = (π₁ ≫ π₁ ⊓ π₂) := by rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge))

/-- the least turns of a turned domino: 0 where its bottom is v, else 1 where its top is -/
theorem upSwap : (swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ up = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := calc
  (swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ up = (swap × 𝟙) ≫ dom (π₁ ≫ π₁ ⊓ π₂) ≫ ⊤ ≫ zero ⊔ (swap × 𝟙) ≫ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by
      rel_step [upEq] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (swap × 𝟙) (dom (π₁ ≫ π₁ ⊓ π₂) ≫ ⊤ ≫ zero) ((𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one))
  _ = dom ((swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₁ ⊓ π₂)) ≫ (swap × 𝟙) ≫ ⊤ ≫ zero ⊔ (swap × 𝟙) ≫ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by
      rel_step [] (simpleDomComp (f := swap × 𝟙) (π₁ ≫ π₁ ⊓ π₂) (prodSimple (C := Num) (D := Num) (S := 𝟙) swapSimple (by rel_step [] rfl)))
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (swap × 𝟙) ≫ ⊤ ≫ zero ⊔ (swap × 𝟙) ≫ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by rel_step [] swapHitTop
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (swap × 𝟙) ≫ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by
      rel_step [] (compTopEntire (prodEntire (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge) (domId (A := Num))) zero)
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom ((swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₁ ⊓ π₂))) ≫ (swap × 𝟙) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by
      rel_step [] (mapComplDom (π₁ ≫ π₁ ⊓ π₂) (prodSimple (C := Num) (D := Num) (S := 𝟙) swapSimple (by rel_step [] rfl)) (prodEntire (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge) (domId (A := Num))))
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (swap × 𝟙) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ ⊤ ≫ one := by rel_step [] swapHitTop
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ dom ((swap × 𝟙 : Dom × Num ⟶ Dom × Num) ≫ (π₁ ≫ π₂ ⊓ π₂)) ≫ (swap × 𝟙) ≫ ⊤ ≫ one := by
      rel_step [] (simpleDomComp (f := swap × 𝟙) (π₁ ≫ π₂ ⊓ π₂) (prodSimple (C := Num) (D := Num) (S := 𝟙) swapSimple (by rel_step [] rfl)))
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ dom (π₁ ≫ π₁ ⊓ π₂) ≫ (swap × 𝟙) ≫ ⊤ ≫ one := by rel_step [] swapHitBottom
  _ = dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := by
      rel_step [] (compTopEntire (prodEntire (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge) (domId (A := Num))) one)

/-- the count of bottoms equal to v -/
theorem countSnd : count π₂ = cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := calc
  count π₂ = cpl ≫ L ((π₂ × 𝟙) ≫ hit1) ≫ sum := countMap π₂
  _ = cpl ≫ L (dom ((π₂ × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom ((π₂ × 𝟙) ≫ (π₁ ⊓ π₂))) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := by
      rel_step [] (hitMap (f := π₂) outrSimple outrEntire)
  _ = cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := by rel_step [] sndHit

/-- a row of 0/1 choices, 1 off `T` where `U` holds, sums to the row's length less its count of `T` -/
theorem topsChain (T U : Dom × Num ⟶ Num) (G : Dom × Num ⟶ Cnt)
    (hG : G = dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom T) ≫ dom U ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one) :
    (safe × 𝟙) ≫ cpl ≫ L G ≫ sum =
      dom (cpl ≫ L (dom T ⊔ dom U)) ≫ ⟨π₁ ≫ Row.length, cpl ≫ L (dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom T) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := calc
  (safe × 𝟙) ≫ cpl ≫ L G ≫ sum = cpl ≫ dom Row.length ≫ L G ≫ sum := by rel_step [safe] (cplLength (A := Dom) (B := Num))
  _ = cpl ≫ dom Row.length ≫ L (dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom T) ≫ dom U ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one) ≫ sum := by
      rel_step [] hG
  _ = cpl ≫ dom (L (dom T ⊔ dom U)) ≫ ⟨Row.length, L (dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom T) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [zero, one] (countCompl T U)
  _ = dom (cpl ≫ L (dom T ⊔ dom U)) ≫ cpl ≫ ⟨Row.length, L (dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom T) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [] (simpleDomComp (f := cpl) (L (dom T ⊔ dom U)) cplSimple)
  _ = dom (cpl ≫ L (dom T ⊔ dom U)) ≫ ⟨cpl ≫ Row.length, cpl ≫ L (dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom T) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [] (mapCompPair Row.length (L (dom T ≫ ⊤ ≫ one ⊔ (𝟙 - dom T) ≫ ⊤ ≫ zero) ≫ sum) cplSimple)
  _ = dom (cpl ≫ L (dom T ⊔ dom U)) ≫ ⟨π₁ ≫ Row.length, cpl ≫ L (dom T ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom T) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [] (cplLen (A := Dom) (B := Num))

/-- the turns bringing v on top of every domino, where v is on each: the row's length less its tops equal to v -/
theorem topsEq : (safe × 𝟙) ≫ tops = dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus := calc
  (safe × 𝟙) ≫ tops = dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [tops] (topsChain (π₁ ≫ π₁ ⊓ π₂) (π₁ ≫ π₂ ⊓ π₂) up upEq)
  _ = dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus := by rel_step [] countFst

/-- the same on the turned row: its length less its bottoms equal to v -/
theorem topsSwapEq : (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops = dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus := calc
  (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops = (safe × 𝟙) ≫ cpl ≫ L ((swap × 𝟙)) ≫ L up ≫ sum := by
      rel_step [tops] (cplNat swap (by rel_step [] rfl) (domId (A := Num)))
  _ = (safe × 𝟙) ≫ cpl ≫ L ((swap × 𝟙) ≫ up) ≫ sum := by rel_step [] (Core.listRelator.map_comp (swap × 𝟙) up)
  _ = dom (cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ⊔ dom (π₁ ≫ π₁ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [] (topsChain (π₁ ≫ π₂ ⊓ π₂) (π₁ ≫ π₁ ⊓ π₂) ((swap × 𝟙) ≫ up) upSwap)
  _ = dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum⟩ ≫ minus := by
      rel_step [] (sup_comm (dom (A := Dom × Num) (B := Num) (π₁ ≫ π₂ ⊓ π₂)) (dom (A := Dom × Num) (B := Num) (π₁ ≫ π₁ ⊓ π₂)))
  _ = dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus := by rel_step [] countSnd

/-- v is on a domino where it is its top or its bottom -/
theorem faceTest : dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂) = dom (π₁ ≫ face ⊓ π₂) := calc
  dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂) = dom ((π₁ ≫ π₁ ⊓ π₂) ⊔ (π₁ ≫ π₂ ⊓ π₂)) := by
      rel_step [] (Core.DistributiveAllegory.dom_sup (C := Core.RelObj) ((π₁ (A := Dom) (B := Num) ≫ π₁ (A := Num) (B := Num)) ⊓ (π₂ (A := Dom) (B := Num))) ((π₁ (A := Dom) (B := Num) ≫ π₂ (A := Num) (B := Num)) ⊓ (π₂ (A := Dom) (B := Num))))
  _ = dom ((π₁ ≫ π₁ ⊔ π₁ ≫ π₂) ⊓ π₂) := by rel_step [] (inf_sup_right (π₁ (A := Dom) (B := Num) ≫ π₁ (A := Num) (B := Num)) (π₁ (A := Dom) (B := Num) ≫ π₂ (A := Num) (B := Num)) (π₂ (A := Dom) (B := Num)))
  _ = dom (π₁ ≫ (π₁ ⊔ π₂) ⊓ π₂) := by
      rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (π₁ (A := Dom) (B := Num)) (π₁ (A := Num) (B := Num)) (π₂ (A := Num) (B := Num)))
  _ = dom (π₁ ≫ face ⊓ π₂) := by rel_step [face] rfl

/-- the counts lie in `[0, 2^63)` -/
theorem countsRange : (count π₁ ⊔ count π₂) ≤ (count π₁ ⊔ count π₂) ≫ range 0 9223372036854775807 := calc
  (count π₁ ⊔ count π₂) = cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum ⊔ count π₂ := by rel_step [] countFst
  _ = cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum ⊔ cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := by rel_step [] countSnd
  _ ≤ cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum ≫ range 0 9223372036854775807 ⊔ cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum := by
      rel_step [zero, one] (countRange (X := Dom × Num) (π₁ ≫ π₁ ⊓ π₂))
  _ ≤ cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum ≫ range 0 9223372036854775807 ⊔ cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum ≫ range 0 9223372036854775807 := by
      rel_step [zero, one] (countRange (X := Dom × Num) (π₁ ≫ π₂ ⊓ π₂))
  _ = count π₁ ≫ range 0 9223372036854775807 ⊔ cpl ≫ L (dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₂ ⊓ π₂)) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero) ≫ sum ≫ range 0 9223372036854775807 := by rel_step [] countFst
  _ = count π₁ ≫ range 0 9223372036854775807 ⊔ count π₂ ≫ range 0 9223372036854775807 := by rel_step [] countSnd
  _ = (count π₁ ⊔ count π₂) ≫ range 0 9223372036854775807 := by
      rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (count π₁) (count π₂) (range 0 9223372036854775807))

/-- the least turns over the common values v: the length less the most dominoes already showing v -/
theorem leastEq : safe ≫ least = ⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := calc
  safe ≫ least = Λ (safe ≫ ⟨𝟙, ∋ ≫ face⟩ ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by
      rel_step [least, safe, est] (lamSimpleEst (pair 𝟙 (∋ ≫ face) ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) (· ≤ ·) (domSimple (Row.length (A := Dom))))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (safe × 𝟙) ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by
      rel_step [safe] (pairIdCorefDom (Row.length (A := Dom)) (∋ ≫ face))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ ((safe × 𝟙) ≫ tops ⊔ (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by
      rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (safe × 𝟙) tops ((L swap × 𝟙) ≫ tops))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus ⊔ (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by
      rel_step [] topsEq
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus ⊔ dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus)) ≫ est (· ≤ ·) := by
      rel_step [] topsSwapEq
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ (⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus ⊔ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus)) ≫ est (· ≤ ·) := by
      rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂)))) (pair (π₁ ≫ Row.length) (count π₁) ≫ minus) (pair (π₁ ≫ Row.length) (count π₂) ≫ minus))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ (⟨π₁ ≫ Row.length, count π₁⟩ ⊔ ⟨π₁ ≫ Row.length, count π₂⟩) ≫ minus) ≫ est (· ≤ ·) := by
      rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (pair (π₁ ≫ Row.length) (count π₁)) (pair (π₁ ≫ Row.length) (count π₂)) minus)
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by
      rel_step [] (pairSup (π₁ ≫ Row.length) (count π₁) (count π₂))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by rel_step [] faceTest
  _ = Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ ⟨π₁ ≫ Row.length, (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by rel_step [] (pairIdFoldAll (∋ ≫ face) face)
  _ = Λ (⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, ⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by
      rel_step [] (pairIdPairFst (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) Row.length (count π₁ ⊔ count π₂))
  _ = ⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by
      rel_step [est] (lamMinusEst (dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length) (pair 𝟙 (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ (count π₁ ⊔ count π₂)) (simpleComp (domSimple (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)) lengthSimple)
        (by rel_step [] (lengthRange (A := Dom))) (by rel_step [] countsRange))

/-- the first common value is a face of a domino and of every domino -/
theorem firstLe : first ≤ (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) := calc
  first = common ≫ inr° ≫ elems ≫ «at» 0 := by rel_step [first] rfl
  _ ≤ common ≫ inr° ≫ elems ≫ ∋ := by rel_step [] (atZeroMem (A := Num))
  _ = (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) := by rel_step [common, has] (interMem face)

/-- there is a first common value exactly where there is a common value -/
theorem firstDom : dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) = dom first := calc
  dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) = dom (common ≫ inr° ≫ elems ≫ ∋) := by rel_step [common, has] (interMem face)
  _ = dom ((common ≫ inr° ≫ elems) ≫ dom ∋) := by
      rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (common ≫ inr° ≫ elems) ∋)
  _ = dom ((common ≫ inr° ≫ elems) ≫ dom («at» 0)) := by rel_step [] (domAtMem (A := Num))
  _ = dom first := by
      rel_step [first, dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (common ≫ inr° ≫ elems) («at» 0))

/-- the intersection fold is simple: one set per row -/
theorem commonSimple : common° ≫ common ≤ 𝟙 := calc
  common° ≫ common = ⦇inl, Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ inr⦈° ≫ ⦇inl, Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ inr⦈ := by rel_step [common] rfl
  _ ≤ 𝟙 := by rel_step [] (foldLSimple inlSimple (simpleComp (lamSimple (π₂ ≫ face ⊓ π₁ ≫ has)) inrSimple))

/-- the first common value is one value -/
theorem firstSimple : first° ≫ first ≤ 𝟙 := calc
  first° ≫ first = (common ≫ inr° ≫ elems ≫ «at» 0)° ≫ (common ≫ inr° ≫ elems ≫ «at» 0) := by rel_step [first] rfl
  _ ≤ 𝟙 := by
      rel_step [] (simpleComp commonSimple (simpleComp (le_of_eq (inrInrRecip (A := Obj.one) (B := Num.P)))
        (simpleComp elemsSimple (atSimple 0))))
/-- step 5: two common values give each other's counts, so every common value gives the same turns -/
theorem commonSame : (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ : Dom.L ⟶ Dom.L × Num)° ≫ ⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂) ≤ (count π₁ ⊔ count π₂) := calc
  (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ : Dom.L ⟶ Dom.L × Num)° ≫ ⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂) ≤ (count π₁ ⊔ count π₂) := by
      rel_step [count, hit1, face, one, zero] (foldAllCount (∋ ≫ face))

/-- the turns at the first common value are defined on every row whose length is a word -/
theorem turnsDom : dom (safe ≫ ⟨𝟙, first⟩ ≫ turnsAt) = dom (safe ≫ first) := calc
  dom (safe ≫ ⟨𝟙, first⟩ ≫ turnsAt) = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙) ≫ turnsAt) := by
      rel_step [safe] (pairIdCorefDom (Row.length (A := Dom)) first)
  _ = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙) ≫ dom turnsAt) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (pair 𝟙 first ≫ (safe × 𝟙)) turnsAt)
  _ = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙) ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁ ⊔ count π₂)) := by
      rel_step [turnsAt, est] (lamMinusEstDom (π₁ (A := Dom.L) (B := Num) ≫ Row.length (A := Dom)) (count π₁ ⊔ count π₂) (by rel_step [] (lengthRange (A := Dom))) countsRange)
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁ ⊔ count π₂)) := by rel_step [safe] (domFst (B := Num) (Row.length (A := Dom)))
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁ ⊔ count π₂)) := by rel_step [] (domIdem (π₁ (A := Dom.L) (B := Num) ≫ Row.length (A := Dom)))
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ (dom (count π₁) ⊔ dom (count π₂))) := by
      rel_step [] (Core.DistributiveAllegory.dom_sup (C := Core.RelObj) (count π₁) (count π₂))
  _ = dom (⟨𝟙, first⟩ ≫ (dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁) ⊔ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₂))) := by
      rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (dom (π₁ (A := Dom.L) (B := Num) ≫ Row.length (A := Dom))) (dom (count π₁)) (dom (count π₂)))
  _ = dom (⟨𝟙, first⟩ ≫ (dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ⊔ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₂))) := by
      rel_step [one, zero, countFst] (countCplDom (A := Dom) (B := Num) (π₁ ≫ π₁ ⊓ π₂))
  _ = dom (⟨𝟙, first⟩ ≫ (dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ⊔ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long))) := by
      rel_step [one, zero, countSnd] (countCplDom (A := Dom) (B := Num) (π₁ ≫ π₂ ⊓ π₂))
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long)) := by rel_step [] (sup_idem (dom (π₁ (A := Dom.L) (B := Num) ≫ Row.length (A := Dom))))
  _ = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙)) := by rel_step [safe] (domFst (B := Num) (Row.length (A := Dom)))
  _ = dom (safe ≫ ⟨𝟙, first⟩) := by rel_step [safe] (pairIdCorefDom (Row.length (A := Dom)) first)
  _ = dom (safe ≫ dom ⟨𝟙, first⟩) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) safe (pair 𝟙 first))
  _ = dom (safe ≫ dom first) := by rel_step [] (pairIdDom first)
  _ = dom (safe ≫ first) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) safe first)

theorem firstPairDom : dom (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ : Dom.L ⟶ Dom.L × Num) ≤ dom ⟨𝟙, first⟩ := calc
  dom (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ : Dom.L ⟶ Dom.L × Num) = dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) := by rel_step [] (pairIdDom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈))
  _ = dom first := by rel_step [] firstDom
  _ ≤ dom ⟨𝟙, first⟩ := by rel_step [] (pairIdDom first)

/-- every common value gives the same turns, so the least over them is the turns at the first -/
theorem leastFirst : safe ≫ least = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt := calc
  safe ≫ least = safe ≫ safe ≫ least := by rel_step [safe] (domIdem (Row.length (A := Dom)))
  _ = safe ≫ ⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [] leastEq
  _ = safe ≫ ⟨dom first ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [] firstDom
  _ = safe ≫ ⟨dom first ≫ Row.length, Λ (⟨𝟙, first⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by
      rel_step [] (simpleCover (count π₁ ⊔ count π₂) (by rel_step [] firstLe) firstPairDom commonSame)
  _ = safe ≫ ⟨dom first ≫ Row.length, ⟨𝟙, first⟩ ≫ Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)⟩ ≫ minus := by
      rel_step [est] (lamSimpleEst (count π₁ ⊔ count π₂) (· ≥ ·) (pairSimple 𝟙 first (by rel_step [] rfl) firstSimple))
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt := by rel_step [turnsAt] (pairIdPairFst first Row.length (Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)))

/-- spec = domino on the rows whose length is a word -/
theorem specDomino : safe ≫ spec = safe ≫ domino := calc
  safe ≫ spec = safe ≫ least ≫ inr ⊔ safe ≫ (𝟙 - dom least) ≫ ⊤ ≫ inl := by
      rel_step [spec] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) safe (least ≫ inr (A := Obj.one) (B := Cnt)) ((𝟙 - dom least) ≫ ⊤ ≫ inl (A := Obj.one) (B := Cnt)))
  _ = safe ≫ least ≫ inr ⊔ safe ≫ (𝟙 - dom (safe ≫ least)) ≫ ⊤ ≫ inl := by rel_step [safe] (corefComplDom Row.length least)
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ safe ≫ (𝟙 - dom (safe ≫ ⟨𝟙, first⟩ ≫ turnsAt)) ≫ ⊤ ≫ inl := by
      rel_step [] leastFirst
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ safe ≫ (𝟙 - dom (safe ≫ first)) ≫ ⊤ ≫ inl := by rel_step [] turnsDom
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ safe ≫ (𝟙 - dom first) ≫ ⊤ ≫ inl := by
      rel_step [safe] (corefComplDom Row.length first)
  _ = safe ≫ domino := by
      rel_step [domino] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) safe (pair 𝟙 first ≫ turnsAt ≫ inr (A := Obj.one) (B := Cnt)) ((𝟙 - dom first) ≫ ⊤ ≫ inl (A := Obj.one) (B := Cnt)))

end Rel.Programs.Domino
