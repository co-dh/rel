import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean
import Rel.Programs.Aop.A4_2
import Rel.Programs.Aop.A5_1
import Rel.Programs.Aop.A5_2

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
/-- a domino left as it is, tagged with no turn: (d, 0) -/
def stay : Dom ⟶ Dom × Cnt := ⟨𝟙, ⊤ ≫ zero⟩
/-- a domino turned over, tagged with one turn: (swap d, 1) -/
def turn : Dom ⟶ Dom × Cnt := ⟨swap, ⊤ ≫ one⟩
/-- rot ≜ 𝟙 ⊔ swap, each choice tagged with its turn count -/
def rot : Dom ⟶ Dom × Cnt := stay ⊔ turn
/-- a list to v when the set of its members is {v}: setify τ° (no empty list) -/
def same : Num.L ⟶ Num := setify ≫ τ°
/-- the turned rows whose tops, or whose bottoms, are all one value -/
def equal : (Dom × Cnt).L ⟶ (Dom × Cnt).L := dom (L (π₁ ≫ π₁) ≫ same) ⊔ dom (L (π₁ ≫ π₂) ≫ same)
/-- the number of turns -/
def turns : (Dom × Cnt).L ⟶ Cnt := L π₂ ≫ sum
/-- the least turns of an equal row -/
def least : Dom.L ⟶ Cnt := Λ (L rot ≫ equal ≫ turns) ≫ est (· ≤ ·)
/-- The specification: the least turns, inl when no row is equal. -/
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

/-- the faces of a domino -/
def face : Dom ⟶ Num := π₁ ⊔ π₂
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
/-- q's =/: broadcast, (xs, v) to [(x, v) | x ← xs]; Knapsack's cpr at Num. A loop, not a fold: its step reads v,
    which no constant seed carries. -/
def distr : Num.L × Num ⟶ (Num × Num).L :=
  ⟨⟨nil, π₂⟩, π₁⟩ ≫ loop ⟨⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ π₁
/-- q's sum v =/: f each: the f-faces equal to v, a 0/1 per domino summed at Cnt -/
def count (f : Dom ⟶ Num) : Dom.L × Num ⟶ Cnt := (L f × 𝟙) ≫ distr ≫ L hit1 ≫ sum
/-- step 3 on the program: the bottoms of the dominoes are the tops of the turned ones -/
theorem countSwap : (L swap × 𝟙) ≫ count π₁ = count π₂ := calc
  (L swap × 𝟙) ≫ count π₁ = (L swap × 𝟙) ≫ (L π₁ × 𝟙) ≫ distr ≫ L hit1 ≫ sum := by rel_step [count] rfl
  _ = ((L swap ≫ L π₁) × (𝟙 ≫ 𝟙)) ≫ distr ≫ L hit1 ≫ sum := by
      rel_step [] (prodComp (E := Num) (P := Num) (Q := Num) (L swap) (L π₁) 𝟙 𝟙)
  _ = (L (swap ≫ π₁) × 𝟙) ≫ distr ≫ L hit1 ≫ sum := by rel_step [] (Core.listRelator.map_comp swap π₁)
  _ = (L (dom π₁ ≫ π₂) × 𝟙) ≫ distr ≫ L hit1 ≫ sum := by rel_step [swap] (pairOutl (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = (L π₂ × 𝟙) ≫ distr ≫ L hit1 ≫ sum := by rel_step [] (outlEntire (A := Num) (B := Num))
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
    _ = f ≫ 𝟙 ⊓ f ≫ R ≫ R° := by rel_step [] (simpleCompInf hf 𝟙 (R ≫ R°))
    _ = (𝟙 ⊓ (f ≫ R ≫ R°) ≫ f°) ≫ f := le_antisymm (by rel_step [] (Core.Rel.modular 𝟙 f (f ≫ R ≫ R°))) (by rel_step [] (Core.Allegory.inf_comp_simple_le (C := Core.RelObj) hf 𝟙 (f ≫ R ≫ R°)))
    _ = (𝟙 ⊓ (f ≫ R) ≫ (f ≫ R)°) ≫ f := by rel_step [] rfl
    _ = dom ((f ≫ R) ⊓ (f ≫ R)) ≫ f := by rel_step [] (domInter (f ≫ R) (f ≫ R))
    _ = dom (f ≫ R) ≫ f := by rel_step [] (inf_idem (f ≫ R))

/-- turning the faces of each choice keeps a row equal: it swaps which of the two tests holds -/
theorem equalSwap : L (swap × 𝟙) ≫ equal = equal ≫ L (swap × 𝟙) := calc
  L (swap × 𝟙) ≫ equal = L (swap × 𝟙) ≫ (dom (L (π₁ ≫ π₁) ≫ same) ⊔ dom (L (π₁ ≫ π₂) ≫ same)) := by rel_step [equal] rfl
  _ = L (swap × 𝟙) ≫ dom (L (π₁ ≫ π₁) ≫ same) ⊔ L (swap × 𝟙) ≫ dom (L (π₁ ≫ π₂) ≫ same) := by
      rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (L (swap × 𝟙)) (dom (L ((π₁ (A := Dom) (B := Num)) ≫ π₁) ≫ same)) (dom (L ((π₁ (A := Dom) (B := Num)) ≫ π₂) ≫ same)))
  _ = dom (L (swap × 𝟙) ≫ L (π₁ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) ⊔ L (swap × 𝟙) ≫ dom (L (π₁ ≫ π₂) ≫ same) := by
      rel_step [] (simpleDomComp (f := L (swap × 𝟙)) (L ((π₁ (A := Dom) (B := Num)) ≫ π₁) ≫ same) (Rel.Programs.Aop.mapIsMapSimple (prodSimple swapSimple (by rel_step [] rfl))))
  _ = dom (L (swap × 𝟙) ≫ L (π₁ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (swap × 𝟙) ≫ L (π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (simpleDomComp (f := L (swap × 𝟙)) (L ((π₁ (A := Dom) (B := Num)) ≫ π₂) ≫ same) (Rel.Programs.Aop.mapIsMapSimple (prodSimple swapSimple (by rel_step [] rfl))))
  _ = dom (L ((swap × 𝟙) ≫ π₁ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (swap × 𝟙) ≫ L (π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (Core.listRelator.map_comp (swap × 𝟙) ((π₁ (A := Dom) (B := Num)) ≫ π₁))
  _ = dom (L ((swap × 𝟙) ≫ π₁ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L ((swap × 𝟙) ≫ π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (Core.listRelator.map_comp (swap × 𝟙) ((π₁ (A := Dom) (B := Num)) ≫ π₂))
  _ = dom (L (π₁ ≫ swap ≫ π₁) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (π₁ ≫ swap ≫ π₂) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (prodCompFstEntire swap (domId (A := Num)))
  _ = dom (L (π₁ ≫ dom π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (π₁ ≫ swap ≫ π₂) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [swap] (pairOutl (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = dom (L (π₁ ≫ dom π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (π₁ ≫ dom π₂ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [swap] (pairOutr (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = dom (L (π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (π₁ ≫ dom π₂ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (outlEntire (A := Num) (B := Num))
  _ = dom (L (π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (π₁ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (outrEntire (A := Num) (B := Num))
  _ = dom (L (π₁ ≫ π₁) ≫ same) ≫ L (swap × 𝟙) ⊔ dom (L (π₁ ≫ π₂) ≫ same) ≫ L (swap × 𝟙) := by
      rel_step [] (sup_comm (dom (L ((π₁ (A := Dom) (B := Num)) ≫ π₂) ≫ same) ≫ L (swap × 𝟙)) (dom (L ((π₁ (A := Dom) (B := Num)) ≫ π₁) ≫ same) ≫ L (swap × 𝟙)))
  _ = (dom (L (π₁ ≫ π₁) ≫ same) ⊔ dom (L (π₁ ≫ π₂) ≫ same)) ≫ L (swap × 𝟙) := by
      rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (dom (L ((π₁ (A := Dom) (B := Num)) ≫ π₁) ≫ same)) (dom (L ((π₁ (A := Dom) (B := Num)) ≫ π₂) ≫ same)) (L (swap × 𝟙)))
  _ = equal ≫ L (swap × 𝟙) := by rel_step [equal] rfl

/-- turning the faces of each choice keeps its turn count -/
theorem turnsSwap : L (swap × 𝟙) ≫ turns = turns := calc
  L (swap × 𝟙) ≫ turns = L (swap × 𝟙) ≫ L π₂ ≫ sum := by rel_step [turns] rfl
  _ = L ((swap × 𝟙) ≫ π₂) ≫ sum := by rel_step [] (Core.listRelator.map_comp (swap × 𝟙) (π₂ (A := Dom) (B := Num)))
  _ = L (π₂ ≫ 𝟙) ≫ sum := by rel_step [] (prodCompSndEntire (C := Num) (D := Num) 𝟙 (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge))
  _ = turns := by rel_step [turns] rfl

/-- turning every domino over is entire: `dom(L swap) = L(dom swap) = L 𝟙` -/
theorem lswapEntire : dom (L swap) = 𝟙 := calc
  dom (L swap) = L (dom swap) := by rel_step [] (Rel.Programs.Aop.mapDom swap)
  _ = L 𝟙 := by rel_step [] (Rel.Programs.Aop.entireOfCompId (R := swap) (S := swap) swapSwap.ge)
  _ = 𝟙 := by rel_step [] (Core.listRelator.map_id Dom.El)

/-- step 3 on the specification: turning every domino over leaves the least turns -/
theorem leastSwap : L swap ≫ least = least := calc
  L swap ≫ least = L swap ≫ Λ (L rot ≫ equal ≫ turns) ≫ est (· ≤ ·) := by rel_step [least] rfl
  _ = Λ (L swap ≫ L rot ≫ equal ≫ turns) ≫ est (· ≤ ·) := by
      rel_step [] (lamFusion (L rot ≫ equal ≫ turns) lswapEntire (Rel.Programs.Aop.mapIsMapSimple swapSimple))
  _ = Λ (L (swap ≫ rot) ≫ equal ≫ turns) ≫ est (· ≤ ·) := by rel_step [] (Core.listRelator.map_comp swap rot)
  _ = Λ (L (rot ≫ (swap × 𝟙)) ≫ equal ≫ turns) ≫ est (· ≤ ·) := by rel_step [] rotSwap
  _ = Λ (L rot ≫ L (swap × 𝟙) ≫ equal ≫ turns) ≫ est (· ≤ ·) := by rel_step [] (Core.listRelator.map_comp rot (swap × 𝟙))
  _ = Λ (L rot ≫ equal ≫ L (swap × 𝟙) ≫ turns) ≫ est (· ≤ ·) := by rel_step [] equalSwap
  _ = Λ (L rot ≫ equal ≫ turns) ≫ est (· ≤ ·) := by rel_step [] turnsSwap
  _ = least := by rel_step [least] rfl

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
      rel_step [] (simpleCompInf (prodSimple (C := Num) (D := Num) (S := 𝟙) staySimple (by rel_step [] rfl)) (π₁ ≫ π₁ ≫ π₁) π₂)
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
      rel_step [] (simpleCompInf (prodSimple (C := Num) (D := Num) (S := 𝟙) turnSimple (by rel_step [] rfl)) (π₁ ≫ π₁ ≫ π₁) π₂)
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
/-- the rows on which no count or sum overflows: fewer than 2^63 dominoes, the rows `Row.length` has a value at -/
def safe : Dom.L ⟶ Dom.L := dom Row.length
/-- 20 and 21 equal dominoes: the program counts 20 matches and has no value at 21 -/
def y : Obj.long ⟶ Dom.L := {(0, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]),
  (1, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)])}
/-- 30 dominoes, five turned: the program counts past 20 -/
def z : Obj.long ⟶ Dom.L := {(0, [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)])}
def zDomino : Obj.long ⟶ Obj.one + Cnt := z ≫ domino
def yDomino : Obj.long ⟶ Obj.one + Cnt := y ≫ domino
def ySafe : Obj.long ⟶ Dom.L := y ≫ safe

-- the den simp set closes neither the sum, the folds nor the set rows these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.Domino.swap.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.stay.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.turn.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.rot.den`: simp leaves the run term's side with [Rel.Obj.atom, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.same.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, List.cons, List.nil, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.equal.den`: simp leaves the run term's side with [List.cons, List.nil, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.turns.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.Domino.least.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.cons, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.spec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.cons, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.face.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.has.den`: simp leaves the run term's side with [Rel.Obj.sum, Rel.Obj.set, CompleteLattice.toLattice, Prop.instCompleteLattice, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.common.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.hit1.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.distr.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Domino.count.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.Domino.first.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt, Rel.Obj.arr, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.Domino.turnsAt.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.domino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.zDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.yDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog

-- f[2 1 2 4 2 2;5 2 6 2 3 2]=2, f[3 5 1 2 3;3 6 3 3 4]=-1, f[1 1;1 1]=0, on the specification and the program
#guard prog.xSpec.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0), (3, .inl ())]
#guard prog.xDomino.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0), (3, .inl ())]
-- the program against the specification on every small row
-- the count is unbounded: 20 and 21 equal dominoes need no turn, 30 dominoes with five turned need five; safe keeps
-- every row (the specification, 2^n choices, runs only on the small rows)
#guard prog.yDomino.map Tab.toList == .ok [(0, .inr 0), (1, .inr 0)]
#guard prog.zDomino.map Tab.toList == .ok [(0, .inr 5)]
#guard (prog.ySafe.map fun t => t.toList.map Prod.fst) == .ok [0, 1]
#guard (do let a ← prog.smallSpec; let b ← prog.smallDomino; pure (a.toList == b.toList && a.toList.length == 80)) == .ok true

end Rel.Programs.Domino
