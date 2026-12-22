/-
  `⟦−⟧`: the meaning of a core term `Tm` as an arrow of `Rel(Set)` (`doc/finished/rel-denotation-design.md` §1, §2, §7.3).
  Total and structural: each node is the `T` its `Gen.*_sound` lemma proves, written with the allegory's operators
  (`≫ ° ∩ ∪ 𝟙 𝟘`, D3 = E); `μ`, `ν` are `Core.Rel.mu`, `nu`, defined for every body, so no monotonicity is assumed here.
-/
module


public import Rel.Run.Lang.Lift
public import Rel.Lang.ObjNotation
public import Rel.Run.Lang.DenAttr
public import Rel.Run.Where
public import Rel.AscOrder
public import Rel.Rep

public import Rel.Core.Fix
-- `Embed`'s `DenMemo.new` simplifies a den term by `Rel.Core.Rel.recip_union`, so a program must see its home



public import Rel.Lang.Alpha
public import Mathlib.Data.List.Forall2

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Lang

open Rel.Kernel Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- A relation argument's meaning with its objects. -/
abbrev Sem := (X Y : Obj) × _root_.Rel (Obj.El X) (Obj.El Y)

/-- What each definition means given its arguments' meanings, by its key `(c, os)` (`Tm.call`): a call reads this,
    never a body, so a pass over a term never walks into a definition (owner decision R). -/
abbrev Callee := Lean.Name → List Obj → List Sem → (A B : Obj) → _root_.Rel (Obj.El A) (Obj.El B)

/-- No definition: every call `𝟘`, as an unbound variable reads. -/
def Callee.none : Callee := fun _ _ _ _ _ => ⊥

/-- The meaning of each variable `k`, at the objects the term asks for: an arrow `A ⟶ B` of `Rel(Set)` between the
    elements of the two objects; and of each definition (`δ`), which a call's body is read under too. -/
structure Val where
  v : Nat → (A B : Obj) → _root_.Rel (Obj.El A) (Obj.El B)
  δ : Callee := Callee.none

instance : CoeFun Val (fun _ => Nat → (A B : Obj) → _root_.Rel (Obj.El A) (Obj.El B)) := ⟨Val.v⟩

@[ext] theorem Val.ext {ρ ρ' : Val} (hv : ∀ k, ρ k = ρ' k) (hδ : ρ.δ = ρ'.δ) : ρ = ρ' := by
  cases ρ; cases ρ'; congr; funext k; exact hv k

/-- No variable bound, the definitions `δ`: what a closed term (a call's body) is read under. -/
def Val.empty (δ : Callee := Callee.none) : Val := ⟨fun _ _ _ => ⊥, δ⟩

open Classical in
/-- `ρ` with the variable `k` bound to `X : A ⟶ B`. A use of `k` at other objects is ill-typed and reads `𝟘`, so
    the binder hides every outer `k`, as `Tm.fv` drops it. -/
noncomputable def Val.bind (ρ : Val) (k : Nat) {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) : Val :=
  ⟨fun j A' B' => if j = k then (if h : A = A' ∧ B = B' then h.1 ▸ h.2 ▸ X else ⊥) else ρ j A' B', ρ.δ⟩

theorem Val.bind_ne {ρ : Val} {k j : Nat} {A B : Obj} {X : _root_.Rel (Obj.El A) (Obj.El B)} (h : j ≠ k) : ρ.bind k X j = ρ j := by
  funext A' B'; simp [Val.bind, h]

theorem Val.bind_same {ρ ρ' : Val} {k : Nat} {A B : Obj} {X : _root_.Rel (Obj.El A) (Obj.El B)} : ρ.bind k X k = ρ'.bind k X k := by
  funext A' B'; simp [Val.bind]

theorem Val.bind_apply (ρ : Val) (k : Nat) {A B A' B' : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B))
    (hA : A = A') (hB : B = B') : ρ.bind k X k A' B' = hA ▸ hB ▸ X := by
  subst A'
  subst B'
  simp [Val.bind]

-- stated applied, with `ρ ≤ ρ'` pointwise: a den reads a valuation only applied, so `gcongr` meets `ρ.bind k X j A' B'`
theorem Val.bind_le {ρ ρ' : Val} {k j : Nat} {A B A' B' : Obj} {X X' : _root_.Rel (Obj.El A) (Obj.El B)}
    (hρ : ∀ j A B, ρ j A B ≤ ρ' j A B) (hX : X ≤ X') : ρ.bind k X j A' B' ≤ ρ'.bind k X' j A' B' := by
  simp only [Val.bind]
  split_ifs with hj h
  · obtain ⟨rfl, rfl⟩ := h; simpa using hX
  · exact _root_.le_refl _
  · exact hρ j A' B'

variable {A B C : Obj} {Φ Ψ : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A) (Obj.El B)} {Y : _root_.Rel (Obj.El A) (Obj.El B)}

/-! ### The named meanings: each the `T` of its node's `Gen.*_sound` lemma -/



/-- `R\S` within the universes `UB`, `UC`: the book's left division where `R` has a column (`R° ≫ ⊤`), every pair
    of the universes where it has none (`UB° ≫ ⊤ ≫ UC`). -/
abbrev ldivDen (TR : _root_.Rel (Obj.El A) (Obj.El B)) (TS : _root_.Rel (Obj.El A) (Obj.El C)) (TB : _root_.Rel (Obj.El B) (Obj.El B)) (TC : _root_.Rel (Obj.El C) (Obj.El C)) : _root_.Rel (Obj.El B) (Obj.El C) :=
  TR \ TS ⊓ ((TR° ≫ Top.top) ⊔ (TB° ≫ Top.top ≫ TC))

/-- `R/S = (S° \ R°)°` within the universes `UA`, `UB`. -/
abbrev rdivDen (TR : _root_.Rel (Obj.El A) (Obj.El C)) (TS : _root_.Rel (Obj.El B) (Obj.El C)) (TA : _root_.Rel (Obj.El A) (Obj.El A)) (TB : _root_.Rel (Obj.El B) (Obj.El B)) : _root_.Rel (Obj.El A) (Obj.El B) :=
  (ldivDen TS° TR° TB TA)°

/-- `ldivDen` at a pair: `c` is in `S` at every `a` of `R`'s column `b`, and `b` has a column or both are in the universes. -/
theorem ldivDen_iff {TR : _root_.Rel (Obj.El A) (Obj.El B)} {TS : _root_.Rel (Obj.El A) (Obj.El C)} {TB : _root_.Rel (Obj.El B) (Obj.El B)} {TC : _root_.Rel (Obj.El C) (Obj.El C)} {b : Obj.El B} {c : Obj.El C} :
    ldivDen TR TS TB TC b c ↔ (∀ a, TR a b → TS a c) ∧ ((∃ a, TR a b) ∨ ((∃ b', TB b' b) ∧ ∃ c', TC c' c)) :=
  and_congr Iff.rfl (or_congr ⟨fun ⟨a, h, _⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, h, trivial⟩⟩
    ⟨fun ⟨b', hb, c', _, hc⟩ => ⟨⟨b', hb⟩, c', hc⟩, fun ⟨⟨b', hb⟩, c', hc⟩ => ⟨b', hb, c', trivial, hc⟩⟩)

/-- `rdivDen` at a pair, the mirror of `ldivDen_iff`. -/
theorem rdivDen_iff {TR : _root_.Rel (Obj.El A) (Obj.El C)} {TS : _root_.Rel (Obj.El B) (Obj.El C)} {TA : _root_.Rel (Obj.El A) (Obj.El A)} {TB : _root_.Rel (Obj.El B) (Obj.El B)} {x : Obj.El A} {y : Obj.El B} :
    rdivDen TR TS TA TB x y ↔ (∀ c, TS y c → TR x c) ∧ ((∃ c, TS y c) ∨ ((∃ a, TA a x) ∧ ∃ b, TB b y)) :=
  ldivDen_iff.trans (and_congr Iff.rfl (or_congr Iff.rfl and_comm))

/-- A division reads its divisor only at its dividend's sources: `R \ S = R \ (dom(R) S)`, the plan's semi-join that
    runs `S` knowing its domain (`Tm.planAt`). -/
theorem ldivDen_dom {TR : _root_.Rel (Obj.El A) (Obj.El B)} {TS : _root_.Rel (Obj.El A) (Obj.El C)}
    {TB : _root_.Rel (Obj.El B) (Obj.El B)} {TC : _root_.Rel (Obj.El C) (Obj.El C)} :
    ldivDen TR ((𝟙 _ ⊓ TR ≫ TR°) ≫ TS) TB TC = ldivDen TR TS TB TC := by
  funext b c; apply propext; rw [ldivDen_iff, ldivDen_iff]
  refine and_congr ⟨fun h a ha => ?_, fun h a ha => ⟨a, ⟨rfl, b, ha, ha⟩, h a ha⟩⟩ Iff.rfl
  obtain ⟨a', ⟨rfl, -⟩, hs⟩ := h a ha; exact hs

/-- The mirror of `ldivDen_dom`: `R / S = (R ran(S)) / S`. -/
theorem rdivDen_ran {TR : _root_.Rel (Obj.El A) (Obj.El C)} {TS : _root_.Rel (Obj.El B) (Obj.El C)}
    {TA : _root_.Rel (Obj.El A) (Obj.El A)} {TB : _root_.Rel (Obj.El B) (Obj.El B)} :
    rdivDen (TR ≫ (𝟙 _ ⊓ TS° ≫ TS°°)) TS TA TB = rdivDen TR TS TA TB := by
  funext x y; apply propext; rw [rdivDen_iff, rdivDen_iff]
  refine and_congr ⟨fun h c hc => ?_, fun h c hc => ⟨c, h c hc, rfl, y, hc, hc⟩⟩ Iff.rfl
  obtain ⟨c', hr, rfl, -⟩ := h c hc; exact hr

/-- The division counit `(R / S) ≫ S ≤ R` at `S = e ≫ m`, `R = e' ≫ m' ≫ R0` with each converse
distributed over the composition, as `Tm.den` unfolds it. Pointwise, since the distributed converse is not definitionally `(e ≫ m)°` (the `∧` swaps). -/
theorem ldivDen_recip_comp_le {C Y X : Obj} {β β' α : Type} (e : _root_.Rel (Obj.El Y) β) (m : _root_.Rel β (Obj.El C))
    (e' : _root_.Rel (Obj.El X) β') (m' : _root_.Rel β' α) (R0 : _root_.Rel α (Obj.El C)) :
    (ldivDen (m° ≫ e°) (R0° ≫ m'° ≫ e'°) Eq Eq)° ≫ (e ≫ m) ≤ e' ≫ m' ≫ R0 :=
  fun a c ⟨b, hab, l, hbl, hlc⟩ => by
    obtain ⟨n, hn, l', hn2, hl'⟩ := (ldivDen_iff.1 hab).1 c ⟨l, hlc, hbl⟩; exact ⟨l', hl', n, hn2, hn⟩

/-- `R÷S = R/S ∩ (S/R)°` within the universes `UA`, `UB`: `x` to `y` when `R x` and `S y` are one image. -/
abbrev symDivDen (TA : _root_.Rel (Obj.El A) (Obj.El A)) (TB : _root_.Rel (Obj.El B) (Obj.El B)) (TR : _root_.Rel (Obj.El A) (Obj.El C)) (TS : _root_.Rel (Obj.El B) (Obj.El C)) : _root_.Rel (Obj.El A) (Obj.El B) :=
  rdivDen TR TS TA TB ⊓ (rdivDen TS TR TB TA)°

/-- The test `a ∈ TU`: the coreflexive on the points `TU` relates to something. -/
abbrev inU {α : Type} (TU : _root_.Rel α α) : _root_.Rel α α := 𝟙 α ⊓ TU ≫ TU°

theorem inU_iff {α : Type} (TU : _root_.Rel α α) (a b : α) : inU TU a b ↔ a = b ∧ ∃ v, TU a v :=
  ⟨fun ⟨h, v, hv, _⟩ => ⟨h, v, hv⟩, fun ⟨h, v, hv⟩ => ⟨h, v, hv, by subst h; exact hv⟩⟩

/-- `nil`: every source to the empty array. -/
abbrev nilDen : _root_.Rel (Obj.El A) (Obj.El (.arr B)) := graph fun _ => []

/-- `at(k)`: the element at position `k`. -/
abbrev atDen (k : Nat) : _root_.Rel (Obj.El (.arr B)) (Obj.El B) := graph (fun xs => xs[k]?) ≫ (graph some)°

theorem atDen_iff (k : Nat) (xs : Obj.El (.arr B)) (x : Obj.El B) : atDen k xs x ↔ ∃ h : k < xs.length, x = xs[k]'h :=
  (graph_recip_graph _ _ _ _).trans (List.getElem?_eq_some_iff.trans (exists_congr fun _ => eq_comm))

/-- The row `at` at `A×N ⟶ A`'s arrays: at `i64` the pair `(xs, k)` to `xs[k]` for a nonneg `k` (`atDen`), `𝟘` elsewhere. -/
def atOn (B : Obj) : (N : Obj) → _root_.Rel (Obj.El (.prod (.arr B) N)) (Obj.El B)
  | .atom .i64 => rpair (graph Prod.snd ≫ graph Int64.toInt ≫ (graph Int.ofNat)°) (graph Prod.fst) ≫
      keyOf atDen ≫ graph Prod.snd
  | _ => ⊥

theorem atOn_iff (p : Obj.El (.prod (.arr B) (.atom .i64))) (x : Obj.El B) :
    atOn B (.atom .i64) p x ↔ 0 ≤ p.2.toInt ∧ atDen p.2.toInt.toNat p.1 x := by
  constructor
  · rintro ⟨q, ⟨⟨_, rfl, _, rfl, hk⟩, hq⟩, r, ⟨hr, hat⟩, rfl⟩
    have hk : p.2.toInt = Int.ofNat q.1 := hk
    have hq : q.2 = p.1 := hq
    refine ⟨by rw [hk]; exact Int.natCast_nonneg _, ?_⟩
    rw [hk, ← hq]; exact hat
  · rintro ⟨h0, hat⟩
    exact ⟨(p.2.toInt.toNat, p.1), ⟨⟨_, rfl, _, rfl, (Int.toNat_of_nonneg h0).symm⟩, rfl⟩, (_, x), ⟨rfl, hat⟩, rfl⟩

/-- `splitAt` (`r = false`), `rsplitAt` (`r = true`): the pair `(xs, k)` to the split `(ys, zs)` of `xs = ys ++ zs` whose
    first part (from the end: second part) has length `k`; none for a negative `k` or one past the length. -/
def cutDen (r : Bool) : _root_.Rel (Obj.El (.prod (.arr B) (.atom .i64))) (Obj.El (.prod (.arr B) (.arr B))) :=
  fun p q => p.1 = q.1 ++ q.2 ∧ (((if r then q.2 else q.1).length : Nat) : Int) = p.2.toInt

/-- The rows `splitAt`, `rsplitAt` at `[B]×N ⟶ [B]×[B]`: `cutDen` at an `i64` count, `𝟘` elsewhere. -/
def splitOn (r : Bool) (B : Obj) : (N : Obj) → _root_.Rel (Obj.El (.prod (.arr B) N)) (Obj.El (.prod (.arr B) (.arr B)))
  | .atom .i64 => cutDen r
  | _ => ⊥

/-- The float order `o` (`Op.flt`, `Op.fle`) on two values of `t`: IEEE's on their `f64` words (`fval`); no pair at an
    atom holding no float. -/
abbrev fordAt (o : Rel.Kernel.Op) (t : QAtomicType) (a b : (Obj.atom t).El) : Prop :=
  ∃ x y, fval t a = some x ∧ fval t b = some y ∧ o.eval x y = .ok 1

/-- The word `R` of an answer `r` as a value of `u`'s atom (`ofBits`); none for an error and where `R` is `2^63` (the
    IEEE answer is NaN, or no value of `u`'s atom). -/
def wordOut (u : QAtomicType) (r : Except String UInt64) : Option (Obj.atom u).El :=
  r.toOption.bind fun R => if R = 0x8000000000000000 then none else some (QAtomicType.ofBits u R)

theorem wordOut_eq_some (u : QAtomicType) (r : Except String UInt64) (w : (Obj.atom u).El) :
    wordOut u r = some w ↔ ∃ R, r = .ok R ∧ R ≠ 0x8000000000000000 ∧ w = QAtomicType.ofBits u R := by
  cases r <;> simp [wordOut, Except.toOption] <;> grind

/-- The integer order `o` (`Op.lt`, `Op.le`) on two values of the ordered atom `t` stored as the number atom `r`
    (`ordNum`): `Int64`'s on the `i64` words of their values (`castWord r .i64`, q's null the least), read from any
    words that hold them (`ofBits`); no pair at an atom with no order. -/
abbrev iordAt (o : Rel.Kernel.Op) (t : QAtomicType) (a b : (Obj.atom t).El) : Prop :=
  ∃ r x y, t.ordNum = some r ∧ QAtomicType.ofBits t x = a ∧ QAtomicType.ofBits t y = b ∧
    o.eval (QAtomicType.castWord r .i64 x) (QAtomicType.castWord r .i64 y) = .ok 1

/-- `<` on the values of the atom `t`: `Int64`'s at `i64`, IEEE's at a float atom (`fordAt .flt`), the integer order
    of the stored values at every other ordered atom (`iordAt .lt`: the narrow integers, `char`, `date`,
    `datetime`), none elsewhere. -/
def ltAt : (t : QAtomicType) → (Obj.atom t).El → (Obj.atom t).El → Prop
  | .i64, a, b => a < b
  | .f32, a, b => fordAt Rel.Kernel.Op.flt .f32 a b
  | .f64, a, b => fordAt Rel.Kernel.Op.flt .f64 a b
  | t, a, b => iordAt Rel.Kernel.Op.lt t a b

/-- `≤` on the values of the atom `t`, as `ltAt`. -/
def leAt : (t : QAtomicType) → (Obj.atom t).El → (Obj.atom t).El → Prop
  | .i64, a, b => a ≤ b
  | .f32, a, b => fordAt Rel.Kernel.Op.fle .f32 a b
  | .f64, a, b => fordAt Rel.Kernel.Op.fle .f64 a b
  | t, a, b => iordAt Rel.Kernel.Op.le t a b

/-- `≤` on the universe `TU` of the atom `t`. -/
abbrev leqDen (t : QAtomicType) (TU : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t)) :=
  inU TU ≫ (leAt t : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) ≫ inU TU

theorem leqDen_iff (t : QAtomicType) (TU : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) (a b : Obj.El (.atom t)) :
    leqDen t TU a b ↔ (∃ v, TU a v) ∧ (∃ v, TU b v) ∧ leAt t a b := by
  simp only [Core.Rel.comp_apply, inU_iff]
  constructor
  · rintro ⟨_, ⟨rfl, ha⟩, _, h, rfl, hb⟩; exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩; exact ⟨a, ⟨rfl, ha⟩, b, h, rfl, hb⟩

/-- `<` on the universe `TU` of the atom `t`. -/
abbrev ltDen (t : QAtomicType) (TU : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t)) :=
  inU TU ≫ (ltAt t : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) ≫ inU TU

theorem ltDen_iff (t : QAtomicType) (TU : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) (a b : Obj.El (.atom t)) :
    ltDen t TU a b ↔ (∃ v, TU a v) ∧ (∃ v, TU b v) ∧ ltAt t a b := by
  simp only [Core.Rel.comp_apply, inU_iff]
  constructor
  · rintro ⟨_, ⟨rfl, ha⟩, _, h, rfl, hb⟩; exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩; exact ⟨a, ⟨rfl, ha⟩, b, h, rfl, hb⟩

/-- The word `Int64`'s verb `k` answers on `p`: `some` of the step when it is not the null and, for `+ - *`, not wrapped. -/
def stepOpt (k : UInt8) (p : Int64 × Int64) : Option Int64 :=
  if Ew.intStep k Alg.nul p.1 p.2 ≠ Alg.nul ∧
    (if k == Ew.add then (0 ≤ p.2 ↔ p.1 ≤ Ew.intStep k Alg.nul p.1 p.2)
     else if k == Ew.sub then (0 ≤ p.2 ↔ Ew.intStep k Alg.nul p.1 p.2 ≤ p.1)
     else if k == Ew.mul then (Ew.intStep Ew.idiv Alg.nul (Ew.intStep k Alg.nul p.1 p.2) p.1 = p.2 ∨ p.1 = 0)
     else True)
  then some (Ew.intStep k Alg.nul p.1 p.2) else none

/-- The value verb `k` itself (`Alg.arith`): `Int64`'s step, not the null and, for `+ - *`, not wrapped. -/
abbrev stepDen (k : UInt8) : _root_.Rel (Obj.El (.prod .long .long)) (Obj.El .long) :=
  graph (stepOpt k) ≫ (graph some)°

theorem stepDen_iff (k : UInt8) (p : Int64 × Int64) (w : Int64) :
    stepDen k p w ↔ w = Ew.intStep k Alg.nul p.1 p.2 ∧ w ≠ Alg.nul ∧
      (if k == Ew.add then (0 ≤ p.2 ↔ p.1 ≤ w) else if k == Ew.sub then (0 ≤ p.2 ↔ w ≤ p.1)
       else if k == Ew.mul then (Ew.intStep Ew.idiv Alg.nul w p.1 = p.2 ∨ p.1 = 0) else True) := by
  refine (graph_recip_graph _ _ _ _).trans ?_
  unfold stepOpt
  rw [Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨hc, h⟩; obtain rfl := (Option.some.inj h); exact ⟨rfl, hc⟩
  · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩

/-- `succ` on a word (owner decision L): `plus`'s step at `(u, 1)` (`stepOpt`), so the largest word has no successor
    (its `u + 1` would wrap to the null); the null word keeps its successor itself. -/
def succOpt (u : Int64) : Option Int64 := if u = Alg.nul then some Alg.nul else stepOpt Ew.add (u, 1)

/-- The row `succ` at `i64`: the graph of `succOpt`. -/
abbrev succStep : _root_.Rel (Obj.El .long) (Obj.El .long) := graph succOpt ≫ (graph some)°

theorem succStep_iff (u w : Int64) :
    succStep u w ↔ u ≠ Int64.maxValue ∧ w = Ew.intStep Ew.add Alg.nul u 1 := by
  refine (graph_recip_graph _ _ _ _).trans ?_
  unfold succOpt
  by_cases hn : u = Alg.nul
  · subst hn; simp [Ew.intStep, Ew.add]; constructor <;> (intro h; first | exact ⟨by decide, h.symm⟩ | exact h.2.symm)
  rw [if_neg hn]
  unfold stepOpt
  have hu := Int64.toInt_lt u; have hu' := Int64.le_toInt u
  have hnul : (Alg.nul : Int64).toInt = -2 ^ 63 := rfl
  have hn' : u.toInt ≠ -2 ^ 63 := fun h => hn (Int64.toInt_inj.1 (h.trans hnul.symm))
  have hs : (Ew.intStep Ew.add Alg.nul u 1).toInt = if u.toInt + 1 < 2 ^ 63 then u.toInt + 1 else -2 ^ 63 := by
    have : ¬ (u = Alg.nul ∨ (1 : Int64) = Alg.nul) := by rintro (h | h); exact hn h; exact absurd h (by decide)
    simp [Ew.intStep, Ew.add, this]; rw [Int.bmod]; split_ifs <;> omega
  have hm : u ≠ Int64.maxValue ↔ u.toInt + 1 < 2 ^ 63 := by
    rw [Ne, ← Int64.toInt_inj, show Int64.maxValue.toInt = 2 ^ 63 - 1 from rfl]; omega
  rw [hm]
  simp only [show (Ew.add == Ew.add) = true from rfl, if_true, Option.ite_none_right_eq_some, Option.some.injEq,
    Ne, ← Int64.toInt_inj, Int64.le_iff_toInt_le, hs, hnul, show (0 : Int64) ≤ 1 by decide, true_iff]
  split_ifs <;> constructor <;> intro h <;> omega

/-- `succStep` off the null word, read on integers: the successor is `u + 1`, so none past the largest word. -/
theorem succStep_toInt {u : Int64} (hu : u ≠ Alg.nul) (w : Int64) : succStep u w ↔ w.toInt = u.toInt + 1 := by
  rw [succStep_iff]
  have hn : ¬ (u = Alg.nul ∨ (1 : Int64) = Alg.nul) := by rintro (h | h); exact hu h; exact absurd h (by decide)
  have hu' := Int64.toInt_lt u; have hw := Int64.toInt_lt w; have hw' := Int64.le_toInt w; have hu'' := Int64.le_toInt u
  have hs : (Ew.intStep Ew.add Alg.nul u 1).toInt = if u.toInt + 1 < 2 ^ 63 then u.toInt + 1 else -2 ^ 63 := by
    simp [Ew.intStep, Ew.add, hn]; rw [Int.bmod]; split_ifs <;> omega
  rw [Ne, ← Int64.toInt_inj, ← Int64.toInt_inj, hs, show Int64.maxValue.toInt = 2 ^ 63 - 1 from rfl]
  split_ifs <;> omega

/-- `succ` on the universe `TU`: `u` and its successor both in it. -/
abbrev succDen (TU : _root_.Rel (Obj.El .long) (Obj.El .long)) : _root_.Rel (Obj.El .long) (Obj.El .long) :=
  inU TU ≫ succStep ≫ inU TU

theorem succDen_iff (TU : _root_.Rel (Obj.El .long) (Obj.El .long)) (u w : Obj.El .long) :
    succDen TU u w ↔ (∃ v, TU u v) ∧ (u ≠ Int64.maxValue ∧ w = Ew.intStep Ew.add Alg.nul u 1) ∧ ∃ v, TU w v := by
  simp only [Core.Rel.comp_apply, inU_iff, ← succStep_iff]
  constructor
  · rintro ⟨_, ⟨rfl, hu⟩, _, h, rfl, hw⟩; exact ⟨hu, h, hw⟩
  · rintro ⟨hu, h, hw⟩; exact ⟨u, ⟨rfl, hu⟩, _, h, rfl, hw⟩

/-- `stepAt` at a float atom: the graph of the `Option` computation of `fstep` on the operands' words. -/
abbrev fstepDen (t : QAtomicType) (k : UInt8) : _root_.Rel (Obj.El (.prod (.atom t) (.atom t))) (Obj.El (.atom t)) :=
  graph (fun p => (fval t p.1).bind fun x => (fval t p.2).bind fun y => wordOut t (fstep t k x y)) ≫ (graph some)°

/-- `max` `min` (`Ew.greater`, `Ew.lesser`) at the atom `t` read off its order (`leAt`, `ltAt`): the operand the order
    picks, `τ(≤)π₂ ∪ τ(>)π₁` (`min` the projections swapped); none at another verb or at an atom with no order. -/
def pickAt (t : QAtomicType) (k : UInt8) : _root_.Rel (Obj.El (.prod (.atom t) (.atom t))) (Obj.El (.atom t)) :=
  if k = Ew.greater then ((graph Prod.fst ≫ leAt t) ⊓ graph Prod.snd) ⊔ ((graph Prod.snd ≫ ltAt t) ⊓ graph Prod.fst)
  else if k = Ew.lesser then ((graph Prod.snd ≫ (leAt t)°) ⊓ graph Prod.fst) ⊔ ((graph Prod.fst ≫ (ltAt t)°) ⊓ graph Prod.snd)
  else ⊥

/-- `pickAt` pointwise: the operand the order picks, where the verb is `max` or `min`. -/
theorem pickAt_apply (t : QAtomicType) (k : UInt8) (p : Obj.El (.prod (.atom t) (.atom t))) (w : Obj.El (.atom t)) :
    pickAt t k p w ↔ (k = Ew.greater ∨ k = Ew.lesser) ∧
      (leAt t p.1 p.2 ∧ w = (if k = Ew.greater then p.2 else p.1) ∨ ltAt t p.2 p.1 ∧ w = (if k = Ew.greater then p.1 else p.2)) := by
  rcases p with ⟨a, b⟩
  have hgl : Ew.lesser ≠ Ew.greater := by decide
  unfold pickAt; split_ifs with h1 h2
  · subst h1; simp only [graph, Relation.Comp, flip, Pi.sup_apply, Pi.inf_apply, sup_Prop_eq, inf_Prop_eq, true_or, true_and, exists_eq_left]
    constructor <;> rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> first | exact Or.inl ⟨h, rfl⟩ | exact Or.inr ⟨h, rfl⟩
  · subst h2; simp only [graph, Relation.Comp, flip, Pi.sup_apply, Pi.inf_apply, sup_Prop_eq, inf_Prop_eq, or_true, true_and, hgl, if_false, exists_eq_left]
    constructor <;> rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> first | exact Or.inl ⟨h, rfl⟩ | exact Or.inr ⟨h, rfl⟩
  · simp [h1, h2]

/-- The value verb `k` at the atom `t`: `stepDen k` at `i64`; at a float atom `fstep` on the operands' `f64` words
    (`fval`), the word of `t` it answers, no row where that is `2^63` (the IEEE answer is NaN); at every other atom the
    order's pick (`pickAt`), the one verb an order gives without arithmetic. -/
def stepAt : (t : QAtomicType) → UInt8 → _root_.Rel (Obj.El (.prod (.atom t) (.atom t))) (Obj.El (.atom t))
  | .i64, k => stepDen k
  | .f32, k => fstepDen .f32 k
  | .f64, k => fstepDen .f64 k
  | t, k => pickAt t k

theorem fstepDen_iff (t : QAtomicType) (k : UInt8) (p : Obj.El (.prod (.atom t) (.atom t))) (w : Obj.El (.atom t)) :
    fstepDen t k p w ↔ ∃ x y r, fval t p.1 = some x ∧ fval t p.2 = some y ∧ fstep t k x y = .ok r ∧
      r ≠ 0x8000000000000000 ∧ w = QAtomicType.ofBits t r := by
  refine (graph_recip_graph _ _ _ _).trans ?_
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩; obtain ⟨r, hr, hne, rfl⟩ := (wordOut_eq_some _ _ _).1 h; exact ⟨x, y, r, hx, hy, hr, hne, rfl⟩
  · rintro ⟨x, y, r, hx, hy, hr, hne, rfl⟩; exact ⟨x, hx, y, hy, (wordOut_eq_some _ _ _).2 ⟨r, hr, hne, rfl⟩⟩

/-- The value verb `k` on the universe `TU` of the atom `t`: both inputs in `TU` (`dom(π₁ TU)`, `dom(π₂ TU)`), as
    `succDen`'s, then the step, its result in `TU`. The input test makes `(TU×TU) arith = arith` at a coreflexive
    `TU`. -/
abbrev arithDen (t : QAtomicType) (k : UInt8) (TU : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t))) : _root_.Rel (Obj.El (.prod (.atom t) (.atom t))) (Obj.El (.atom t)) :=
  (𝟙 _ ⊓ (graph Prod.fst ≫ TU) ≫ (graph Prod.fst ≫ TU)°) ≫
    ((𝟙 _ ⊓ (graph Prod.snd ≫ TU) ≫ (graph Prod.snd ≫ TU)°) ≫ (stepAt t k ≫ TU))

/-- One unfolding of `⦇e, S⦈` over `[nil, snoc]`, `μX. (nil ≫ ⊤ ≫ ran e) ∪ (snoc° ≫ (X × 𝟙) ≫ S)`: the empty array
    has the value `v` of `e`'s range, an array `xs ++ [x]` the step `S` of a value of `xs` and `x`. -/
abbrev foldStep {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V))
    (X : _root_.Rel (Obj.El (.arr E)) (Obj.El V)) : _root_.Rel (Obj.El (.arr E)) (Obj.El V) :=
  (corefl (Eq ([] : List E.El)) ≫ Top.top ≫ (𝟙 _ ⊓ Te° ≫ Top.top)) ⊔
    ((graph fun p : List E.El × E.El => p.1 ++ [p.2])° ≫ rprodMap X (𝟙 _) ≫ TS)

/-- The left fold `⦇e, S⦈` over `[nil, snoc]`: the least fixed point of `foldStep`. `foldDen_iff` reads it as a chain
    of values `ys`, its first from `e`, each the step `S` of the value before and the element, the result its last. -/
abbrev foldDen {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) : _root_.Rel (Obj.El (.arr E)) (Obj.El V) :=
  mu (foldStep Te TS)

/-- One unfolding of `fold(e, S)` over `[nil, cons]`: `μX. (nil ≫ ⊤ ≫ ran e) ∪ (cons° ≫ (𝟙 × X) ≫ S)`. -/
abbrev foldrStep {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V))
    (X : _root_.Rel (Obj.El (.arr E)) (Obj.El V)) : _root_.Rel (Obj.El (.arr E)) (Obj.El V) :=
  (corefl (Eq ([] : List E.El)) ≫ Top.top ≫ (𝟙 _ ⊓ Te° ≫ Top.top)) ⊔
    ((graph fun p : E.El × List E.El => p.1 :: p.2)° ≫ rprodMap (𝟙 _) X ≫ TS)

/-- `fold(e, S)`: the least fixed point of `foldrStep`; `foldrDen_iff` reads it as a chain of values `ys`, its last
    from `e`, each the step `S` of the element and the next value. -/
abbrev foldrDen {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) : _root_.Rel (Obj.El (.arr E)) (Obj.El V) :=
  mu (foldrStep Te TS)

theorem foldStep_mono {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) :
    Monotone (foldStep Te TS) := fun _ _ h =>
  fun _ _ hx => hx.elim Or.inl fun ⟨p, hp, q, hq, hS⟩ => Or.inr ⟨p, hp, q, ⟨h _ _ hq.1, hq.2⟩, hS⟩

theorem foldrStep_mono {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) :
    Monotone (foldrStep Te TS) := fun _ _ h =>
  fun _ _ hx => hx.elim Or.inl fun ⟨p, hp, q, hq, hS⟩ => Or.inr ⟨p, hp, q, ⟨hq.1, h _ _ hq.2⟩, hS⟩


/-- The left fold of no elements is the range of `e`. -/
theorem foldDen_empty {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) (w : V.El) :
    foldDen Te TS [] w ↔ ∃ a, Te a w := by
  refine (Iff.of_eq (congrFun (congrFun (mu_fix (foldStep_mono Te TS)).symm _) _)).trans ?_
  simp only [foldStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply, flip, Core.Rel.graph, Core.Rel.rprodMap]
  constructor
  · rintro (⟨_, ⟨-, -⟩, _, -, rfl, e, he, -⟩ | ⟨p, hp, -⟩)
    · exact ⟨e, he⟩
    · exact absurd (List.append_eq_nil_iff.1 hp.symm).2 (List.cons_ne_nil _ _)
  · rintro ⟨a, ha⟩
    exact Or.inl ⟨[], ⟨rfl, trivial⟩, w, trivial, rfl, a, ha, trivial⟩

/-- The left fold of `xs ++ [x]` is one step from the left fold of `xs`. -/
theorem foldDen_snoc {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) (xs : List E.El) (x : E.El) (w : V.El) :
    foldDen Te TS (xs ++ [x]) w ↔ ∃ u, foldDen Te TS xs u ∧ TS (u, x) w := by
  refine (Iff.of_eq (congrFun (congrFun (mu_fix (foldStep_mono Te TS)).symm _) _)).trans ?_
  simp only [foldStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, flip, Core.Rel.graph,
    Core.Rel.rprodMap]
  constructor
  · rintro (⟨_, ⟨-, h⟩, -⟩ | ⟨⟨ys, y⟩, hp, ⟨u, z⟩, ⟨hu, hz⟩, hS⟩)
    · exact absurd (List.append_eq_nil_iff.1 h.symm).2 (List.cons_ne_nil _ _)
    · obtain ⟨rfl, h⟩ := List.append_inj' hp rfl
      obtain rfl := (List.cons.inj h).1
      obtain rfl := hz
      exact ⟨u, hu, hS⟩
  · rintro ⟨u, hu, hS⟩
    exact Or.inr ⟨(xs, x), rfl, (u, x), ⟨hu, rfl⟩, hS⟩

/-- The right fold of no elements is the range of `e`. -/
theorem foldrDen_empty {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) (w : V.El) :
    foldrDen Te TS [] w ↔ ∃ a, Te a w := by
  refine (Iff.of_eq (congrFun (congrFun (mu_fix (foldrStep_mono Te TS)).symm _) _)).trans ?_
  simp only [foldrStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply, flip, Core.Rel.graph, Core.Rel.rprodMap]
  constructor
  · rintro (⟨_, ⟨-, -⟩, _, -, rfl, e, he, -⟩ | ⟨p, hp, -⟩)
    · exact ⟨e, he⟩
    · exact absurd hp.symm (List.cons_ne_nil _ _)
  · rintro ⟨a, ha⟩
    exact Or.inl ⟨[], ⟨rfl, trivial⟩, w, trivial, rfl, a, ha, trivial⟩

/-- The right fold of `x :: xs` is one step from `x` and the right fold of `xs`. -/
theorem foldrDen_cons {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) (x : E.El) (xs : List E.El) (w : V.El) :
    foldrDen Te TS (x :: xs) w ↔ ∃ u, foldrDen Te TS xs u ∧ TS (x, u) w := by
  refine (Iff.of_eq (congrFun (congrFun (mu_fix (foldrStep_mono Te TS)).symm _) _)).trans ?_
  simp only [foldrStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, flip, Core.Rel.graph,
    Core.Rel.rprodMap]
  constructor
  · rintro (⟨_, ⟨-, h⟩, -⟩ | ⟨⟨y, ys⟩, hp, ⟨z, u⟩, ⟨hz, hu⟩, hS⟩)
    · exact absurd h.symm (List.cons_ne_nil _ _)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hp
      obtain rfl := hz
      exact ⟨u, hu, hS⟩
  · rintro ⟨u, hu, hS⟩
    exact Or.inr ⟨(x, xs), rfl, (x, u), ⟨rfl, hu⟩, hS⟩

/-- A chain of values for `xs ++ [x]` is one for `xs` and a step (the chain form of `foldDen_snoc`). -/
theorem foldChain_snoc {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) (xs : List E.El) (x : E.El) (w : V.El) :
    (∃ ys : List V.El, ∃ hy : ys.length = (xs ++ [x]).length + 1,
      (∃ a, Te a (ys[0]'(by omega))) ∧
      (∀ t (ht : t < (xs ++ [x]).length), TS (ys[t]'(by omega), (xs ++ [x])[t]'ht) (ys[t + 1]'(by omega))) ∧
      w = ys[(xs ++ [x]).length]'(by omega)) ↔
    ∃ u, (∃ ys : List V.El, ∃ hy : ys.length = xs.length + 1,
      (∃ a, Te a (ys[0]'(by omega))) ∧
      (∀ t (ht : t < xs.length), TS (ys[t]'(by omega), xs[t]'ht) (ys[t + 1]'(by omega))) ∧
      u = ys[xs.length]'(by omega)) ∧ TS (u, x) w := by
  constructor
  · rintro ⟨ys, hy, ⟨a, ha⟩, hs, rfl⟩
    simp only [List.length_append, List.length_singleton] at hy
    refine ⟨ys[xs.length]'(by omega), ⟨ys.take (xs.length + 1), by simp; omega, ⟨a, by simpa using ha⟩,
      fun t ht => ?_, by simp⟩, ?_⟩
    · have := hs t (by simp; omega)
      simpa [List.getElem_append_left ht, List.getElem_take] using this
    · have := hs xs.length (by simp)
      simpa using this
  · rintro ⟨u, ⟨ys, hy, ⟨a, ha⟩, hs, rfl⟩, hS⟩
    refine ⟨ys ++ [w], by simp [hy], ⟨a, by rw [List.getElem_append_left (by omega)]; exact ha⟩, fun t ht => ?_,
      by simp [hy]⟩
    simp only [List.length_append, List.length_singleton] at ht
    by_cases ht' : t < xs.length
    · have := hs t ht'
      simpa [List.getElem_append_left ht', List.getElem_append_left (show t < ys.length by omega),
        List.getElem_append_left (show t + 1 < ys.length by omega)] using this
    · obtain rfl : t = xs.length := by omega
      simpa [List.getElem_append_left (show xs.length < ys.length by omega), hy] using hS

/-- `foldDen` pointwise: a chain of values `ys`, its first from `e`, each the step `S` of the value before and the
    element (`(acc, x)`, index 0 first), the result its last. -/
theorem foldDen_iff {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) (xs : List E.El) (w : V.El) :
    foldDen Te TS xs w ↔ ∃ ys : List V.El, ∃ hy : ys.length = xs.length + 1,
      (∃ a, Te a (ys[0]'(by omega))) ∧
      (∀ t (ht : t < xs.length), TS (ys[t]'(by omega), xs[t]'ht) (ys[t + 1]'(by omega))) ∧
      w = ys[xs.length]'(by omega) := by
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n := ⟨_, rfl⟩
  induction n generalizing xs w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [foldDen_empty]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨[w], rfl, ⟨a, ha⟩, fun _ ht => absurd ht (Nat.not_lt_zero _), rfl⟩
    · rintro ⟨ys, hy, ⟨a, ha⟩, -, rfl⟩
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hy
      exact ⟨a, ha⟩
  | succ n ih =>
    obtain ⟨xs', x, rfl⟩ : ∃ xs' x, xs = xs' ++ [x] := by
      obtain h | ⟨xs', x, h⟩ := List.eq_nil_or_concat xs
      · simp [h] at hn
      · exact ⟨xs', x, by simpa using h⟩
    rw [foldDen_snoc, foldChain_snoc]
    exact exists_congr fun u => and_congr_left' (ih xs' u (by simpa using hn))

/-- A chain of values for `x :: xs` is one for `xs` and a step (the chain form of `foldrDen_cons`). -/
theorem foldrChain_cons {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) (x : E.El) (xs : List E.El) (w : V.El) :
    (∃ ys : List V.El, ∃ hy : ys.length = (x :: xs).length + 1,
      (∃ a, Te a (ys[(x :: xs).length]'(by omega))) ∧
      (∀ t (ht : t < (x :: xs).length), TS ((x :: xs)[t]'ht, ys[t + 1]'(by omega)) (ys[t]'(by omega))) ∧
      w = ys[0]'(by omega)) ↔
    ∃ u, (∃ ys : List V.El, ∃ hy : ys.length = xs.length + 1,
      (∃ a, Te a (ys[xs.length]'(by omega))) ∧
      (∀ t (ht : t < xs.length), TS (xs[t]'ht, ys[t + 1]'(by omega)) (ys[t]'(by omega))) ∧
      u = ys[0]'(by omega)) ∧ TS (x, u) w := by
  constructor
  · rintro ⟨_ | ⟨y, ys⟩, hy, ⟨a, ha⟩, hs, rfl⟩
    · simp at hy
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hy
      exact ⟨ys[0]'(by omega), ⟨ys, hy, ⟨a, by simpa using ha⟩, fun t ht => hs (t + 1) (Nat.succ_lt_succ ht), rfl⟩,
        hs 0 (Nat.zero_lt_succ _)⟩
  · rintro ⟨u, ⟨ys, hy, ⟨a, ha⟩, hs, rfl⟩, hS⟩
    refine ⟨w :: ys, by simp [hy], ⟨a, by simpa using ha⟩, fun t ht => ?_, rfl⟩
    cases t with
    | zero => simpa using hS
    | succ t => simpa using hs t (by simpa using ht)

/-- `foldrDen` pointwise: a chain of values `ys`, its last from `e`, each the step `S` of the element and the next
    value, the result its first. -/
theorem foldrDen_iff {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) (xs : List E.El) (w : V.El) :
    foldrDen Te TS xs w ↔ ∃ ys : List V.El, ∃ hy : ys.length = xs.length + 1,
      (∃ a, Te a (ys[xs.length]'(by omega))) ∧
      (∀ t (ht : t < xs.length), TS (xs[t]'ht, ys[t + 1]'(by omega)) (ys[t]'(by omega))) ∧
      w = ys[0]'(by omega) := by
  induction xs generalizing w with
  | nil =>
    rw [foldrDen_empty]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨[w], rfl, ⟨a, ha⟩, fun _ ht => absurd ht (Nat.not_lt_zero _), rfl⟩
    · rintro ⟨ys, hy, ⟨a, ha⟩, -, rfl⟩
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hy
      exact ⟨a, ha⟩
  | cons x xs ih =>
    rw [foldrDen_cons, foldrChain_cons]
    exact exists_congr fun u => and_congr_left' (ih u)


/-- `fold(e, S)` given a family: at the key `i`, the left fold whose start is the fibre of `e` at `i` and whose step
    is `S` at `i`, keeping the key. -/
abbrev foldIDen {I E V : Obj} (Te : _root_.Rel (Obj.El I) (Obj.El (.prod V V))) (TS : _root_.Rel (Obj.El (.prod (.prod I V) E)) (Obj.El (.prod I V))) :
    _root_.Rel (Obj.El (.prod I (.arr E))) (Obj.El V) :=
  ((graph Prod.fst ≫ (graph Prod.fst)°) ⊓
    (graph Prod.snd ≫ foldDen (E := E) (V := .prod I V)
      (𝟙 _ ⊓ (rpair (𝟙 _) (Te ≫ graph Prod.snd))° ≫ (rpair (𝟙 _) (Te ≫ graph Prod.snd))°°)
      (TS ⊓ (graph Prod.fst ≫ graph Prod.fst ≫ (graph Prod.fst)°)))) ≫ graph Prod.snd

/-- `foldIDen` is one `foldDen` on the carrier `I×V`: start `ran⟨𝟙, Te ≫ π₂⟩`, step `TS` met with
    `π₁ ≫ π₁ ≫ π₁°` (the step keeps the index), its result's index met with the key's, then `π₂`; at a pair it is the
    `foldDen` of the family at the key. -/
theorem foldIDen_iff {I E V : Obj} (Te : _root_.Rel (Obj.El I) (Obj.El (.prod V V))) (TS : _root_.Rel (Obj.El (.prod (.prod I V) E)) (Obj.El (.prod I V))) (p : Obj.El (.prod I (.arr E))) (w : Obj.El V) :
    foldIDen Te TS p w ↔ foldDen (fun a b => Te p.1 (a, b)) (fun q v => TS ((p.1, q.1), q.2) (p.1, v)) p.2 w := by
  simp only [foldIDen, flip, Core.Rel.graph]
  constructor
  · rintro ⟨q, ⟨⟨i, rfl, hq⟩, xs, rfl, hF⟩, rfl⟩
    obtain ⟨zs, hz, ⟨_, rfl, j, ⟨rfl, b, hb, hb2⟩, -, -⟩, hS, rfl⟩ := (foldDen_iff _ _ _ _).1 hF
    -- the step keeps the index, so every value of the chain carries the seed's, which the result's is the key's
    have hz0 : ∀ t (ht : t < zs.length), zs[t].1 = zs[0].1 := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        obtain ⟨-, _, rfl, _, rfl, he⟩ := hS t (by omega)
        exact he.symm.trans (ih (by omega))
    have hidx : ∀ t (ht : t < zs.length), zs[t].1 = p.1 := fun t ht =>
      (hz0 t ht).trans ((hz0 p.2.length (by omega)).symm.trans hq.symm)
    refine (foldDen_iff _ _ _ _).2 ⟨zs.map Prod.snd, by simp [hz], ⟨b.1, ?_⟩, fun t ht => ?_, by simp⟩
    · have e := hidx 0 (by omega)
      have hb2' : zs[0].snd = b.snd := hb2
      simp only [List.getElem_map, hb2', ← e]
      exact hb
    · obtain ⟨h, -⟩ := hS t ht
      have h1 : ((p.1, zs[t + 1].2) : (I.prod V).El) = zs[t + 1] := Prod.ext (hidx (t + 1) (by omega)).symm rfl
      have h0 : ((p.1, zs[t].2) : (I.prod V).El) = zs[t] := Prod.ext (hidx t (by omega)).symm rfl
      simp only [List.getElem_map]
      rw [h1, h0]
      exact h
  · intro h
    obtain ⟨ys, hy, ⟨a, ha⟩, hS, rfl⟩ := (foldDen_iff _ _ _ _).1 h
    refine ⟨(p.1, ys[p.2.length]), ⟨⟨_, rfl, rfl⟩, _, rfl, (foldDen_iff _ _ _ _).2 ⟨ys.map (p.1, ·), by simp [hy],
      ⟨_, rfl, p.1, ⟨?_, _, ha, ?_⟩, ?_, _, ha, ?_⟩, fun t ht => ⟨?_, _, rfl, _, rfl, ?_⟩, ?_⟩⟩, rfl⟩
    all_goals first | (simp [Core.Rel.graph]; done) | rfl | simpa using hS _ ‹_ < _›


/-- `Rᴵ`: the family `R : I ⟶ A×B` as one relation of the key and the source. -/
abbrev flatDen {I A B : Obj} (T : _root_.Rel (Obj.El I) (Obj.El (.prod A B))) : _root_.Rel (Obj.El (.prod I A)) (Obj.El B) :=
  ((graph Prod.fst ≫ T) ⊓ (graph Prod.snd ≫ (graph Prod.fst)°)) ≫ graph Prod.snd

theorem flatDen_iff {I A B : Obj} (T : _root_.Rel (Obj.El I) (Obj.El (.prod A B))) (x : Obj.El (.prod I A)) (b : Obj.El B) :
    flatDen T x b ↔ T x.1 (x.2, b) :=
  ⟨fun ⟨p, ⟨⟨_, rfl, hT⟩, _, rfl, hp⟩, hb⟩ => by obtain ⟨a, c⟩ := p; cases hp; cases hb; exact hT,
   fun h => ⟨(x.2, b), ⟨⟨_, rfl, h⟩, _, rfl, rfl⟩, rfl⟩⟩

@[gcongr] theorem flatDen_le {I A B : Obj} {T T' : _root_.Rel (Obj.El I) (Obj.El (.prod A B))} (h : T ≤ T') :
    flatDen T ≤ flatDen T' :=
  fun x b hx => (flatDen_iff T' x b).2 (h _ _ ((flatDen_iff T x b).1 hx))


/-- `∋` at lists: a list to its members. The one base-relation leaf of membership. -/
abbrev listMem (X : Type) : _root_.Rel (List X) X := fun xs x => x ∈ xs

/-- `∋`: an array to each of its elements. The leaf every power operation composes. -/
abbrev memDen : _root_.Rel (Obj.El (.arr A)) (Obj.El A) := listMem _

/-- The pair test `TQ` read at `(b, c)` as a relation `B ⟶ B`: `qtDen TQ b c ↔ TQ (b, c) (b, c)`. -/
abbrev qtDen (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) : _root_.Rel (Obj.El B) (Obj.El B) :=
  (graph Prod.fst)° ≫ (𝟙 _ ⊓ TQ) ≫ graph Prod.snd

theorem qtDen_iff (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) (b c : Obj.El B) :
    qtDen TQ b c ↔ TQ (b, c) (b, c) :=
  ⟨fun ⟨p, hp, q, ⟨hpq, hT⟩, hc⟩ => by obtain ⟨b', c'⟩ := p; cases hp; cases hpq; cases hc; exact hT,
   fun h => ⟨(b, c), rfl, _, ⟨rfl, h⟩, rfl⟩⟩

/-- `est(Q)` keeps `b` of `xs` unless some other `c` of `xs` fails `Q` at `(b, c)`: `∋ ∩ (∋° \ (𝟙 ∪ Qt°))`. -/
abbrev estDen (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) : _root_.Rel (Obj.El (.arr B)) (Obj.El B) :=
  memDen ⊓ memDen° \ (𝟙 _ ⊔ (qtDen TQ)°)

theorem estDen_iff (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) (xs : Obj.El (.arr B)) (b : Obj.El B) :
    estDen TQ xs b ↔ b ∈ xs ∧ ¬ ∃ c, c ∈ xs ∧ c ≠ b ∧ ¬ TQ (b, c) (b, c) :=
  and_congr_right fun _ => by
    simp only [ldiv_apply, flip, Function.flip_def, qtDen_iff]
    exact ⟨fun h ⟨c, hc, hne, hq⟩ => (h c hc).elim hne hq, fun h c hc => by
      by_cases e : c = b
      · exact .inl e
      · exact .inr (Classical.byContradiction fun hq => h ⟨c, hc, e, hq⟩)⟩

/-- `elems : P(B) ⟶ [B]`: a set to its ascending list, the graph of `Obj.elems` (`doc/set-type.zh.typ` §4). -/
abbrev elemsDen : _root_.Rel (Obj.El (.set B)) (Obj.El (.arr B)) := graph Obj.elems

/-- `Λ(T)` with `𝒫B` held as `[B]` (D2 = C): `a` to the one list of its image strictly ascending by `Obj.lt`, the
    order `Rel.Canon` puts a table's rows in; no list where that image has no such list. -/
def lamDen (T : _root_.Rel (Obj.El A) (Obj.El B)) : _root_.Rel (Obj.El A) (Obj.El (.arr B)) :=
  (T / memDen ⊓ (memDen / T)°) ≫ corefl (List.Pairwise B.lt)

theorem lamDen_iff (T : _root_.Rel (Obj.El A) (Obj.El B)) (a : Obj.El A) (ys : Obj.El (.arr B)) :
    lamDen T a ys ↔ ys.Pairwise B.lt ∧ ∀ b, b ∈ ys ↔ T a b :=
  ⟨fun ⟨_, ⟨h1, h2⟩, rfl, hp⟩ => ⟨hp, fun b => ⟨h1 b, h2 b⟩⟩,
   fun ⟨hp, h⟩ => ⟨_, ⟨fun b => (h b).1, fun b => (h b).2⟩, rfl, hp⟩⟩

/-- `Λ(T)` into sets, `lamDen T ≫ elemsDen°`: `a` to the one set whose members are the `T`-images of `a`. -/
theorem lamSet_iff (T : _root_.Rel (Obj.El A) (Obj.El B)) (a : Obj.El A) (s : Obj.El (.set B)) :
    (lamDen T ≫ elemsDen°) a s ↔ ∀ b, b ∈ (s : Finset B.El) ↔ T a b :=
  ⟨by rintro ⟨_, hl, rfl⟩; exact fun b => (Obj.mem_elems s b).symm.trans (((lamDen_iff T a _).1 hl).2 b),
   fun h => ⟨_, (lamDen_iff T a _).2 ⟨Obj.set_sorted s, fun b => (Obj.mem_elems s b).trans (h b)⟩, rfl⟩⟩

/-- `Λ(T)` is `T ÷ ∋` within the universes everything and the sorted arrays (companion 0.10a row 3, freyd `Λ R := R /ₛ ∋`). -/
theorem lamDen_symDiv (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen T = symDivDen (fun _ _ => True) (corefl (List.Pairwise B.lt)) T memDen ≫ corefl (List.Pairwise B.lt) := by
  funext a ys
  refine propext ((lamDen_iff T a ys).trans ⟨fun ⟨hp, h⟩ => ⟨ys, ⟨rdivDen_iff.2 ⟨fun c hc => (h c).1 hc, .inr ⟨⟨a, trivial⟩, ys, rfl, hp⟩⟩,
      rdivDen_iff.2 ⟨fun c hc => (h c).2 hc, .inr ⟨⟨ys, rfl, hp⟩, a, trivial⟩⟩⟩, rfl, hp⟩,
    fun ⟨_, ⟨h1, h2⟩, rfl, hp⟩ => ⟨hp, fun b => ⟨(rdivDen_iff.1 h1).1 b, (rdivDen_iff.1 h2).1 b⟩⟩⟩)

/-- Absorption `Λ(S) E(T) = Λ(S T)` (companion 0.10a `Λ_absorption`, the power monad's composition law), on arrays:
    the premise says `S` has an array at every point, which every relation on a declared finite object has. -/
theorem lamDen_absorb (S : _root_.Rel (Obj.El A) (Obj.El B)) (T : _root_.Rel (Obj.El B) (Obj.El C))
    (hS : ∀ a, ∃ ys, lamDen S a ys) : lamDen S ≫ lamDen (memDen ≫ T) = lamDen (S ≫ T) := by
  funext a zs
  refine propext ⟨fun ⟨ys, h1, h2⟩ => ?_, fun hh => ?_⟩
  · obtain ⟨hp, hy⟩ := (lamDen_iff S a ys).1 h1
    obtain ⟨hq, hz⟩ := (lamDen_iff (memDen ≫ T) ys zs).1 h2
    exact (lamDen_iff (S ≫ T) a zs).2 ⟨hq, fun c => (hz c).trans
      ⟨fun ⟨y, hyy, hTy⟩ => ⟨y, (hy y).1 hyy, hTy⟩, fun ⟨y, hSy, hTy⟩ => ⟨y, (hy y).2 hSy, hTy⟩⟩⟩
  · obtain ⟨ys, h1⟩ := hS a
    obtain ⟨hp, hy⟩ := (lamDen_iff S a ys).1 h1
    obtain ⟨hq, hz⟩ := (lamDen_iff (S ≫ T) a zs).1 hh
    exact ⟨ys, h1, (lamDen_iff (memDen ≫ T) ys zs).2 ⟨hq, fun c => (hz c).trans
      ⟨fun ⟨y, hSy, hTy⟩ => ⟨y, (hy y).2 hSy, hTy⟩, fun ⟨y, hyy, hTy⟩ => ⟨y, (hy y).1 hyy, hTy⟩⟩⟩⟩

/-- `F(T)`: the right fold with seed `nil` and step `(T × 𝟙) cons` (the type functor `⦇[nil, (T×𝟙)cons]⦈ʳ`); `mapDen_iff`
    reads it as two arrays of one length, related elementwise by `T`. -/
def mapDen {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) : _root_.Rel (Obj.El (.arr A)) (Obj.El (.arr B)) :=
  foldrDen (E := A) (V := .arr B) nilDen
    (Core.Rel.rprodMap T (𝟙 _) ≫ graph fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2)

theorem mapDen_iff {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) (xs : Obj.El (.arr A)) (ys : Obj.El (.arr B)) :
    mapDen T xs ys ↔ ys.length = xs.length ∧ ∀ t (ht : t < xs.length) (ht' : t < ys.length), T (xs[t]'ht) (ys[t]'ht') := by
  induction xs generalizing ys with
  | nil =>
    unfold mapDen
    rw [foldrDen_empty]
    simp [Core.Rel.graph]
  | cons x xs ih =>
    unfold mapDen at ih ⊢
    rw [foldrDen_cons]
    simp only [Core.Rel.graph, Core.Rel.rprodMap, ih]
    constructor
    · rintro ⟨u, ⟨hl, hT⟩, ⟨y, w⟩, ⟨hy, rfl⟩, h⟩
      cases h
      refine ⟨by simp [hl], fun t ht ht' => ?_⟩
      cases t with
      | zero => exact hy
      | succ t => exact hT t (by simpa using ht) (by simpa [hl] using ht')
    · rintro ⟨hl, hT⟩
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        refine ⟨ys, ⟨by simpa using hl, fun t ht ht' => hT (t + 1) (by simpa using ht) (by simpa using ht')⟩,
          (y, ys), ⟨hT 0 (by simp) (by simp), rfl⟩, rfl⟩

/-- `dom(T) (𝟙 × ≥) dom(T)`: `(k, i)` to `(k, j)`, both in `dom(T)`, `j ≤ i` in the order `leAt t` of the position
    atom `t`; `𝟙 × ≥` is `π₁ π₁° ∩ π₂ ≥ π₂°`. -/
abbrev upToDen {K V : Obj} {t : QAtomicType} (T : _root_.Rel (Obj.El (.prod K (.atom t))) (Obj.El V)) :
    _root_.Rel (Obj.El (.prod K (.atom t))) (Obj.El (.prod K (.atom t))) :=
  (𝟙 _ ⊓ T ≫ T°) ≫ ((graph Prod.fst ≫ (graph Prod.fst)°) ⊓
    (graph Prod.snd ≫ (leAt t : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom t)))° ≫ (graph Prod.snd)°)) ≫ (𝟙 _ ⊓ T ≫ T°)

/-- A value of the atom `t` to its `f64` word (`fval`): none at an atom holding no float. -/
abbrev fwideDen (t : QAtomicType) : _root_.Rel (Obj.El (.atom t)) (Obj.El (.atom .f64)) := graph (fval t) ≫ (graph some)°
theorem fwideDen_iff (t : QAtomicType) (x : Obj.El (.atom t)) (X : Obj.El (.atom .f64)) :
    fwideDen t x X ↔ fval t x = some X := graph_recip_graph _ _ _ _

/-- `Op.fadd` of two `f64` words, not rounded. -/
abbrev faddDen : _root_.Rel (Obj.El (.prod (.atom .f64) (.atom .f64))) (Obj.El (.atom .f64)) :=
  graph (fun p : Obj.El (.prod (.atom .f64) (.atom .f64)) => Rel.Kernel.Op.fadd.eval p.1 p.2) ≫ (graph Except.ok)°
theorem faddDen_iff (p : Obj.El (.prod (.atom .f64) (.atom .f64))) (r : Obj.El (.atom .f64)) :
    faddDen p r ↔ Rel.Kernel.Op.fadd.eval p.1 p.2 = .ok r := graph_recip_graph _ _ _ _

/-- An `f64` word to the word of the atom `t` nearest it: `Op.fto t`, then the coreflexive `corefl` dropping `2^63` (a NaN),
    then the value `ofBits t` of the word. -/
abbrev froundDen (t : QAtomicType) : _root_.Rel (Obj.El (.atom .f64)) (Obj.El (.atom t)) :=
  (graph ((Rel.Kernel.Op.fto t).eval 0) ≫ (graph Except.ok)° : _root_.Rel (Obj.El (.atom .f64)) UInt64) ≫
    sdiff (𝟙 _) ((graph fun _ : Unit => (0x8000000000000000 : UInt64))° ≫ graph fun _ : Unit => 0x8000000000000000) ≫
    (graph (QAtomicType.ofBits t) : _root_.Rel UInt64 (Obj.El (.atom t)))

theorem froundDen_iff (t : QAtomicType) (r : Obj.El (.atom .f64)) (y : Obj.El (.atom t)) :
    froundDen t r y ↔ ∃ R, (Rel.Kernel.Op.fto t).eval 0 r = .ok R ∧ R ≠ 0x8000000000000000 ∧ y = QAtomicType.ofBits t R :=
  ⟨fun ⟨R, h, _, ⟨rfl, hn⟩, hy⟩ => ⟨R, (Core.Rel.graph_recip_graph _ _ _ _).1 h, fun e => hn ⟨(), e, e⟩, hy⟩,
   fun ⟨R, h, hn, hy⟩ => ⟨R, (Core.Rel.graph_recip_graph _ _ _ _).2 h, _, ⟨rfl, fun ⟨_, e, _⟩ => hn e⟩, hy⟩⟩

/-- **`⦇[0, plus]⦈` at the float atom `u`**: the left fold over pairs (carry, value) from `u`'s `0` paired with
    the `f64` word `+0` (the seed column `sumTailF` scans, read as stored), each element widened (`fwideDen`), added to the carry in
    `f64` unrounded (`faddDen`), the new carry paired with its one rounding to `u` (`froundDen`, none at a NaN); then
    the value `π₂`. So a float sum accumulates in `f64` and rounds once to `u`, every prefix being checked for a NaN. -/
abbrev fsumDen (u : QAtomicType) : _root_.Rel (Obj.El (.arr (.atom u))) (Obj.El (.atom u)) :=
  foldDen (E := .atom u) (V := .prod (.atom .f64) (.atom u))
      (graph fun _ => ((0 : UInt64), QAtomicType.ofBits u 0))
      (rpair (graph fun p : Obj.El (.prod (.prod (.atom .f64) (.atom u)) (.atom u)) => p.1.1)
          (graph Prod.snd ≫ fwideDen u) ≫ faddDen ≫ rpair (𝟙 _) (froundDen u)) ≫ graph Prod.snd

theorem fsumDen_seed (u : QAtomicType) (a b : Obj.El (.prod (.atom .f64) (.atom u))) :
    (graph fun _ => ((0 : UInt64), QAtomicType.ofBits u 0) : _root_.Rel _ (Obj.El (.prod (.atom .f64) (.atom u)))) a b ↔
      b = (0, QAtomicType.ofBits u 0) :=
  Iff.rfl

/-- `a` is in the domain of `T`: the test a row with a relation argument (`filter`, `takewhile`, `positions`, `asc`)
    applies to an element. A test, not a relation, so its body is a predicate of points by nature. -/
abbrev inDom {α β : Type} (T : _root_.Rel α β) (a : α) : Prop := ∃ b, T a b

/-- **The null of the atom `u`** (q's `0N`, `0n`; owner decision O), read off the encoding: at an integer atom the
    word below its range (`value` none), at a float atom a NaN `f64` word (exponent all ones, fraction not `0`), so
    `±∞` are values; no word is the null at any other atom. -/
def nulAt (u : QAtomicType) (x : (Obj.atom u).El) : Bool := match u.storeFmt? with
  | some (.int ..) => (QAtomicType.value u x).isNone
  -- the test `sumTailF`'s chain `[(.and, 0x7fff…), (.lt, 0x7ff0…)]` computes, so the run reads it with no bit lemma
  | some (.float ..) => (fval u x).any fun X =>
    decide (Rel.Kernel.Op.i 0x7ff0000000000000 < Rel.Kernel.Op.i (0x7fffffffffffffff &&& X))
  | none => false

/-- **`catMaybes` at the atom `u`** (owner decision O, q's aggregates skip the null): the values, each null dropped
    (`nulAt`). At `i64` it is `filter(dom(⟨𝟙, ⊤ 0⟩ plus))`, the prelude's `catMaybes` (`catDen_plus`). -/
def catDen (u : QAtomicType) : _root_.Rel (Obj.El (.arr (.atom u))) (Obj.El (.arr (.atom u))) :=
  graph fun xs => xs.filter fun x => !nulAt u x

/-- **`⦇[0, plus]⦈` at the atom `u`**, the one fold `sum` and `sums` read, each null skipped (`catDen`, owner decision
    O): then `fsumDen` at a float atom (one rule for every float atom: added in `f64`, rounded once), at any other atom
    the left fold of `stepAt u add` from the word `0` (exact at `i64`, none past a wrap). -/
def sumDen : (u : QAtomicType) → _root_.Rel (Obj.El (.arr (.atom u))) (Obj.El (.atom u))
  | .f32 => catDen .f32 ≫ fsumDen .f32
  | .f64 => catDen .f64 ≫ fsumDen .f64
  | u => catDen u ≫ foldDen (graph fun _ => QAtomicType.ofBits u 0) (stepAt u Ew.add)

/-- q's `sums` per key, `agg(dom(x) (𝟙 × ≥) dom(x), F(x) sumDen)` with `agg(R, f) = dom(R) Λ(R) f`: `(k, i)` to
    `sumDen u` of `x`'s values at `(k, j)`, `j ≤ i` ascending: none at or after a step `plus` refuses (a wrap, the
    null, a NaN); at a float atom each prefix the `f64` sum rounded once to `u`. -/
abbrev sumsDen {K : Obj} {t u : QAtomicType} (T : _root_.Rel (Obj.El (.prod K (.atom t))) (Obj.El (.atom u))) :
    _root_.Rel (Obj.El (.prod K (.atom t))) (Obj.El (.atom u)) :=
  (𝟙 _ ⊓ upToDen T ≫ (upToDen T)°) ≫ lamDen (upToDen T) ≫ mapDen T ≫ sumDen u

/-- `sums` at the position object `P` and the value object `V`: `sumsDen` where both are atoms, `𝟘` elsewhere (no
    `≤`, no `plus`). -/
def sumsAt (K : Obj) : (P V : Obj) → _root_.Rel (Obj.El (.prod K P)) (Obj.El V) → _root_.Rel (Obj.El (.prod K P)) (Obj.El V)
  | .atom _, .atom _, T => sumsDen T
  | _, _, _ => ⊥

/-- `sum` at the element object `V`: `sumDen t` where `V` is the atom `t` (q's order, index `0` up); at a product
    each component's sum, as q's `sum` of a list of tuples (`select sum a, sum b`); `𝟘` elsewhere (no `plus`). -/
def sumAt : (V : Obj) → _root_.Rel (Obj.El (.arr V)) (Obj.El V)
  | .atom t => sumDen t
  | .prod A B => Core.Rel.rpair (mapDen (graph Prod.fst) ≫ sumAt A) (mapDen (graph Prod.snd) ≫ sumAt B)
  | _ => ⊥

/-- q's group of a column `T : ℕ ⟶ C` as a relation, `distinct(T) T°`: the group `j` to the positions holding its key. -/
abbrev groupDen {C : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C)) : _root_.Rel (Obj.El .long) (Obj.El .long) :=
  distinctDen T ≫ T°

/-- `aggregate`'s meaning `⟨distinct(T), agg(distinct(T) T°, F)⟩`, `agg(R, f) = dom(R) Λ(R) f`: the group `j` to its key
beside `F` of the list of its positions, ascending. -/
abbrev byDen {C D : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C)) (F : _root_.Rel (Obj.El (.arr .long)) (Obj.El D)) :
    _root_.Rel (Obj.El .long) (Obj.El (.prod C D)) :=
  Core.Rel.rpair (distinctDen T) ((𝟙 _ ⊓ groupDen T ≫ (groupDen T)°) ≫ lamDen (groupDen T) ≫ F)

/-- `lastBy(T, V) = aggregate(T, last V)`, `last = unsnoc π₂`: each group's key beside `V` at its last position. -/
abbrev lastByDen {C D : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C)) (V : _root_.Rel (Obj.El .long) (Obj.El D)) :
    _root_.Rel (Obj.El .long) (Obj.El (.prod C D)) :=
  byDen T ((graph fun p : Obj.El (.prod (.arr .long) .long) => p.1 ++ [p.2])° ≫ graph Prod.snd ≫ V)

/-- `sumBy(T, V) = aggregate(T, L(V) sum)`: each group's key beside the sum of `V` over its positions ascending. -/
abbrev sumByDen {C D : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C)) (V : _root_.Rel (Obj.El .long) (Obj.El D)) :
    _root_.Rel (Obj.El .long) (Obj.El (.prod C D)) :=
  byDen T (mapDen V ≫ sumAt D)

/-- `groups(T) = aggregate(T, 𝟙)`, q's `group T`: each group's key beside the list of its positions ascending. -/
abbrev groupsDen {C : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C)) :
    _root_.Rel (Obj.El .long) (Obj.El (.prod C (.arr .long))) :=
  byDen T Eq

/-- `E(T) = Λ(∋ T)`: an array to the canonical list of the images of its elements. -/
abbrev EDen (T : _root_.Rel (Obj.El A) (Obj.El B)) : _root_.Rel (Obj.El (.arr A)) (Obj.El (.arr B)) := lamDen (memDen ≫ T)

/-- `front(Q)`: the canonical list of the `c` of `xs` that no `b` of `xs` beats
    strictly, `Q` read as its pair test as in `estDen`. -/
abbrev frontDen (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) : _root_.Rel (Obj.El (.arr B)) (Obj.El (.arr B)) :=
  lamDen (memDen ⊓ memDen° \ sdiff Top.top (sdiff (qtDen TQ) (qtDen TQ)°))

theorem frontDen_iff (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) (xs ys : Obj.El (.arr B)) :
    frontDen TQ xs ys ↔ ys.Pairwise B.lt ∧ ∀ c, c ∈ ys ↔ c ∈ xs ∧ ¬ ∃ b, b ∈ xs ∧ TQ (b, c) (b, c) ∧ ¬ TQ (c, b) (c, b) := by
  simp only [frontDen, lamDen_iff, flip, Function.flip_def, qtDen_iff]
  refine and_congr_right fun _ => forall_congr' fun c => iff_congr Iff.rfl (and_congr_right fun _ => ?_)
  exact ⟨fun h ⟨b, hb, h1, h2⟩ => (h b hb).2 ⟨(qtDen_iff _ _ _).2 h1, h2⟩, fun h b hb => ⟨trivial, fun h' => h ⟨b, hb, (qtDen_iff _ _ _).1 h'.1, h'.2⟩⟩⟩

/-! ### The rows of `prims` -/

/-- A row's meaning `D` of its one relation argument, read at `X ⟶ Y`; `𝟘` where the arguments are not one at
    `X ⟶ Y`, where `RowCode.unary` has no code. -/
def Sem.one {X Y A B : Obj} (D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El A) (Obj.El B)) : List Sem → _root_.Rel (Obj.El A) (Obj.El B)
  | [⟨X', Y', T⟩] => if h : X' = X ∧ Y' = Y then D (h.1 ▸ h.2 ▸ T) else ⊥
  | _ => ⊥

/-- `Sem.one` for a row of two relation arguments, read at `X ⟶ Y` and `X₂ ⟶ Y₂`. -/
def Sem.two {X Y X₂ Y₂ A B : Obj} (D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El X₂) (Obj.El Y₂) → _root_.Rel (Obj.El A) (Obj.El B)) : List Sem → _root_.Rel (Obj.El A) (Obj.El B)
  | [⟨X', Y', T⟩, ⟨X₂', Y₂', U⟩] =>
    if h : X' = X ∧ Y' = Y ∧ X₂' = X₂ ∧ Y₂' = Y₂ then D (h.1 ▸ h.2.1 ▸ T) (h.2.2.1 ▸ h.2.2.2 ▸ U) else ⊥
  | _ => ⊥

/-- The arguments `ss` bound to the variables `ks`, one for one, the first outermost (as `List.lookup` finds the
    first); every other variable `𝟘`: what a call's body is read under (`Tm.call`). -/
noncomputable def Val.args : List Nat → List Sem → Val
  | k :: ks, ⟨_, _, T⟩ :: ss => (Val.args ks ss).bind k T
  | _, _ => Val.empty

/-- Forget the proof on a non-empty list. -/
abbrev toListDen {B : Obj} : _root_.Rel (Obj.El B.L⁺) (Obj.El (.arr B)) := graph Subtype.val

/-- `bagify : [B] ⟶ Bag B` (B&dM p.256), a list to the bag of its members: `Quot.mk`, the identity on storage. -/
abbrev bagifyDen {B : Obj} : _root_.Rel (Obj.El (.arr B)) (Obj.El (.bag B)) := graph fun l => (l : Multiset B.El)

/-- A singleton or a head prepended to its non-empty tail. -/
def alphaNonEmptyEl {B : Obj} : (Obj.sum B (.prod B B.L⁺)).El → B.L⁺.El
  | .inl a => ⟨[a], List.cons_ne_nil _ _⟩
  | .inr (a, xs) => ⟨a :: xs.1, List.cons_ne_nil _ _⟩

/-- A row of `prims`: its symbol and its objects at its object variables `σ`. -/
structure RowCode where
  sym : String
  ty : List Obj → Obj × Obj

/-- The first and second object variables. -/
abbrev σ₁ (σ : List Obj) : Obj := σ.headD .long
abbrev σ₂ (σ : List Obj) : Obj := σ.getD 1 .long

/-! The rows, each named so its meaning names it. -/
namespace RowCode
def toList : RowCode := ⟨"toList", fun σ => ((σ₁ σ).L⁺, .arr (σ₁ σ))⟩
def toNonEmpty : RowCode := ⟨"toNonEmpty", fun σ => (.arr (σ₁ σ), (σ₁ σ).L⁺)⟩
def alphaNonEmpty : RowCode := ⟨"α", fun σ => (.sum (σ₁ σ) (.prod (σ₁ σ) (σ₁ σ).L⁺), (σ₁ σ).L⁺)⟩
def alphaNonEmptyConv : RowCode := ⟨"α°", fun σ => ((σ₁ σ).L⁺, .sum (σ₁ σ) (.prod (σ₁ σ) (σ₁ σ).L⁺))⟩
def tau : RowCode := ⟨"τ", fun σ => (σ₁ σ, .arr (σ₁ σ))⟩
def cons : RowCode := ⟨"cons", fun σ => (.prod (σ₁ σ) (.arr (σ₁ σ)), .arr (σ₁ σ))⟩
def map : RowCode := ⟨"L", fun σ => (.arr (σ₁ σ), .arr (σ₂ σ))⟩
def filter : RowCode := ⟨"filter", fun σ => (.arr (σ₁ σ), .arr (σ₁ σ))⟩
def takewhile : RowCode := ⟨"takewhile", fun σ => (.arr (σ₁ σ), .arr (σ₁ σ))⟩
def thinL : RowCode := ⟨"thinL", fun σ => (.arr (σ₁ σ), .arr (σ₁ σ))⟩
def merge : RowCode := ⟨"merge", fun σ => (.prod (.arr (σ₁ σ)) (.arr (σ₁ σ)), .arr (σ₁ σ))⟩
def loop : RowCode := ⟨"loop", fun σ => (.prod (σ₁ σ) (.arr (σ₂ σ)), σ₁ σ)⟩
def uncons : RowCode := ⟨"uncons", fun σ => (.arr (σ₁ σ), .prod (σ₁ σ) (.arr (σ₁ σ)))⟩
def length : RowCode := ⟨"length", fun σ => (.arr (σ₁ σ), .long)⟩
def sum : RowCode := ⟨"sum", fun σ => (.arr (σ₁ σ), σ₁ σ)⟩
def inits : RowCode := ⟨"inits", fun σ => (.arr (σ₁ σ), .arr (.arr (σ₁ σ)))⟩
def tails : RowCode := ⟨"tails", fun σ => (.arr (σ₁ σ), .arr (.arr (σ₁ σ)))⟩
def «prefix» : RowCode := ⟨"prefix", fun σ => (.arr (σ₁ σ), .arr (σ₁ σ))⟩
def suffix : RowCode := ⟨"suffix", fun σ => (.arr (σ₁ σ), .arr (σ₁ σ))⟩
def concat : RowCode := ⟨"concat", fun σ => (.arr (.arr (σ₁ σ)), .arr (σ₁ σ))⟩
def cat : RowCode := ⟨"cat", fun σ => (.prod (.arr (σ₁ σ)) (.arr (σ₁ σ)), .arr (σ₁ σ))⟩
def uncat : RowCode := ⟨"uncat", fun σ => (.arr (σ₁ σ), .prod (.arr (σ₁ σ)) (.arr (σ₁ σ)))⟩
def star : RowCode := ⟨"star", fun σ => (σ₁ σ, σ₁ σ)⟩
def zip : RowCode := ⟨"zip", fun σ => (.prod (.arr (σ₁ σ)) (.arr (σ₂ σ)), .arr (.prod (σ₁ σ) (σ₂ σ)))⟩
def snoc : RowCode := ⟨"snoc", fun σ => (.prod (.arr (σ₁ σ)) (σ₁ σ), .arr (σ₁ σ))⟩
def unsnoc : RowCode := ⟨"unsnoc", fun σ => (.arr (σ₁ σ), .prod (.arr (σ₁ σ)) (σ₁ σ))⟩
def setify : RowCode := ⟨"setify", fun σ => (.arr (σ₁ σ), .set (σ₁ σ))⟩
def positions : RowCode := ⟨"positions", fun σ => (.arr (σ₁ σ), .arr .long)⟩
def asc : RowCode := ⟨"asc", fun σ => (.long, σ₁ σ)⟩
def iasc : RowCode := ⟨"iasc", fun σ => (.long, σ₁ σ)⟩
def distinct : RowCode := ⟨"distinct", fun σ => (.long, σ₂ σ)⟩
def lastBy : RowCode := ⟨"lastBy", fun σ => (.long, .prod (σ₂ σ) (σ.getD 2 .long))⟩
def sumBy : RowCode := ⟨"sumBy", fun σ => (.long, .prod (σ₂ σ) (σ.getD 2 .long))⟩
def groups : RowCode := ⟨"groups", fun σ => (.long, .prod (σ₂ σ) (.arr .long))⟩
def sums : RowCode := ⟨"sums", fun σ => (.prod (σ₁ σ) (σ₂ σ), σ.getD 2 .long)⟩
def flat : RowCode := ⟨"flat", fun σ => (.prod (σ₁ σ) (σ₂ σ), σ.getD 2 .long)⟩
def cast : RowCode := ⟨"$", fun σ => (σ₁ σ, σ₂ σ)⟩
def ymd : RowCode := ⟨"ymd", fun σ => (.arr (σ₁ σ), σ₂ σ)⟩
def foldI : RowCode := ⟨"foldI", fun σ => (.prod (σ₁ σ) (.arr (σ.getD 2 .long)), σ₂ σ)⟩
def dom : RowCode := ⟨"dom", fun σ => (σ₁ σ, σ₁ σ)⟩
def pull : RowCode := ⟨"pull", fun σ => (σ₁ σ, σ₁ σ)⟩
def ran : RowCode := ⟨"ran", fun σ => (σ₂ σ, σ₂ σ)⟩
def nil : RowCode := ⟨"nil", fun σ => (σ₁ σ, .arr (σ₂ σ))⟩
def est : RowCode := ⟨"est", fun σ => (.arr (σ₁ σ), σ₁ σ)⟩
def front : RowCode := ⟨"front", fun σ => (.arr (σ₁ σ), .arr (σ₁ σ))⟩
def elems : RowCode := ⟨"elems", fun σ => (.set (σ₁ σ), .arr (σ₁ σ))⟩
def bagify : RowCode := ⟨"bagify", fun σ => (.arr (σ₁ σ), .bag (σ₁ σ))⟩
end RowCode

/-- `ymd` at `[char] ⟶ date`: the graph of `Db.Csv.ymd` on the text's chars (a partial function, the formula not
    copied), the day at `date`'s carrier; `𝟘` at any other objects. -/
def ymdDen : (A B : Obj) → _root_.Rel (Obj.El A) (Obj.El B)
  | .arr (.atom .char), .atom .date => graph (fun cs => (Db.Csv.ymd cs).map Int32.ofInt) ≫ (graph some)°
  | _, _ => ⊥
theorem ymdDen_iff (cs : Obj.El (.arr (.atom .char))) (d : Obj.El (.atom .date)) :
    ymdDen _ _ cs d ↔ (Db.Csv.ymd cs).map Int32.ofInt = some d := graph_recip_graph _ _ _ _

/-- `$` at `A ⟶ B`: the graph of the embedding of `A`'s atom in `B`'s (`QAtomicType.embed`), a partial function that
    never rounds; `𝟘` where a side is no atom. -/
def castDen : (A B : Obj) → _root_.Rel (Obj.El A) (Obj.El B)
  | .atom s, .atom t => graph (QAtomicType.embed s t) ≫ (graph some)°
  | _, _ => ⊥
theorem castDen_iff (s t : QAtomicType) (x : Obj.El (.atom s)) (y : Obj.El (.atom t)) :
    castDen _ _ x y ↔ QAtomicType.embed s t x = some y := graph_recip_graph _ _ _ _

/-- A float verb `o` of `floatOps`: at `F ⟶ D` for an `o` reading one operand, `o` on the value's `f64` word (`fval`);
    at `F×F ⟶ D` for one reading two, `o` on the two components' words; then the word of `D`'s atom for the answer
    (`Op.ofF64`), no row where that is `2^63` (NaN, or no value of `D`'s atom); `𝟘` at any other objects. -/
def floatDen (o : Rel.Kernel.Op) : (A B : Obj) → _root_.Rel (Obj.El A) (Obj.El B)
  | .atom t, .atom u => if o.readsAcc = false then
      graph (fun x => (fval t x).bind fun X => wordOut u ((o.eval 0 X).bind fun Y => (Rel.Kernel.Op.ofF64 u).eval 0 Y)) ≫
        (graph some)° else ⊥
  | .prod (.atom t) (.atom t'), .atom u => if o.readsAcc = true ∧ t = t' then
      graph (fun x => (fval t x.1).bind fun X => (fval t' x.2).bind fun X' =>
        wordOut u ((o.eval X X').bind fun Y => (Rel.Kernel.Op.ofF64 u).eval 0 Y)) ≫ (graph some)° else ⊥
  | _, _ => ⊥

theorem floatDen_iff₁ (o : Rel.Kernel.Op) (t u : QAtomicType) (x : Obj.El (.atom t)) (w : Obj.El (.atom u)) :
    floatDen o (.atom t) (.atom u) x w ↔ o.readsAcc = false ∧ ∃ X Y R, fval t x = some X ∧ o.eval 0 X = .ok Y ∧
      (Rel.Kernel.Op.ofF64 u).eval 0 Y = .ok R ∧ R ≠ 0x8000000000000000 ∧ w = QAtomicType.ofBits u R := by
  by_cases h : o.readsAcc = false
  · simp only [floatDen, h, if_true, true_and]
    refine (graph_recip_graph _ _ _ _).trans ?_
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨X, hX, hw⟩; obtain ⟨R, hR, hne, rfl⟩ := (wordOut_eq_some _ _ _).1 hw
      obtain ⟨Y, hY, hR'⟩ := Rel.Except.bind_eq_ok'.1 hR; exact ⟨X, Y, R, hX, hY, hR', hne, rfl⟩
    · rintro ⟨X, Y, R, hX, hY, hR, hne, rfl⟩
      exact ⟨X, hX, (wordOut_eq_some _ _ _).2 ⟨R, Rel.Except.bind_eq_ok'.2 ⟨Y, hY, hR⟩, hne, rfl⟩⟩
  · simp only [floatDen]; rw [if_neg h]; exact ⟨False.elim, fun ⟨h', _⟩ => absurd h' h⟩

theorem floatDen_iff₂ (o : Rel.Kernel.Op) (t t' u : QAtomicType) (x : Obj.El (.prod (.atom t) (.atom t')))
    (w : Obj.El (.atom u)) : floatDen o (.prod (.atom t) (.atom t')) (.atom u) x w ↔ o.readsAcc = true ∧ t = t' ∧
      ∃ X X' Y R, fval t x.1 = some X ∧ fval t' x.2 = some X' ∧ o.eval X X' = .ok Y ∧
      (Rel.Kernel.Op.ofF64 u).eval 0 Y = .ok R ∧ R ≠ 0x8000000000000000 ∧ w = QAtomicType.ofBits u R := by
  by_cases h : o.readsAcc = true ∧ t = t'
  · simp only [floatDen, h, if_true, h.1, h.2, true_and]
    refine (graph_recip_graph _ _ _ _).trans ?_
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨X, hX, X', hX', hw⟩; obtain ⟨R, hR, hne, rfl⟩ := (wordOut_eq_some _ _ _).1 hw
      obtain ⟨Y, hY, hR'⟩ := Rel.Except.bind_eq_ok'.1 hR; exact ⟨X, X', Y, R, hX, hX', hY, hR', hne, rfl⟩
    · rintro ⟨X, X', Y, R, hX, hX', hY, hR, hne, rfl⟩
      exact ⟨X, hX, X', hX', (wordOut_eq_some _ _ _).2 ⟨R, Rel.Except.bind_eq_ok'.2 ⟨Y, hY, hR⟩, hne, rfl⟩⟩
  · simp only [floatDen]; rw [if_neg h]; exact ⟨False.elim, fun ⟨a, b, _⟩ => absurd ⟨a, b⟩ h⟩

/-- The value verb `k` on two present words of `1+i64`: a word that is the null answers `Ew.intStep`'s null (unchanged
    null handling), two others `stepOpt` (owner decision L: none where the true result leaves `i64` or is the null). -/
def nulOpt (k : UInt8) (p : Int64 × Int64) : Option Int64 :=
  if p.1 = Alg.nul ∨ p.2 = Alg.nul then some (Ew.intStep k Alg.nul p.1 p.2) else stepOpt k p

/-- At `max`/`min` `nulOpt` is `Ew.intStep` everywhere: the step of two words neither the null is one of them. -/
theorem nulOpt_order {k : UInt8} (hk : k = Ew.greater ∨ k = Ew.lesser) (p : Int64 × Int64) :
    nulOpt k p = some (Ew.intStep k Alg.nul p.1 p.2) := by
  unfold nulOpt
  by_cases h1 : p.1 = Alg.nul ∨ p.2 = Alg.nul
  · rw [if_pos h1]
  rw [if_neg h1]; unfold stepOpt; apply if_pos
  obtain ⟨h1, h2⟩ := not_or.1 h1
  rcases hk with rfl | rfl <;> refine ⟨?_, by simp (config := {decide := true})⟩ <;>
    simp (config := {decide := true}) only [Ew.intStep, if_false, if_true] <;> split <;> assumption

/-- A value verb `k` at `1+i64` where it orders null (`nulVerb k = some (o, b, _)`, `Op.nulFold`): null is below every
    value, so two values give `Ew.intStep k` of them, and a null beside a value gives the value where `b` is `and`
    (`max`) and the null where it is `or` (`min`); two nulls give the null. As `maxO`/`minO` of
    `Rel/Lang/TestNullMaxMin.lean`, which compose the same cases from `inl°`, `inr°` and the atom verb. -/
def nulStep (k : UInt8) : _root_.Rel (Obj.El (.prod (.opt .long) (.opt .long))) (Obj.El (.opt .long)) :=
  match nulVerb k with
  | some (_, b, _) =>
    (rprodMap Core.Rel.inr° Core.Rel.inr° ≫ graph (nulOpt k) ≫ (graph some)° ≫ Core.Rel.inr) ⊔
    (if b = Op.and then (rprodMap Core.Rel.inr° Core.Rel.inl° ≫ graph Prod.fst ≫ Core.Rel.inr) ⊔
        (rprodMap Core.Rel.inl° Core.Rel.inr° ≫ graph Prod.snd ≫ Core.Rel.inr) ⊔
        (rprodMap Core.Rel.inl° Core.Rel.inl° ≫ graph Prod.fst ≫ Core.Rel.inl)
     else (graph Prod.fst ≫ Core.Rel.inl° ≫ Core.Rel.inl) ⊔ (graph Prod.snd ≫ Core.Rel.inl° ≫ Core.Rel.inl))
  | none => ⊥

theorem nulStep_iff (k : UInt8) (p : Obj.El (.prod (.opt .long) (.opt .long))) (w : Obj.El (.opt .long)) :
    nulStep k p w ↔ ∃ o b f, nulVerb k = some (o, b, f) ∧ match p.1, p.2 with
      | .inr x, .inr y => (nulOpt k (x, y)).map .inr = some w
      | .inr x, .inl _ | .inl _, .inr x => b = Op.and ∧ w = .inr x ∨ b ≠ Op.and ∧ w = .inl ()
      | .inl _, .inl _ => w = .inl () := by
  obtain ⟨p1, p2⟩ := p
  unfold nulStep
  cases hv : nulVerb k with
  | none => simp
  | some v =>
    obtain ⟨o, b, f⟩ := v
    by_cases hb : b = Op.and <;> rcases p1 with ⟨⟩ | x <;> rcases p2 with ⟨⟩ | y <;> rcases w with ⟨⟩ | z <;>
      simp [hb, flip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
        Core.Rel.rprodMap, and_assoc]

/-- A value verb `k` of `arithOps` at `A`: `stepAt` at an atom (`arithDen` with no universe), `𝟘` elsewhere. -/
def stepOn (k : UInt8) : (A : Obj) → _root_.Rel (Obj.El (.prod A A)) (Obj.El A)
  | .atom t => stepAt t k
  | .opt .long => nulStep k
  | _ => ⊥

/-- The row `succ` at `A`: at `i64` `succStep` (`succDen` with no universe; none at the largest word), at `nat`
    `Nat.succ` (no wrap), `𝟘` elsewhere. -/
def succOn : (A : Obj) → _root_.Rel (Obj.El A) (Obj.El A)
  | .atom .i64 => succStep
  | .atom .nat => graph Nat.succ
  | _ => ⊥

/-- The row `mix` at `A`: at `i64` each counter `u` to `Op.mixWord u`, splitmix64 there; `𝟘` elsewhere. -/
def mixOn : (A : Obj) → _root_.Rel (Obj.El A) (Obj.El A)
  | .atom .i64 => graph fun u => (Rel.Kernel.Op.mixWord u.toUInt64).toInt64
  | _ => ⊥

/-- An order test of `cmpOps` at `A`: at an atom the coreflexive on the pairs `(a, b)` with `ltAt t a b` (`s`) or
    `leAt t a b`, `𝟘` elsewhere. -/
def ordDen (s : Bool) : (A : Obj) → _root_.Rel (Obj.El (.prod A A)) (Obj.El (.prod A A))
  | .atom t => 𝟙 _ ⊓ (graph Prod.fst ≫ (if s then (ltAt t : _root_.Rel _ _) else leAt t) ≫ (graph Prod.snd)°)
  | _ => ⊥

theorem ordDen_iff (s : Bool) (t : QAtomicType) (p q : Obj.El (.prod (.atom t) (.atom t))) :
    ordDen s (.atom t) p q ↔ q = p ∧ if s then ltAt t p.1 p.2 else leAt t p.1 p.2 := by
  cases s <;> exact ⟨fun ⟨h, _, rfl, _, hR, hq⟩ => ⟨h.symm, by cases h; cases hq; exact hR⟩,
    fun ⟨h, hR⟩ => ⟨h.symm, _, rfl, _, hR, by cases h; rfl⟩⟩

/-- The row `cmpRelRow` at `A` given the universe `U`: `ltDen`/`leqDen` at an atom (IEEE's order at a float),
    elsewhere `Obj.lt` (`s`) or `Obj.lt` or `=` on `U`'s domain, the key order `asc` sorts by (lexicographic on a
    product, recursively). -/
def ordRelDen (s : Bool) : (A : Obj) → _root_.Rel (Obj.El A) (Obj.El A) → _root_.Rel (Obj.El A) (Obj.El A)
  | .atom t => fun U => if s then ltDen t U else leqDen t U
  | A => fun U => inU U ≫ (fun a b => A.lt a b ∨ (s = false ∧ a = b)) ≫ inU U

/-- A row's meaning at its object variables `σ`, given its relation arguments' meanings. -/
abbrev RowDen (c : RowCode) := (σ : List Obj) → List Sem → _root_.Rel (Obj.El (c.ty σ).1) (Obj.El (c.ty σ).2)


/-- The rows `prefix`/`suffix`: the first/second component of a splitting of `xs` (`uncat`). -/
def splitDen (s : Bool) (A : Type) : _root_.Rel (List A) (List A) :=
  (graph fun p : List A × List A => p.1 ++ p.2)° ≫ if s then graph Prod.fst else graph Prod.snd

theorem splitDen_iff (s : Bool) {A : Type} (xs ys : List A) : splitDen s A xs ys ↔ if s then ys <+: xs else ys <:+ xs := by
  cases s
  · exact ⟨fun ⟨p, h, e⟩ => ⟨p.1, by subst e; exact h.symm⟩, fun ⟨t, h⟩ => ⟨(t, ys), h.symm, rfl⟩⟩
  · exact ⟨fun ⟨p, h, e⟩ => ⟨p.2, by subst e; exact h.symm⟩, fun ⟨t, h⟩ => ⟨(ys, t), h.symm, rfl⟩⟩

/-- The row `loop` given the step `T`: the left fold of `T` over the list whose start is the pair's own first
    component, as `foldIDen` with the key as the start and the step keeping the key; `loopDen_iff` reads it pointwise. -/
abbrev loopDen {X Y : Obj} (T : _root_.Rel (Obj.El (.prod X Y)) (Obj.El X)) : _root_.Rel (Obj.El (.prod X (.arr Y))) (Obj.El X) :=
  foldIDen (graph fun x => (x, x))
    (rpair (graph fun q : (X.El × X.El) × Y.El => q.1.1) (rprodMap (graph fun q : X.El × X.El => q.2) (𝟙 _) ≫ T))

theorem loopDen_iff {X Y : Obj} (T : _root_.Rel (Obj.El (.prod X Y)) (Obj.El X)) (p : Obj.El (.prod X (.arr Y))) (c : X.El) :
    loopDen T p c ↔ ∃ g : Nat → X.El, g 0 = p.1 ∧ (∀ t (ht : t < p.2.length), T (g t, p.2[t]'ht) (g (t + 1))) ∧ c = g p.2.length := by
  rw [loopDen, foldIDen_iff]; erw [foldDen_iff]
  simp only [Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph]
  constructor
  · rintro ⟨ys, hy, ⟨a, ha⟩, hs, rfl⟩
    refine ⟨fun t => ys[t]?.getD p.1, by simpa [List.getElem?_eq_getElem (show 0 < ys.length by omega)] using (Prod.mk.inj ha).2, fun t ht => ?_, by simp [hy]⟩
    obtain ⟨-, b, ⟨hb, hb'⟩, hT⟩ := hs t ht
    obtain rfl : b = (ys[t], p.2[t]) := Prod.ext hb (hb'.symm)
    simpa [show t < ys.length by omega, show t + 1 < ys.length by omega] using hT
  · rintro ⟨g, hg0, hg, rfl⟩
    refine ⟨(List.range (p.2.length + 1)).map g, by simp, ⟨p.1, by simp [hg0]⟩, fun t ht => ⟨trivial, (g t, p.2[t]), ⟨by simp [Core.Rel.graph], rfl⟩, ?_⟩, by simp⟩
    simpa using hg t ht

/-- `length`: each list shorter than `2^63` to its count, an `Int64` (`Row.length`, `Prim.den_lengthRow`). -/
def lengthDen {E : Obj} : _root_.Rel (Obj.El (.arr E)) (Obj.El .long) :=
  Core.Rel.corefl (GT.gt (2 ^ 63) ∘ List.length) ≫ graph fun xs => Int64.ofNat xs.length

theorem lengthDen_iff {E : Obj} (xs : List E.El) (w : Int64) :
    lengthDen xs w ↔ w = Int64.ofNat xs.length ∧ xs.length < 2 ^ 63 :=
  ⟨fun ⟨_, ⟨h, hl⟩, e⟩ => by subst h; exact ⟨e, hl⟩, fun ⟨e, hl⟩ => ⟨xs, ⟨rfl, hl⟩, e⟩⟩

open Classical RowCode in
/-- Every row of `prims` with its meaning. `setify` is `Λ(∋)`. -/
def rowDens : List ((c : RowCode) × RowDen c) :=
  [⟨tau, fun _ _ => graph fun a => [a]⟩,
   ⟨cons, fun _ _ => graph fun p => p.1 :: p.2⟩,
   ⟨map, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) mapDen⟩,
   ⟨filter, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T => graph fun xs => xs.filter fun x => decide (inDom T x)⟩,
   ⟨takewhile, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T =>
      graph fun xs => xs.takeWhile fun x => decide (inDom T x)⟩,
   ⟨thinL, fun σ => Sem.one (X := .prod (σ₁ σ) (σ₁ σ)) (Y := .prod (σ₁ σ) (σ₁ σ)) fun T =>
      thinLDen fun a b => decide (T (a, b) (a, b))⟩,
   ⟨merge, fun σ => Sem.one (X := .prod (σ₁ σ) (σ₁ σ)) (Y := .prod (σ₁ σ) (σ₁ σ)) fun T =>
      graph fun p => List.merge p.1 p.2 fun a b => decide (T (a, b) (a, b))⟩,
   ⟨loop, fun σ => Sem.one (X := .prod (σ₁ σ) (σ₂ σ)) (Y := σ₁ σ) loopDen⟩,
   ⟨uncons, fun _ _ => (graph fun p => p.1 :: p.2)°⟩,
   ⟨length, fun σ _ => lengthDen (E := σ₁ σ)⟩,
   ⟨sum, fun σ _ => sumAt (σ₁ σ)⟩,
   ⟨inits, fun _ _ => graph fun xs => (List.range (xs.length + 1)).map fun k => xs.take k⟩,
   ⟨tails, fun _ _ => graph fun xs => (List.range (xs.length + 1)).map fun k => xs.drop k⟩,
   -- the prefixes of `xs` are the first components of its splittings `uncat`, the suffixes the second
   ⟨«prefix», fun σ _ => splitDen true (σ₁ σ).El⟩,
   ⟨suffix, fun σ _ => splitDen false (σ₁ σ).El⟩,
   ⟨concat, fun _ _ => graph fun xss => xss.flatten⟩,
   ⟨cat, fun _ _ => graph fun p => p.1 ++ p.2⟩,
   ⟨uncat, fun _ _ => (graph fun p => p.1 ++ p.2)°⟩,
   ⟨zip, fun _ _ => graph fun p => p.1.zip p.2⟩,
   ⟨snoc, fun _ _ => graph fun p => p.1 ++ [p.2]⟩,
   ⟨unsnoc, fun _ _ => (graph fun p => p.1 ++ [p.2])°⟩,
   ⟨setify, fun σ _ => lamDen (memDen (A := σ₁ σ)) ≫ elemsDen°⟩,
   -- dataframe §3.1's `where(dom(xs ≫ p))`: the positions of `xs` whose element is in `dom(p)`, ascending
   ⟨positions, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T =>
      graph (positionsL fun x => decide (inDom T x))⟩,
   -- q's `asc` of the set `dom P`: `j` to its `j`-th element in `Obj.lt` order
   ⟨asc, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T => ascDen (σ₁ σ) (inDom T)⟩,
   -- q's `iasc` of a column: `asc` of its pairs `(c i, i)` read at the position
   ⟨iasc, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) iascDen⟩,
   -- `firstOcc(x) x`: each first position's value, numbered in position order
   ⟨distinct, fun σ => Sem.one (X := .long) (Y := σ₂ σ) distinctDen⟩,
   -- `aggregate(c, last v)` and `aggregate(c, L(v) sum)`: q's `last v by c`, `sum v by c`
   ⟨lastBy, fun σ => Sem.two (X := .long) (Y := σ₂ σ) (X₂ := .long) (Y₂ := σ.getD 2 .long) lastByDen⟩,
   ⟨sumBy, fun σ => Sem.two (X := .long) (Y := σ₂ σ) (X₂ := .long) (Y₂ := σ.getD 2 .long) sumByDen⟩,
   -- `aggregate(c, 𝟙)`: q's `group c`
   ⟨groups, fun σ => Sem.one (X := .long) (Y := σ₂ σ) groupsDen⟩,
   ⟨sums, fun σ => Sem.one (X := .prod (σ₁ σ) (σ₂ σ)) (Y := σ.getD 2 .long) (sumsAt (σ₁ σ) (σ₂ σ) (σ.getD 2 .long))⟩,
   ⟨flat, fun σ => Sem.one (X := σ₁ σ) (Y := .prod (σ₂ σ) (σ.getD 2 .long)) flatDen⟩,
   ⟨cast, fun σ _ => castDen (σ₁ σ) (σ₂ σ)⟩,
   -- a text to the day it spells (`ymdDen`)
   ⟨ymd, fun σ _ => ymdDen (.arr (σ₁ σ)) (σ₂ σ)⟩,
   ⟨foldI, fun σ => Sem.two (X := σ₁ σ) (Y := .prod (σ₂ σ) (σ₂ σ))
      (X₂ := .prod (.prod (σ₁ σ) (σ₂ σ)) (σ.getD 2 .long)) (Y₂ := .prod (σ₁ σ) (σ₂ σ)) foldIDen⟩,
   -- the prelude's `star(R) ≜ μX : 𝟙 ∪ R X`, its body as `Tm.den` reads the definition's `μ`
   ⟨star, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T => Core.Rel.mu fun X => 𝟙 _ ⊔ T ≫ X⟩,
   ⟨dom, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T ≫ T°⟩,
   -- `pull(f, Q) = dom(f Q)`
   ⟨pull, fun σ => Sem.two (X := σ₁ σ) (Y := σ₂ σ) (X₂ := σ₂ σ) (Y₂ := σ₂ σ) fun f Q => 𝟙 _ ⊓ (f ≫ Q) ≫ (f ≫ Q)°⟩,
   ⟨ran, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T° ≫ T°°⟩,
   ⟨nil, fun _ _ => nilDen⟩,
   ⟨est, fun σ => Sem.one (X := .prod (σ₁ σ) (σ₁ σ)) (Y := .prod (σ₁ σ) (σ₁ σ)) estDen⟩,
   ⟨front, fun σ => Sem.one (X := .prod (σ₁ σ) (σ₁ σ)) (Y := .prod (σ₁ σ) (σ₁ σ)) frontDen⟩,
   ⟨elems, fun _ _ => elemsDen⟩,
   ⟨toList, fun _ _ => toListDen⟩,
   ⟨toNonEmpty, fun _ _ => toListDen°⟩,
   ⟨bagify, fun _ _ => bagifyDen⟩,
   ⟨RowCode.alphaNonEmpty, fun _ _ => graph alphaNonEmptyEl⟩,
   ⟨RowCode.alphaNonEmptyConv, fun _ _ => (graph alphaNonEmptyEl)°⟩] ++
  floatOps.map (fun (s, o, _) =>
    ⟨⟨s, fun σ => (if o.readsAcc then .prod (σ₁ σ) (σ₁ σ) else σ₁ σ, σ₂ σ)⟩, fun _ _ => floatDen o _ _⟩) ++
  arithOps.map (fun (s, k) => ⟨⟨s, fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩, fun σ _ => stepOn k (σ₁ σ)⟩) ++
  [⟨⟨"succ", fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ _ => succOn (σ₁ σ)⟩,
   ⟨⟨"mix", fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ _ => mixOn (σ₁ σ)⟩,
   ⟨⟨"at", fun σ => (.prod (.arr (σ₁ σ)) (σ₂ σ), σ₁ σ)⟩, fun σ _ => atOn (σ₁ σ) (σ₂ σ)⟩,
   ⟨⟨"splitAt", fun σ => (.prod (.arr (σ₁ σ)) (σ₂ σ), .prod (.arr (σ₁ σ)) (.arr (σ₁ σ)))⟩, fun σ _ => splitOn false (σ₁ σ) (σ₂ σ)⟩,
   ⟨⟨"rsplitAt", fun σ => (.prod (.arr (σ₁ σ)) (σ₂ σ), .prod (.arr (σ₁ σ)) (.arr (σ₁ σ)))⟩, fun σ _ => splitOn true (σ₁ σ) (σ₂ σ)⟩] ++
  cmpOps.map (fun (s, b) => ⟨⟨s, fun σ => (.prod (σ₁ σ) (σ₁ σ), .prod (σ₁ σ) (σ₁ σ))⟩, fun σ _ => ordDen b (σ₁ σ)⟩) ++
  cmpOps.map fun (_, b) => ⟨⟨ordSym b, fun σ => (σ₁ σ, σ₁ σ)⟩,
    fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) (ordRelDen b (σ₁ σ))⟩


/-- The row `r`'s meaning at `A ⟶ B` given its relation arguments' meanings, found as `Prim.run` finds its code;
    `𝟘` where it has none there. -/
def Prim.den (r : Prim) (A B : Obj) (ss : List Sem) : _root_.Rel (Obj.El A) (Obj.El B) :=
  match rowDens.find? (·.1.sym == r.sym), r.objs A B (ss.map fun s => (s.1, s.2.1)) with
  | some ⟨c, D⟩, some σ => if h : (c.ty σ).1 = A ∧ (c.ty σ).2 = B then h.1 ▸ h.2 ▸ D σ ss else ⊥
  | _, _ => ⊥

/-- Two rows with one symbol and one reading of their objects mean one relation (`Prim.den` reads only these). -/
theorem Prim.den_of_sym {r r' : Prim} {A B : Obj} {ss : List Sem} (hs : r.sym = r'.sym)
    (ho : r.objs A B (ss.map fun s => (s.1, s.2.1)) = r'.objs A B (ss.map fun s => (s.1, s.2.1))) :
    Prim.den r A B ss = Prim.den r' A B ss := by
  unfold Prim.den; rw [hs, ho]

/-! ### `⟦−⟧` -/

mutual
/-- `⟦t⟧ρ`, one clause per constructor. A row and its arguments (`prim` under `arg`s) mean the row's meaning of
    its arguments' (`Tm.argDen`). A call reads the table `ρ.δ` at its key (owner decision R), never a body: its
    entry's body under its arguments, never under the caller's `ρ` (`Callee.Has`). -/
noncomputable def Tm.den : Val → {A B : Obj} → Tm A B → _root_.Rel (Obj.El A) (Obj.El B)
  | _, _, _, .val R => rep R
  | _, _, _, .uni U => (graph U.row)° ≫ graph U.row
  | _, _, _, .zero => ⊥
  | _, _, _, .id => 𝟙 _
  | ρ, _, _, .top V => Top.top ≫ V.den ρ
  | _, _, _, .outl => graph Prod.fst
  | _, _, _, .outr => graph Prod.snd
  | ρ, _, _, .comp R S => R.den ρ ≫ S.den ρ
  | ρ, _, _, .conv R => (R.den ρ)°
  | ρ, _, _, .meet R S => R.den ρ ⊓ S.den ρ
  | ρ, _, _, .join R S => R.den ρ ⊔ S.den ρ
  | ρ, _, _, .diff R S => sdiff (R.den ρ) (S.den ρ)
  | ρ, _, _, .ldiv R S U V => ldivDen (R.den ρ) (S.den ρ) (U.den ρ) (V.den ρ)
  | ρ, _, _, .rdiv R S U V => rdivDen (R.den ρ) (S.den ρ) (U.den ρ) (V.den ρ)
  | ρ, _, _, .pair R S => rpair (R.den ρ) (S.den ρ)
  | ρ, _, _, .lam R => lamDen (R.den ρ)
  | _, _, _, .mem => memDen
  | _, _, _, .inl => Core.Rel.inl
  | _, _, _, .inr => Core.Rel.inr
  | _, _, _, .alpha F h => h ▸ F.alphaDen
  | _, A, B, .prim r => Prim.den r A B []
  | ρ, _, _, .foldr e S => foldrDen (e.den ρ) (S.den ρ)
  | ρ, _, _, .fold e S => foldDen (e.den ρ) (S.den ρ)
  | ρ, A, B, .var k => ρ k A B
  | ρ, _, _, .call c _ os => ρ.δ c os [] _ _
  | ρ, _, _, .arg f x => f.argDen ρ [⟨_, _, x.den ρ⟩]
  -- the rounds start at `⟦S⟧` and meet each with it (`Gen.nu`), so `S` bounds the greatest fixed point
  | ρ, _, _, .nu k S b => Core.Rel.nu fun X => S.den ρ ⊓ b.den (ρ.bind k X)
  | ρ, _, _, .mu k _ _ b => Core.Rel.mu fun X => b.den (ρ.bind k X)
  | ρ, _, _, .hylo k _ b => Core.Rel.mu fun X => b.den (ρ.bind k X)
  -- last, so the numbered equations above (`Tm.den.eq_24`, read by `PreludePositions`) keep their numbers
  | _, _, _, .pi R k hA hB => graph fun a => Schema.proj (V := Obj.El) Prod.fst Prod.snd R k hB (cast (congrArg Obj.El hA) a)

/-- The spine `f` of a row given the meanings `ss` of its later arguments: the row's meaning of all of them, in
    the order `compile` passes their codes; a call's entry given them (`ρ.δ`); `𝟘` where `f` is neither
    a row nor a call under `arg`s. -/
noncomputable def Tm.argDen : Val → {A B : Obj} → Tm A B → List Sem → _root_.Rel (Obj.El A) (Obj.El B)
  | _, A, B, .prim r, ss => Prim.den r A B ss
  | ρ, _, _, .call c _ os, ss => ρ.δ c os ss _ _
  | ρ, _, _, .arg f x, ss => f.argDen ρ (⟨_, _, x.den ρ⟩ :: ss)
  -- a spine's converse (`convTm` of a row with no converse row) means its meaning conversed
  | ρ, _, _, .conv R, ss => (R.argDen ρ ss)°
  | _, _, _, _, _ => ⊥
end

example (F : PF Obj true) (ρ : Val) : (Tm.alpha F rfl).den ρ = F.alphaDen := rfl

/-- The valuation at the key `i` of the families `ρ` holds over `I`: each variable `k : X ⟶ Y` the fibre at `i` of
    `ρ k : I ⟶ X×Y` (`Rel.Prog.fib`). -/
def Val.fib (ρ : Val) (I : Obj) (i : I.El) : Val := ⟨fun k X Y a b => ρ k I (.prod X Y) i (a, b), ρ.δ⟩

/-- A nonempty universe at the unit, in front of any `t` from the unit, changes nothing: `uni U` there is `𝟙`, so
    `uni U ; t` and `t` mean one relation (`calcMatch` reads a closed term up to this). -/
theorem Tm.uni_comp_den {m : USize} (U : Vals .one m) (h : 0 < m.toNat) {B : Obj} (ρ : Val) (t : Tm .one B) :
    Tm.den ρ (.comp (.uni U) t) = Tm.den ρ t := by
  funext a b; apply propext
  simp only [Tm.den, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨c, -, hc⟩
    cases a; cases c; exact hc
  · intro H
    exact ⟨a, ⟨⟨0, h⟩, trivial, rfl⟩, H⟩

/-- Any nonempty universe at the unit is `𝟙`. A pre-rule of `rel_den`, so a `⊤ e` row reads `⊤ ≫ e` before `Tm.den`
    unfolds the universe to its rows. -/
@[rel_den ↓ high] theorem Tm.uni_den {m : USize} (U : Vals .one m) (h0 : 0 < m.toNat) (ρ : Val) :
    Tm.den ρ (.uni U) = 𝟙 Obj.one.El := by
  funext a b; apply propext
  cases a; cases b
  simp only [Tm.den, Function.flip_def, Core.Rel.graph]
  exact ⟨fun _ => trivial, fun _ => ⟨⟨0, h0⟩, trivial, rfl⟩⟩

/-- A term under a cast of its type (`Tm.instObj.fixed`) means the term's meaning at objects equal to its own: the law
    the simproc `tmDenCast` reads any constructor through, its `hAB` decided by defeq. -/
theorem Tm.den_cast {A B A' B' : Obj} (ρ : Val) (t : Tm A B) (h : Tm A B = Tm A' B') (hAB : A' = A ∧ B' = B) :
    Tm.den ρ (cast h t) = cast (by rw [hAB.1, hAB.2]) (Tm.den ρ t) := by
  obtain ⟨rfl, rfl⟩ := hAB; simp only [cast_eq]

/-- `Tm.uni_comp_den` for the universe as `Tm.instObj` leaves it at objects `A` that are the unit (`hA`), under the
    cast of its type. -/
theorem Tm.uni_cast_comp_den {m : USize} (U : Vals .one m) (h0 : 0 < m.toNat) {A B : Obj} (hA : A = .one)
    (h : Tm .one .one = Tm A A) (ρ : Val) (t : Tm A B) :
    Tm.den ρ (.comp (cast h (Tm.uni U)) t) = Tm.den ρ t := by
  subst hA; exact Tm.uni_comp_den U h0 ρ t

/-- `domRow` at `A ⟶ A` given `T : A ⟶ B` means `𝟙 ∩ T T°`; its definition `⟨𝟙,R⟩π₁` means the same
    (`Tm.domDef_den`). -/
theorem Prim.den_domRow {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    Prim.den domRow A A [⟨A, B, T⟩] = 𝟙 _ ⊓ T ≫ T° := by
  have ho : domRow.objs A A [(A, B)] = some [A, B] := by
    simp [Prim.objs, Option.orElse, domRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == domRow.sym) =
      some ⟨RowCode.dom, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T ≫ T°⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- `pullRow` at `A ⟶ A` given `f : A ⟶ B`, `Q : B ⟶ B` means `dom(f Q)`. -/
theorem Prim.den_pullRow {A B : Obj} (f : _root_.Rel (Obj.El A) (Obj.El B)) (Q : _root_.Rel (Obj.El B) (Obj.El B)) :
    Prim.den pullRow A A [⟨A, B, f⟩, ⟨B, B, Q⟩] = 𝟙 _ ⊓ (f ≫ Q) ≫ (f ≫ Q)° := by
  have ho : pullRow.objs A A [(A, B), (B, B)] = some [A, B] := by
    simp [Prim.objs, Option.orElse, pullRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == pullRow.sym) = some ⟨RowCode.pull, fun σ =>
      Sem.two (X := σ₁ σ) (Y := σ₂ σ) (X₂ := σ₂ σ) (Y₂ := σ₂ σ) fun f Q => 𝟙 _ ⊓ (f ≫ Q) ≫ (f ≫ Q)°⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.two]; exact dif_pos ⟨rfl, rfl, rfl, rfl⟩

/-- `dom(𝟙) = 𝟙`, at the row as a variable equal to `domRow` (a quoted row is a `Prim.mk` literal): with
    `Core.Rel.rpair_fst_snd` and `inl_inr_union` it drops the guard `dom(F(𝟙,…,𝟙))` a call's converse operand reads.
    `𝟙` as a premise `hT`, by defeq: simp's key for `𝟙 A.El` is `Obj.El`, the reduced relator's is its carrier. -/
theorem Prim.den_domRow_id {d : Prim} (hd : d = domRow) {A : Obj} {T : _root_.Rel A.El A.El} (hT : T = 𝟙 _) :
    Prim.den d A A [⟨A, A, T⟩] = 𝟙 _ := by
  subst hd hT; rw [Prim.den_domRow]; exact Core.Rel.ext fun _ b => ⟨And.left, fun h => ⟨h, b, h, rfl⟩⟩

/-- `ranRow` at `B ⟶ B` given `T : A ⟶ B` means `𝟙 ∩ T° T`; its definition `dom(R°)` means the same
    (`Tm.ranDef_den`). -/
theorem Prim.den_ranRow {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    Prim.den ranRow B B [⟨A, B, T⟩] = 𝟙 _ ⊓ T° ≫ T°° := by
  have ho : ranRow.objs B B [(A, B)] = some [A, B] := by
    simp [Prim.objs, Option.orElse, ranRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == ranRow.sym) =
      some ⟨RowCode.ran, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T° ≫ T°°⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- `starRow` at `A ⟶ A` given `T` means Mathlib's Kleene star `T∗` (`Core.Rel.instKleeneAlgebra`'s `μX : 𝟙 ∪ T X`):
    reify reads a written `R∗` as the row, as the elaborator does. -/
theorem Prim.den_starRow {A : Obj} (T : _root_.Rel (Obj.El A) (Obj.El A)) :
    Prim.den starRow A A [⟨A, A, T⟩] = KStar.kstar T := by
  have ho : starRow.objs A A [(A, A)] = some [A] := by
    simp [Prim.objs, Option.orElse, starRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == starRow.sym) =
      some ⟨RowCode.star, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T => Core.Rel.mu fun X => 𝟙 _ ⊔ T ≫ X⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- `nilRow` at `A ⟶ [B]` means `nilDen`; its definition `Λ(𝟘)` means the same (`Tm.nilDef_den`). -/
theorem Prim.den_nilRow {A B : Obj} : Prim.den nilRow A (.arr B) [] = nilDen := by
  have ho : nilRow.objs A (.arr B) [] = some [A, B] := by
    simp [Prim.objs, Option.orElse, nilRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == nilRow.sym) = some ⟨RowCode.nil, fun _ _ => nilDen⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `elemsRow` at `P(B) ⟶ [B]` means `elemsDen`. -/
theorem Prim.den_elemsRow {B : Obj} : Prim.den elemsRow (.set B) (.arr B) [] = elemsDen := by
  have ho : elemsRow.objs (.set B) (.arr B) [] = some [B] := by
    simp [Prim.objs, Option.orElse, elemsRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == elemsRow.sym) = some ⟨RowCode.elems, fun _ _ => elemsDen⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `setify = Λ(∋)`: a list to the set of its members. -/
theorem Prim.den_setify {B : Obj} : Prim.den setifyRow (.arr B) (.set B) [] = lamDen memDen ≫ elemsDen° := by
  have ho : setifyRow.objs (.arr B) (.set B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, setifyRow, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == setifyRow.sym) =
      some ⟨RowCode.setify, fun σ _ => lamDen (memDen (A := σ₁ σ)) ≫ elemsDen°⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]; rfl

/-- `Tm.dom R`, `domRow` given `R`, means `𝟙 ∩ R R°` (`Prim.den_domRow`). -/
theorem Tm.dom_den (ρ : Val) {A B : Obj} (R : Tm A B) : (Tm.dom R).den ρ = 𝟙 _ ⊓ R.den ρ ≫ (R.den ρ)° := by
  simp only [Tm.dom, Tm.den, Tm.argDen]; exact Prim.den_domRow _


/-- A term whose domain is the identity has an image at every point. -/
theorem Tm.entire_of_dom {A B : Obj} {ρ : Val} {R : Tm A B}
    (h : (Tm.dom R).den ρ = (Tm.id (A := A)).den ρ) : Relator.LeftTotal (R.den ρ) := by
  rw [Tm.dom_den] at h
  intro a
  have ha : (𝟙 A.El ⊓ R.den ρ ≫ (R.den ρ)°) a a := h.symm ▸ rfl
  obtain ⟨b, hab, _⟩ := ha.2
  exact ⟨b, hab⟩

/-- `Tm.ran R`, `ranRow` given `R`, means `𝟙 ∩ R° R` (`Prim.den_ranRow`). -/
theorem Tm.ran_den (ρ : Val) {A B : Obj} (R : Tm A B) : (Tm.ran R).den ρ = 𝟙 _ ⊓ (R.den ρ)° ≫ (R.den ρ)°° := by
  simp only [Tm.ran, Tm.den, Tm.argDen]; exact Prim.den_ranRow _

/-- `ran(R)` relates `x` to itself when `x` is a target of `R` (`Tm.ran_den`). -/
theorem Tm.ran_den' (ρ : Val) {A B : Obj} (R : Tm A B) (x v : Obj.El B) :
    (Tm.ran R).den ρ x v ↔ x = v ∧ ∃ m, R.den ρ m x := by
  rw [Tm.ran_den]
  constructor
  · rintro ⟨rfl, m, h, -⟩; exact ⟨rfl, m, h⟩
  · rintro ⟨rfl, m, h⟩; exact ⟨rfl, m, h, h⟩

-- the call table's demand bits a lifted family reads (`Tm.constRun`), fixed by the term the theorem is about
variable {cd : CallDem}

/-- `Tm.constRun` means `t` at every key. -/
theorem Tm.constRun_den (I : Obj) (ρ : Val) {A B : Obj} (t : Tm A B) :
    (t.constRun cd I).den ρ = fun _ p => t.den ρ p.1 p.2 := by
  funext i p; rcases p with ⟨a, b⟩
  unfold Tm.constRun; split
  · simp only [Tm.den, Tm.dom_den, Relation.Comp, graph, Top.top, Pi.inf_apply, inf_Prop_eq, flip]
    exact propext ⟨fun ⟨_, _, rfl, _, ⟨⟨_, rfl, h⟩, rfl⟩, _⟩ => h,
      fun h => ⟨(a, b), trivial, rfl, b, ⟨⟨a, rfl, h⟩, rfl⟩, ⟨a, rfl, h⟩, rfl⟩⟩
  · simp only [Tm.den, Tm.dom_den, Relation.Comp, rpair, Top.top, Pi.inf_apply, inf_Prop_eq]
    exact propext ⟨fun ⟨_, _, rfl, h⟩ => h, fun h => ⟨a, ⟨a, trivial, rfl, b, h, h⟩, rfl, h⟩⟩

/-- A constant family means `t` at every key: `fam fun _ => t`, `Rel.Prog.fam` unfolded; from the unit it runs
    `uni(∗) t`, which is `t` (`Tm.uni_comp_den`). -/
theorem Tm.const_den (I : Obj) (ρ : Val) {A B : Obj} (t : Tm A B) : (t.const cd I).den ρ = fun _ p => t.den ρ p.1 p.2 := by
  unfold Tm.const; split
  · rw [Tm.constRun_den]; funext i p; rcases p with ⟨a, b⟩; apply propext
    simp only [Tm.den, Function.flip_def, Core.Rel.graph]
    exact ⟨fun ⟨c, _, hc⟩ => by cases a; cases c; exact hc, fun H => ⟨a, ⟨⟨0, by simp⟩, trivial, rfl⟩, H⟩⟩
  · exact Tm.constRun_den I ρ _

/-- `estRow` at `[B] ⟶ B` given the pair test `T` means `estDen T`; its definition `∋ ∩ (∈ \ (Q ∪ 𝟙)°)` means the
    same where `T` is `τ(Q)` (`Tm.estDef_den`). -/
theorem Prim.den_estRow {B : Obj} (T : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) :
    Prim.den estRow (.arr B) B [⟨.prod B B, .prod B B, T⟩] = estDen T := by
  have ho : estRow.objs (.arr B) B [(.prod B B, .prod B B)] = some [B] := by
    simp [Prim.objs, Option.orElse, estRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == estRow.sym) = some ⟨RowCode.est, fun σ =>
      Sem.one (X := .prod (σ₁ σ) (σ₁ σ)) (Y := .prod (σ₁ σ) (σ₁ σ)) estDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- `Tm.est Q`, `estRow` given the pair test `Q`, means `estDen` of it (`Prim.den_estRow`). -/
theorem Tm.est_den (ρ : Val) {B : Obj} (Q : Tm (.prod B B) (.prod B B)) : (Tm.est Q).den ρ = estDen (Q.den ρ) := by
  simp only [Tm.est, Tm.den, Tm.argDen]; exact Prim.den_estRow _

/-- `succRow` at `ℕ ⟶ ℕ` is `succStep` (`succOn`). -/
theorem Prim.den_succRow : Prim.den succRow .long .long [] = succStep := by
  have ho : ∀ ps, succRow.objs .long .long ps = some [.long] := by
    simp [Prim.objs, Option.orElse, succRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == succRow.sym) =
      some ⟨⟨"succ", fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ _ => succOn (σ₁ σ)⟩ := rfl
  unfold Prim.den; rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `arithRow "plus"` at the atom `t` is `stepAt t add` (`stepOn`). -/
theorem Prim.den_plusRow {t : QAtomicType} :
    Prim.den (arithRow "plus") (.prod (.atom t) (.atom t)) (.atom t) [] = stepAt t Ew.add := by
  have ho : ∀ ps, (arithRow "plus").objs (.prod (.atom t) (.atom t)) (.atom t) ps = some [.atom t] := by
    simp [Prim.objs, Option.orElse, arithRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (arithRow "plus").sym) =
      some ⟨⟨"plus", fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩, fun σ _ => stepOn Ew.add (σ₁ σ)⟩ := rfl
  unfold Prim.den; rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- **`succ` cut to a coreflexive `U` is `succDen`**: `U succ U` (`Tm.cut1`) keeps `u` and `u + 1` both in `U`. -/
theorem Tm.cut1_succ_den (ρ : Val) (U : Tm .long .long) (hU : ∀ x y, U.den ρ x y → x = y) :
    (Tm.cut1 succRow U).den ρ = succDen (U.den ρ) := by
  funext a w; apply propext
  rw [succDen_iff]
  simp only [Tm.cut1, Tm.den, Tm.argDen, Prim.den_succRow, ← succStep_iff]
  constructor
  · rintro ⟨a', h1, w', hs, h2⟩; obtain rfl := hU _ _ h1; obtain rfl := hU _ _ h2; exact ⟨⟨_, h1⟩, hs, _, h2⟩
  · rintro ⟨⟨v, h1⟩, hs, v', h2⟩; obtain rfl := hU _ _ h1; obtain rfl := hU _ _ h2; exact ⟨_, h1, _, hs, h2⟩

/-- **`R × S` is a definition**: `⟨π₁R, π₂S⟩` (`Tm.prod`) means `rprodMap`, each side of a pair through its
    operand (`Rep.rpair_eq_meet_proj` for the pair as a meet of projections). -/
theorem Tm.prod_den (ρ : Val) {A B C D : Obj} (R : Tm A B) (S : Tm C D) :
    (R.prod S).den ρ = rprodMap (R.den ρ) (S.den ρ) := by
  apply Core.Rel.ext; intro p q
  simp [Tm.prod, Tm.den, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph]

/-- **`μX : φ` is its term**: the clause `μ(X ↦ ⟦b⟧(ρ.bind k X))` is `μφ` when the body reads `φ` under the binder
    (`hb`). Stated once for every body: `hb` is what reading a body under a binder (`ρ.bind k X`) proves. -/
theorem Tm.den_mu {ρ : Val} {A B : Obj} {k : Nat} {w : String} {n : Nat} {b : Tm A B}
    {φ : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A) (Obj.El B)} (hb : ∀ X, b.den (ρ.bind k X) = φ X) :
    (Tm.mu k w n b).den ρ = Core.Rel.mu φ :=
  congrArg Core.Rel.mu (funext hb)

/-- **`νX : φ` is its term**: the clause `ν(X ↦ ⟦S⟧ ⊓ ⟦b⟧(ρ.bind k X))` is `νφ` when the body reads `φ` under the
    binder (`hb`) and the bound `S` is above every `φ X` (`hle`, `S` a conjunct of `φ`): the meet absorbs it. -/
theorem Tm.den_nu {ρ : Val} {A B : Obj} {k : Nat} {S b : Tm A B} {s : _root_.Rel (Obj.El A) (Obj.El B)}
    {φ : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A) (Obj.El B)} (hS : S.den ρ = s)
    (hb : ∀ X, b.den (ρ.bind k X) = φ X) (hle : ∀ X, φ X ≤ s) : (Tm.nu k S b).den ρ = Core.Rel.nu φ := by
  show Core.Rel.nu (fun X => S.den ρ ⊓ b.den (ρ.bind k X)) = _
  exact congrArg _ (funext fun X => by rw [hS, hb X]; exact inf_eq_right.mpr (hle X))

/-- **`R / S` is `Tm.rdiv` cut to `𝟙`**: the universes `𝟙` cut nothing (`TB° ≫ ⊤ ≫ TA` is `⊤`). -/
theorem Tm.rdiv_den_id (ρ : Val) {A B C : Obj} (R : Tm A C) (S : Tm B C) :
    (Tm.rdiv R S .id .id).den ρ = R.den ρ / S.den ρ := by
  apply Core.Rel.ext; intro a b
  simp [Tm.den, rdivDen, ldivDen]

/-- **`R \ S` is `Tm.ldiv` cut to `𝟙`**. -/
theorem Tm.ldiv_den_id (ρ : Val) {A B C : Obj} (R : Tm A B) (S : Tm A C) :
    (Tm.ldiv R S .id .id).den ρ = R.den ρ \ S.den ρ := by
  apply Core.Rel.ext; intro b c
  simp [Tm.den, ldivDen]

/-- The closed product universe `ran(⟨u, ⊤(v)⟩)` (`Tm.prodUni`) means `u × v` where `u` and `v` are coreflexives,
    as a universe is. -/
theorem Tm.prodUni_den (ρ : Val) {A B : Obj} (u : Tm A A) (v : Tm B B) (hu : ∀ x y, u.den ρ x y → x = y)
    (hv : ∀ x y, v.den ρ x y → x = y) : (u.prodUni v).den ρ = rprodMap (u.den ρ) (v.den ρ) := by
  apply Core.Rel.ext; intro p q
  simp only [Tm.prodUni, Tm.ran_den, Tm.den, Core.Rel.rpair, Core.Rel.rprodMap,
    flip]
  constructor
  · rintro ⟨rfl, m, ⟨h1, y, -, h2⟩, -⟩
    obtain rfl := hu _ _ h1; obtain rfl := hv _ _ h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
    obtain rfl := hu _ _ h1; obtain rfl := hv _ _ h2
    exact ⟨rfl, a, ⟨h1, b, trivial, h2⟩, h1, b, trivial, h2⟩

/-- The guard `dom A × dom B` the elaborator puts in front of a product `A×B` of two closed operands is redundant:
    `dom(R) R = R` on each side. Stated at the constructors the elaborator emits, the rows as variables equal to
    `domRow`, `ranRow` (a quoted row is a `Prim.mk` literal), so `Embed.denRules` drops it as it drops `uni`. -/
theorem Tm.prodUni_dom_comp_den {P P' Q Q' : Obj} {d d' r : Prim} (hd : d = domRow) (hd' : d' = domRow)
    (hr : r = ranRow) (ρ : Val) (A : Tm P P') (B : Tm Q Q') :
    Tm.den ρ (Tm.comp (Tm.arg (Tm.prim r) (Tm.pair (Tm.arg (Tm.prim d) A : Tm P P)
        (Tm.top (Tm.arg (Tm.prim d') B : Tm Q Q)))) (Tm.pair (.comp .outl A) (.comp .outr B))) =
      Tm.den ρ (Tm.pair (.comp .outl A) (.comp .outr B)) := by
  subst hd hd' hr
  have hd : ∀ {X Y : Obj} (R : Tm X Y), (Tm.dom R).den ρ ≫ R.den ρ = R.den ρ := fun R => by
    funext x y; apply propext
    simp only [Tm.dom_den, flip]
    exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨x, ⟨rfl, y, h, h⟩, h⟩⟩
  have hc : ∀ {X Y : Obj} (R : Tm X Y) (x v : X.El), (Tm.dom R).den ρ x v → x = v :=
    fun R x v h => by rw [Tm.dom_den] at h; exact h.1
  change (Tm.prodUni (Tm.dom A) (Tm.dom B)).den ρ ≫ (A.prod B).den ρ = (A.prod B).den ρ
  rw [Tm.prodUni_den ρ _ _ (hc A) (hc B), Tm.prod_den, Core.BiRelator.prod.map_comp, hd, hd]


/-- The table's meaning, newest entry first: an entry read under its arguments and the entries after it. -/
noncomputable def Defs.den : Defs → Callee
  | [] => Callee.none
  | e :: ds => fun c os ss A B => if h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then
      h.2.2.1 ▸ h.2.2.2 ▸ e.t.den ⟨(Val.args e.ks ss).v, Defs.den ds⟩ else Defs.den ds c os ss A B

/-- `δ` reads entry `e` as its body under its arguments and `δ` itself: what a call of `e` relies on. -/
noncomputable def Callee.Has (δ : Callee) (e : Entry) : Prop :=
  ∀ ss, δ e.c e.os ss e.A e.B = e.t.den ⟨(Val.args e.ks ss).v, δ⟩

/-- `δ` reads each entry of `D` as its body: what a law reading a call through the table relies on (at the
    entry `Defs.find?` returns, `Defs.find?_mem`), and what a `wf` table's own meaning gives (`Defs.den_get`). -/
def Callee.Tab (δ : Callee) (D : Defs) : Prop := ∀ e ∈ D, Callee.Has δ e

/-- A call read through the table where `δ` holds its entry: its body under its arguments. -/
theorem Tm.call_den {ρ : Val} {A B : Obj} {ks : List Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj}
    {b : Tm A B} (h : Callee.Has ρ.δ ⟨c, os, ks, A, B, b⟩) :
    (Tm.call (A := A) (B := B) c cv os).den ρ = b.den ⟨(Val.args ks []).v, ρ.δ⟩ ∧
      ∀ ss, (Tm.call (A := A) (B := B) c cv os).argDen ρ ss = b.den ⟨(Val.args ks ss).v, ρ.δ⟩ := ⟨h [], h⟩

/-- `δ` holds the entry at the key `(c, os)` at `A ⟶ B`, its arguments `ks` and body `t`: an instance argument
    found by the key alone, `ks`, `t` filled from the instance and checked against the law's at default transparency, so
    a table's literal body meets a law's named one (`Tm.fold1Body`), which a whole-entry key does not. -/
class Callee.Holds (δ : Callee) (c : Lean.Name) (os : List Obj) (A B : Obj) (ks : outParam (List Nat))
    (t : outParam (Tm A B)) : Prop where
  has : Callee.Has δ ⟨c, os, ks, A, B, t⟩

/-- `⟦t⟧`, and `t`'s meaning as a row's spine, read `ρ` only at the variables free in `t` and at the keys it calls
    (`Tm.callAll p`). -/
theorem Tm.den_congr (p : Calls fun _ _ => Bool) : ∀ {A B : Obj} (t : Tm A B) (ρ ρ' : Val), t.callAll p = true →
    (∀ c os A B, p c os A B = true → ∀ ss, ρ.δ c os ss A B = ρ'.δ c os ss A B) → (∀ i ∈ t.fv, ρ i = ρ' i) →
    t.den ρ = t.den ρ' ∧ ∀ ss, t.argDen ρ ss = t.argDen ρ' ss := by
  intro A B t
  induction t with
  | var k => intro ρ ρ' _ _ h; exact ⟨by simp only [Tm.den, h k (by simp [Tm.fv])], fun _ => rfl⟩
  | top V ih =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll] at hc
    exact ⟨by simp only [Tm.den, (ih ρ ρ' hc hδ fun i hi => h i (by simp [Tm.fv, hi])).1], fun _ => rfl⟩
  | comp R S ihR ihS | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS
  | foldr R S ihR ihS | fold R S ihR ihS =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll, Bool.and_eq_true] at hc
    exact ⟨by simp only [Tm.den, (ihR ρ ρ' hc.1 hδ fun i hi => h i (by simp [Tm.fv, hi])).1,
      (ihS ρ ρ' hc.2 hδ fun i hi => h i (by simp [Tm.fv, hi])).1], fun _ => rfl⟩
  | arg f x ihf ihx =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll, Bool.and_eq_true] at hc
    have hx := (ihx ρ ρ' hc.2 hδ fun i hi => h i (by simp [Tm.fv, hi])).1
    have hf := (ihf ρ ρ' hc.1 hδ fun i hi => h i (by simp [Tm.fv, hi])).2
    exact ⟨by simp only [Tm.den, hx, hf], fun _ => by simp only [Tm.argDen, hx, hf]⟩
  | conv R ih =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll] at hc
    have e := ih ρ ρ' hc hδ fun i hi => h i (by simp [Tm.fv, hi])
    exact ⟨by simp only [Tm.den, e.1], fun ss => by simp only [Tm.argDen, e.2 ss]⟩
  | lam R ih =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll] at hc
    exact ⟨by simp only [Tm.den, (ih ρ ρ' hc hδ fun i hi => h i (by simp [Tm.fv, hi])).1], fun _ => rfl⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll, Bool.and_eq_true, and_assoc] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨by simp only [Tm.den, (ihR ρ ρ' h1 hδ fun i hi => h i (by simp [Tm.fv, hi])).1,
      (ihS ρ ρ' h2 hδ fun i hi => h i (by simp [Tm.fv, hi])).1, (ihU ρ ρ' h3 hδ fun i hi => h i (by simp [Tm.fv, hi])).1,
      (ihV ρ ρ' h4 hδ fun i hi => h i (by simp [Tm.fv, hi])).1], fun _ => rfl⟩
  | nu k S b ihS ih =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll, Bool.and_eq_true] at hc
    refine ⟨?_, fun _ => rfl⟩
    simp only [Tm.den, (ihS ρ ρ' hc.1 hδ fun i hi => h i (by simp [Tm.fv, hi])).1]
    congr 1; funext X; congr 1
    refine (ih (ρ.bind k X) (ρ'.bind k X) hc.2 hδ fun i hi => ?_).1
    by_cases e : i = k
    · subst e; exact Val.bind_same
    · rw [Val.bind_ne e, Val.bind_ne e]; exact h i (by simp [Tm.fv, hi, e])
  | mu k _ _ b ih | hylo k _ b ih =>
    intro ρ ρ' hc hδ h; simp only [Tm.callAll] at hc
    refine ⟨?_, fun _ => rfl⟩
    simp only [Tm.den]
    congr 1; funext X
    refine (ih (ρ.bind k X) (ρ'.bind k X) hc hδ fun i hi => ?_).1
    by_cases e : i = k
    · subst e; exact Val.bind_same
    · rw [Val.bind_ne e, Val.bind_ne e]; exact h i (by simp [Tm.fv, hi, e])
  | call c _ os =>
    intro ρ ρ' hc hδ _; simp only [Tm.callAll] at hc
    exact ⟨by simp only [Tm.den, hδ c os _ _ hc], fun _ => by simp only [Tm.argDen, hδ c os _ _ hc]⟩
  | _ => intro ρ ρ' _ _ _; exact ⟨rfl, fun _ => rfl⟩

/-- **A `wf` table's meaning reads each of its entries as that entry's body** under its arguments and the table
    itself: what discharges the `Callee.Has` premises of the laws a program's calls cite. -/
theorem Defs.den_get : ∀ {D : Defs}, Defs.wf D = true → Callee.Tab (Defs.den D) D
  | e₀ :: ds, hw, e, h => by
    have hw' := hw; simp only [Defs.wf, Bool.and_eq_true] at hw'
    -- the table after `e₀` and the whole one agree at every key `ds` has
    have ext : ∀ c os A B, Defs.has ds c os A B = true → ∀ ss, Defs.den ds c os ss A B = Defs.den (e₀ :: ds) c os ss A B :=
      fun c os A B hk ss => by simp only [Defs.den, dif_neg (Defs.wf_ne hw hk)]
    have agree : ∀ {X Y : Obj} (t : Tm X Y) (v : Nat → (A B : Obj) → _root_.Rel A.El B.El),
        t.callAll (Defs.has ds) = true → t.den ⟨v, Defs.den ds⟩ = t.den ⟨v, Defs.den (e₀ :: ds)⟩ :=
      fun t v hc => (t.den_congr (Defs.has ds) ⟨v, Defs.den ds⟩ ⟨v, Defs.den (e₀ :: ds)⟩ hc ext fun _ _ => rfl).1
    intro ss
    rcases List.mem_cons.1 h with rfl | h
    · simp only [Defs.den, dif_pos (And.intro rfl (And.intro rfl (And.intro rfl rfl)))]
      exact agree _ _ hw'.1.2
    · show Defs.den (e₀ :: ds) e.c e.os ss e.A e.B = _
      rw [← ext _ _ _ _ (Defs.has_mem h) ss, Defs.den_get hw'.2 e h ss]
      exact agree _ _ (Defs.wf_mem hw'.2 h)

/-- `Tm.key l` keeps the key and holds `l`'s fibre at it. -/
theorem Tm.key_den (ρ : Val) {I A B : Obj} (l : Tm I (.prod A B)) :
    l.key.den ρ = fun p q => p.1 = q.1 ∧ l.den ρ p.1 (p.2, q.2) := by
  funext p q; rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
  simp [Tm.key, Tm.den, Relation.Comp, rpair, graph, flip]

/-- `Tm.unkey M` holds at `i` the pairs `M` takes from key `i` to key `i`. -/
theorem Tm.unkey_den (ρ : Val) {I A B : Obj} (M : Tm (.prod I A) (.prod I B)) :
    M.unkey.den ρ = fun i p => M.den ρ (i, p.1) (i, p.2) := by
  funext i p; rcases p with ⟨a, b⟩
  simp only [Tm.unkey, Tm.den, Tm.dom_den, Relation.Comp, rpair, graph, flip, Pi.inf_apply, inf_Prop_eq]
  aesop

/-- Binding a family at `k` binds, at each key, its fibre. -/
theorem Val.fib_bind (ρ : Val) (I : Obj) (i : I.El) (k : Nat) {A B : Obj} (X : _root_.Rel I.El (Obj.El (.prod A B))) :
    (ρ.bind k X).fib I i = (ρ.fib I i).bind k (fun a b => X i (a, b)) := by
  refine Val.ext (fun j => ?_) rfl; funext X' Y' a b
  by_cases hj : j = k
  · subst hj
    by_cases e : A = X' ∧ B = Y'
    · obtain ⟨rfl, rfl⟩ := e; simp [Val.fib, Val.bind]
    · simp [Val.fib, Val.bind, e]
  · simp [Val.fib, Val.bind, hj]

/-- `μ` of a functional acting key by key is, at each key, `μ` of its action there: the other keys of a prefixed
    point are filled with `⊤`, so no monotonicity is asked. -/
theorem mu_fam {ι α β : Type} (Φ : ι → _root_.Rel α β → _root_.Rel α β) :
    Core.Rel.mu (fun (F : _root_.Rel ι (α × β)) i p => Φ i (fun a b => F i (a, b)) p.1 p.2) =
      fun i p => Core.Rel.mu (Φ i) p.1 p.2 := by
  classical
  funext i p
  apply propext; constructor
  · intro h Y hY
    have hF := h (fun j q => if j = i then Y q.1 q.2 else True) fun j q hq => by
      by_cases e : j = i
      · subst e; simpa using hY _ _ (by simpa using hq)
      · simp [e]
    simpa using hF
  · intro h F hF
    exact h (fun a b => F i (a, b)) fun a b hab => hF i (a, b) hab

/-- `ν` of a functional acting key by key is, at each key, `ν` of its action there (the other keys filled with `⊥`). -/
theorem nu_fam {ι α β : Type} (Φ : ι → _root_.Rel α β → _root_.Rel α β) :
    Core.Rel.nu (fun (F : _root_.Rel ι (α × β)) i p => Φ i (fun a b => F i (a, b)) p.1 p.2) =
      fun i p => Core.Rel.nu (Φ i) p.1 p.2 := by
  classical
  funext i p
  apply propext; constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨fun a b => F i (a, b), fun a b hab => hF i (a, b) hab, h⟩
  · rintro ⟨Y, hY, h⟩
    refine ⟨fun j q => j = i ∧ Y q.1 q.2, fun j q hq => ?_, rfl, h⟩
    obtain ⟨rfl, hq⟩ := hq
    simpa using hY _ _ hq

/-- The left fold of keyed relations keeps the key: at `i`, the fold of `e`'s and `S`'s fibres there. -/
theorem foldDen_key {I E V : Obj} (Te : I.El → _root_.Rel V.El V.El) (TS : I.El → _root_.Rel (Obj.El (.prod V E)) V.El)
    (xs : List E.El) (i : I.El) (w : V.El) :
    foldDen (E := E) (V := .prod I V) (fun p q => p.1 = q.1 ∧ Te p.1 p.2 q.2)
      (fun p q => p.1.1 = q.1 ∧ TS p.1.1 (p.1.2, p.2) q.2) xs (i, w) ↔ foldDen (Te i) (TS i) xs w := by
  induction xs using List.reverseRecOn generalizing w with
  | nil =>
    rw [foldDen_empty, foldDen_empty]
    exact ⟨fun ⟨⟨_, a⟩, rfl, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨(i, a), rfl, h⟩⟩
  | append_singleton xs x ih =>
    rw [foldDen_snoc, foldDen_snoc]
    exact ⟨fun ⟨⟨_, u⟩, hu, rfl, h⟩ => ⟨u, (ih u).1 hu, h⟩, fun ⟨u, hu, h⟩ => ⟨(i, u), (ih u).2 hu, rfl, h⟩⟩

/-- The right fold of keyed relations keeps the key, as `foldDen_key`. -/
theorem foldrDen_key {I E V : Obj} (Te : I.El → _root_.Rel V.El V.El) (TS : I.El → _root_.Rel (Obj.El (.prod E V)) V.El)
    (xs : List E.El) (i : I.El) (w : V.El) :
    foldrDen (E := E) (V := .prod I V) (fun p q => p.1 = q.1 ∧ Te p.1 p.2 q.2)
      (fun p q => p.2.1 = q.1 ∧ TS p.2.1 (p.1, p.2.2) q.2) xs (i, w) ↔ foldrDen (Te i) (TS i) xs w := by
  induction xs generalizing w with
  | nil =>
    rw [foldrDen_empty, foldrDen_empty]
    exact ⟨fun ⟨⟨_, a⟩, rfl, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨(i, a), rfl, h⟩⟩
  | cons x xs ih =>
    rw [foldrDen_cons, foldrDen_cons]
    exact ⟨fun ⟨⟨_, u⟩, hu, rfl, h⟩ => ⟨u, (ih u).1 hu, h⟩, fun ⟨u, hu, h⟩ => ⟨(i, u), (ih u).2 hu, rfl, h⟩⟩

/-! ### Keyed lifting (§e): the law `Prim.keyLift` claims, and a family term as one term over the index (`Tm.lift`) -/

/-- `r` commutes with keying: at the objects `I×v`, given each family `F` keyed, `⟨π₁,Fᴵ⟩` (`keyOf`), it means the
    keyed family of its meaning at each key `i` given the fibres `F i`. What `appliedRowL` needs to run `r` once on
    the keyed families of a program in place of once per key. -/
def Prim.KeyLifts (r : Prim) : Prop :=
  ∀ (I A B : Obj) (fs : List ((X : Obj) × (Y : Obj) × (I.El → _root_.Rel (Obj.El X) (Obj.El Y)))),
    Prim.den r (.prod I A) (.prod I B) (fs.map fun ⟨X, Y, F⟩ => ⟨.prod I X, .prod I Y, keyOf F⟩) =
      keyOf fun i => Prim.den r A B (fs.map fun ⟨X, Y, F⟩ => ⟨X, Y, F i⟩)

/-- `star(R) ≜ μX : 𝟙 ∪ R X` commutes with keying (`star_keyOf`); at any other arguments both sides are `𝟘`. -/
theorem Prim.starRow_keyLifts : starRow.KeyLifts := by
  intro I A B fs
  have hf : rowDens.find? (·.1.sym == starRow.sym) = some ⟨RowCode.star, fun σ =>
      Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T => Core.Rel.mu fun X => 𝟙 _ ⊔ T ≫ X⟩ := rfl
  have ho : ∀ C D ps, starRow.objs C D ps = if D = C then some [C] else none := fun C D ps => by
    by_cases h : D = C <;> simp [h, Prim.objs, starRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups,
      List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  unfold Prim.den; rw [hf]; simp only [ho]
  by_cases hAB : B = A
  · subst hAB; simp only [if_true, RowCode.star, σ₁, List.headD, and_self, dite_true]
    match fs with
    | [] => exact keyOf_zero.symm
    | _ :: _ :: _ => exact keyOf_zero.symm
    | [⟨X, Y, F⟩] =>
      simp only [List.map_cons, List.map_nil, Sem.one]
      by_cases h : X = B ∧ Y = B
      · obtain ⟨rfl, rfl⟩ := h; simp only [and_self, dite_true]; exact star_keyOf F
      · simp only [Obj.prod.injEq, true_and, h, dite_false]; exact keyOf_zero.symm
  · simp only [Obj.prod.injEq, true_and, hAB, if_false]; exact keyOf_zero.symm

/-- `dom(R) = 𝟙 ∩ R R°` commutes with keying (`id_keyOf`, `comp_keyOf`, `conv_keyOf`, `inter_keyOf`); at any other
    arguments both sides are `𝟘`. -/
theorem Prim.domRow_keyLifts : domRow.KeyLifts := by
  intro I A B fs
  have hf : rowDens.find? (·.1.sym == domRow.sym) = some ⟨RowCode.dom, fun σ =>
      Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T ≫ T°⟩ := rfl
  have h0 : ∀ C D, domRow.objs C D [] = none := fun C D => by
    by_cases h : D = C <;> simp [h, Prim.objs, domRow, ranRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  have h1 : ∀ C D X Y ps, domRow.objs C D ((X, Y) :: ps) = if D = C ∧ X = C then some [C, Y] else none :=
    fun C D X Y ps => by by_cases h : D = C <;> by_cases h' : X = C <;> simp [h, h', Prim.objs, domRow, ranRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  unfold Prim.den; rw [hf]
  match fs with
  | [] => simp only [List.map_nil, h0]; exact keyOf_zero.symm
  | ⟨X, Y, F⟩ :: fs =>
    simp only [List.map_cons, h1, Obj.prod.injEq, true_and]
    by_cases h : B = A ∧ X = A
    · obtain ⟨rfl, rfl⟩ := h
      match fs with
      | [] =>
        simp only [List.map_nil, ite_true, and_self, RowCode.dom, σ₁, σ₂, List.headD, List.getD, Sem.one,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, true_and, dite_true]
        rw [conv_keyOf, comp_keyOf, id_keyOf]; exact inter_keyOf _ _
      | _ :: _ => simp [Sem.one, RowCode.dom, σ₁, σ₂]; exact keyOf_zero.symm
    · simp only [h, ite_false]; exact keyOf_zero.symm

/-- `ran(R) = 𝟙 ∩ R° R` commutes with keying, as `dom` does. -/
theorem Prim.ranRow_keyLifts : ranRow.KeyLifts := by
  intro I A B fs
  have hf : rowDens.find? (·.1.sym == ranRow.sym) = some ⟨RowCode.ran, fun σ =>
      Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T° ≫ T°°⟩ := rfl
  have h0 : ∀ C D, ranRow.objs C D [] = none := fun C D => by
    by_cases h : D = C <;> simp [h, Prim.objs, domRow, ranRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  have h1 : ∀ C D X Y ps, ranRow.objs C D ((X, Y) :: ps) = if D = C ∧ Y = C then some [X, C] else none :=
    fun C D X Y ps => by by_cases h : D = C <;> by_cases h' : Y = C <;> simp [h, h', Prim.objs, domRow, ranRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  unfold Prim.den; rw [hf]
  match fs with
  | [] => simp only [List.map_nil, h0]; exact keyOf_zero.symm
  | ⟨X, Y, F⟩ :: fs =>
    simp only [List.map_cons, h1, Obj.prod.injEq, true_and]
    by_cases h : B = A ∧ Y = A
    · obtain ⟨rfl, rfl⟩ := h
      match fs with
      | [] =>
        simp only [List.map_nil, ite_true, and_self, RowCode.ran, σ₁, σ₂, List.headD, List.getD, Sem.one,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, true_and, dite_true]
        rw [conv_keyOf, conv_keyOf, comp_keyOf, id_keyOf]; exact inter_keyOf _ _
      | _ :: _ => simp [Sem.one, RowCode.ran, σ₁, σ₂]; exact keyOf_zero.symm
    · simp only [h, ite_false]; exact keyOf_zero.symm

/-- **Every row with `keyLift` commutes with keying**: the obligations enumerated from `prims` itself, so a row that
    sets `keyLift` without a proof here fails `rfl`. -/
theorem Prim.keyLifts_ok (r : Prim) (hr : r ∈ prims) (hk : r.keyLift = true) : r.KeyLifts := by
  have e : prims.filter (·.keyLift) = [starRow, domRow, ranRow] := rfl
  have h := List.mem_filter.2 ⟨hr, hk⟩
  rw [e] at h
  rcases List.mem_cons.1 h with rfl | h
  · exact Prim.starRow_keyLifts
  rcases List.mem_cons.1 h with rfl | h
  · exact Prim.domRow_keyLifts
  rw [List.mem_singleton] at h; subst h; exact Prim.ranRow_keyLifts

/-- `foldI` given `e`, `S` means `foldIDen e S` (`rowDens`'s `Sem.two`). -/
theorem Prim.den_foldIRow {I A B : Obj} (Te : _root_.Rel (Obj.El I) (Obj.El (.prod B B)))
    (TS : _root_.Rel (Obj.El (.prod (.prod I B) A)) (Obj.El (.prod I B))) :
    Prim.den foldIRow (.prod I (.arr A)) B [⟨I, .prod B B, Te⟩, ⟨.prod (.prod I B) A, .prod I B, TS⟩] =
      foldIDen Te TS := by
  have ho : foldIRow.objs (.prod I (.arr A)) B [(I, .prod B B), (.prod (.prod I B) A, .prod I B)] =
      some [I, B, A] := by
    simp [Prim.objs, Prim.vars, foldIRow, Option.orElse, OExp.unify, OExp.vars,
      List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == foldIRow.sym) = some ⟨RowCode.foldI, fun σ => Sem.two (X := σ₁ σ)
      (Y := .prod (σ₂ σ) (σ₂ σ)) (X₂ := .prod (.prod (σ₁ σ) (σ₂ σ)) (σ.getD 2 .long)) (Y₂ := .prod (σ₁ σ) (σ₂ σ))
      foldIDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (by repeat' constructor)]
  simp only [Sem.two]; exact dif_pos (by repeat' constructor)

/-- `ran`, `dom` lifted (`Tm.liftRanDom`) mean the row at each key's fibre, given `l` means `x`'s family. -/
theorem Tm.liftRanDom_den {I : Obj} (ρ : Val) {A B C D : Obj} (f : Tm A B) (x : Tm C D) (xl : Tm I (.prod C D))
    {l : Tm I (.prod A B)} (h : Tm.liftRanDom I f xl = some l)
    (hx : xl.den ρ = fun i p => x.den (ρ.fib I i) p.1 p.2) :
    l.den ρ = fun i p => (Tm.arg f x).den (ρ.fib I i) p.1 p.2 := by
  unfold Tm.liftRanDom at h
  split at h
  · next r =>
    split at h
    · next hr =>
      obtain ⟨hs, ho, rfl, rfl⟩ := hr
      cases h
      funext i p; rcases p with ⟨b, b'⟩
      simp only [cast_eq]
      simp only [Tm.den, Tm.argDen, Prim.den_of_sym (ss := [⟨_, _, x.den (ρ.fib I i)⟩]) hs (by simpa using ho),
        Prim.den_ranRow]
      simp only [Relation.Comp, rpair, graph, Pi.inf_apply, inf_Prop_eq, flip, Prod.exists, Prod.mk.injEq] at hx ⊢
      simp only [hx]; apply propext; aesop
    · split at h
      · next _ hr =>
        obtain ⟨hs, ho, rfl, rfl⟩ := hr
        cases h
        funext i p; rcases p with ⟨a, a'⟩
        simp only [cast_eq]
        simp only [Tm.den, Tm.argDen, Prim.den_of_sym (ss := [⟨_, _, x.den (ρ.fib I i)⟩]) hs (by simpa using ho),
          Prim.den_domRow]
        simp only [Relation.Comp, rpair, graph, Pi.inf_apply, inf_Prop_eq, flip, Prod.exists, Prod.mk.injEq] at hx ⊢
        simp only [hx]; apply propext; aesop
      · cases h
  · cases h

/-- `dom` keyed (`Tm.liftDomK`) means the row at each key's fibre, given `k` means `x` keyed. -/
theorem Tm.liftDomK_den {I : Obj} (ρ : Val) {A B C D : Obj} (f : Tm A B) (x : Tm C D) (k : Tm (.prod I C) D)
    {k' : Tm (.prod I A) B} (h : Tm.liftDomK I f k = some k')
    (hx : k.den ρ = fun p c => x.den (ρ.fib I p.1) p.2 c) :
    k'.den ρ = fun p c => (Tm.arg f x).den (ρ.fib I p.1) p.2 c := by
  unfold Tm.liftDomK at h
  split at h
  · next r =>
    split at h
    · next hr =>
      obtain ⟨hs, ho, rfl, rfl⟩ := hr
      cases h
      funext p c; rcases p with ⟨i, a⟩
      simp only [cast_eq]
      simp only [Tm.den, Tm.dom_den, hx, Tm.argDen,
        Prim.den_of_sym (ss := [⟨_, _, x.den (ρ.fib I i)⟩]) hs (by simpa using ho), Prim.den_domRow]
      simp only [Relation.Comp, rpair, graph, Pi.inf_apply, inf_Prop_eq, flip, Prod.exists, Prod.mk.injEq]
      apply propext; aesop
    · cases h
  · cases h

/-- A closed `t` keyed, `π₂t`, means `t` at every key's fibre (`Tm.liftK`'s first case). -/
theorem Tm.liftK_closed_den {I : Obj} (ρ : Val) {A B : Obj} (t : Tm A B) (hc : t.fv.isEmpty = true) :
    (Tm.comp .outr t : Tm (.prod I A) B).den ρ = fun p c => t.den (ρ.fib I p.1) p.2 c := by
  funext p c; rcases p with ⟨i, a⟩
  simp [Tm.den, Relation.Comp, graph, (Tm.den_congr _ t ρ (ρ.fib I i) (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun j hj => by simp_all).1]

/-- A node `t` whose keyed form is `π₂t` closed, else its family read at the key (`Tm.liftK`'s last case): the keyed
    form means `t` at the key's fibre, given the family does; one case of `Tm.lift_den`'s third part. -/
theorem Tm.liftK_and {I : Obj} (ρ : Val) {A B : Obj} {t : Tm A B} {P : Prop}
    (hk : ∀ l, t.liftK cd I l = if t.fv.isEmpty then some (.comp .outr t) else some (.comp l.key .outr))
    (h1 : ∀ l : Tm I (.prod A B), t.lift cd I = some l → l.den ρ = fun i p => t.den (ρ.fib I i) p.1 p.2) (h2 : P) :
    (∀ l : Tm I (.prod A B), t.lift cd I = some l → l.den ρ = fun i p => t.den (ρ.fib I i) p.1 p.2) ∧ P ∧
      ∀ (l : Tm I (.prod A B)) (k : Tm (.prod I A) B), t.lift cd I = some l → t.liftK cd I l = some k →
        k.den ρ = fun p c => t.den (ρ.fib I p.1) p.2 c := by
  refine ⟨h1, h2, fun l k hl hkl => ?_⟩
  rw [hk] at hkl; split at hkl
  · cases hkl; exact Tm.liftK_closed_den ρ t ‹_›
  rw [Option.some.injEq] at hkl; subst hkl
  funext p c; rcases p with ⟨i, a⟩
  simp [Tm.den, Tm.key_den, h1 l hl, Relation.Comp, rpair, graph]

/-- `Tm.ldivFam` of families meaning `TR TS TU TV` means `R\S` within `U`, `V` at each key. -/
theorem Tm.ldivFam_den (ρ : Val) {I A B C : Obj} {Rl : Tm I (.prod A B)} {Sl : Tm I (.prod A C)}
    {Ul : Tm I (.prod B B)} {Vl : Tm I (.prod C C)} {TR : I.El → _root_.Rel (Obj.El A) (Obj.El B)}
    {TS : I.El → _root_.Rel (Obj.El A) (Obj.El C)} {TU : I.El → _root_.Rel (Obj.El B) (Obj.El B)}
    {TV : I.El → _root_.Rel (Obj.El C) (Obj.El C)} (hR : Rl.den ρ = fun i p => TR i p.1 p.2)
    (hS : Sl.den ρ = fun i p => TS i p.1 p.2) (hU : Ul.den ρ = fun i p => TU i p.1 p.2)
    (hV : Vl.den ρ = fun i p => TV i p.1 p.2) :
    (Tm.ldivFam Rl Sl Ul Vl).den ρ = fun i p => ldivDen (TR i) (TS i) (TU i) (TV i) p.1 p.2 := by
  funext i p; rcases p with ⟨b, c⟩
  simp only [Tm.ldivFam, Tm.den, Tm.key_den, hR, hS, hU, hV, ldivDen_iff]
  simp [Relation.Comp, rpair, graph]
  aesop

/-- A row whose converse is itself at its first relation's converse (`Prim.convArg`), at all objects and later
    arguments: `convTm` writes `(r x)°` as `r x°`. -/
def Prim.ConvArg (r : Prim) : Prop := ∀ (A B C D : Obj) (T : _root_.Rel (Obj.El C) (Obj.El D)) (ss : List Sem),
  Prim.den r B A (⟨D, C, T°⟩ :: ss) = (Prim.den r A B (⟨C, D, T⟩ :: ss))°

/-- `star(R)° = star(R°)` (`kstar_recip`); at any other objects or arguments both sides are `𝟘`. -/
theorem Prim.starRow_convArg : starRow.ConvArg := by
  intro A B C D T ss
  have hf : rowDens.find? (·.1.sym == starRow.sym) = some ⟨RowCode.star, fun σ =>
      Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T => Core.Rel.mu fun X => 𝟙 _ ⊔ T ≫ X⟩ := rfl
  have ho : ∀ C D ps, starRow.objs C D ps = if D = C then some [C] else none := fun C D ps => by
    by_cases h : D = C <;> simp [h, Prim.objs, starRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups,
      List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  unfold Prim.den; rw [hf]; simp only [ho]
  by_cases hAB : B = A
  · subst hAB; simp only [if_true, RowCode.star, σ₁, List.headD, and_self, dite_true]
    match ss with
    | _ :: _ => rfl
    | [] =>
      simp only [List.map_cons, List.map_nil, Sem.one]
      by_cases h : C = B ∧ D = B
      · obtain ⟨rfl, rfl⟩ := h; simp only [and_self, dite_true]; exact (kstar_recip T).symm
      · rw [dif_neg (by rintro ⟨rfl, rfl⟩; exact h ⟨rfl, rfl⟩), dif_neg (by rintro ⟨rfl, rfl⟩; exact h ⟨rfl, rfl⟩)]; rfl
  · simp only [hAB, Ne.symm hAB, if_false]; rfl

/-- **Every row with `convArg` is its own converse at its relation's converse**: the obligations enumerated from
    `prims` itself, so a row that sets `convArg` without a proof here fails `rfl`. -/
theorem Prim.convArg_ok (r : Prim) (hr : r ∈ prims) (hk : r.convArg = true) : r.ConvArg := by
  have e : prims.filter (·.convArg) = [starRow] := rfl
  have h := List.mem_filter.2 ⟨hr, hk⟩
  rw [e, List.mem_singleton] at h; subst h; exact Prim.starRow_convArg

/-- The valuation `σ` reads under `ρ`: a substituted variable its term's meaning, any other `ρ`'s. -/
noncomputable def Subst.den (σ : Subst) (ρ : Val) : Val := ⟨fun j A B => match σ j A B with
  | some x => x.den ρ
  | none => ρ j A B, ρ.δ⟩

/-- **Substitution**: `t` with `σ` put for its variables means `t` under the valuation `σ` reads, where no term of `σ`
    reads a variable a binder of `t` binds. -/
theorem Tm.den_subst {A B : Obj} (t : Tm A B) : ∀ (σ : Subst) (ρ ρ' : Val),
    (∀ j C D x, σ j C D = some x → ∀ i ∈ x.fv, i ∉ t.bv) → ρ.δ = ρ'.δ → (∀ i ∈ t.fv, σ.den ρ i = ρ' i) →
    (t.subst σ false).den ρ = t.den ρ' ∧ ∀ ss, (t.subst σ true).argDen ρ ss = t.argDen ρ' ss := by
  induction t with
  | @var A' B' k =>
    intro σ ρ ρ' _ _ h
    refine ⟨?_, fun _ => rfl⟩
    have e := congrFun (congrFun (h k (by simp [Tm.fv])) A') B'
    simp only [Subst.den] at e
    simp only [Tm.subst, Bool.false_eq_true, ↓reduceIte]
    cases hs : σ k A' B' with
    | none => simp only [hs] at e; simp only [Option.getD_none, Tm.den]; exact e
    | some x => simp only [hs] at e; simp only [Option.getD_some]; exact e
  | top V ih | lam V ih =>
    intro σ ρ ρ' hσ hδ h
    exact ⟨by simp only [Tm.subst, Tm.den, (ih σ ρ ρ' (fun j C D x hx i hi hb => hσ j C D x hx i hi
      (by simp [Tm.bv, hb])) hδ fun i hi => h i (by simp [Tm.fv, hi])).1], fun _ => rfl⟩
  | comp R S ihR ihS | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS
  | foldr R S ihR ihS | fold R S ihR ihS =>
    intro σ ρ ρ' hσ hδ h
    exact ⟨by simp only [Tm.subst, Tm.den,
      (ihR σ ρ ρ' (fun j C D x hx i hi hb => hσ j C D x hx i hi (by simp [Tm.bv, hb])) hδ
        fun i hi => h i (by simp [Tm.fv, hi])).1,
      (ihS σ ρ ρ' (fun j C D x hx i hi hb => hσ j C D x hx i hi (by simp [Tm.bv, hb])) hδ
        fun i hi => h i (by simp [Tm.fv, hi])).1], fun _ => rfl⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    intro σ ρ ρ' hσ hδ h
    have g : ∀ {X Y : Obj} (u : Tm X Y), (∀ i ∈ u.bv, i ∈ R.bv ++ S.bv ++ U.bv ++ V.bv) →
        (∀ i ∈ u.fv, i ∈ R.fv ++ S.fv ++ U.fv ++ V.fv) →
        (∀ (σ : Subst) (ρ ρ' : Val), (∀ j C D x, σ j C D = some x → ∀ i ∈ x.fv, i ∉ u.bv) → ρ.δ = ρ'.δ →
          (∀ i ∈ u.fv, σ.den ρ i = ρ' i) →
          (u.subst σ false).den ρ = u.den ρ' ∧ ∀ ss, (u.subst σ true).argDen ρ ss = u.argDen ρ' ss) →
        (u.subst σ false).den ρ = u.den ρ' := fun u hb hf ih =>
      (ih σ ρ ρ' (fun j C D x hx i hi hb' => hσ j C D x hx i hi (by simpa [Tm.bv] using hb i hb')) hδ
        fun i hi => h i (by simpa [Tm.fv] using hf i hi)).1
    exact ⟨by simp only [Tm.subst, Tm.den, g R (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) ihR,
      g S (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) ihS, g U (fun i hi => by simp [hi])
      (fun i hi => by simp [hi]) ihU, g V (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) ihV], fun _ => rfl⟩
  | arg f x ihf ihx =>
    intro σ ρ ρ' hσ hδ h
    have hx := (ihx σ ρ ρ' (fun j C D y hy i hi hb => hσ j C D y hy i hi (by simp [Tm.bv, hb])) hδ
      fun i hi => h i (by simp [Tm.fv, hi])).1
    have hf := (ihf σ ρ ρ' (fun j C D y hy i hi hb => hσ j C D y hy i hi (by simp [Tm.bv, hb])) hδ
      fun i hi => h i (by simp [Tm.fv, hi])).2
    exact ⟨by simp only [Tm.subst, Tm.den, hx, hf], fun _ => by simp only [Tm.subst, Tm.argDen, hx, hf]⟩
  | conv R ih =>
    intro σ ρ ρ' hσ hδ h
    have e := ih σ ρ ρ' (fun j C D x hx i hi hb => hσ j C D x hx i hi (by simp [Tm.bv, hb])) hδ
      fun i hi => h i (by simp [Tm.fv, hi])
    exact ⟨by simp only [Tm.subst, Tm.den, e.1], fun ss => by simp only [Tm.subst, Tm.argDen, e.2 ss]⟩
  | nu k S b ihS ih =>
    intro σ ρ ρ' hσ hδ h
    refine ⟨?_, fun _ => rfl⟩
    simp only [Tm.subst, Tm.den, (ihS σ ρ ρ' (fun j C D x hx i hi hb => hσ j C D x hx i hi (by simp [Tm.bv, hb])) hδ
      fun i hi => h i (by simp [Tm.fv, hi])).1]
    congr 1; funext X; congr 1
    refine (ih (σ.erase k) (ρ.bind k X) (ρ'.bind k X) (fun j C D x hx i hi hb => ?_) hδ fun i hi => ?_).1
    · simp only [Subst.erase] at hx; split at hx
      · cases hx
      · exact hσ j C D x hx i hi (by simp [Tm.bv, hb])
    · exact Subst.den_erase hσ (by simp [Tm.bv]) (fun i hi e => h i (by simp [Tm.fv, hi, e])) i hi
  | mu k _ _ b ih | hylo k _ b ih =>
    intro σ ρ ρ' hσ hδ h
    refine ⟨?_, fun _ => rfl⟩
    simp only [Tm.subst, Tm.den]
    congr 1; funext X
    refine (ih (σ.erase k) (ρ.bind k X) (ρ'.bind k X) (fun j C D x hx i hi hb => ?_) hδ fun i hi => ?_).1
    · simp only [Subst.erase] at hx; split at hx
      · cases hx
      · exact hσ j C D x hx i hi (by simp [Tm.bv, hb])
    · exact Subst.den_erase hσ (by simp [Tm.bv]) (fun i hi e => h i (by simp [Tm.fv, hi, e])) i hi
  | _ => intro σ ρ ρ' _ hδ _; exact ⟨by simp only [Tm.subst, Tm.den, hδ], fun _ => by simp only [Tm.subst, Tm.argDen, hδ]⟩
where
  /-- Under a binder of `k` (`k ∈ bs`, the binders no term of `σ` reads), `σ.erase k` read under `ρ.bind k X` is
      `ρ'.bind k X` wherever `σ` read under `ρ` is `ρ'`. -/
  Subst.den_erase {σ : Subst} {ρ ρ' : Val} {k : Nat} {bs : List Nat} {E F : Obj} {X : _root_.Rel (Obj.El E) (Obj.El F)}
      (hσ : ∀ j C D x, σ j C D = some x → ∀ i ∈ x.fv, i ∉ bs) (hk : k ∈ bs)
      {fs : List Nat} (h : ∀ i ∈ fs, i ≠ k → σ.den ρ i = ρ' i) :
      ∀ i ∈ fs, (σ.erase k).den (ρ.bind k X) i = (ρ'.bind k X) i := by
    intro i hf
    funext C D
    by_cases e : i = k
    · subst e; simp only [Subst.den, Subst.erase, ite_true]; exact congrFun (congrFun Val.bind_same C) D
    · have hi := congrFun (congrFun (h i hf e) C) D
      simp only [Subst.den, Subst.erase, e, ite_false] at hi ⊢
      rw [Val.bind_ne (ρ := ρ') e, ← hi]
      cases hs : σ i C D with
      | none => simp only [Val.bind_ne e]
      | some x => exact (x.den_congr _ _ _ (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun j hj => Val.bind_ne fun ejk => hσ i C D x hs j hj (by subst ejk; exact hk)).1

/-- A spine headed by an argument means its head given every argument after it (`Tm.argDen`). -/
theorem Tm.applyAll_den_arg (ρ : Val) : ∀ {A B C D : Obj} (f : Tm A B) (x : Tm C D) (ys : List Res),
    ((Tm.arg f x).applyAll ys).den ρ = (Tm.arg f x).argDen ρ (ys.map fun y => ⟨y.1, y.2.1, y.2.2.den ρ⟩)
  | _, _, _, _, f, x, [] => by simp only [Tm.applyAll, Tm.den, Tm.argDen, List.map_nil]
  | _, _, _, _, f, x, ⟨_, _, y⟩ :: ys => by
    rw [Tm.applyAll, Tm.applyAll_den_arg ρ (.arg f x) y ys]; simp only [Tm.argDen, List.map_cons]

/-- A call given the arguments `ys` reads the table at its key given their meanings. -/
theorem Tm.applyAll_den_call (ρ : Val) {A B : Obj} (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) :
    ∀ ys : List Res, ((Tm.call (A := A) (B := B) c cv os).applyAll ys).den ρ =
      ρ.δ c os (ys.map fun y => ⟨y.1, y.2.1, y.2.2.den ρ⟩) _ _
  | [] => by simp only [Tm.applyAll, Tm.den, List.map_nil]
  | ⟨_, _, y⟩ :: ys => by rw [Tm.applyAll, Tm.applyAll_den_arg]; simp only [Tm.argDen, List.map_cons]

/-- A term `Subst.ofList bs` puts reads only the variables of the terms of `bs`. -/
theorem Subst.ofList_fv : ∀ (bs : List (Nat × Res)) {j : Nat} {C D : Obj} {x : Tm C D}, Subst.ofList bs j C D = some x →
    ∀ i ∈ x.fv, ∃ b ∈ bs, i ∈ b.2.2.2.fv
  | [], _, _, _, _, h => by simp [Subst.ofList] at h
  | (k, ⟨X, Y, y⟩) :: bs, j, C, D, x, h => by
    intro i hi
    simp only [Subst.ofList] at h
    split_ifs at h with e e'
    · obtain ⟨rfl, rfl⟩ := e'; cases h; exact ⟨_, List.mem_cons_self, hi⟩
    · obtain ⟨b, hb, hb'⟩ := Subst.ofList_fv bs h i hi; exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

theorem Subst.off_fv : ∀ (bs : List (Nat × Res)) {j : Nat} {C D : Obj} {x : Tm C D}, Subst.off bs j C D = some x →
    x.fv = []
  | [], _, _, _, _, h => by simp [Subst.off] at h
  | (k, ⟨X, Y, y⟩) :: bs, j, C, D, x, h => by
    simp only [Subst.off] at h
    split_ifs at h with e e'
    · cases h; rfl
    · exact Subst.off_fv bs h

/-- `Subst.off` puts only `𝟘`. -/
theorem Subst.off_zero : ∀ (bs : List (Nat × Res)) {j : Nat} {C D : Obj} {x : Tm C D}, Subst.off bs j C D = some x →
    x = .zero
  | [], _, _, _, _, h => by simp [Subst.off] at h
  | (k, ⟨X, Y, y⟩) :: bs, j, C, D, x, h => by
    simp only [Subst.off] at h
    split_ifs at h with e e'
    · cases h; rfl
    · exact Subst.off_zero bs h

/-- Where `Subst.off bs` keeps a variable of `bs`, the call's arguments bound (`Val.args`) and the terms put for
    them (`Subst.ofList`) read the same. -/
theorem Subst.off_args (ρ : Val) : ∀ (bs : List (Nat × Res)) (j : Nat) (A B : Obj), j ∈ bs.map (·.1) →
    Subst.off bs j A B = none →
    (Val.args (bs.map (·.1)) ((bs.map (·.2)).map fun y => ⟨y.1, y.2.1, y.2.2.den ρ⟩)).v j A B =
      (Subst.ofList bs).den ρ j A B
  | [], _, _, _, h, _ => by simp at h
  | (k, ⟨X, Y, x⟩) :: bs, j, A, B, hj, ho => by
    by_cases e : j = k
    · subst e
      by_cases h : X = A ∧ Y = B
      · obtain ⟨rfl, rfl⟩ := h
        simp [Subst.den, Subst.ofList, Val.args, Val.bind]
      · simp [Subst.off, h] at ho
    · have hj' : j ∈ bs.map (·.1) := by simpa [e] using hj
      have ho' : Subst.off bs j A B = none := by simpa [Subst.off, e] using ho
      have ih := Subst.off_args ρ bs j A B hj' ho'
      simp only [Subst.den, Subst.ofList, e, ite_false, List.map_cons, Val.args, Val.bind] at ih ⊢
      exact ih

/-- **A derived entry means the body it was cut from**: the call of an entry `c` whose parameters are `bs`'s
    variables, given `bs`'s terms (the caller's own parameters, then the parts cut out), means the entry's body `t` with
    those terms put back (`Subst.ofList`), where `t` reads only `bs`'s variables (`hfv`), each at its term's objects
    (`hz`), and no binder of `t` binds a variable a term reads (`hb`). -/
theorem Tm.derived_den {ρ : Val} {A B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj}
    (bs : List (Nat × Res)) {t : Tm A B} (h : Callee.Has ρ.δ ⟨c, os, bs.map (·.1), A, B, t⟩)
    (hfv : ∀ i ∈ t.fv, i ∈ bs.map (·.1)) (hz : t.subst (Subst.off bs) false = t)
    (hb : ∀ b ∈ bs, ∀ i ∈ b.2.2.2.fv, i ∉ t.bv) :
    ((Tm.call c cv os).applyAll (bs.map (·.2))).den ρ = (t.subst (Subst.ofList bs) false).den ρ := by
  have hof : ∀ j C D x, Subst.ofList bs j C D = some x → ∀ i ∈ x.fv, i ∉ t.bv := fun _ _ _ _ hx i hi => by
    obtain ⟨b, hb', hi'⟩ := Subst.ofList_fv bs hx i hi; exact hb b hb' i hi'
  have hoff : ∀ j C D x, Subst.off bs j C D = some x → ∀ i ∈ x.fv, i ∉ t.bv := fun _ _ _ _ hx i hi => by
    simp [Subst.off_fv bs hx] at hi
  rw [Tm.applyAll_den_call, h, (t.den_subst _ ρ ((Subst.ofList bs).den ρ) hof rfl fun _ _ => rfl).1]
  conv => lhs; rw [← hz]
  conv => rhs; rw [← hz]
  have key : ∀ ρ' : Val, (t.subst (Subst.off bs) false).den ρ' = t.den ((Subst.off bs).den ρ') :=
    fun ρ' => (t.den_subst _ ρ' ((Subst.off bs).den ρ') hoff rfl fun _ _ => rfl).1
  rw [key, key]
  refine (t.den_congr _ _ _ (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => ?_).1
  funext C D
  cases ho : Subst.off bs i C D with
  | some x => simp only [Subst.den, ho, Subst.off_zero bs ho, Tm.den]
  | none => simp only [Subst.den, ho]; exact Subst.off_args ρ bs i C D (hfv i hi) ho

/-- Inside a keyed `μX` the family reads of `X` read its fibres: the valuation `Subst.unkeyed` reads under `X` bound
    keyed is, at each key, the fibre valuation with `X`'s fibre bound. -/
theorem Subst.unkeyed_fib (ρ : Val) (I : Obj) (k : Nat) {A B : Obj} (Y : _root_.Rel (Obj.El (.prod I A)) (Obj.El B))
    (i : I.El) : ((Subst.unkeyed I k A B).den (ρ.bind k Y)).fib I i = (ρ.fib I i).bind k fun a c => Y (i, a) c := by
  have hI : Obj.prod I A ≠ I := fun h => by have := congrArg sizeOf h; simp only [Obj.prod.sizeOf_spec] at this; omega
  refine Val.ext (fun j => ?_) rfl; funext X' Y' a c
  by_cases hj : j = k
  · subst hj
    by_cases e : A = X' ∧ B = Y'
    · obtain ⟨rfl, rfl⟩ := e
      simp [Val.fib, Subst.den, Subst.unkeyed, Tm.unkey_den, Tm.den, Val.bind, rpair, graph]
    · have e' : ¬ (X' = A ∧ Y' = B) := fun ⟨h1, h2⟩ => e ⟨h1.symm, h2.symm⟩
      simp [Val.fib, Subst.den, Subst.unkeyed, Val.bind, e, e', hI]
  · simp [Val.fib, Subst.den, Subst.unkeyed, Val.bind, hj]

/-- `μ` crosses an order isomorphism `e`: the prefixed points of `e φ e⁻¹` are the images of those of `φ`, and `e` keeps
    their meet, so no monotonicity is asked. -/
theorem mu_orderIso {α β γ δ : Type} (e : _root_.Rel α β ≃o _root_.Rel γ δ) (f : _root_.Rel α β → _root_.Rel α β) :
    mu (fun Y => e (f (e.symm Y))) = e (mu f) := by
  rw [mu_eq_sInf, mu_eq_sInf, e.map_sInf, ← sInf_image]
  congr 1; ext Y
  exact ⟨fun h => ⟨e.symm Y, e.le_symm_apply.2 h, e.apply_symm_apply Y⟩,
    fun ⟨X, hX, hY⟩ => by subst hY; simp only [Set.mem_setOf_eq, e.symm_apply_apply]; exact e.monotone hX⟩

/-- A family `F : ι ⟶ α×β` read keyed, `Fᴵ : ι×α ⟶ β` with `Fᴵ (i,a) b = F i (a,b)` (`Tm.liftK`'s form): an order
    isomorphism, so `μ` crosses it (`mu_orderIso`). -/
def keyIso {α β ι : Type} : _root_.Rel ι (α × β) ≃o _root_.Rel (ι × α) β where
  toFun F p b := F p.1 (p.2, b)
  invFun Y i q := Y (i, q.1) q.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h i q hq => h (i, q.1) q.2 hq, fun h p b hb => h p.1 (p.2, b) hb⟩

/-- A lifted term means the family of the term's meanings at the fibres, `(lift t).den ρ = fam fun i => t.den ρᵢ`
    (`Rel.Prog.fam G = fun i p => G i p.1 p.2` unfolded, `ρᵢ` = `ρ.fib I i`), by induction on `t`. -/
theorem Tm.lift_den {I : Obj} (ρ : Val) {A B : Obj} (t : Tm A B) {l : Tm I (.prod A B)} (h : t.lift cd I = some l) :
    l.den ρ = fun i p => t.den (ρ.fib I i) p.1 p.2 := by
  -- with a row's spine at the keyed objects (`Tm.liftRow`): the keyed fibres of the spine given the fibres
  suffices H : ∀ {A B : Obj} (t : Tm A B) (ρ : Val),
      (∀ l : Tm I (.prod A B), t.lift cd I = some l → l.den ρ = fun i p => t.den (ρ.fib I i) p.1 p.2) ∧
      (∀ (fs : List ((X : Obj) × (Y : Obj) × (I.El → _root_.Rel (Obj.El X) (Obj.El Y)))) (f' : Tm (.prod I A) (.prod I B)),
        t.liftRow cd I (fs.map fun F => (F.1, F.2.1)) = some f' →
        f'.argDen ρ (fs.map fun ⟨X, Y, F⟩ => ⟨.prod I X, .prod I Y, keyOf F⟩) =
          keyOf fun i => t.argDen (ρ.fib I i) (fs.map fun ⟨X, Y, F⟩ => ⟨X, Y, F i⟩)) ∧
      ∀ (l : Tm I (.prod A B)) (k : Tm (.prod I A) B), t.lift cd I = some l → t.liftK cd I l = some k →
        k.den ρ = fun p c => t.den (ρ.fib I p.1) p.2 c from (H t ρ).1 l h
  intro A B t
  induction t with
  | var k => exact fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => by cases h; rfl) (fun _ _ h => by simp [Tm.liftRow] at h)
  | top V ih =>
    refine fun ρ => ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k _ hk => ?_⟩
    rotate_left
    · simp only [Tm.liftK] at hk; split at hk
      · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hk
      obtain ⟨V', hV, rfl⟩ := hk
      funext p c; rcases p with ⟨i, a⟩
      simp [Tm.den, (ih ρ).1 _ hV, Relation.Comp, graph, Prod.exists]
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨V', hV, rfl⟩ := h
    funext i p; rcases p with ⟨a, b⟩
    simp [Tm.den, (ih ρ).1 _ hV, Relation.Comp, rpair, graph]
  | comp R S ihR ihS =>
    refine fun ρ => ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k hl hk => ?_⟩
    · simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨S', hS, k, hk, R', hR, rfl⟩ := h
      funext i p; rcases p with ⟨a, c⟩
      simp [Tm.den, (ihR ρ).1 _ hR, (ihS ρ).2.2 _ _ hS hk, Relation.Comp, rpair, graph]
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨R', hR, kR, hkR, S', hS, kS, hkS, rfl⟩ := hk
    funext p c; rcases p with ⟨i, a⟩
    simp [Tm.den, (ihR ρ).2.2 _ _ hR hkR, (ihS ρ).2.2 _ _ hS hkS, Relation.Comp, rpair, graph]
  | conv R ih =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨R', hR, rfl⟩ := h
    funext i p; rcases p with ⟨a, b⟩
    simp [Tm.den, (ih ρ).1 _ hR, Relation.Comp, rpair, graph]
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS =>
    refine fun ρ => ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k hl hk => ?_⟩
    · simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨R', hR, S', hS, rfl⟩ := h
      funext i p; rcases p with ⟨a, b⟩
      simp [Tm.den, (ihR ρ).1 _ hR, (ihS ρ).1 _ hS]
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨R', hR, kR, hkR, S', hS, kS, hkS, rfl⟩ := hk
    funext p c; rcases p with ⟨i, a⟩
    simp [Tm.den, (ihR ρ).2.2 _ _ hR hkR, (ihS ρ).2.2 _ _ hS hkS]
  | pair R S ihR ihS =>
    refine fun ρ => ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k hl hk => ?_⟩
    · simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨R', hR, S', hS, h⟩ := h
      split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h <;> obtain ⟨k, hk, rfl⟩ := h <;>
        funext i p <;> rcases p with ⟨a, b, c⟩
      · simp [Tm.den, (ihR ρ).2.2 _ _ hR hk, (ihS ρ).1 _ hS, Relation.Comp, rpair, graph, and_comm]
      · simp [Tm.den, (ihR ρ).1 _ hR, (ihS ρ).2.2 _ _ hS hk, Relation.Comp, rpair, graph]
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨R', hR, kR, hkR, S', hS, kS, hkS, rfl⟩ := hk
    funext p c; rcases p with ⟨i, a⟩
    rcases c with ⟨b, d⟩
    simp [Tm.den, (ihR ρ).2.2 _ _ hR hkR, (ihS ρ).2.2 _ _ hS hkS, rpair, graph, Relation.Comp]
  | ldiv R S U V ihR ihS ihU ihV =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨R', hR, S', hS, U', hU, V', hV, rfl⟩ := h
    exact Tm.ldivFam_den ρ ((ihR ρ).1 _ hR) ((ihS ρ).1 _ hS) ((ihU ρ).1 _ hU) ((ihV ρ).1 _ hV)
  | rdiv R S U V ihR ihS ihU ihV =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨R', hR, S', hS, U', hU, V', hV, rfl⟩ := h
    have hc : ∀ {X Y : Obj} (l : Tm I (.prod X Y)) (T : I.El → _root_.Rel (Obj.El X) (Obj.El Y)),
        l.den ρ = (fun i p => T i p.1 p.2) → (Tm.comp l (.pair .outr .outl)).den ρ = fun i p => (T i)° p.1 p.2 :=
      fun l T h => by funext i p; rcases p with ⟨a, b⟩; simp [Tm.den, h, Relation.Comp, rpair, graph, flip]
    exact hc _ _ (Tm.ldivFam_den ρ (hc _ _ ((ihS ρ).1 _ hS)) (hc _ _ ((ihR ρ).1 _ hR)) ((ihV ρ).1 _ hV) ((ihU ρ).1 _ hU))
  | lam R ih =>
    refine fun ρ => ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k _ hk => ?_⟩
    · simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨R', hR, rfl⟩ := h
      funext i p; rcases p with ⟨a, ys⟩
      simp only [Tm.unkey_den, Tm.den, Tm.key_den, (ih ρ).1 _ hR, lamDen_iff, rpair, graph, Relation.Comp]
      simp [Prod.exists]
    · simp only [Tm.liftK] at hk; split at hk
      · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hk
      obtain ⟨R', hR, kR, hkR, rfl⟩ := hk
      funext p ys; rcases p with ⟨i, a⟩
      simp only [Tm.den, (ih ρ).2.2 _ _ hR hkR, lamDen_iff]
  | fold e S ihe ihS =>
    refine fun ρ => ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k _ hk => ?_⟩
    · simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e', he, S', hS, kS, hkS, rfl⟩ := h
      have hS' : (Tm.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (.pair .outl kS)).den ρ =
          fun p q => p.1.1 = q.1 ∧ S.den (ρ.fib I p.1.1) (p.1.2, p.2) q.2 := by
        funext p q; rcases q with ⟨j, b⟩; simp [Tm.den, (ihS ρ).2.2 _ _ hS hkS, Relation.Comp, rpair, graph, eq_comm]
      generalize Tm.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (.pair .outl kS) = T at hS' ⊢
      funext i p; rcases p with ⟨xs, w⟩
      simp only [Tm.unkey_den, Tm.den, Tm.key_den]
      rw [hS', (ihe ρ).1 _ he]
      simpa [Relation.Comp, graph] using foldDen_key (fun j => e.den (ρ.fib I j)) (fun j => S.den (ρ.fib I j)) xs i w
    -- keyed, the row `foldI`: at the key `i`, the fold of `e`'s and `S`'s fibres (`foldIDen_iff`)
    · simp only [Tm.liftK] at hk; split at hk
      · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hk
      obtain ⟨e', he, S', hS, kS, hkS, rfl⟩ := hk
      have hS' : (Tm.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (.pair .outl kS)).den ρ =
          fun p q => p.1.1 = q.1 ∧ S.den (ρ.fib I p.1.1) (p.1.2, p.2) q.2 := by
        funext p q; rcases q with ⟨j, b⟩; simp [Tm.den, (ihS ρ).2.2 _ _ hS hkS, Relation.Comp, rpair, graph, eq_comm]
      generalize Tm.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (.pair .outl kS) = T at hS' ⊢
      funext p w; rcases p with ⟨i, xs⟩
      simp only [Tm.den, Tm.argDen, (ihe ρ).1 _ he, Prim.den_foldIRow]
      apply propext; rw [foldIDen_iff, hS']
      simp only [Tm.den, true_and]
  | foldr e S ihe ihS =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨e', he, S', hS, kS, hkS, rfl⟩ := h
    have hS' : (Tm.comp (.pair (.comp .outr .outl) (.pair .outl (.comp .outr .outr))) (.pair .outl kS)).den ρ =
        fun p q => p.2.1 = q.1 ∧ S.den (ρ.fib I p.2.1) (p.1, p.2.2) q.2 := by
      funext p q; rcases q with ⟨j, b⟩; simp [Tm.den, (ihS ρ).2.2 _ _ hS hkS, Relation.Comp, rpair, graph, eq_comm]
    generalize Tm.comp (.pair (.comp .outr .outl) (.pair .outl (.comp .outr .outr))) (.pair .outl kS) = T at hS' ⊢
    funext i p; rcases p with ⟨xs, w⟩
    simp only [Tm.unkey_den, Tm.den, Tm.key_den]
    rw [hS', (ihe ρ).1 _ he]
    simpa [Relation.Comp, graph] using foldrDen_key (fun j => e.den (ρ.fib I j)) (fun j => S.den (ρ.fib I j)) xs i w
  | nu k S b ihS ihb =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨S', hS, b', hb, rfl⟩ := h
    simp only [Tm.den, (ihS ρ).1 _ hS, fun X => (ihb (ρ.bind k X)).1 _ hb, Val.fib_bind]
    exact nu_fam (fun i X => S.den (ρ.fib I i) ⊓ b.den ((ρ.fib I i).bind k X))
  | @mu A B k w n b ih =>
    have h1 : ∀ ρ (l : Tm I (.prod A B)), (Tm.mu k w n b).lift cd I = some l →
        l.den ρ = fun i p => (Tm.mu k w n b).den (ρ.fib I i) p.1 p.2 := fun ρ l h => by
      simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b', hb, rfl⟩ := h
      simp only [Tm.den, fun X => (ih (ρ.bind k X)).1 _ hb, Val.fib_bind]
      exact mu_fam (fun i X => b.den ((ρ.fib I i).bind k X))
    refine fun ρ => ⟨h1 ρ, fun _ _ h => by simp [Tm.liftRow] at h, fun l kt hl hk => ?_⟩
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
    split at hk
    · next t' hd =>
      cases hk
      simp only [bind, Option.bind_eq_some_iff] at hd
      obtain ⟨b', hb', kb, hkb, hd⟩ := hd
      split at hd
      · cases hd
      next hbv =>
      cases hd
      -- the body read through `Subst.unkeyed` is `b` at the fibres with `X`'s fibre bound (`den_subst`)
      have e : ∀ Y : _root_.Rel (Obj.El (.prod I A)) (Obj.El B),
          (kb.subst (Subst.unkeyed I k A B) false).den (ρ.bind k Y) =
            fun p c => b.den ((ρ.fib I p.1).bind k fun a c => Y (p.1, a) c) p.2 c := fun Y => by
        rw [(Tm.den_subst kb _ _ _ (fun j C D x hx i hi => ?_) (by rfl) fun _ _ => rfl).1, (ih _).2.2 b' kb hb' hkb]
        · funext p c; rw [Subst.unkeyed_fib]
        · simp only [Subst.unkeyed] at hx; split at hx
          · next hj =>
            obtain ⟨rfl, rfl, rfl⟩ := hj; cases hx
            simp [Tm.unkey, Tm.dom, Tm.fv] at hi; subst hi; exact hbv
          · cases hx
      simp only [Tm.den, e]
      -- `μ` crosses the keyed form of a family (`keyIso`), then is taken key by key (`mu_fam`)
      exact (mu_orderIso keyIso
        fun F i p => b.den ((ρ.fib I i).bind k fun a c => F i (a, c)) p.1 p.2).trans
        (congrArg keyIso (mu_fam fun i X => b.den ((ρ.fib I i).bind k X)))
    · cases hk
      funext p c; rcases p with ⟨i, a⟩
      simp [Tm.den, Tm.key_den, h1 ρ l hl, Relation.Comp, rpair, graph]
  | hylo k w b ih =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b', hb, rfl⟩ := h
    simp only [Tm.den, fun X => (ih (ρ.bind k X)).1 _ hb, Val.fib_bind]
    exact mu_fam (fun i X => b.den ((ρ.fib I i).bind k X))
  | prim r =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun fs f' h => ?_)
    · simp only [Tm.lift, Option.some.injEq] at h; subst h; exact Tm.const_den I ρ _
    simp only [Tm.liftRow] at h
    split at h
    · next hk =>
      cases h
      obtain ⟨p, hp, hk⟩ := List.any_eq_true.1 hk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨hl, hs⟩, ho⟩, hq⟩ := hk
      simp only [Tm.argDen]
      rw [Prim.den_of_sym (r' := p) hs.symm (by simpa [List.map_map, Function.comp_def] using hq.symm),
        Prim.keyLifts_ok p hp hl I _ _ fs]
      congr 1; funext i
      exact Prim.den_of_sym hs (by simpa [List.map_map, Function.comp_def] using ho)
    · cases h
  | arg f x ihf ihx =>
    have hka : ∀ ρ a', Tm.keyArg cd (x.lift cd I) (x.liftK cd I) = some a' → a'.den ρ = keyOf fun i => x.den (ρ.fib I i) := by
      intro ρ a' h
      simp only [Tm.keyArg, bind, Option.bind_eq_some_iff] at h
      obtain ⟨x', hx, h⟩ := h
      split at h
      · simp only [pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨kx, hkx, rfl⟩ := h
        funext p q; simp [Tm.den, (ihx ρ).2.2 x' kx hx hkx, keyOf, rpair, graph, eq_comm]
      · cases h; rw [Tm.key_den, (ihx ρ).1 x' hx]; funext p q; simp [keyOf, rpair, graph, eq_comm]
    have hr : ∀ ρ (fs : List ((X : Obj) × (Y : Obj) × (I.El → _root_.Rel (Obj.El X) (Obj.El Y)))) f',
        (Tm.arg f x).liftRow cd I (fs.map fun F => (F.1, F.2.1)) = some f' →
        f'.argDen ρ (fs.map fun ⟨X, Y, F⟩ => ⟨.prod I X, .prod I Y, keyOf F⟩) =
          keyOf fun i => (Tm.arg f x).argDen (ρ.fib I i) (fs.map fun ⟨X, Y, F⟩ => ⟨X, Y, F i⟩) := by
      intro ρ fs f' h
      simp only [Tm.liftRow, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨g', hg, a', ha, rfl⟩ := h
      have hk := hka ρ a' ha
      have e := (ihf ρ).2.1 (⟨_, _, fun i => x.den (ρ.fib I i)⟩ :: fs) g' (by simpa using hg)
      simp only [Tm.argDen, hk]; simpa using e
    refine fun ρ => ?_
    have h1 : ∀ l, (Tm.arg f x).lift cd I = some l → l.den ρ = fun i p => (Tm.arg f x).den (ρ.fib I i) p.1 p.2 := by
      intro l h
      simp only [Tm.lift] at h
      split at h
      · next hc =>
        cases h
        rw [Tm.const_den]
        funext i p
        exact congrFun (congrFun ((Tm.den_congr _ _ ρ (ρ.fib I i) (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun j hj => by simp_all).1) p.1) p.2
      · simp only [bind, pure, Option.bind_eq_some_iff] at h
        obtain ⟨x', hx, h⟩ := h
        cases hrd : Tm.liftRanDom I f x' with
        | some r =>
          rw [hrd] at h; cases h
          exact Tm.liftRanDom_den ρ f x x' hrd ((ihx ρ).1 x' hx)
        | none =>
        rw [hrd] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨g', hg, a', ha, rfl⟩ := h
        have e := hr ρ [] (.arg g' a') (by simp [Tm.liftRow, hg, ha])
        funext i p
        rw [Tm.unkey_den]
        simpa [Tm.den, Tm.argDen, keyOf, rpair, graph] using congrFun (congrFun e (i, p.1)) (i, p.2)
    refine ⟨h1, hr ρ, fun l k hl hk => ?_⟩
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact Tm.liftK_closed_den ρ _ ‹_›
    split at hk
    · next k' hd =>
      cases hk
      simp only [bind, Option.bind_eq_some_iff] at hd
      obtain ⟨x', hx', kx, hkx, hd⟩ := hd
      exact Tm.liftDomK_den ρ f x kx hd ((ihx ρ).2.2 x' kx hx' hkx)
    split at hk
    · cases hk
      funext p c; rcases p with ⟨i, a⟩
      simp [Tm.den, Tm.key_den, h1 l hl, Relation.Comp, rpair, graph]
    split at hk
    · next k' hd =>
      cases hk
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hd
      obtain ⟨g', hg, a', ha, rfl⟩ := hd
      have e := hr ρ [] (.arg g' a') (by simp [Tm.liftRow, hg, ha])
      funext p c; rcases p with ⟨i, a⟩
      have e' := fun q => congrFun (congrFun e (i, a)) q
      simp only [Tm.den, Tm.argDen, keyOf, rpair, graph, Relation.Comp, Prod.exists, List.map_nil] at e' ⊢
      apply propext; constructor
      · rintro ⟨j, b, h, rfl⟩; exact ((e' (j, c)).mp h).2
      · intro h; exact ⟨i, c, (e' (i, c)).mpr ⟨rfl, h⟩, rfl⟩
    · cases hk
      funext p c; rcases p with ⟨i, a⟩
      simp [Tm.den, Tm.key_den, h1 l hl, Relation.Comp, rpair, graph]
  | _ =>
    refine fun ρ => Tm.liftK_and ρ (fun _ => rfl) (fun l h => ?_) (fun _ _ h => by simp [Tm.liftRow] at h)
    simp only [Tm.lift, Option.some.injEq] at h
    subst h; exact Tm.const_den I ρ _

/-- `Schema.proj` commutes with a map `φ` that commutes with `fst` and `snd`: a row of a column set's projection is the
    projection of its row, the projection of a `WF` value is the value's. -/
theorem Schema.proj_nat {V W : Obj → Type} {fV : ∀ {A B : Obj}, V (.prod A B) → V A} {sV : ∀ {A B : Obj}, V (.prod A B) → V B}
    {fW : ∀ {A B : Obj}, W (.prod A B) → W A} {sW : ∀ {A B : Obj}, W (.prod A B) → W B} (φ : ∀ {X : Obj}, V X → W X)
    (hf : ∀ {A B : Obj} (x : V (.prod A B)), φ (fV x) = fW (φ x)) (hs : ∀ {A B : Obj} (x : V (.prod A B)), φ (sV x) = sW (φ x)) :
    ∀ (R : List (String × Obj)) (k : Nat) {B : Obj} (hB : R[k]?.map Prod.snd = some B) (x : V (Schema.objR .long .prod R)),
    φ (Schema.proj fV sV R k hB x) = Schema.proj fW sW R k hB (φ x)
  | [], _, _, h, _ => by simp at h
  | [_], _ + 1, _, h, _ => by simp at h
  | [_], 0, _, h, x => by obtain rfl := Option.some.inj h; rfl
  | _ :: _ :: _, 0, _, h, x => by obtain rfl := Option.some.inj h; exact hs x
  | _ :: g :: R, k + 1, _, h, x => by
    show φ (Schema.proj fV sV (g :: R) k h (fV x)) = Schema.proj fW sW (g :: R) k h (fW (φ x))
    exact (Schema.proj_nat (fV := fV) (sV := sV) (fW := fW) (sW := sW) φ hf hs (g :: R) k h (fV x)).trans
      (congrArg _ (hf x))

/-- `Schema.proj` on the `outl`/`outr` chain after `x` means `x` then the projection of a row. -/
theorem Schema.proj_den (ρ : Val) {X : Obj} : ∀ (R : List (String × Obj)) (k : Nat) {B : Obj}
    (hB : R[k]?.map Prod.snd = some B) (x : Tm X (Schema.objR .long .prod R)),
    (Schema.proj (V := Tm X) (·.comp .outl) (·.comp .outr) R k hB x).den ρ =
      x.den ρ ≫ graph (Schema.proj (V := Obj.El) Prod.fst Prod.snd R k hB)
  | [], _, _, h, _ => by simp at h
  | [_], _ + 1, _, h, _ => by simp at h
  | [_], 0, _, h, x => by
    obtain rfl := Option.some.inj h
    funext a c; apply propext; constructor
    · intro hx; exact ⟨c, hx, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact hb
  | _ :: _ :: _, 0, _, h, x => by obtain rfl := Option.some.inj h; rfl
  | _ :: g :: R, k + 1, _, h, x => by
    show (Schema.proj (V := Tm X) (·.comp .outl) (·.comp .outr) (g :: R) k h (x.comp .outl)).den ρ =
      x.den ρ ≫ graph fun y => Schema.proj (V := Obj.El) Prod.fst Prod.snd (g :: R) k h y.1
    rw [Schema.proj_den ρ (g :: R) k h]
    funext a c; apply propext; constructor
    · rintro ⟨b, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩

/-- **`π(k)` is the `outl`/`outr` chain** to the column `k` of `R` (decision D): one node, the same relation, so every
    law of the binary product applies to it. -/
theorem Tm.pi_den (ρ : Val) (R : List (String × Obj)) (k : Nat) {B : Obj} (hB : R[k]?.map Prod.snd = some B) :
    (Tm.pi R k rfl hB).den ρ = (Schema.proj (V := Tm _) (·.comp .outl) (·.comp .outr) R k hB .id).den ρ := by
  rw [Schema.proj_den]; funext a c; apply propext; constructor
  · intro h; exact ⟨a, rfl, h⟩
  · rintro ⟨b, rfl, h⟩; exact h

/-! ### Substitution -/

/-- A call's arguments `xs` for its variables `ks`, one for one, as `Val.args` binds their meanings: at other objects,
    and for every other variable, `𝟘`, since a call's body reads no variable of its caller. -/
def Subst.args : List Nat → List ((C D : Obj) × Tm C D) → Subst
  | k :: ks, ⟨C, D, x⟩ :: xs => fun j A B =>
    if j = k then some (if h : C = A ∧ D = B then h.1 ▸ h.2 ▸ x else .zero) else Subst.args ks xs j A B
  | [], _ => fun _ _ _ => some .zero
  | _ :: _, [] => fun _ _ _ => some .zero

/-- A spine `f` given the arguments `xs` (`Elab.callNode`'s fold) means `f` given their meanings first. -/
theorem Tm.argDen_spine {A B : Obj} (ρ : Val) (xs : List ((C D : Obj) × Tm C D)) : ∀ (f : Tm A B) (ss : List Sem),
    (xs.foldl (fun f x => .arg f x.2.2) f).argDen ρ ss = f.argDen ρ (xs.map (fun x => ⟨_, _, x.2.2.den ρ⟩) ++ ss) := by
  induction xs with
  | nil => intro f ss; rfl
  | cons x xs ih => intro f ss; rw [List.foldl_cons, ih]; rfl

theorem Subst.args_fv : ∀ (ks : List Nat) (xs : List ((C D : Obj) × Tm C D)) j A B x, Subst.args ks xs j A B = some x →
    ∀ i ∈ x.fv, ∃ y ∈ xs, i ∈ y.2.2.fv
  | k :: ks, ⟨C, D, y⟩ :: xs, j, A, B, x, hx, i, hi => by
    simp only [Subst.args] at hx
    split at hx
    · cases hx
      split at hi
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨C, D, y⟩, List.mem_cons_self, hi⟩
      · simp [Tm.fv] at hi
    · obtain ⟨y', hy', hi'⟩ := Subst.args_fv ks xs j A B x hx i hi
      exact ⟨y', List.mem_cons_of_mem _ hy', hi'⟩
  | [], _, _, _, _, x, hx, i, hi => by simp only [Subst.args, Option.some.injEq] at hx; subst hx; simp [Tm.fv] at hi
  | _ :: _, [], _, _, _, x, hx, i, hi => by simp only [Subst.args, Option.some.injEq] at hx; subst hx; simp [Tm.fv] at hi

theorem Subst.den_args (ρ : Val) : ∀ (ks : List Nat) (xs : List ((C D : Obj) × Tm C D)),
    ((Subst.args ks xs).den ρ).v = (Val.args ks (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩)).v
  | k :: ks, ⟨C, D, y⟩ :: xs => by
    funext j A B
    by_cases e : j = k
    · subst e
      simp only [Subst.den, Subst.args, ite_true, List.map_cons, Val.args, Val.bind]
      by_cases h : C = A ∧ D = B
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp only [dif_neg h, Tm.den]
    · have := congrFun (congrFun (congrFun (Subst.den_args ρ ks xs) j) A) B
      simp only [Subst.den, Subst.args, e, ite_false, List.map_cons, Val.args, Val.bind] at this ⊢
      exact this
  | [], _ => by funext j A B; simp [Subst.den, Subst.args, Val.args, Val.empty, Tm.den]
  | _ :: _, [] => by funext j A B; simp [Subst.den, Subst.args, Val.args, Val.empty, Tm.den]

/-- **A call means its entry's body with its arguments put for its variables** (`Tm.subst`): `c(xs)` and its
    expansion read one relation, where no argument reads a variable a binder of the body binds. -/
theorem Tm.den_call {A B : Obj} (ks : List Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (b : Tm A B)
    (xs : List ((C D : Obj) × Tm C D)) (ρ : Val) (hc : Callee.Has ρ.δ ⟨c, os, ks, A, B, b⟩)
    (h : ∀ y ∈ xs, ∀ i ∈ y.2.2.fv, i ∉ b.bv) :
    (xs.foldl (fun f x => .arg f x.2.2) (Tm.call (A := A) (B := B) c cv os)).den ρ =
      (b.subst (Subst.args ks xs) false).den ρ := by
  rw [(b.den_subst _ ρ ⟨(Val.args ks (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩)).v, ρ.δ⟩
    (fun j C D x hx i hi => let ⟨y, hy, hi'⟩ := Subst.args_fv ks xs j C D x hx i hi; h y hy i hi') rfl
    fun i _ => congrFun (Subst.den_args ρ ks xs) i).1, ← hc]
  clear h hc
  obtain rfl | ⟨ys, x, rfl⟩ := xs.eq_nil_or_concat
  · rfl
  · simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, Tm.den, Tm.argDen_spine,
      Tm.argDen, List.map_append,
      List.map_cons, List.map_nil]

/-! ### Monotoneity -/

/-- `ρ'` grows `ρ` at the variable `k` and agrees with it at every other. -/
def Val.Grow (k : Nat) (ρ ρ' : Val) : Prop := ((∀ A B, ρ k A B ≤ ρ' k A B) ∧ ρ.δ = ρ'.δ) ∧ ∀ i, i ≠ k → ρ i = ρ' i

/-- `X ≤ Y` read with the sign `s`: `true` keeps it, `false` turns it round. -/
def sle (s : Bool) {A B : Obj} (X Y : _root_.Rel (Obj.El A) (Obj.El B)) : Prop := cond s (X ≤ Y) (Y ≤ X)

theorem Val.Grow.congr {k : Nat} {ρ ρ' : Val} (g : Grow k ρ ρ') {A B : Obj} {t : Tm A B}
    (h : t.fv.contains k = false) : t.den ρ = t.den ρ' :=
  (t.den_congr _ ρ ρ' (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rw [g.1.2]) fun i hi => g.2 i fun e => by subst e; simp [hi] at h).1

theorem Val.Grow.bind {k j : Nat} {ρ ρ' : Val} (g : Grow k ρ ρ') (hj : j ≠ k) {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) :
    Grow k (ρ.bind j X) (ρ'.bind j X) := by
  refine ⟨⟨fun A' B' => ?_, g.1.2⟩, fun i hi => ?_⟩
  · rw [Val.bind_ne (Ne.symm hj), Val.bind_ne (Ne.symm hj)]; exact g.1.1 A' B'
  · by_cases e : i = j
    · subst e; exact Val.bind_same
    · rw [Val.bind_ne e, Val.bind_ne e]; exact g.2 i hi

/-- Binding `k` to a larger `Y` grows the valuation at `k`. -/
theorem Val.Grow.of_le {k : Nat} {ρ : Val} {X Y : _root_.Rel (Obj.El A) (Obj.El B)} (hXY : X ≤ Y) : Grow k (ρ.bind k X) (ρ.bind k Y) := by
  refine ⟨⟨fun A' B' => ?_, rfl⟩, fun i hi => by rw [Val.bind_ne hi, Val.bind_ne hi]⟩
  simp only [Val.bind, if_true]
  by_cases h : A = A' ∧ B = B'
  · obtain ⟨rfl, rfl⟩ := h; simpa using hXY
  · simp only [dif_neg h]; exact _root_.le_refl _

section ops
variable {D E F : Obj}

theorem comp_le' {X X' : _root_.Rel (Obj.El A) (Obj.El B)} {Y Y' : _root_.Rel (Obj.El B) (Obj.El C)} (hX : X ≤ X') (hY : Y ≤ Y') : X ≫ Y ≤ X' ≫ Y' :=
  fun a c h => by
    rw [comp_apply] at h ⊢; obtain ⟨b, h1, h2⟩ := h; exact ⟨b, hX _ _ h1, hY _ _ h2⟩

theorem conv_le' {X X' : _root_.Rel (Obj.El A) (Obj.El B)} (hX : X ≤ X') : X° ≤ X'° :=
  fun a b h => by rw [recip_apply] at h ⊢; exact hX _ _ h

@[gcongr] theorem ldiv_le {R : _root_.Rel (Obj.El A) (Obj.El B)} {S S' : _root_.Rel (Obj.El A) (Obj.El C)} {U U' : _root_.Rel (Obj.El B) (Obj.El B)} {V V' : _root_.Rel (Obj.El C) (Obj.El C)} (hS : S ≤ S') (hU : U ≤ U')
    (hV : V ≤ V') : ldivDen R S U V ≤ ldivDen R S' U' V' :=
  fun _ _ h => have h := ldivDen_iff.1 h
    ldivDen_iff.2 ⟨fun a ha => hS _ _ (h.1 a ha),
      h.2.imp id fun ⟨⟨b', hb⟩, c', hc⟩ => ⟨⟨b', hU _ _ hb⟩, c', hV _ _ hc⟩⟩

@[gcongr] theorem rdiv_le {R R' : _root_.Rel (Obj.El A) (Obj.El C)} {S : _root_.Rel (Obj.El B) (Obj.El C)} {U U' : _root_.Rel (Obj.El A) (Obj.El A)} {V V' : _root_.Rel (Obj.El B) (Obj.El B)} (hR : R ≤ R') (hU : U ≤ U')
    (hV : V ≤ V') : rdivDen R S U V ≤ rdivDen R' S U' V' :=
  fun _ _ h => have h := rdivDen_iff.1 h
    rdivDen_iff.2 ⟨fun c hc => hR _ _ (h.1 c hc),
      h.2.imp id fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨⟨a, hU _ _ ha⟩, b, hV _ _ hb⟩⟩

theorem pair_le {X X' : _root_.Rel (Obj.El A) (Obj.El B)} {Y Y' : _root_.Rel (Obj.El A) (Obj.El C)} (hX : X ≤ X') (hY : Y ≤ Y') : rpair X Y ≤ rpair X' Y' :=
  fun _ _ h => ⟨hX _ _ h.1, hY _ _ h.2⟩

-- `est` drops `b` only where `Q` fails, so a larger `Q` drops fewer
@[gcongr] theorem est_le {Q Q' : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))} (hQ : Q ≤ Q') : estDen Q ≤ estDen Q' :=
  fun _ _ h => (estDen_iff ..).2 (let h := (estDen_iff ..).1 h; ⟨h.1, fun ⟨c, hc, hne, hq⟩ => h.2 ⟨c, hc, hne, fun h' => hq (hQ _ _ h')⟩⟩)

@[gcongr] theorem ordRelDen_le (s : Bool) (A : Obj) {U U' : _root_.Rel (Obj.El A) (Obj.El A)} (hU : U ≤ U') :
    ordRelDen s A U ≤ ordRelDen s A U' := by
  cases A
  case atom t =>
    refine fun _ _ h => ?_
    cases s <;> simp only [ordRelDen, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> (first | rw [leqDen_iff] at h ⊢ | rw [ltDen_iff] at h ⊢) <;>
      obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩, e⟩ := h <;> exact ⟨⟨v, hU _ _ hv⟩, ⟨v', hU _ _ hv'⟩, e⟩
  all_goals
    rintro _ _ ⟨x, ⟨e1, v, hv, hv'⟩, y, hxy, e2, w, hw, hw'⟩
    exact ⟨x, ⟨e1, v, hU _ _ hv, hU _ _ hv'⟩, y, hxy, e2, w, hU _ _ hw, hU _ _ hw'⟩

@[gcongr] theorem foldr_le {e e' : _root_.Rel (Obj.El B) (Obj.El B)} {S S' : _root_.Rel (Obj.El (.prod A B)) (Obj.El B)} (he : e ≤ e') (hS : S ≤ S') :
    foldrDen e S ≤ foldrDen e' S' :=
  fun _ _ h =>
    let ⟨ys, hy, ⟨a, ha⟩, hs, hw⟩ := (foldrDen_iff _ _ _ _).1 h
    (foldrDen_iff _ _ _ _).2 ⟨ys, hy, ⟨a, he _ _ ha⟩, fun t ht => hS _ _ (hs t ht), hw⟩

@[gcongr] theorem fold_le {e e' : _root_.Rel (Obj.El B) (Obj.El B)} {S S' : _root_.Rel (Obj.El (.prod B A)) (Obj.El B)} (he : e ≤ e') (hS : S ≤ S') :
    foldDen e S ≤ foldDen e' S' :=
  fun _ _ h =>
    let ⟨ys, hy, ⟨a, ha⟩, hs, hw⟩ := (foldDen_iff _ _ _ _).1 h
    (foldDen_iff _ _ _ _).2 ⟨ys, hy, ⟨a, he _ _ ha⟩, fun t ht => hS _ _ (hs t ht), hw⟩

@[gcongr] theorem foldI_le {e e' : _root_.Rel (Obj.El C) (Obj.El (.prod B B))} {S S' : _root_.Rel (Obj.El (.prod (.prod C B) A)) (Obj.El (.prod C B))} (he : e ≤ e')
    (hS : S ≤ S') : foldIDen e S ≤ foldIDen e' S' :=
  fun _ _ h => (foldIDen_iff _ _ _ _).2 ((fold_le (fun _ _ h => he _ _ h)
    (fun _ _ h => hS _ _ h)) _ _ ((foldIDen_iff _ _ _ _).1 h))

end ops

/-- `ss'` grows `ss` argument by argument, each at the same objects. -/
inductive Sems.le : List Sem → List Sem → Prop
  | nil : Sems.le [] []
  | cons {X Y : Obj} {T T' : _root_.Rel (Obj.El X) (Obj.El Y)} {ss ss' : List Sem} :
    T ≤ T' → Sems.le ss ss' → Sems.le (⟨X, Y, T⟩ :: ss) (⟨X, Y, T'⟩ :: ss')

/-- `ss ≤ ss'` are at the same objects, which `Prim.objs` reads. -/
theorem Sems.le.objs {ss ss' : List Sem} (h : Sems.le ss ss') :
    ss.map (fun s => (s.1, s.2.1)) = ss'.map fun s => (s.1, s.2.1) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

/-- `Sems.le` read with the sign `s`, as `sle` reads `⊑`. -/
def Sems.sle (s : Bool) (ss ss' : List Sem) : Prop := cond s (Sems.le ss ss') (Sems.le ss' ss)

theorem Sems.sle.nil (s : Bool) : Sems.sle s [] [] := by cases s <;> exact Sems.le.nil

theorem Sems.sle.cons {s : Bool} {X Y : Obj} {T T' : _root_.Rel (Obj.El X) (Obj.El Y)} {ss ss' : List Sem} (h : Rel.Lang.sle s T T')
    (hs : Sems.sle s ss ss') : Sems.sle s (⟨X, Y, T⟩ :: ss) (⟨X, Y, T'⟩ :: ss') := by
  cases s
  · exact Sems.le.cons h hs
  · exact Sems.le.cons h hs

theorem Sem.one_mono {X Y A B : Obj} {D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El A) (Obj.El B)} (hD : ∀ {T T'}, T ≤ T' → D T ≤ D T')
    {ss ss' : List Sem} (h : Sems.le ss ss') : Sem.one D ss ≤ Sem.one D ss' := by
  cases h with
  | nil => exact _root_.le_refl _
  | @cons X' Y' T T' _ _ h t =>
    cases t with
    | nil =>
      simp only [Sem.one]
      by_cases hh : X' = X ∧ Y' = Y
      · simp only [dif_pos hh]; obtain ⟨rfl, rfl⟩ := hh; exact hD h
      · simp only [dif_neg hh]; exact _root_.le_refl _
    | cons => first | exact _root_.le_refl _ | (simp only [Sem.one]; exact _root_.le_refl _)

theorem Sem.two_mono {X Y X₂ Y₂ A B : Obj} {D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El X₂) (Obj.El Y₂) → _root_.Rel (Obj.El A) (Obj.El B)}
    (hD : ∀ {T T' U U'}, T ≤ T' → U ≤ U' → D T U ≤ D T' U') {ss ss' : List Sem} (h : Sems.le ss ss') :
    Sem.two D ss ≤ Sem.two D ss' := by
  rcases h with _ | @⟨X', Y', T, T', _, _, h, _ | @⟨X₂', Y₂', U, U', _, _, h', _ | _⟩⟩
  all_goals first | exact _root_.le_refl _ | simp only [Sem.two]
  all_goals first | exact _root_.le_refl _ | skip
  by_cases hh : X' = X ∧ Y' = Y ∧ X₂' = X₂ ∧ Y₂' = Y₂
  · simp only [dif_pos hh]; obtain ⟨rfl, rfl, rfl, rfl⟩ := hh; exact hD h h'
  · simp only [dif_neg hh]; exact _root_.le_refl _

/-- Every row its `prims` entry marks `mono` reads its relation arguments monotonically, however many: the fact
    `Tm.spinePol` rests on. -/
theorem rowDens_mono : ∀ e ∈ rowDens, (Prim.find? e.1.sym).any (·.mono) = true →
    ∀ σ {ss ss' : List Sem}, Sems.le ss ss' → e.2 σ ss ≤ e.2 σ ss' := by
  intro e he hm σ ss ss' h
  simp only [rowDens, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  -- a `floatOps`, `arithOps`, `succ`, `mix`, `at`, `splitAt`, `rsplitAt` or `cmpOps` row takes no relation; then one case per row whatever their number,
  -- in `rowDens` order
  rcases he with ((((he | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
  rotate_left
  iterate 8 exact _root_.le_refl _
  · dsimp only; exact Sem.one_mono (fun hT => ordRelDen_le _ _ hT) h
  repeat' first | (rcases he with rfl | he) | subst he
  all_goals first | exact _root_.le_refl _ | exact absurd hm (by decide) | skip
  · dsimp only; refine Sem.one_mono (fun hT => fun _ _ hm => ?_) h
    obtain ⟨hl, hs⟩ := (mapDen_iff _ _ _).1 hm
    exact (mapDen_iff _ _ _).2 ⟨hl, fun t ht ht' => hT _ _ (hs t ht ht')⟩
  · dsimp only; refine Sem.one_mono (fun hT => fun _ _ hm => ?_) h
    obtain ⟨g, h0, hs, hc⟩ := (loopDen_iff _ _ _).1 hm
    exact (loopDen_iff _ _ _).2 ⟨g, h0, fun t ht => hT _ _ (hs t ht), hc⟩
  · dsimp only; refine Sem.one_mono (fun hT => fun _ _ hm => ?_) h
    exact (flatDen_iff _ _ _).2 (hT _ _ ((flatDen_iff _ _ _).1 hm))
  · exact Sem.two_mono foldI_le h
  · dsimp only; refine Sem.one_mono (fun hT => Core.Rel.mu_mono fun _ => fun _ _ hm => ?_) h
    exact hm.elim .inl fun ⟨b, hb, hx⟩ => .inr ⟨b, hT _ _ hb, hx⟩
  -- `dom`, `ran`: `𝟙 ∩ T T°`, `𝟙 ∩ T° T` grow with `T`; `est`: a larger test refutes fewer elements
  -- `pull`: `𝟙 ∩ (f Q)(f Q)°` grows with `f` and `Q`
  all_goals first
    | (dsimp only; exact Sem.two_mono (fun hT hU _ _ hm => by
        obtain ⟨he, y, ⟨z, h1, h2⟩, ⟨z', h3, h4⟩⟩ := hm
        exact ⟨he, y, ⟨z, hT _ _ h1, hU _ _ h2⟩, ⟨z', hT _ _ h3, hU _ _ h4⟩⟩) h)
    | skip
  all_goals
    dsimp only; refine Sem.one_mono (fun hT => fun _ _ hm => ?_) h
    first
    | (obtain ⟨he, y, h1, h2⟩ := hm; exact ⟨he, y, hT _ _ h1, hT _ _ h2⟩)
    | exact (est_le hT) _ _ hm

theorem Prim.den_mono {r : Prim} (hr : (Prim.find? r.sym).any (·.mono) = true) {A B : Obj} {ss ss' : List Sem}
    (h : Sems.le ss ss') : Prim.den r A B ss ≤ Prim.den r A B ss' := by
  unfold Prim.den; rw [h.objs]
  split
  next c D σ hf _ =>
    have hc : c.sym = r.sym := by simpa using List.find?_some hf
    have hm := rowDens_mono ⟨c, D⟩ (List.mem_of_find?_eq_some hf) (by rw [hc]; exact hr) σ h
    by_cases hh : (c.ty σ).1 = A ∧ (c.ty σ).2 = B
    · simp only [dif_pos hh]; obtain ⟨rfl, rfl⟩ := hh; exact hm
    · simp only [dif_neg hh]; exact _root_.le_refl _
  next => exact _root_.le_refl _

theorem sle.refl {s : Bool} (X : _root_.Rel (Obj.El A) (Obj.El B)) : sle s X X := by cases s <;> exact _root_.le_refl X

theorem sle.of_eq {s : Bool} {X Y : _root_.Rel (Obj.El A) (Obj.El B)} (h : X = Y) : sle s X Y := h ▸ sle.refl X

theorem sle.map1 {A' B' : Obj} {f : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A') (Obj.El B')} (hf : ∀ {X X'}, X ≤ X' → f X ≤ f X') :
    ∀ {s X X'}, sle s X X' → sle s (f X) (f X')
  | true, _, _, h | false, _, _, h => hf h

theorem sle.map2 {A' B' A'' B'' : Obj} {f : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A') (Obj.El B') → _root_.Rel (Obj.El A'') (Obj.El B'')}
    (hf : ∀ {X X' Y Y'}, X ≤ X' → Y ≤ Y' → f X Y ≤ f X' Y') :
    ∀ {s X X' Y Y'}, sle s X X' → sle s Y Y' → sle s (f X Y) (f X' Y')
  | true, _, _, _, _, h1, h2 | false, _, _, _, _, h1, h2 => hf h1 h2

/-- The second argument antitone: `diff`. -/
theorem sle.anti2 {f : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A) (Obj.El B)} (hf : ∀ {X X' Y Y'}, X ≤ X' → Y' ≤ Y → f X Y ≤ f X' Y') :
    ∀ {s X X' Y Y'}, sle s X X' → sle (!s) Y Y' → sle s (f X Y) (f X' Y')
  | true, _, _, _, _, h1, h2 | false, _, _, _, _, h1, h2 => hf h1 h2

theorem sle.map3 {A' B' A'' B'' A''' B''' : Obj} {f : _root_.Rel (Obj.El A) (Obj.El B) → _root_.Rel (Obj.El A') (Obj.El B') → _root_.Rel (Obj.El A'') (Obj.El B'') → _root_.Rel (Obj.El A''') (Obj.El B''')}
    (hf : ∀ {X X' Y Y' Z Z'}, X ≤ X' → Y ≤ Y' → Z ≤ Z' → f X Y Z ≤ f X' Y' Z') :
    ∀ {s X X' Y Y' Z Z'}, sle s X X' → sle s Y Y' → sle s Z Z' → sle s (f X Y Z) (f X' Y' Z')
  | true, _, _, _, _, _, _, h1, h2, h3 | false, _, _, _, _, _, _, h1, h2, h3 => hf h1 h2 h3

theorem sle.lfp {s : Bool} (h : ∀ X, sle s (Φ X) (Ψ X)) : sle s (Core.Rel.mu Φ) (Core.Rel.mu Ψ) := by
  cases s
  · exact Core.Rel.mu_mono h
  · exact Core.Rel.mu_mono h

theorem sle.gfp {s : Bool} (h : ∀ X, sle s (Φ X) (Ψ X)) : sle s (Core.Rel.nu Φ) (Core.Rel.nu Ψ) := by
  cases s
  · exact Core.Rel.nu_mono h
  · exact Core.Rel.nu_mono h

/-- **Polarity**: where `t.pol s k`, growing the variable `k` moves `⟦t⟧` with the sign `s`; where
    `t.spinePol s k`, it moves the spine's meaning given arguments `ss` that move with `s` too, so a row given `n`
    relations is one induction over its spine. `den_mono` and `den_anti` are the first half's two signs. -/
theorem Tm.den_pol_spine (k : Nat) : ∀ {A B : Obj} (t : Tm A B),
    (∀ (s : Bool) (ρ ρ' : Val), t.pol s k = true → Val.Grow k ρ ρ' → sle s (t.den ρ) (t.den ρ')) ∧
    ∀ (s : Bool) (ρ ρ' : Val) (ss ss' : List Sem), t.spinePol s k = true → Val.Grow k ρ ρ' →
      Sems.sle s ss ss' → sle s (t.argDen ρ ss) (t.argDen ρ' ss') := by
  intro A B t
  induction t with
  | var j =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩
    simp only [Tm.den]
    by_cases e : j = k
    · subst e; simp only [Tm.pol, beq_self_eq_true, if_true] at hp; subst hp; exact g.1.1 _ _
    · rw [g.2 j e]; exact sle.refl _
  | top V ih => refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; exact sle.map1 (comp_le' (_root_.le_refl _)) (ih.1 s ρ ρ' hp g)
  | conv R ih => refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; exact sle.map1 conv_le' (ih.1 s ρ ρ' hp g)
  | comp R S ihR ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.map2 comp_le' (ihR.1 s ρ ρ' hp.1 g) (ihS.1 s ρ ρ' hp.2 g)
  | meet R S ihR ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.map2 inf_le_inf (ihR.1 s ρ ρ' hp.1 g) (ihS.1 s ρ ρ' hp.2 g)
  | join R S ihR ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.map2 sup_le_sup (ihR.1 s ρ ρ' hp.1 g) (ihS.1 s ρ ρ' hp.2 g)
  | pair R S ihR ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.map2 pair_le (ihR.1 s ρ ρ' hp.1 g) (ihS.1 s ρ ρ' hp.2 g)
  | diff R S ihR ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.anti2 sdiff_le_sdiff (ihR.1 s ρ ρ' hp.1 g) (ihS.1 (!s) ρ ρ' hp.2 g)
  | ldiv R S U V _ ihS ihU ihV =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [Tm.den, g.congr hp.1.1.1]
    exact sle.map3 ldiv_le (ihS.1 s ρ ρ' hp.1.1.2 g) (ihU.1 s ρ ρ' hp.1.2 g) (ihV.1 s ρ ρ' hp.2 g)
  | rdiv R S U V ihR _ ihU ihV =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [Tm.den, g.congr hp.1.1.2]
    exact sle.map3 rdiv_le (ihR.1 s ρ ρ' hp.1.1.1 g) (ihU.1 s ρ ρ' hp.1.2 g) (ihV.1 s ρ ρ' hp.2 g)
  | nu j S b ihS ih =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩
    simp only [Tm.pol, Bool.and_eq_true] at hp
    simp only [Tm.den]
    have hS := ihS.1 s ρ ρ' hp.1 g
    by_cases e : j = k
    · subst e
      have hb : ∀ {A' B' : Obj} (X : _root_.Rel (Obj.El A') (Obj.El B')), ρ.bind j X = ρ'.bind j X := fun X => Val.ext (fun i => by
        by_cases e' : i = j
        · subst e'; exact Val.bind_same
        · rw [Val.bind_ne e', Val.bind_ne e', g.2 i e']) g.1.2
      simp only [hb]; exact sle.gfp fun X => sle.map2 (f := fun X Y => X ⊓ Y) inf_le_inf hS (sle.refl _)
    · simp only [Bool.or_eq_true, beq_iff_eq, e, false_or] at hp
      exact sle.gfp fun X => sle.map2 (f := fun X Y => X ⊓ Y) inf_le_inf hS (ih.1 s _ _ hp.2 (g.bind e X))
  | mu j _ _ b ih | hylo j _ b ih =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩
    simp only [Tm.den]
    by_cases e : j = k
    · subst e
      have hb : ∀ {A' B' : Obj} (X : _root_.Rel (Obj.El A') (Obj.El B')), ρ.bind j X = ρ'.bind j X := fun X => Val.ext (fun i => by
        by_cases e' : i = j
        · subst e'; exact Val.bind_same
        · rw [Val.bind_ne e', Val.bind_ne e', g.2 i e']) g.1.2
      simp only [hb]; exact sle.refl _
    · simp only [Tm.pol, Bool.or_eq_true, beq_iff_eq, e, false_or] at hp
      exact sle.lfp fun X => ih.1 s _ _ hp (g.bind e X)
  | foldr e S ihe ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.map2 foldr_le (ihe.1 s ρ ρ' hp.1 g) (ihS.1 s ρ ρ' hp.2 g)
  | fold e S ihe ihS =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩; simp only [Tm.pol, Bool.and_eq_true] at hp
    exact sle.map2 fold_le (ihe.1 s ρ ρ' hp.1 g) (ihS.1 s ρ ρ' hp.2 g)
  | prim r =>
    refine ⟨fun s ρ ρ' _ _ => sle.refl _, fun s ρ ρ' ss ss' hp _ h => ?_⟩
    simp only [Tm.spinePol] at hp
    cases s
    · exact Prim.den_mono hp h
    · exact Prim.den_mono hp h
  | arg f x ihf ihx =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun s ρ ρ' ss ss' hp g h => ?_⟩
    · by_cases hc : (Tm.arg f x).fv.contains k = false
      · exact sle.of_eq (g.congr hc)
      · have hc : k ∈ (Tm.arg f x).fv := by simpa using hc
        have hp : f.spinePol s k = true ∧ x.pol s k = true := by simpa [Tm.pol, hc] using hp
        exact ihf.2 s ρ ρ' _ _ hp.1 g (Sems.sle.cons (ihx.1 s ρ ρ' hp.2 g) (Sems.sle.nil s))
    · simp only [Tm.spinePol, Bool.and_eq_true] at hp
      exact ihf.2 s ρ ρ' _ _ hp.1 g (Sems.sle.cons (ihx.1 s ρ ρ' hp.2 g) h)
  | _ =>
    refine ⟨fun s ρ ρ' hp g => ?_, fun _ _ _ _ _ h => by simp [Tm.spinePol] at h⟩
    exact sle.of_eq (g.congr (by first | simpa [Tm.pol] using hp | simp [Tm.fv]))

theorem Tm.den_pol (k : Nat) {A B : Obj} (t : Tm A B) (s : Bool) (ρ ρ' : Val) (hp : t.pol s k = true)
    (g : Val.Grow k ρ ρ') : sle s (t.den ρ) (t.den ρ') := (t.den_pol_spine k).1 s ρ ρ' hp g

/-- Named by `mkConst` in the `rel_program` elaborator (`Rel/Run/Lang/Embed.lean`; the index misses it): keep it, do not inline. -/
theorem Tm.den_mono {A' B' : Obj} {t : Tm A' B'} {k : Nat} (h : t.pol true k = true) {ρ : Val}
    {X Y : _root_.Rel (Obj.El A) (Obj.El B)} (hXY : X ≤ Y) : t.den (ρ.bind k X) ≤ t.den (ρ.bind k Y) :=
  t.den_pol k true _ _ h (Val.Grow.of_le hXY)

/-- **`⟦t⟧` distributes over `∪` in `X`** where `t.linIn k`, by induction on `Tm.linIn`'s cases; a part free of `k`
    reads the same under the three bindings (`Val.Grow.congr`). What makes `Tab.muLin`'s rounds `Tab.mu`'s
    (`GenK.mu_sound`). -/
theorem Tm.den_linIn {k : Nat} {A' B' : Obj} {t : Tm A' B'} (h : t.linIn k = true) (ρ : Val)
    (X Y : _root_.Rel (Obj.El A) (Obj.El B)) : t.den (ρ.bind k (X ⊔ Y)) ≤ t.den (ρ.bind k X) ⊔ t.den (ρ.bind k Y) := by
  have g₁ : Val.Grow k (ρ.bind k X) (ρ.bind k (X ⊔ Y)) := Val.Grow.of_le (fun _ _ => Or.inl)
  have g₂ : Val.Grow k (ρ.bind k Y) (ρ.bind k (X ⊔ Y)) := Val.Grow.of_le (fun _ _ => Or.inr)
  have hk : ∀ A' B', ρ.bind k (X ⊔ Y) k A' B' ≤ ρ.bind k X k A' B' ⊔ ρ.bind k Y k A' B' := fun A' B' => by
    simp only [Val.bind, if_true]
    by_cases e : A = A' ∧ B = B'
    · obtain ⟨rfl, rfl⟩ := e; simp only [dif_pos (show A = A ∧ B = B from ⟨rfl, rfl⟩)]
      exact fun _ _ h => h
    · simp only [dif_neg e]; exact fun _ _ h => h.elim
  generalize ρ.bind k (X ⊔ Y) = ρ₀ at g₁ g₂ hk ⊢
  generalize ρ.bind k X = ρ₁ at g₁ g₂ hk ⊢
  generalize ρ.bind k Y = ρ₂ at g₁ g₂ hk ⊢
  have free : ∀ {A B : Obj} (t : Tm A B), t.fv.contains k = false → t.den ρ₀ ≤ t.den ρ₁ ⊔ t.den ρ₂ :=
    fun t hc => fun a b h => Or.inl (by rw [g₁.congr hc]; exact h)
  revert h
  induction t with
  | var j =>
    intro _
    by_cases e : j = k
    · subst e; exact hk _ _
    · exact free _ (by simp [Tm.fv, Ne.symm e])
  | join R S ihR ihS =>
    intro h; simp only [Tm.linIn, Bool.and_eq_true] at h; simp only [Tm.den]
    exact fun a b hab => hab.elim
      (fun hr => ((ihR h.1) a b hr).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h))
      fun hs => ((ihS h.2) a b hs).elim (fun h => Or.inl (Or.inr h)) fun h => Or.inr (Or.inr h)
  | comp R S ihR ihS =>
    intro h; simp only [Tm.linIn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h; simp only [Tm.den]
    rcases h with ⟨hR, hS⟩ | ⟨hR, hS⟩
    · rw [g₁.congr hS, g₂.congr hS]
      exact fun a c ⟨b, hab, hbc⟩ =>
        ((ihR hR) a b hab).elim (fun h => Or.inl ⟨b, h, hbc⟩) fun h => Or.inr ⟨b, h, hbc⟩
    · rw [g₁.congr hR, g₂.congr hR]
      exact fun a c ⟨b, hab, hbc⟩ =>
        ((ihS hS) b c hbc).elim (fun h => Or.inl ⟨b, hab, h⟩) fun h => Or.inr ⟨b, hab, h⟩
  | meet R S ihR ihS =>
    intro h; simp only [Tm.linIn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h; simp only [Tm.den]
    rcases h with ⟨hR, hS⟩ | ⟨hR, hS⟩
    · rw [g₁.congr hS, g₂.congr hS]
      exact fun a b ⟨hr, hs⟩ =>
        ((ihR hR) a b hr).elim (fun h => Or.inl ⟨h, hs⟩) fun h => Or.inr ⟨h, hs⟩
    · rw [g₁.congr hR, g₂.congr hR]
      exact fun a b ⟨hr, hs⟩ =>
        ((ihS hS) a b hs).elim (fun h => Or.inl ⟨hr, h⟩) fun h => Or.inr ⟨hr, h⟩
  | pair R S ihR ihS =>
    intro h; simp only [Tm.linIn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h; simp only [Tm.den]
    rcases h with ⟨hR, hS⟩ | ⟨hR, hS⟩
    · rw [g₁.congr hS, g₂.congr hS]
      exact fun a p ⟨hr, hs⟩ =>
        ((ihR hR) a p.1 hr).elim (fun h => Or.inl ⟨h, hs⟩) fun h => Or.inr ⟨h, hs⟩
    · rw [g₁.congr hR, g₂.congr hR]
      exact fun a p ⟨hr, hs⟩ =>
        ((ihS hS) a p.2 hs).elim (fun h => Or.inl ⟨hr, h⟩) fun h => Or.inr ⟨hr, h⟩
  | conv R ih =>
    intro h; simp only [Tm.linIn] at h; simp only [Tm.den]
    exact fun b a hab => (ih h) a b hab
  | _ => intro h; exact free _ (by simpa [Tm.linIn] using h)

/-- `F(T)` relates two lists exactly when they are `List.Forall₂ T`. -/
theorem mapDen_all2 {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    ∀ (xs : List A.El) (ys : List B.El), mapDen T xs ys ↔ List.Forall₂ T xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys; rw [mapDen_iff]; constructor
    · rintro ⟨hl, -⟩; cases ys with | nil => exact .nil | cons => simp at hl
    · intro h; cases h; exact ⟨rfl, fun t ht => absurd ht (by simp)⟩
  | cons x xs ih =>
    intro ys; rw [mapDen_iff]; constructor
    · rintro ⟨hl, h⟩
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        exact .cons (h 0 (by simp) (by simp)) ((ih ys).1 ((mapDen_iff _ _ _).2 ⟨by simpa using hl,
          fun t ht ht' => h (t + 1) (by simpa using ht) (by simpa using ht')⟩))
    · intro h
      cases h with
      | cons hr ht =>
        obtain ⟨hl, h'⟩ := (mapDen_iff _ _ _).1 ((ih _).2 ht)
        exact ⟨by simp [hl], fun t ht ht' => by
          cases t with
          | zero => exact hr
          | succ t => exact h' t (by simpa using ht) (by simpa using ht')⟩

/-- **Locality of `T(R)` (list)**: `T(R)` at `xs` reads `R` only at the members of `xs`. The one proof of it; a row's
    `F(x)` (`Prim.den_map_congr`) and the composite `G(T(X))` (`PF.memT_local`) are instances. -/
theorem _root_.List.Forall₂.local_iff {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ∀ x ∈ xs, ∀ y, R x y ↔ S x y) : List.Forall₂ R xs ys ↔ List.Forall₂ S xs ys := by
  have go : ∀ {R S : α → β → Prop} {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, R x y ↔ S x y) →
      List.Forall₂ R xs ys → List.Forall₂ S xs ys := fun {R S xs ys} h a => by
    induction a with
    | nil => exact .nil
    | cons hr _ ih =>
      exact .cons ((h _ List.mem_cons_self _).1 hr) (ih fun x hx y => h x (List.mem_cons_of_mem _ hx) y)
  exact ⟨go h, go fun x hx y => (h x hx y).symm⟩

/-- `Tm.memAt` at `[E] ⟶ E` is `∋`: it relates a list to its members. -/
theorem Tm.den_memAt {ρ : Val} {E : Obj} : (Tm.memAt (.arr E) E).den ρ = fun (xs : (Obj.arr E).El) x => x ∈ xs := by
  simp only [Tm.memAt, dite_true]; rfl

/-- A row `F(T)` at `xs` reads `T` only at the members of `xs`. -/
theorem Prim.den_map_congr {r : Prim} (hr : (r.sym == mapRow.sym) = true) {A B C D : Obj} {T T' : _root_.Rel (Obj.El C) (Obj.El D)}
    {ρ : Val} {a : A.El} (h : ∀ m, (Tm.memAt A C).den ρ a m → ∀ e, (T m e ↔ T' m e)) (d : B.El) :
    r.den A B [⟨C, D, T⟩] a d ↔ r.den A B [⟨C, D, T'⟩] a d := by
  have hf : rowDens.find? (·.1.sym == mapRow.sym) =
      some ⟨RowCode.map, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) mapDen⟩ := rfl
  unfold Prim.den; rw [eq_of_beq hr, hf]; simp only [List.map_cons, List.map_nil]
  cases r.objs A B [(C, D)] with
  | none => exact Iff.rfl
  | some σ =>
    dsimp only
    by_cases hh : (RowCode.map.ty σ).1 = A ∧ (RowCode.map.ty σ).2 = B
    · obtain ⟨rfl, rfl⟩ := hh
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]
      simp only [Sem.one]
      by_cases hc : C = σ₁ σ ∧ D = σ₂ σ
      · obtain ⟨rfl, rfl⟩ := hc
        erw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩, mapDen_all2, mapDen_all2]
        exact List.Forall₂.local_iff fun x hx y => h x (Tm.den_memAt ▸ hx) y
      · erw [dif_neg hc, dif_neg hc]
    · rw [dif_neg hh, dif_neg hh]

/-- A row `dom(T)` at `a` reads `T` only at `a`. -/
theorem Prim.den_dom_congr {r : Prim} (hr : (r.sym == domRow.sym) = true) {A B C D : Obj} {T T' : _root_.Rel (Obj.El C) (Obj.El D)}
    {ρ : Val} {a : A.El} (h : ∀ m, (Tm.idAt A C).den ρ a m → ∀ e, (T m e ↔ T' m e)) (d : B.El) :
    r.den A B [⟨C, D, T⟩] a d ↔ r.den A B [⟨C, D, T'⟩] a d := by
  have hf : rowDens.find? (·.1.sym == domRow.sym) =
      some ⟨RowCode.dom, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) fun T => 𝟙 _ ⊓ T ≫ T°⟩ := rfl
  unfold Prim.den; rw [eq_of_beq hr, hf]; simp only [List.map_cons, List.map_nil]
  cases r.objs A B [(C, D)] with
  | none => exact Iff.rfl
  | some σ =>
    dsimp only
    by_cases hh : (RowCode.dom.ty σ).1 = A ∧ (RowCode.dom.ty σ).2 = B
    · obtain ⟨rfl, rfl⟩ := hh
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]
      simp only [Sem.one]
      by_cases hc : C = σ₁ σ ∧ D = σ₂ σ
      · obtain ⟨rfl, rfl⟩ := hc
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]
        have hi : (Tm.idAt (σ₁ σ) (σ₁ σ)).den ρ a a := by simp only [Tm.idAt, dite_true]; exact (rfl : a = a)
        exact and_congr_right fun e => by
          subst e; exact exists_congr fun m => and_congr (h a hi m) (h a hi m)
      · rw [dif_neg hc, dif_neg hc]
    · rw [dif_neg hh, dif_neg hh]

/-- **`hylo`'s body is local along its children**: where `X` and `Y` agree at the children
    `t.kids k A` reaches from `a`, `t` reads the same at `a` under either bound to `k`. -/
theorem Tm.den_local (k : Nat) {A B : Obj} (ρ : Val) (X Y : _root_.Rel (Obj.El A) (Obj.El B)) : ∀ {C D : Obj} (t : Tm C D) (c : Tm C A),
    t.kids k A = some c → ∀ a, (∀ a', c.den ρ a a' → ∀ b, (X a' b ↔ Y a' b)) →
      ∀ d, t.den (ρ.bind k X) a d ↔ t.den (ρ.bind k Y) a d := by
  have free : ∀ {C D : Obj} (t : Tm C D), t.fv.contains k = false → ∀ a d,
      t.den (ρ.bind k X) a d ↔ t.den (ρ.bind k Y) a d := fun t h a d => by
    rw [(t.den_congr _ _ (ρ.bind k Y) (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => by
      rw [Val.bind_ne (by rintro rfl; simp [hi] at h), Val.bind_ne (by rintro rfl; simp [hi] at h)]).1]
  intro C D t
  induction t with
  | @var C' D' j =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · rename_i hk
      simp only [Tm.fv, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hk
      subst hk
      dsimp only at hc
      simp only [Tm.den, Val.bind, if_true]
      by_cases h : A = C' ∧ B = D'
      · obtain ⟨rfl, rfl⟩ := h
        rw [dif_pos rfl] at hc; cases hc
        rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]
        exact hX a rfl d
      · simp only [dif_neg h]
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d
  | comp R S ihR ihS =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · dsimp only at hc
      cases hS : S.fv.contains k
      · simp only [hS, Bool.not_false, if_true] at hc
        simp only [Tm.den]
        exact exists_congr fun m => and_congr (ihR c hc a hX m) (free S hS m d)
      · cases hR : R.fv.contains k
        rotate_left
        · simp only [hS, hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hc
        simp only [hS, hR, Bool.not_true, Bool.false_eq_true, if_false] at hc
        cases hs : S.kids k A <;> simp only [hs, reduceCtorEq, Option.some.injEq] at hc
        subst hc
        rename_i s
        have eX := (R.den_congr _ (ρ.bind k X) ρ (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => Val.bind_ne (by rintro rfl; simp [hi] at hR)).1
        have eY := (R.den_congr _ (ρ.bind k Y) ρ (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => Val.bind_ne (by rintro rfl; simp [hi] at hR)).1
        simp only [Tm.den, eX, eY]
        exact exists_congr fun m => and_congr_right fun hm => ihS s hs m (fun a' h' => hX a' ⟨m, hm, h'⟩) d
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d
  | meet R S ihR ihS =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · dsimp only at hc
      cases hr : R.kids k A <;> cases hs : S.kids k A <;> simp only [hr, hs, reduceCtorEq, Option.some.injEq] at hc
      subst hc
      exact and_congr (ihR _ hr a (fun a' h => hX a' (Or.inl h)) d) (ihS _ hs a (fun a' h => hX a' (Or.inr h)) d)
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d
  | join R S ihR ihS =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · dsimp only at hc
      cases hr : R.kids k A <;> cases hs : S.kids k A <;> simp only [hr, hs, reduceCtorEq, Option.some.injEq] at hc
      subst hc
      exact or_congr (ihR _ hr a (fun a' h => hX a' (Or.inl h)) d) (ihS _ hs a (fun a' h => hX a' (Or.inr h)) d)
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d
  | pair R S ihR ihS =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · dsimp only at hc
      cases hr : R.kids k A <;> cases hs : S.kids k A <;> simp only [hr, hs, reduceCtorEq, Option.some.injEq] at hc
      subst hc
      exact and_congr (ihR _ hr a (fun a' h => hX a' (Or.inl h)) d.1)
        (ihS _ hs a (fun a' h => hX a' (Or.inr h)) d.2)
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d
  | arg f x _ ihx =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · cases f with
      | prim r =>
        dsimp only at hc
        split at hc
        · rename_i hr
          cases hs : x.kids k A <;> simp only [hs, reduceCtorEq, Option.some.injEq] at hc
          subst hc
          rename_i s
          simp only [Tm.den, Tm.argDen]
          refine Prim.den_map_congr (ρ := ρ) hr (fun m hm e => ?_) d
          exact ihx s hs m (fun a' h' => hX a' ⟨m, hm, h'⟩) e
        · split at hc
          · rename_i hr
            cases hs : x.kids k A <;> simp only [hs, reduceCtorEq, Option.some.injEq] at hc
            subst hc
            rename_i s
            simp only [Tm.den, Tm.argDen]
            refine Prim.den_dom_congr (ρ := ρ) hr (fun m hm e => ?_) d
            exact ihx s hs m (fun a' h' => hX a' ⟨m, hm, h'⟩) e
          · cases hc
      | _ => dsimp only at hc; cases hc
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d
  | _ =>
    intro c hc a hX d
    unfold Tm.kids at hc; split at hc
    · dsimp only at hc; cases hc
    · exact free _ (Bool.eq_false_iff.mpr ‹_›) a d


theorem Tm.den_comp_eq {A B C : Obj} (ρ : Val) (X : Tm A B) (Y : Tm B C) : (Tm.comp X Y).den ρ = X.den ρ ≫ Y.den ρ := by
  simp only [Tm.den]

/-- `s` and `t` are one composition bracketed two ways: a derivation, so the kernel checks a rebracketing by its
    structure where `comp_assoc` rewriting reads both denotations (`Tm.Fills.reassoc`). -/
inductive Tm.Assoc : {A B : Obj} → Tm A B → Tm A B → Prop
  | refl {A B : Obj} (t : Tm A B) : Tm.Assoc t t
  | symm {A B : Obj} {s t : Tm A B} : Tm.Assoc s t → Tm.Assoc t s
  | trans {A B : Obj} {s t r : Tm A B} : Tm.Assoc s t → Tm.Assoc t r → Tm.Assoc s r
  | assoc {A B C D : Obj} (R : Tm A B) (S : Tm B C) (T : Tm C D) :
      Tm.Assoc (.comp (.comp R S) T) (.comp R (.comp S T))
  | comp {A B C : Obj} {R R' : Tm A B} {S S' : Tm B C} : Tm.Assoc R R' → Tm.Assoc S S' →
      Tm.Assoc (.comp R S) (.comp R' S')

theorem Tm.Assoc.den {A B : Obj} {s t : Tm A B} (h : Tm.Assoc s t) (ρ : Val) :
    s.den ρ = t.den ρ ∧ ∀ ss, s.argDen ρ ss = t.argDen ρ ss := by
  induction h with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, fun ss => (ih.2 ss).symm⟩
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun ss => (ih.2 ss).trans (ih'.2 ss)⟩
  | assoc => exact ⟨by simp only [Tm.den, Relation.comp_assoc], fun _ => rfl⟩
  | comp _ _ ih ih' => exact ⟨by simp only [Tm.den, ih.1, ih'.1], fun _ => rfl⟩

/-- `t`'s spine, through `arg`'s function and `conv`, is the variable `k`: there `argDen` reads `𝟘`, not the
    meaning of what fills `k`, so `Tm.Fills.arg` keeps the hole out of a spine. -/
def Tm.spineIs (k : Nat) : {A B : Obj} → Tm A B → Bool
  | _, _, .var j => j == k
  | _, _, .arg f _ => f.spineIs k
  | _, _, .conv R => R.spineIs k
  | _, _, _ => false

/-- `a` is the context `C` with its variable `k`, at `u`'s objects, filled by `u`, up to bracketing: what `holes`
    splits a calc step into, a derivation `certifyCalc` builds along the split, so `Tm.Fills.den` gives the step
    from the context read at `u` with no reading of either. A binder on the way to the hole binds no variable of
    `u`; a part without `k` is kept. -/
inductive Tm.Fills (k : Nat) {X Y : Obj} (u : Tm X Y) : {A B : Obj} → Tm A B → Tm A B → Prop
  | hit : Tm.Fills k u (.var k) u
  | keep {A B : Obj} (t : Tm A B) : t.fv.contains k = false → Tm.Fills k u t t
  | reassoc {A B : Obj} {C a a' : Tm A B} : Tm.Fills k u C a → Tm.Assoc a a' → Tm.Fills k u C a'
  | top {A B : Obj} {V V' : Tm B B} : Tm.Fills k u V V' → Tm.Fills k u (.top (A := A) V) (.top V')
  | comp {A B C : Obj} {R R' : Tm A B} {S S' : Tm B C} : Tm.Fills k u R R' → Tm.Fills k u S S' →
      Tm.Fills k u (.comp R S) (.comp R' S')
  | conv {A B : Obj} {R R' : Tm A B} : Tm.Fills k u R R' → Tm.Fills k u (.conv R) (.conv R')
  | meet {A B : Obj} {R R' S S' : Tm A B} : Tm.Fills k u R R' → Tm.Fills k u S S' →
      Tm.Fills k u (.meet R S) (.meet R' S')
  | join {A B : Obj} {R R' S S' : Tm A B} : Tm.Fills k u R R' → Tm.Fills k u S S' →
      Tm.Fills k u (.join R S) (.join R' S')
  | diff {A B : Obj} {R R' S S' : Tm A B} : Tm.Fills k u R R' → Tm.Fills k u S S' →
      Tm.Fills k u (.diff R S) (.diff R' S')
  | ldiv {A B C : Obj} {R R' : Tm A B} {S S' : Tm A C} {U U' : Tm B B} {V V' : Tm C C} : Tm.Fills k u R R' →
      Tm.Fills k u S S' → Tm.Fills k u U U' → Tm.Fills k u V V' → Tm.Fills k u (.ldiv R S U V) (.ldiv R' S' U' V')
  | rdiv {A B C : Obj} {R R' : Tm A C} {S S' : Tm B C} {U U' : Tm A A} {V V' : Tm B B} : Tm.Fills k u R R' →
      Tm.Fills k u S S' → Tm.Fills k u U U' → Tm.Fills k u V V' → Tm.Fills k u (.rdiv R S U V) (.rdiv R' S' U' V')
  | pair {A B C : Obj} {R R' : Tm A B} {S S' : Tm A C} : Tm.Fills k u R R' → Tm.Fills k u S S' →
      Tm.Fills k u (.pair R S) (.pair R' S')
  | lam {A B : Obj} {R R' : Tm A B} : Tm.Fills k u R R' → Tm.Fills k u (.lam R) (.lam R')
  | foldr {E V : Obj} {e e' : Tm V V} {S S' : Tm (.prod E V) V} : Tm.Fills k u e e' → Tm.Fills k u S S' →
      Tm.Fills k u (.foldr e S) (.foldr e' S')
  | fold {E V : Obj} {e e' : Tm V V} {S S' : Tm (.prod V E) V} : Tm.Fills k u e e' → Tm.Fills k u S S' →
      Tm.Fills k u (.fold e S) (.fold e' S')
  | arg {A B C D : Obj} {f f' : Tm A B} {x x' : Tm C D} : f.spineIs k = false → Tm.Fills k u f f' →
      Tm.Fills k u x x' → Tm.Fills k u (.arg f x) (.arg f' x')
  | nu {A B : Obj} (j : Nat) {S S' b b' : Tm A B} : (j == k) = false → u.fv.contains j = false →
      Tm.Fills k u S S' → Tm.Fills k u b b' → Tm.Fills k u (.nu j S b) (.nu j S' b')
  | mu {A B : Obj} (j : Nat) (w : String) (n : Nat) {b b' : Tm A B} : (j == k) = false →
      u.fv.contains j = false → Tm.Fills k u b b' → Tm.Fills k u (.mu j w n b) (.mu j w n b')
  | hylo {A B : Obj} (j : Nat) (w : String) {b b' : Tm A B} : (j == k) = false → u.fv.contains j = false →
      Tm.Fills k u b b' → Tm.Fills k u (.hylo j w b) (.hylo j w b')

/-- Named by `mkConst` in the `rel_program` elaborator (`lawInContext`; the index misses it): keep it, do not inline.
    The filled term means the context read with `k` bound to `u`'s meaning, as a row's spine too unless the hole is
    that spine. -/
theorem Tm.Fills.den {k : Nat} {X Y : Obj} {u : Tm X Y} {A B : Obj} {C a : Tm A B} (h : Tm.Fills k u C a) :
    ∀ ρ : Val, a.den ρ = C.den (ρ.bind k (u.den ρ)) ∧
      (C.spineIs k = false → ∀ ss, a.argDen ρ ss = C.argDen (ρ.bind k (u.den ρ)) ss) := by
  -- a binder `j ≠ k` on the way: the context reads `k` under it, and `u` reads the same without `j`
  have under : ∀ (j : Nat) (ρ : Val) {A' B' : Obj} (Z : _root_.Rel (Obj.El A') (Obj.El B')), (j == k) = false →
      u.fv.contains j = false → (ρ.bind j Z).bind k (u.den (ρ.bind j Z)) = (ρ.bind k (u.den ρ)).bind j Z := by
    intro j ρ A' B' Z hjk hju
    have hu : u.den (ρ.bind j Z) = u.den ρ := (u.den_congr _ _ _ (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => Val.bind_ne (by
      rintro rfl; simp [hi] at hju)).1
    have hjk : j ≠ k := by simpa using hjk
    rw [hu]; refine Val.ext (fun i => ?_) rfl; funext A'' B''
    by_cases hi : i = j
    · subst hi; simp [Val.bind, hjk]
    · by_cases hk : i = k
      · subst hk; simp [Val.bind, hi]
      · simp [Val.bind, hi, hk]
  induction h with
  | hit => exact fun ρ => ⟨(Val.bind_apply ρ k _ rfl rfl).symm, fun h => by simp [Tm.spineIs] at h⟩
  | keep t ht =>
    intro ρ
    have e := t.den_congr _ ρ (ρ.bind k (u.den ρ)) (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => (Val.bind_ne (by rintro rfl; simp [hi] at ht)).symm
    exact ⟨e.1, fun _ => e.2⟩
  | reassoc _ h ih =>
    intro ρ
    exact ⟨(h.den ρ).1.symm.trans (ih ρ).1, fun hs ss => ((h.den ρ).2 ss).symm.trans ((ih ρ).2 hs ss)⟩
  | top _ ih | conv _ ih | lam _ ih =>
    intro ρ
    refine ⟨by simp only [Tm.den, (ih ρ).1], fun hs ss => ?_⟩
    first | rfl | exact congrArg flip ((ih ρ).2 (by simpa [Tm.spineIs] using hs) ss)
  | comp _ _ ih ih' | meet _ _ ih ih' | join _ _ ih ih' | diff _ _ ih ih' | pair _ _ ih ih'
  | foldr _ _ ih ih' | fold _ _ ih ih' =>
    exact fun ρ => ⟨by simp only [Tm.den, (ih ρ).1, (ih' ρ).1], fun _ _ => rfl⟩
  | ldiv _ _ _ _ ih₁ ih₂ ih₃ ih₄ | rdiv _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact fun ρ => ⟨by simp only [Tm.den, (ih₁ ρ).1, (ih₂ ρ).1, (ih₃ ρ).1, (ih₄ ρ).1], fun _ _ => rfl⟩
  | arg hf _ _ ihf ihx =>
    intro ρ
    refine ⟨by simp only [Tm.den, (ihx ρ).1, (ihf ρ).2 hf], fun hs ss => ?_⟩
    simp only [Tm.argDen, (ihx ρ).1, (ihf ρ).2 (by simpa [Tm.spineIs] using hs)]
  | nu j hjk hju _ _ ihS ih =>
    intro ρ
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [Tm.den, (ihS ρ).1]
    congr 1; funext Z; congr 1
    rw [(ih _).1, under j ρ Z hjk hju]
  | mu j _ _ hjk hju _ ih | hylo j _ hjk hju _ ih =>
    intro ρ
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [Tm.den]
    congr 1; funext Z
    rw [(ih _).1, under j ρ Z hjk hju]

end Rel.Lang
