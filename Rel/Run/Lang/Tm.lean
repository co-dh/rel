module


public import Rel.Run.Lang.Syntax
-- v4.33: a `#guard` evaluates at compile time, so what it runs is imported `meta`
public meta import Rel.Run.Lang.Syntax

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The core term `Tm` of the Rel language, indexed by its source and target, and `Tm.dem`, whether it runs on
    demand; the elaborator (`Elab`) builds it and `Expand` reads it (`doc/finished/rel-lang-design.md` §a, §e). -/

namespace Rel.Lang

open Tab

/-- The object of `R`, a schema reversed, its columns paired by `prod` (`none` when it has none): its head is the
    last column. -/
def Schema.objR {α : Type} (none : α) (prod : α → α → α) : List (String × α) → α
  | [] => none
  | [f] => f.2
  | f :: g :: R => prod (objR none prod (g :: R)) f.2

/-- The column `k` of `x`, a value of `R`'s object (`R` reversed, as `objR`: `k = 0` its last column), at the object
    `B` it has in `R`, read from `x` by `fst` and `snd` alone: one definition for a row (`Obj.El`), a column set
    (`Vals`) and the `outl`/`outr` chain (`Tm`), so each of them is this projection. -/
def Schema.proj {V : Obj → Type} (fst : ∀ {A B : Obj}, V (.prod A B) → V A) (snd : ∀ {A B : Obj}, V (.prod A B) → V B) :
    (R : List (String × Obj)) → (k : Nat) → {B : Obj} → R[k]?.map Prod.snd = some B → V (objR .long .prod R) → V B
  | [], _, _, h, _ => by simp at h
  | [_], 0, _, h, x => Option.some.inj h ▸ x
  | [_], _ + 1, _, h, _ => by simp at h
  | _ :: _ :: _, 0, _, h, x => Option.some.inj h ▸ snd x
  | _ :: g :: R, k + 1, _, h, x => proj fst snd (g :: R) k h (fst x)

/-! ### The core term -/

/-- A core term `A ⟶ B` over `Alg`. Whether it runs on DEMAND (§a), its value read only at the keys the
    coreflexive its left context supplies, is `Tm.dem`; a term with `dem = false` needs no keys: a closed term.
    A field documented closed is not checked by the type: the elaborator puts only closed terms there (`closed?`). -/
inductive Tm : Obj → Obj → Type where
  | val {A B : Obj} (R : Tab A B) : Tm A B
  | uni {A : Obj} {m : USize} (U : Vals A m) : Tm A A
  | zero {A B : Obj} : Tm A B
  | id {A : Obj} : Tm A A
  /-- `⊤` onto the values of the closed coreflexive `V`. -/
  | top {A B : Obj} (V : Tm B B) : Tm A B
  | outl {A B : Obj} : Tm (.prod A B) A
  | outr {A B : Obj} : Tm (.prod A B) B
  /-- `π(k)`, the column `k` of the schema `R` (reversed, as `Schema.objR`): one node where the `outl`/`outr` chain
      `Schema.proj` builds is many, equal to it by `Tm.pi_den`. `hA` stands for the index `objR R`, as `alpha`'s `h`. -/
  | pi {A B : Obj} (R : List (String × Obj)) (k : Nat) (hA : A = Schema.objR .long .prod R)
      (hB : R[k]?.map Prod.snd = some B) : Tm A B
  | comp {A B C : Obj} (R : Tm A B) (S : Tm B C) : Tm A C
  | conv {A B : Obj} (R : Tm A B) : Tm B A
  | meet {A B : Obj} (R : Tm A B) (S : Tm A B) : Tm A B
  | join {A B : Obj} (R : Tm A B) (S : Tm A B) : Tm A B
  | diff {A B : Obj} (R : Tm A B) (S : Tm A B) : Tm A B
  | ldiv {A B C : Obj} (R : Tm A B) (S : Tm A C) (UB : Tm B B) (UC : Tm C C) : Tm B C
  | rdiv {A B C : Obj} (R : Tm A C) (S : Tm B C) (UA : Tm A A) (UB : Tm B B) : Tm A B
  | pair {A B C : Obj} (R : Tm A B) (S : Tm A C) : Tm A (.prod B C)
  /-- `Λ(R)`, a map: total on the keys in demand, `[]` where `R` has no image, so it always runs on demand and a
      closed use reads its source's universe (`closeRes`). -/
  | lam {A B : Obj} (R : Tm A B) : Tm A (.arr B)
  /-- `∋`, an array to each of its elements, on the arrays in demand. -/
  | mem {B : Obj} : Tm (.arr B) B
  /-- The injections into a sum; their converses `inl°`, `inr°` are `conv inl`, `conv inr`, run on the sum values in
      demand (`Tm.dem`, `Tab.inlConv`). -/
  | inl {A B : Obj} : Tm A (.sum A B)
  | inr {A B : Obj} : Tm B (.sum A B)
  /-- `α : F(fix F) ⟶ fix F`, the constructor of the least fixed point; `α°` is `conv (alpha F rfl)`. The equation
      `h` stands for the index `Tm (F.app (.fix F)) (.fix F)`, which `cases` cannot take. -/
  | alpha {A : Obj} (F : Lang.PF Obj true) (h : A = F.app fun _ => .fix F) : Tm A (.fix F)
  /-- The row `r` of `prims` at `A ⟶ B`, an instance of its constant's type; its relations given by `arg`. -/
  | prim {A B : Obj} (r : Prim) : Tm A B
  /-- `⦇e,S⦈ʳ`, the right fold, on the arrays in demand: each read from its end, `S` on `(x, acc)`. -/
  | foldr {E V : Obj} (e : Tm V V) (S : Tm (.prod E V) V) : Tm (.arr E) V
  /-- `⦇e,S⦈`, the left fold, on the arrays in demand: each read from index 0, `S` on `(acc, x)`. -/
  | fold {E V : Obj} (e : Tm V V) (S : Tm (.prod V E) V) : Tm (.arr E) V
  /-- The variable `k` of the fixed point that binds it: its value in the round being run; or a constant's
      parameter, on the keys in demand when its argument is a pair test (`Form`). Its demand bit is its binder's
      (`Tm.dem`). -/
  | var {A B : Obj} (k : Nat) : Tm A B
  /-- `let ks := args in b`: the definition elaborated once to the constant `c`, called before its arguments
      (`arg`). `b` its body at the call's objects (`Tm.instObj`), `ks` the variables of `b` its arguments bind, in
      the order `arg` gives them; `c` at `os`, the objects of the variables it is generic over, its shared code.
      `cv`: the constant of the converse `c°` (`convTm`), `none` where no converse runs on demand. `c°` is `c` itself
      where it is a theorem (`perm° = perm`, which the fold `perm` is cannot derive), else `c'` the converse the body
      `b` derives. A closed part `R` numbered `k` among the program's closed parts (`Tm.number`) is the nullary call
      `call (slotName k) none []`: its code is built once (`Code.shares`). The call names its table entry by the key
      `(c, os)` and carries no body (`Entry`, `Defs`): the body is stored once, in the program's table. -/
  | call {A B : Obj} (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) : Tm A B
  /-- `f` given one more argument `x`: a relation, a pair test, or the universe of one of its object variables. -/
  | arg {A B C D : Obj} (f : Tm A B) (x : Tm C D) : Tm A B
  /-- `νX : φ`, `X` the variable `k`: rounds of `body` from `S`, the conjuncts of `φ` without `X`, down to the
      greatest fixed point. -/
  | nu {A B : Obj} (k : Nat) (S body : Tm A B) : Tm A B
  /-- `μX : φ`: rounds of `body` from `𝟘` up to the least fixed point, at most `cap`; `what` names the `μ` in the
      failure a run that reaches `cap` first reports. -/
  | mu {A B : Obj} (k : Nat) (what : String) (cap : Nat) (body : Tm A B) : Tm A B
  /-- `hylo(c, S)` = `μX : c G(X) S`, `X` the variable `k`, on the keys in demand: bottom-up over the nodes the
      children `body.kids k` (`c` then `G`'s membership) reach from them, each node's value `body` run once its
      children have theirs; `what` names the coalgebra `c`, where the failure a cycle of the children reports is. -/
  | hylo {A B : Obj} (k : Nat) (what : String) (body : Tm A B) : Tm A B

/-! ### Polynomial functors `PF` (architecture §8.1 item 1) -/

-- `PF` itself is declared in `Rel.Run.Core`, before `Obj`, which holds a `PF Obj` in `Obj.fix`.

/-- The term constructors `PF.map` is written with, over objects `O` and terms `T A B` (`tmAlg`: `Tm`; the
    elaborator: `Pre`, whose terms carry their objects as arguments). One definition of `F(R)` serves both, so the
    elaborator has no second functor action. `[R,S]` is `inl° R ∪ inr° S` (`Pre.junc`), so it needs no field. -/
structure PF.Alg (O : Type) [PF.Ob O] (T : O → O → Type) where
  id : (A : O) → T A A
  comp : {A B C : O} → T A B → T B C → T A C
  outl : (A B : O) → T (PF.Ob.prod A B) A
  outr : (A B : O) → T (PF.Ob.prod A B) B
  pair : {A B C : O} → T A B → T A C → T A (PF.Ob.prod B C)
  inl : (A B : O) → T A (PF.Ob.sum A B)
  inr : (A B : O) → T B (PF.Ob.sum A B)
  conv : {A B : O} → T A B → T B A
  join : {A B : O} → T A B → T A B → T A B

/-- `F(R) : F(σ) ⟶ F(τ)` for the relations `R i : σ i ⟶ τ i` of the positions (§8.5): `X i` ↦ `R i`; `1` and `const`
    ↦ `𝟙`; `F₁×F₂` ↦ `⟨π₁F₁(R), π₂F₂(R)⟩`; `F₁+F₂` ↦ `inl° F₁(R) inl ∪ inr° F₂(R) inr`. One position is
    `fun _ => R`. -/
def PF.map {O : Type} [PF.Ob O] {T : O → O → Type} (g : PF.Alg O T) :
    {b : Bool} → (F : PF O b) → {σ τ : Nat → O} → ((i : Nat) → T (σ i) (τ i)) → T (F.app σ) (F.app τ)
  | _, .one, _, _, _ => g.id _
  | _, .const C, _, _, _ => g.id C
  | _, .X i, _, _, R => R i
  | _, .prod F G _, σ, _, R =>
    g.pair (g.comp (g.outl (F.app σ) (G.app σ)) (F.map g R)) (g.comp (g.outr (F.app σ) (G.app σ)) (G.map g R))
  | _, .sum F G _, σ, τ, R =>
    g.join (g.comp (g.conv (g.inl (F.app σ) (G.app σ))) (g.comp (F.map g R) (g.inl (F.app τ) (G.app τ))))
      (g.comp (g.conv (g.inr (F.app σ) (G.app σ))) (g.comp (G.map g R) (g.inr (F.app τ) (G.app τ))))

/-- `PF.map` at the core term `Tm`. -/
def PF.tmAlg : PF.Alg Obj Tm where
  id _ := .id
  comp := .comp
  outl _ _ := .outl
  outr _ _ := .outr
  pair := .pair
  inl _ _ := .inl
  inr _ _ := .inr
  conv := .conv
  join := .join

-- `1 + X×A` at `R : i64 ⟶ i32`: `inl° 𝟙 inl ∪ inr° ⟨π₁R, π₂𝟙⟩ inr`
#guard match PF.map PF.tmAlg (.sum .one (.prod (.X 0) (.const (.atom .i64)) rfl) rfl) (σ := fun _ => .atom .i64) (τ := fun _ => .atom .i32) (fun _ => .var 0) with
  | .join (.comp (.conv .inl) (.comp .id .inl))
      (.comp (.conv .inr) (.comp (.pair (.comp .outl (.var 0)) (.comp .outr .id)) .inr)) => true
  | _ => false

/-- `A` holds no array, no `general` atom and no `nat` (infinitely many): its elements are finitely many and `Obj.key` tells them apart
    (`Obj.key_inj_of_flat`, `Obj.fin_of_flat`), so every relation into `A` has an array image at every point
    (`lamDen_of_flat`). -/
def _root_.Rel.Obj.flat : Obj → Bool
  | .atom t => t != .general && t != .nat
  | .prod a b | .sum a b => a.flat && b.flat
  | .arr _ => false
  | .set _ => false
  | .nonEmpty _ => false
  | .vec _ _ => false
  | .bag _ => false
  | .one => true
  | .fix _ => false

/-- `Λ(S) E(∋ X) = Λ(S X)` as a term, where `S`'s target is flat so `Λ(S)` has an array at every point
    (`Tm.fuseLam_den`); any other pair is the composition. -/
def Tm.fuseLam : {A B C : Obj} → Tm A B → Tm B C → Tm A C
  | _, .arr B, _, .lam S, .lam (.comp .mem X) => if B.flat then .lam (.comp S X) else .comp (.lam S) (.lam (.comp .mem X))
  | _, _, _, t, u => .comp t u

/-- The constant of the closed part numbered `k` (`Tm.number`), and `k` read back from it: no definition's name has
    this shape, so a nullary call is a slot exactly where `Lean.Name.slot?` answers. -/
def slotName (k : Nat) : Lean.Name := .num `_slot k

def _root_.Lean.Name.slot? : Lean.Name → Option Nat
  | .num `_slot k => some k
  | _ => none

/-- The entry an entry derived by cutting its repeated parts (`Entry.cut`) was cut from: its name is `c._part.r`, `r`
    the round of the cut. -/
def _root_.Lean.Name.part? : Lean.Name → Option Lean.Name
  | .num (.str c "_part") _ => some c
  | _ => none

/-- The closed part numbered `k`: a nullary call of its slot, whose term is the share table's entry `k`. -/
def Tm.slot {A B : Obj} (k : Nat) : Tm A B := .call (slotName k) none []

/-- A built term with its objects. -/
abbrev Res := (A : Obj) × (B : Obj) × Tm A B

/-- A definition's body at one tuple of objects `os`, with the variables `ks` its arguments bind: the table entry a
    call names by its key `(c, os)`. -/
structure Entry where
  c : Lean.Name
  os : List Obj
  ks : List Nat
  A : Obj
  B : Obj
  t : Tm A B

/-- A program's table, newest entry first: an entry reads only the entries after it (pushed before it), so the table
    is acyclic by construction. -/
abbrev Defs := List Entry

/-- What each definition gives a pass over a term, by its key `(c, os)` at `A ⟶ B`: a call reads this, never a body. -/
abbrev Calls (β : Obj → Obj → Type) := Lean.Name → List Obj → (A B : Obj) → β A B

/-- `Name` equality as the kernel reduces it: core's `Name.beq` is not exposed to an importing module, so a key
    compared through core's instance sticks in the kernel's `rfl` of `Defs.wf` (`TmGen`'s `n.wf`). -/
def nameEq : Lean.Name → Lean.Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str q t => s == t && nameEq p q
  | .num p n, .num q m => n == m && nameEq p q
  | _, _ => false

theorem nameEq_iff {a b : Lean.Name} : nameEq a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [nameEq, and_comm]

/-- The table's key comparison: `nameEq`, which the kernel reduces. -/
local instance (priority := high) : DecidableEq Lean.Name := fun _ _ => decidable_of_iff _ nameEq_iff

/-- What one entry reads as, computed, at its key: a table's reading is a list of these. Data, because the compiler
    eta-expands a recursion that returns a function, and then every call runs the entries below it again. -/
structure Held (γ : Obj → Obj → Type) where
  c : Lean.Name
  os : List Obj
  A : Obj
  B : Obj
  v : γ A B

/-- `e`'s value computed from those of the entries after it, put before them. -/
def Held.push {γ : Obj → Obj → Type} (f : (e : Entry) → List (Held γ) → γ e.A e.B) (e : Entry) (m : List (Held γ)) :
    List (Held γ) := ⟨e.c, e.os, e.A, e.B, f e m⟩ :: m

/-- Each entry's value, computed once. -/
def Held.all {γ : Obj → Obj → Type} (f : (e : Entry) → List (Held γ) → γ e.A e.B) : Defs → List (Held γ)
  | [] => []
  | e :: ds => Held.push f e (Held.all f ds)

/-- The value at a key. -/
def Held.find {γ : Obj → Obj → Type} : List (Held γ) → Calls fun A B => Option (γ A B)
  | [], _, _, _, _ => none
  | e :: m, c, os, A, B => if h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then some (h.2.2.1 ▸ h.2.2.2 ▸ e.v)
      else Held.find m c os A B

/-- The value at a key, `z` where there is none. -/
def Held.look {β : Obj → Obj → Type} (z : (A B : Obj) → β A B) (m : List (Held β)) : Calls β :=
  fun c os A B => (Held.find m c os A B).getD (z A B)

/-- A value given arguments `α`: computed already where it takes none. -/
inductive Held.Fn (α β : Type) where
  | val (b : β)
  | fn (f : α → β)

def Held.Fn.app {α β : Type} : Held.Fn α β → α → β
  | .val b, _ => b
  | .fn f, a => f a

/-- The table read entry by entry: at the key of `e :: ds`, `f e` given the reading of `ds` (what its body's calls
    read); `z` at a key no entry has (`Defs.read_cons`). Every per-entry pass is one (`Defs.den`, `Defs.dem`, the code),
    so each reads a body once per entry, never a copy at a call. `macro_inline`, as is each reading below: the list is
    computed where the reading is written and held in the closure, not computed again by each call. -/
@[macro_inline] def Defs.read {β : Obj → Obj → Type} (z : (A B : Obj) → β A B)
    (f : (e : Entry) → Calls β → β e.A e.B) (D : Defs) : Calls β :=
  Held.look z (Held.all (fun e m => f e (Held.look z m)) D)

theorem Defs.read_cons {β : Obj → Obj → Type} {z : (A B : Obj) → β A B} {f : (e : Entry) → Calls β → β e.A e.B}
    {e : Entry} {ds : Defs} {c : Lean.Name} {os : List Obj} {A B : Obj} : Defs.read z f (e :: ds) c os A B =
      if h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then h.2.2.1 ▸ h.2.2.2 ▸ f e (Defs.read z f ds)
      else Defs.read z f ds c os A B := by
  simp only [Defs.read, Held.look, Held.all, Held.push, Held.find]
  split
  · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  · rfl

/-- The entry at the key `(c, os)` at `A ⟶ B`: its parameters and body, and the entries after it, which it reads. -/
def Defs.find? (D : Defs) : Calls fun A B => Option (List Nat × Tm A B × Defs) :=
  fun c os A B => match D with
  | [] => none
  | e :: ds => if h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then some (e.ks, h.2.2.1 ▸ h.2.2.2 ▸ e.t, ds)
      else Defs.find? ds c os A B

/-- `t`'s size with each call counting `m` at its key (`Defs.size`: its body's, read through the table), so a body read
    through a call is smaller than the call (`Defs.size_find`): the measure of a pass that reads bodies. -/
def Tm.sizeW (m : Calls fun _ _ => Nat) : {A B : Obj} → Tm A B → Nat
  | _, _, .top R | _, _, .conv R | _, _, .lam R
  | _, _, .mu _ _ _ R | _, _, .hylo _ _ R => R.sizeW m + 1
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .foldr R S | _, _, .fold R S | _, _, .arg R S
  | _, _, .nu _ R S => R.sizeW m + S.sizeW m + 1
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.sizeW m + S.sizeW m + U.sizeW m + V.sizeW m + 1
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi .. | _, _, .mem
  | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .var .. => 1
  | A, B, .call c _ os => m c os A B + 1

/-- Every call of `t` passes `p` at its key. -/
def Tm.callAll (p : Calls fun _ _ => Bool) : {A B : Obj} → Tm A B → Bool
  | _, _, .top R | _, _, .conv R | _, _, .lam R
  | _, _, .mu _ _ _ R | _, _, .hylo _ _ R => R.callAll p
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .foldr R S | _, _, .fold R S | _, _, .arg R S
  | _, _, .nu _ R S => R.callAll p && S.callAll p
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.callAll p && S.callAll p && U.callAll p && V.callAll p
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi .. | _, _, .mem
  | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .var .. => true
  | A, B, .call c _ os => p c os A B

/-- Whether `D` has an entry at the key. -/
def Defs.has (D : Defs) : Calls fun _ _ => Bool := fun c os A B => (D.find? c os A B).isSome

/-- Each key once, each body's calls among the entries after it: a call then reads the one entry of its key, and a
    body read through the table is smaller than its call (`Defs.size_find`). Checked once per program. -/
def Defs.wf : Defs → Bool
  | [] => true
  | e :: ds => !Defs.has ds e.c e.os e.A e.B && e.t.callAll (Defs.has ds) && Defs.wf ds

/-- Each entry's `Tm.sizeW`: its body's size with its calls read at the entries after it. -/
@[macro_inline] def Defs.size (D : Defs) : Calls fun _ _ => Nat := D.read (fun _ _ => 0) fun e m => e.t.sizeW m

theorem Defs.wf_tail {e : Entry} {ds : Defs} (h : Defs.wf (e :: ds) = true) : Defs.wf ds = true := by
  simp only [Defs.wf, Bool.and_eq_true] at h; exact h.2

theorem Tm.sizeW_congr {p : Calls fun _ _ => Bool} {m m' : Calls fun _ _ => Nat}
    (hm : ∀ c os A B, p c os A B = true → m c os A B = m' c os A B) {A B : Obj} (t : Tm A B) :
    t.callAll p = true → t.sizeW m = t.sizeW m' := by
  induction t <;> intro h <;> simp_all [Tm.sizeW, Tm.callAll]

theorem Tm.callAll_mono {p p' : Calls fun _ _ => Bool} (hp : ∀ c os A B, p c os A B = true → p' c os A B = true)
    {A B : Obj} (t : Tm A B) : t.callAll p = true → t.callAll p' = true := by
  induction t <;> intro h <;> simp_all [Tm.callAll]

theorem Tm.callAll_true {A B : Obj} (t : Tm A B) : t.callAll (fun _ _ _ _ => true) = true := by
  induction t <;> simp_all [Tm.callAll]

theorem Defs.has_cons {e : Entry} {ds : Defs} {c : Lean.Name} {os : List Obj} {A B : Obj}
    (h : Defs.has ds c os A B = true) : Defs.has (e :: ds) c os A B = true := by
  simp only [Defs.has, Defs.find?] at *; split <;> simp_all

/-- The entry `find?` returns is one of the table's. -/
theorem Defs.find?_mem : ∀ {D : Defs} {c : Lean.Name} {os : List Obj} {A B : Obj} {ks : List Nat} {b : Tm A B}
    {D' : Defs}, Defs.find? D c os A B = some (ks, b, D') → (⟨c, os, ks, A, B, b⟩ : Entry) ∈ D
  | [], _, _, _, _, _, _, _, hf => by simp [Defs.find?] at hf
  | e :: ds, c, os, A, B, ks, b, D', hf => by
    simp only [Defs.find?] at hf
    split at hf
    · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl, rfl⟩ := hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Defs.find?_mem hf)

/-- The table has the key of each of its entries. -/
theorem Defs.has_mem : ∀ {D : Defs} {e : Entry}, e ∈ D → Defs.has D e.c e.os e.A e.B = true
  | e₀ :: ds, e, h => by
    simp only [Defs.has, Defs.find?]
    split
    · rfl
    · rename_i hn
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hn
      · exact Defs.has_mem h

/-- Each entry of a `wf` table calls only keys the table has. -/
theorem Defs.wf_mem : ∀ {D : Defs}, Defs.wf D = true → ∀ {e : Entry}, e ∈ D → e.t.callAll (Defs.has D) = true
  | e₀ :: ds, hw, e, h => by
    have hw' := hw; simp only [Defs.wf, Bool.and_eq_true] at hw'
    rcases List.mem_cons.1 h with rfl | h
    · exact Tm.callAll_mono (fun _ _ _ _ => Defs.has_cons) _ hw'.1.2
    · exact Tm.callAll_mono (fun _ _ _ _ => Defs.has_cons) _ (Defs.wf_mem hw'.2 h)

/-- **A per-entry reading keeps a property of its keys**: `Q` at a key no entry has (`z`), and at each entry's key given
    `Q` at every key of the reading its body's calls read: the induction every soundness of a `Defs.read` pass runs. -/
theorem Defs.read_ind {β : Obj → Obj → Type} {z : (A B : Obj) → β A B} {f : (e : Entry) → Calls β → β e.A e.B}
    (Q : Calls fun A B => β A B → Prop) (hz : ∀ c os A B, Q c os A B (z A B)) :
    ∀ {D : Defs}, (∀ e ∈ D, ∀ m : Calls β, (∀ c os A B, Q c os A B (m c os A B)) → Q e.c e.os e.A e.B (f e m)) →
    ∀ c os A B, Q c os A B (Defs.read z f D c os A B)
  | [], _, c, os, A, B => hz c os A B
  | e :: ds, hf, c, os, A, B => by
    have ih := Defs.read_ind Q hz (D := ds) fun e' h => hf e' (List.mem_cons_of_mem _ h)
    rw [Defs.read_cons]
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hf e List.mem_cons_self _ ih
    · exact ih c os A B

/-- A key `ds` has is not `e`'s where `e :: ds` is `wf`. -/
theorem Defs.wf_ne {e : Entry} {ds : Defs} (hw : Defs.wf (e :: ds) = true) {c : Lean.Name} {os : List Obj} {A B : Obj}
    (h : Defs.has ds c os A B = true) : ¬(e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B) := by
  rintro ⟨rfl, rfl, rfl, rfl⟩; simp_all [Defs.wf]

/-- **A body found at a key reads, under a `wf` table, smaller than its call**: its `Defs.size` is the body's
    `sizeW` (its calls the entries after it, which the whole table reads alike), and it calls only keys `D` has. -/
theorem Defs.size_find : ∀ {D : Defs}, Defs.wf D = true → ∀ {c : Lean.Name} {os : List Obj} {A B : Obj} {ks : List Nat}
    {b : Tm A B} {D' : Defs}, Defs.find? D c os A B = some (ks, b, D') →
    Defs.size D c os A B = b.sizeW (Defs.size D) ∧ b.callAll (Defs.has D) = true
  | [], _, _, _, _, _, _, _, _, hf => by simp [Defs.find?] at hf
  | e :: ds, hw, c, os, A, B, ks, b, D', hf => by
    have hne := fun {c os A B} (h : Defs.has ds c os A B = true) => Defs.wf_ne hw (c := c) (os := os) (A := A) (B := B) h
    have hc : ∀ c os A B, Defs.has ds c os A B = true → Defs.size ds c os A B = Defs.size (e :: ds) c os A B :=
      fun c os A B h => by simp only [Defs.size, Defs.read_cons, dif_neg (hne h)]
    simp only [Defs.find?] at hf
    split at hf
    · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl, rfl⟩ := hf
      have hw' := hw; simp only [Defs.wf, Bool.and_eq_true] at hw'
      refine ⟨?_, Tm.callAll_mono (fun _ _ _ _ => Defs.has_cons) _ hw'.1.2⟩
      simp only [Defs.size, Defs.read_cons, dif_pos (And.intro rfl (And.intro rfl (And.intro rfl rfl)))]
      exact Tm.sizeW_congr hc _ hw'.1.2
    · rename_i h
      obtain ⟨ih, ha⟩ := Defs.size_find (Defs.wf_tail hw) hf
      refine ⟨?_, Tm.callAll_mono (fun _ _ _ _ => Defs.has_cons) _ ha⟩
      simp only [Defs.size, Defs.read_cons, dif_neg h]
      exact ih.trans (Tm.sizeW_congr hc _ ha)

/-- The object variables `σ` that make the pattern `o` the object `A`, extending `σ`: none where they cannot. -/
def OExp.unify : OExp → Obj → List (String × Obj) → Option (List (String × Obj))
  | .var _ n, A, σ => match σ.lookup n with
    | some B => if A = B then some σ else none
    | none => some ((n, A) :: σ)
  | .prod a b, .prod A B, σ | .sum a b, .sum A B, σ => a.unify A σ >>= b.unify B
  | .list a, .arr A, σ | .set a, .set A, σ | .nonEmpty a, .nonEmpty A, σ
  | .bag a, .bag A, σ => a.unify A σ
  | _, _, _ => none

/-- The row `r`'s object variables (`Prim.vars` order) at `A ⟶ B` given arguments at the objects `ps`: read off its
    constant's type, and a variable only a parameter names (`dom(R : A ⟶ B) : A ⟶ A`'s `B`) off that argument's
    objects, a pair-test parameter (`some true`, §a) at `X×Y ⟶ X×Y` as `rowObjs` gives it. -/
def Prim.objs (r : Prim) (A B : Obj) (ps : List (Obj × Obj)) : Option (List Obj) := do
  let σ ← r.sig.2.1.unify A [] >>= r.sig.2.2.unify B
  r.vars.mapM fun v => (σ.lookup v).orElse fun _ => ((r.sig.1.zip ps).foldlM (fun τ (((x, y), fm), X, Y) =>
    let (x, y) := if fm == some true then (OExp.prod x y, OExp.prod x y) else (x, y)
    x.unify X τ >>= y.unify Y) σ) >>= List.lookup v

/-- The registry certifies the symbol and its object instantiation. The term's row must read the same objects. -/
def Prim.mapAt (r : Prim) (A B : Obj) : Bool :=
  match Prim.find? r.sym with
  | some p => p.map && match p.objs A B [] with
    | some σ => decide (r.objs A B [] = some σ)
    | none => false
  | none => false

/-- `t` denotes a map, simple and entire (`Tm.isMap_den`), by its form: `𝟙`, `π₁` `π₂`, `inl` `inr`, `α`, and their
    `≫`, `⟨,⟩` and calls of maps (`m`, `Defs.isMap`), and registered map rows at their signatures. This selects
    `E(f)` for `P(f)` (`Tm.pMap_den`, `doc/set-type.zh.typ` U1). -/
def Tm.isMap (m : Calls fun _ _ => Bool) : {A B : Obj} → Tm A B → Bool
  | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi .. | _, _, .inl | _, _, .inr | _, _, .alpha _ _ => true
  | _, _, .comp R S | _, _, .pair R S => R.isMap m && S.isMap m
  | A, B, .prim r => r.mapAt A B
  | A, B, .call c _ os => m c os A B
  | _, _, _ => false

/-- Each entry's `Tm.isMap`, its calls read at the entries after it. -/
@[macro_inline] def Defs.isMap (D : Defs) : Calls fun _ _ => Bool := D.read (fun _ _ => false) fun e m => e.t.isMap m

-- `⟨π₂, π₁⟩ ≫ inl` and a call of `α` are maps; `∋` and `π₁ ∪ π₁` are not
#guard (Tm.comp (.pair .outr .outl) .inl : Tm (.prod .long .long) (.sum (.prod .long .long) .one)).isMap (Defs.isMap [])
#guard (Tm.call `al none [] : Tm (.sum .one (.fix (.sum .one (.X 0) rfl))) (.fix (.sum .one (.X 0) rfl))).isMap
  (Defs.isMap [⟨`al, [], [], _, _, .alpha (.sum .one (.X 0) rfl) rfl⟩])
#guard !(Tm.mem : Tm (.arr .long) .long).isMap (Defs.isMap [])
#guard !(Tm.join .outl .outl : Tm (.prod .long .long) .long).isMap (Defs.isMap [])

#guard (Tm.prim alphaNonEmpty : Tm (.sum .long (.prod .long (.nonEmpty .long))) (.nonEmpty .long)).isMap (Defs.isMap [])

instance {A B : Obj} : Inhabited (Tm A B) := ⟨.var 0⟩

/-- The spine `t` is headed by a row whose dem is read off its relations (`Prim.dem` `whole` or `arg`). -/
def Tm.whole : {A B : Obj} → Tm A B → Bool
  | _, _, .prim r => (r.dem matches .whole | .arg)
  | _, _, .arg f _ => f.whole
  | _, _, _ => false

/-- The spine `t` is headed by a `bounds` row (`PrimDem`): lazy on `Known`, so no keys are asked of it given its
    relations, whatever they are. -/
def Tm.bounds : {A B : Obj} → Tm A B → Bool
  | _, _, .prim r => r.dem == .bounds
  | _, _, .arg f _ => f.bounds
  | _, _, _ => false

/-- Whether a definition runs on demand given its arguments' bits and `lz` (`Tm.dem`), by its key. -/
abbrev CallDem := Calls fun _ _ => List Bool → Bool → Bool

/-- The demand bit of each variable, written by its binder, and of each definition (`cd`, `Defs.dem`): `Val`'s and
    `Code`'s twin for `Tm.dem`. -/
structure Dem where
  v : Nat → Bool
  cd : CallDem

instance : CoeFun Dem (fun _ => Nat → Bool) := ⟨Dem.v⟩

/-- No variable needs keys; the definitions `cd`. -/
def Dem.empty (cd : CallDem) : Dem := ⟨fun _ => false, cd⟩

/-- `δ` with `k` bound to `d`. -/
def Dem.bind (δ : Dem) (k : Nat) (d : Bool) : Dem := ⟨fun j => if j = k then d else δ j, δ.cd⟩

/-- A call's `ks` bound to its arguments' bits `ds`, one for one, the first outermost, and no other variable
    (`Code.args`'s twin), under the definitions `cd`; a variable with no bit is closed. -/
def Dem.args (cd : CallDem) (ks : List Nat) (ds : List Bool) : Dem := ⟨fun k => ((ks.zip ds).lookup k).getD false, cd⟩

/-- `t` runs on demand (§a): read only at the keys its left context supplies. A function of the constructor and its
    parts, except `var`, which reads its binder's bit in `δ`; a row made from its relations' whole tables
    (`Tm.whole`) given all of them needs keys where one of them does, its head alone (`prim`) is no term that runs.
    `ds`: the bits of the arguments of the spine not yet bound, which `call` binds to its `ks`. `lz` (default `false`)
    counts a `bounds` row as running on demand: the value `GenK` makes of it is `Rel.lazy`, which `meetK`, `pairK`
    and `diff` read to let the other operand bound it, though the elaborator asks it no keys. -/
def Tm.dem : {A B : Obj} → Tm A B → Dem → List Bool → optParam Bool false → Bool
  | _, _, .arg R x, δ, ds, lz =>
    let d := x.dem δ [] lz
    if R.whole then (!(R matches .prim _) && R.dem δ (d :: ds) lz) || d else R.dem δ (d :: ds) lz && (lz || !R.bounds)
  -- the entry's body sees its `ks` at its arguments' bits and no other variable (`Defs.dem`)
  | A, B, .call c _ os, δ, ds, lz => δ.cd c os A B ds lz
  | _, _, .comp R _, δ, _, lz => R.dem δ [] lz
  | _, _, .join R S, δ, _, lz => R.dem δ [] lz || S.dem δ [] lz
  -- `⟨R,S⟩`'s domain is `dom R ∩ dom S`, `R ∩ S` within `R` and `S`, so one closed operand bounds the other
  -- (`GenK.pairK`, `GenK.meetK`); `R − S` within `R`, which bounds `S` (`GenK.diff`)
  | _, _, .pair R S, δ, _, lz | _, _, .meet R S, δ, _, lz => R.dem δ [] lz && S.dem δ [] lz
  | _, _, .diff R _, δ, _, lz => R.dem δ [] lz
  | _, _, .var k, δ, _, _ => δ k
  -- an injection's or `α`'s converse runs on the values in demand (`Tab.inlConv`, `Tab.alphaConv`); any other
  -- converse is read whole (`lz`: `GenK.conv` is `lift1`, lazy where `R` is)
  | _, _, .conv R, δ, _, lz => (R matches .inl | .inr | .alpha ..) || (lz && R.dem δ [] lz)
  -- every leaf listed, as in `Tm.fv`
  | _, _, .val _, _, _, _ | _, _, .uni _, _, _, _ | _, _, .zero, _, _, _ | _, _, .ldiv .., _, _, _
  | _, _, .rdiv .., _, _, _ | _, _, .nu .., _, _, _ | _, _, .mu .., _, _, _ => false
  | _, _, .id, _, _, _ | _, _, .top _, _, _, _ | _, _, .outl, _, _, _ | _, _, .outr, _, _, _ | _, _, .pi .., _, _, _
  | _, _, .lam _, _, _, _
  | _, _, .mem, _, _, _ | _, _, .inl, _, _, _ | _, _, .inr, _, _, _ | _, _, .alpha .., _, _, _ | _, _, .prim _, _, _, _
  | _, _, .foldr .., _, _, _ | _, _, .fold .., _, _, _ | _, _, .hylo .., _, _, _ => true

/-- An entry's `Tm.dem` given its arguments' bits: its bit at `lz` false and at `lz` true, each computed when read. -/
abbrev DemFn := Held.Fn (List Bool) (Thunk Bool × Thunk Bool)

/-- The demand bits held in `m`; `false` at a key it lacks. -/
def Held.dem (m : List (Held fun _ _ => DemFn)) : CallDem := fun c os A B ds lz =>
  match Held.find m c os A B with
  | none => false
  | some v => let p := v.app ds; if lz then p.2.get else p.1.get

/-- `e`'s `Tm.dem`, its calls read at the entries after it: computed once where `e` has no parameter. -/
def Entry.demFn (e : Entry) (m : List (Held fun _ _ => DemFn)) : DemFn :=
  let cd := Held.dem m
  let bits (ds : List Bool) : Thunk Bool × Thunk Bool :=
    (⟨fun _ => e.t.dem (Dem.args cd e.ks ds) [] false⟩, ⟨fun _ => e.t.dem (Dem.args cd e.ks ds) [] true⟩)
  if e.ks.isEmpty then .val (bits []) else .fn bits

/-- Each entry's `Tm.dem`: its body at its arguments' bits, its calls read at the entries after it. -/
@[macro_inline] def Defs.dem (D : Defs) : CallDem := Held.dem (Held.all Entry.demFn D)

/-- `R × S ≜ ⟨π₁R, π₂S⟩` (`Tm.prod_den`): on demand, each operand on its side of the pairs in demand; where none
    are, the product is closed by its source's universe (`closeRes`, `Tm.prodUni`). -/
def Tm.prod {A B C D : Obj} (R : Tm A B) (S : Tm C D) : Tm (.prod A C) (.prod B D) :=
  .pair (.comp .outl R) (.comp .outr S)

/-- `dom(R) = 𝟙 ∩ R R°`, the row `domRow` given `R` (`Tm.dom_den`). -/
def Tm.dom {A B : Obj} (R : Tm A B) : Tm A A := .arg (.prim domRow) R

/-- `ran(R) = 𝟙 ∩ R° R`, the row `ranRow` given `R` (`Tm.ran_den`). -/
def Tm.ran {A B : Obj} (R : Tm A B) : Tm B B := .arg (.prim ranRow) R

/-- `≤`, `<` on the number universe `U` of the atom `t` (`ltAt`): the row `cmpRelRow` given `U`, run fused
    (`GenK.cmpRel`); its composition `Tm.cmpDef` is tied to it (`Tm.ltDef_den`, `Tm.leqDef_den`). -/
def Tm.leq {t : QAtomicType} (U : Tm (.atom t) (.atom t)) : Tm (.atom t) (.atom t) := .arg (.prim (cmpRelRow false)) U

def Tm.lt {t : QAtomicType} (U : Tm (.atom t) (.atom t)) : Tm (.atom t) (.atom t) := .arg (.prim (cmpRelRow true)) U

/-- `≤`, `<` on the universe `U` of an object `B` as a composition of relations, `⟨dom U, ⊤(dom U)⟩ c π₂`, `c` the
    test of the pair (the row `le`/`lt` of `cmpOps` at an atom, the prelude's `le`/`lt` elsewhere). `Tm.lt`/`Tm.leq` are
    the row `cmpRelRow` given `U`, run fused (`GenK.cmpRel`: closed, or on the pairs a meet hands it); this composition
    runs on demand only (`Tm.dem`: `⊤` and `dom` do), which the frame tests refuse (`<°`, `quantile`). -/
def Tm.cmpDef {B : Obj} (c : Tm (.prod B B) (.prod B B)) (U : Tm B B) : Tm B B :=
  .comp (.pair (.dom U) (.top (.dom U))) (.comp c .outr)

/-- `asc(P) : ℕ ⟶ B`, the row `ascRow` given `P` (`Prim.den_ascRow`): the set `dom P` numbered by `Obj.lt` order. -/
def Tm.asc {B : Obj} (P : Tm B B) : Tm .long B := .arg (.prim ascRow) P

/-- `[] : A ⟶ [B]`, the row `nilRow` (`Tm.nil_den`). -/
def Tm.nil {A B : Obj} : Tm A (.arr B) := .prim nilRow

/-- `est(Q) ≜ ∋ ∩ (∈ \ (Q ∪ 𝟙)°)`, the row `estRow` given the pair test `τ(Q)` (`Tm.est_den`). -/
def Tm.est {B : Obj} (Q : Tm (.prod B B) (.prod B B)) : Tm (.arr B) B := .arg (.prim estRow) Q

/-- The closed universe `u × v` of a product object, `ran(⟨u, ⊤(v)⟩)`: `u` runs closed and bounds `⊤(v)`, so the
    pair is CROSS of `u`'s values and `v`'s, which `Tab.top` and `Tab.pair` refuse past `crossMax`
    (`Tm.prodUni_den`). -/
def Tm.prodUni {A B : Obj} (u : Tm A A) (v : Tm B B) : Tm (.prod A B) (.prod A B) :=
  .ran (.pair u (.top v))

/-- A unary atom row `r` (`succRow`) cut to the universe `U`: `U r U` (§3.5, `Tm.cut1_den`). -/
def Tm.cut1 {A : Obj} (r : Prim) (U : Tm A A) : Tm A A := .comp U (.comp (.prim r) U)

/-- A binary atom row `r` (`arithRow`) cut to the universe `U`: `(U×U) r U`, i.e. `⟨π₁U, π₂U⟩ r U` (§3.5,
    `Tm.cut2_den`). -/
def Tm.cut2 {A : Obj} (r : Prim) (U : Tm A A) : Tm (.prod A A) A := .comp (U.prod U) (.comp (.prim r) U)

/-- The universe `us` gives the `num` variable `ν` of a row's signature `o`, at the object `X` the variable stands for:
    `u` for a bare variable, `F(u)` under a list; none where `o` has no such variable. -/
def Prim.cutUni (us : List (String × (X : Obj) × Tm X X)) : OExp → (X : Obj) → Option (Tm X X)
  | .var _ ν, X => (us.find? (·.1 == ν)).bind fun ⟨_, Y, u⟩ => if h : Y = X then some (h ▸ u) else none
  | .list (.var _ ν), .arr X => (us.find? (·.1 == ν)).bind fun ⟨_, Y, u⟩ =>
    if h : Y = X then some (.arg (.prim mapRow : Tm (.arr X) (.arr X)) (h ▸ u)) else none
  | _, _ => none

/-- The row `r` built as `f` (its parameters applied), cut to the universes `us` of its `num` variables, read off its
    signature `S ⟶ T` (§3.5, `Tm.cut1`/`Tm.cut2` give the atom rows the same form): `u` before it where `S` is a `num`
    variable (`F(u)` under a list), `u` after it where `T` is one; `f` itself where neither is. -/
def Prim.cut (r : Prim) {A B : Obj} (f : Tm A B) (us : List (String × (X : Obj) × Tm X X)) : Tm A B :=
  match Prim.cutUni us r.sig.2.1 A, Prim.cutUni us r.sig.2.2 B with
  | none, none => f
  | some s, none => .comp s f
  | none, some t => .comp f t
  | some s, some t => .comp (.comp s f) t

/-- One per node, a `prim` one whatever its row: `kids` puts `mem` for `mapRow`, and must not grow a term
    (`size_kids`), since `Tm.gen` recurses into `kids` of a `hylo`'s body. -/
def Tm.size : {A B : Obj} → Tm A B → Nat
  | _, _, .top R | _, _, .conv R | _, _, .lam R
  | _, _, .mu _ _ _ R | _, _, .hylo _ _ R =>
    R.size + 1
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .foldr R S | _, _, .fold R S | _, _, .arg R S
  | _, _, .nu _ R S => R.size + S.size + 1
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.size + S.size + U.size + V.size + 1
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi .. | _, _, .mem
  | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .var .. | _, _, .call .. => 1

local macro "lt_size" : term => `(by simp only [Tm.size]; omega)

/-- `t` with each of its parts through `f`, one level down, `f` given that the part is smaller than `t`, so a walk
    may recurse on it with `termination_by t.size` (`Tm.number`). A `share` is closed and numbered, so no walk
    enters it. -/
def Tm.mapMSz {m : Type → Type} [Monad m] : {A B : Obj} → (t : Tm A B) →
    ({C D : Obj} → (c : Tm C D) → c.size < t.size → m (Tm C D)) → m (Tm A B)
  | _, _, .top V, f => return .top (← f V lt_size)
  | _, _, .comp R S, f => return .comp (← f R lt_size) (← f S lt_size)
  | _, _, .conv R, f => return .conv (← f R lt_size)
  | _, _, .meet R S, f => return .meet (← f R lt_size) (← f S lt_size)
  | _, _, .join R S, f => return .join (← f R lt_size) (← f S lt_size)
  | _, _, .diff R S, f => return .diff (← f R lt_size) (← f S lt_size)
  | _, _, .ldiv R S U V, f => return .ldiv (← f R lt_size) (← f S lt_size) (← f U lt_size) (← f V lt_size)
  | _, _, .rdiv R S U V, f => return .rdiv (← f R lt_size) (← f S lt_size) (← f U lt_size) (← f V lt_size)
  | _, _, .pair R S, f => return .pair (← f R lt_size) (← f S lt_size)
  | _, _, .lam R, f => return .lam (← f R lt_size)
  | _, _, .foldr e S, f => return .foldr (← f e lt_size) (← f S lt_size)
  | _, _, .fold e S, f => return .fold (← f e lt_size) (← f S lt_size)
  | _, _, .arg g x, f => return .arg (← f g lt_size) (← f x lt_size)
  | _, _, .nu k S b, f => return .nu k (← f S lt_size) (← f b lt_size)
  | _, _, .mu k w n b, f => return .mu k w n (← f b lt_size)
  | _, _, .hylo k w b, f => return .hylo k w (← f b lt_size)
  | _, _, t, _ => pure t

/-- `t` with each of its parts through `f`, one level down; every walk over `Tm` is an instance (`Tm.parts`,
    `Tm.fv`, `Expand.mus`, `Tm.number`), through `Tm.mapMSz`. -/
def Tm.mapM {m : Type → Type} [Monad m] (f : {A B : Obj} → Tm A B → m (Tm A B)) {A B : Obj} (t : Tm A B) :
    m (Tm A B) :=
  t.mapMSz fun c _ => f c

/-- The parts of `t`, in `Tm.mapM`'s order. -/
def Tm.parts {A B : Obj} (t : Tm A B) : List Res :=
  (Id.run ((t.mapM (m := StateM (List Res)) fun c => do modify (· ++ [⟨_, _, c⟩]); pure c).run [])).2

/-- The terms a check over every node of `t` visits next: its parts (a call is a leaf; its entry is checked once,
    in the table). -/
def Tm.inner {A B : Obj} (t : Tm A B) : List Res := t.parts

/-- The variables free in `t`: a binder (`μ`, `ν`, `hylo`) drops its own, and a `share` is closed. Structural,
    so `den_congr` can be stated with it. -/
def Tm.fv : {A B : Obj} → Tm A B → List Nat
  | _, _, .var k => [k]
  | _, _, .top V => V.fv
  | _, _, .comp R S => R.fv ++ S.fv
  | _, _, .conv R => R.fv
  | _, _, .meet R S => R.fv ++ S.fv
  | _, _, .join R S => R.fv ++ S.fv
  | _, _, .diff R S => R.fv ++ S.fv
  | _, _, .ldiv R S U V => R.fv ++ S.fv ++ U.fv ++ V.fv
  | _, _, .rdiv R S U V => R.fv ++ S.fv ++ U.fv ++ V.fv
  | _, _, .pair R S => R.fv ++ S.fv
  | _, _, .lam R => R.fv
  | _, _, .foldr e S | _, _, .fold e S => e.fv ++ S.fv
  | _, _, .arg g x => g.fv ++ x.fv
  | _, _, .nu k S b => S.fv ++ b.fv.filter (· != k)
  | _, _, .mu k _ _ b => b.fv.filter (· != k)
  | _, _, .hylo k _ b => b.fv.filter (· != k)
  -- every leaf listed: a wildcard makes the equation lemmas of this 40-constructor family slow to build
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi ..
  | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .call .. => []

/-- A term that needs no keys and reads no fixed-point variable: computed once, its slot of the share table
    (`Tm.number`), so a copy of it costs nothing. -/
def Tm.closed (cd : CallDem) {A B : Obj} (t : Tm A B) : Bool := !t.dem (Dem.empty cd) [] && t.fv.isEmpty

mutual
/-- `X`, the variable `k`, occurs in `t` only with sign `s` (`true` positive): the one monotonicity check (D5 = J),
    `den_mono`/`den_anti`. A node with no rule below must not mention `k` at all. `ldiv`'s `R` and `rdiv`'s `S`
    occur on both sides (`ldivDen`'s `∀` and its `∃`), so they must be free of `k`; `Λ`, `front` hold an image
    whole (`lamDen`'s `↔`), so their part must be too. A row given any number of relations passes their sign where
    its `prims` entry is `mono` (`Tm.spinePol`, `rowDens_mono`), `F(X)` among them. -/
def Tm.pol (s : Bool) (k : Nat) : {A B : Obj} → Tm A B → Bool
  | _, _, .var j => if j == k then s else true
  | _, _, .top V => V.pol s k
  | _, _, .comp R S => R.pol s k && S.pol s k
  | _, _, .conv R => R.pol s k
  | _, _, .meet R S => R.pol s k && S.pol s k
  | _, _, .join R S => R.pol s k && S.pol s k
  | _, _, .diff R S => R.pol s k && S.pol (!s) k
  | _, _, .ldiv R S U V => !R.fv.contains k && S.pol s k && U.pol s k && V.pol s k
  | _, _, .rdiv R S U V => R.pol s k && !S.fv.contains k && U.pol s k && V.pol s k
  | _, _, .pair R S => R.pol s k && S.pol s k
  | _, _, .nu j S b => S.pol s k && (j == k || b.pol s k)
  | _, _, .mu j _ _ b => j == k || b.pol s k
  | _, _, .hylo j _ b => j == k || b.pol s k
  | _, _, .foldr e S | _, _, .fold e S => e.pol s k && S.pol s k
  | _, _, t@(.arg f x) => f.spinePol s k && x.pol s k || !t.fv.contains k
  | _, _, t@(.lam _) => !t.fv.contains k
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi ..
  | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .call .. => true

/-- `t` a `mono` row (`prims`) given relations, each occurring with sign `s` in `k` (`Tm.pol`): the spine
    `.arg (… (.arg (.prim r) x₁) …) xₙ`, of any length `n` (`Tm.den_pol_spine`). -/
def Tm.spinePol (s : Bool) (k : Nat) : {A B : Obj} → Tm A B → Bool
  | _, _, .prim r => (Prim.find? r.sym).any (·.mono)
  | _, _, .arg f x => f.spinePol s k && x.pol s k
  | _, _, _ => false
end

/-- `X`, the variable `k`, occurs in `t` only where `⟦t⟧` distributes over `∪` in it, `⟦t⟧(X ∪ Y) ⊑ ⟦t⟧X ∪ ⟦t⟧Y`
    (`Tm.den_linIn`): what lets `μ` run semi-naive (`Tab.muLin`). `k` itself, a part free of `k`, `∪` of two such, `°`
    and `own` of one, `≫`, `∩`, `⟨,⟩` with `k` in one operand only: in both, `(X ∪ Y) ≫ (X ∪ Y)` holds `X ≫ Y`. Any
    other node holding `k` fails: `−`, `Λ`, a division (`∀`), a fold or nested fixed point, a row's argument (`F(X ∪ Y)`
    relates lists mixing `X` and `Y` steps, which neither `F(X)` nor `F(Y)` holds). -/
def Tm.linIn (k : Nat) : {A B : Obj} → Tm A B → Bool
  | _, _, .var _ => true
  | _, _, .join R S => R.linIn k && S.linIn k
  | _, _, .comp R S | _, _, .meet R S | _, _, .pair R S =>
    R.linIn k && !S.fv.contains k || !R.fv.contains k && S.linIn k
  | _, _, .conv R => R.linIn k
  | _, _, t => !t.fv.contains k

/-! ### The children of a recursion -/

/-- `∋` at `C ⟶ E`: `mem` where `C` is `[E]`, `𝟘` at any other objects, as a row's meaning is at objects not its
    own (`Prim.den`); what `kids` puts for `F(x)`, whose source a row's type does not fix. -/
def Tm.memAt : (C E : Obj) → Tm C E
  | .arr B, E => if h : B = E then h ▸ .mem else .zero
  | _, _ => .zero

@[simp] theorem Tm.size_memAt (C E : Obj) : (Tm.memAt C E).size = 1 := by
  unfold Tm.memAt; split <;> (try split) <;> (try subst_vars) <;> rfl

@[simp] theorem Tm.sizeW_memAt (m : Calls fun _ _ => Nat) (C E : Obj) : (Tm.memAt C E).sizeW m = 1 := by
  unfold Tm.memAt; split <;> (try split) <;> (try subst_vars) <;> rfl

/-- `𝟙` at `C ⟶ E`: `id` where `C` is `E`, `𝟘` at any other objects; what `kids` puts for `dom(x)`, which reads
    `x` at its own source, a source a row's type does not tie to `x`'s. -/
def Tm.idAt (C E : Obj) : Tm C E := if h : C = E then h ▸ .id else .zero

@[simp] theorem Tm.size_idAt (C E : Obj) : (Tm.idAt C E).size = 1 := by
  unfold Tm.idAt; split <;> (try subst_vars) <;> rfl

@[simp] theorem Tm.sizeW_idAt (m : Calls fun _ _ => Nat) (C E : Obj) : (Tm.idAt C E).sizeW m = 1 := by
  unfold Tm.idAt; split <;> (try subst_vars) <;> rfl

/-- The children `t` reads the variable `k : A ⟶ _` at: from `t`'s source to the nodes of `A` (`Tm.den_local`);
    `𝟘` where `t` does not mention `k`, `none` where it reads `k` in a shape no relation bounds. The shapes are
    those `hyloG` builds `G(X)` from: the place, `⟨ , ⟩`, `[ , ]`, `F`, a part composed with a closed one. -/
def Tm.kids (k : Nat) (A : Obj) {C D : Obj} (t : Tm C D) : Option (Tm C A) :=
  if t.fv.contains k then
    match C, D, t with
    | C, _, .var _ => if h : C = A then some (h ▸ .id) else some .zero
    | _, _, .comp R S =>
      if !S.fv.contains k then R.kids k A
      else if R.fv.contains k then none
      else match S.kids k A with | some s => some (.comp R s) | none => none
    | _, _, .meet R S | _, _, .join R S | _, _, .pair R S => match R.kids k A, S.kids k A with
      | some r, some s => some (.join r s) | _, _ => none
    -- `F(x)` reads `X` at the children of the members, `dom(x)` at those of its key
    | _, _, .arg (.prim r) x =>
      if r.sym == mapRow.sym then match x.kids k A with | some s => some (.comp (memAt _ _) s) | none => none
      else if r.sym == domRow.sym then match x.kids k A with | some s => some (.comp (idAt _ _) s) | none => none
      else none
    | _, _, _ => none
  else some .zero

theorem Tm.size_kids (k : Nat) (A : Obj) {C D : Obj} (t : Tm C D) : ((t.kids k A).getD .zero).size ≤ t.size := by
  induction t
  case arg f x _ _ => cases f <;> unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;> simp_all [Tm.size] <;> omega
  all_goals unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;> (try subst_vars) <;> simp_all [Tm.size] <;> omega

theorem Tm.sizeW_kids (m : Calls fun _ _ => Nat) (k : Nat) (A : Obj) {C D : Obj} (t : Tm C D) :
    ((t.kids k A).getD .zero).sizeW m ≤ t.sizeW m := by
  induction t
  case arg f x _ _ => cases f <;> unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;> simp_all [Tm.sizeW] <;> omega
  all_goals unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;> (try subst_vars) <;> simp_all [Tm.sizeW] <;> omega

/-- A substitution: the term `σ k A B` for the variable `k` read at `A ⟶ B`; `none` keeps the variable. -/
abbrev Subst := (k : Nat) → (A B : Obj) → Option (Tm A B)

/-- `σ` under a binder of `k`, where `k` is the binder's. -/
def Subst.erase (σ : Subst) (k : Nat) : Subst := fun j A B => if j = k then none else σ j A B

/-- The variables the binders (`μ`, `ν`, `hylo`) of `t` bind, a call's body (closed) not read. -/
def Tm.bv : {A B : Obj} → Tm A B → List Nat
  | _, _, .top V | _, _, .conv V | _, _, .lam V => V.bv
  | _, _, .comp R S => R.bv ++ S.bv
  | _, _, .meet R S | _, _, .join R S | _, _, .diff R S => R.bv ++ S.bv
  | _, _, .pair R S => R.bv ++ S.bv
  | _, _, .ldiv R S U V => R.bv ++ S.bv ++ U.bv ++ V.bv
  | _, _, .rdiv R S U V => R.bv ++ S.bv ++ U.bv ++ V.bv
  | _, _, .foldr e S => e.bv ++ S.bv
  | _, _, .fold e S => e.bv ++ S.bv
  | _, _, .arg g x => g.bv ++ x.bv
  | _, _, .nu k S b => k :: (S.bv ++ b.bv)
  | _, _, .mu k _ _ b => k :: b.bv
  | _, _, .hylo k _ b => k :: b.bv
  -- every leaf listed, as `Tm.fv` lists them
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi .. | _, _, .var _
  | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .call .. => []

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

/-- `t` with each variable `k` at `A ⟶ B` replaced by `σ k A B` where that is `some`: a binder keeps its own variable,
    a call's body (closed) is kept. `hd`: `t` is a spine (`Tm.argDen`), where a variable stays, since a spine headed by a
    variable means `𝟘`. -/
def Tm.subst (σ : Subst) (hd : Bool) : {A B : Obj} → Tm A B → Tm A B
  | _, _, .var k => if hd then .var k else (σ k _ _).getD (.var k)
  | _, _, .top V => .top (V.subst σ false)
  | _, _, .comp R S => .comp (R.subst σ false) (S.subst σ false)
  | _, _, .conv R => .conv (R.subst σ hd)
  | _, _, .meet R S => .meet (R.subst σ false) (S.subst σ false)
  | _, _, .join R S => .join (R.subst σ false) (S.subst σ false)
  | _, _, .diff R S => .diff (R.subst σ false) (S.subst σ false)
  | _, _, .ldiv R S U V => .ldiv (R.subst σ false) (S.subst σ false) (U.subst σ false) (V.subst σ false)
  | _, _, .rdiv R S U V => .rdiv (R.subst σ false) (S.subst σ false) (U.subst σ false) (V.subst σ false)
  | _, _, .pair R S => .pair (R.subst σ false) (S.subst σ false)
  | _, _, .lam R => .lam (R.subst σ false)
  | _, _, .foldr e S => .foldr (e.subst σ false) (S.subst σ false)
  | _, _, .fold e S => .fold (e.subst σ false) (S.subst σ false)
  | _, _, .arg f x => .arg (f.subst σ true) (x.subst σ false)
  | _, _, .nu k S b => .nu k (S.subst σ false) (b.subst (σ.erase k) false)
  | _, _, .mu k w n b => .mu k w n (b.subst (σ.erase k) false)
  | _, _, .hylo k w b => .hylo k w (b.subst (σ.erase k) false)
  | _, _, t@(.val _) | _, _, t@(.uni _) | _, _, t@.zero | _, _, t@.id | _, _, t@.outl | _, _, t@.outr | _, _, t@(.pi ..)
  | _, _, t@.mem | _, _, t@.inl | _, _, t@.inr | _, _, t@(.alpha ..) | _, _, t@(.prim _) | _, _, t@(.call ..) => t

/-- `f` given the arguments `xs` in order, the first innermost: `Tm.argDen` reads their meanings first to last. -/
def Tm.applyAll {A B : Obj} (f : Tm A B) : List Res → Tm A B
  | [] => f
  | ⟨_, _, x⟩ :: xs => (Tm.arg f x).applyAll xs

/-- Each variable of `bs` replaced by its term at that term's objects, the first of a variable's: a call's arguments
    as `Val.args` binds them, written as a substitution. -/
def Subst.ofList : List (Nat × Res) → Subst
  | [] => fun _ _ _ => none
  | (k, ⟨X, Y, x⟩) :: bs => fun j A B =>
    if j = k then (if h : X = A ∧ Y = B then some (h.1 ▸ h.2 ▸ x) else none) else Subst.ofList bs j A B

/-- `𝟘` for each variable of `bs` read at objects other than its first term's: `t.subst (Subst.off bs) false = t` says
    `t` reads each only where `Val.args` binds it. -/
def Subst.off : List (Nat × Res) → Subst
  | [] => fun _ _ _ => none
  | (k, ⟨X, Y, _⟩) :: bs => fun j A B => if j = k then (if X = A ∧ Y = B then none else some .zero) else Subst.off bs j A B

end Rel.Lang
