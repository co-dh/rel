module 

public import Rel.Lang.HomAttr
public import Rel.Lang.Laws.Elems
public import Rel.Lang.Laws.NatFold


public import Rel.Lang.RelAttr
 public meta import Rel.Core.Allegory  public meta import Rel.Lang.HomAttr public meta import Rel.Lang.Laws.Elems public meta import Rel.Lang.Laws.NatFold  public meta import Rel.Lang.ObjNotation public meta import Rel.Lang.RelAttr public meta import Rel.Run.Lang.Gen @[expose] public section

/-! The notation of a Rel program written as plain Lean declarations (`doc/rel-lean-subset.zh.typ` §2, §3): a
    relation is typed at its objects, `A ⟶ B`, never at the whnf of their `El`, so Lean infers the middle object of
    a composition. A program file opens `Rel.Prog` and `Rel.Obj (L P)`. -/

namespace Rel

attribute [rel law] Obj.L Obj.P Obj.N Obj.Bag

namespace Prog
open Rel.Lang

/-- `A ⟶ B`: a relation between the elements of two objects. -/
@[rel law] abbrev Hom (A B : Obj) := _root_.Rel A.El B.El

-- beside Mathlib's `Quiver.Hom`: at `A B : Obj` there is no `Quiver Obj`, so the overload resolves here
scoped infixr:10 " ⟶ " => Hom
-- argument-less: the object comes from the expected type (`Rel.Core`'s `𝟙 α` stays in the core's proofs)
scoped notation "𝟙" => Eq
scoped infixr:80 " ≫ " => Relation.Comp
scoped postfix:max "°" => flip
scoped infixr:35 " × " => Obj.prod
-- notation, not an `Add Obj` instance: a printed `A + B` is then `Obj.sum A B` itself, the term `X.rel` states, where
-- `simpa`'s closing check does not unfold an instance
scoped infixl:65 " + " => Obj.sum
-- the divisions are `/` `\` as in `.rel` and the design doc, set difference `-`; levels as Lean's own `/` `\` `-`.
-- `\` outranks Lean's `SDiff` `\` in scope (both elaborate at a relation); `/` resolves by type (no `Div` on `Rel`)
scoped infixl:70 " / " => Rel.Core.Rel.rdiv
scoped infix:70 (priority := high) " \\ " => Rel.Core.Rel.ldiv
/-- `a - b`: Lean's subtraction where `a`'s type has one (`n - 1`), else set difference `SDiff` (a relation). One
    parser, not two overloads: an overload pair is ambiguous wherever the operand types are still open. -/
scoped syntax:65 (name := diff) (priority := high) term:65 " - " term:66 : term

open Lean Elab Term Meta in
@[scoped term_elab diff] meta def elabDiff : TermElab := fun stx ty? => do
  let a ← elabTerm stx[0] none
  let t ← instantiateMVars (← inferType a)
  if t.hasMVar then tryPostpone
  -- a type still open after postponing is a relation's `?A ⟶ ?B`: no `Sub` holds on a predicate type
  let sub ← if t.hasMVar then pure false else do pure (← synthInstance? (mkApp (.const ``Sub [← getDecLevel t]) t)).isSome
  let a' ← exprToSyntax a
  let b : Term := ⟨stx[2]⟩
  if sub then elabTerm (← `(binop% HSub.hSub $a' $b)) ty? else elabTerm (← `(SDiff.sdiff $a' $b)) ty?

variable {A B C D : Obj}

@[rel law] def dom (R : A ⟶ B) : A ⟶ A := 𝟙 ⊓ R ≫ R°
@[rel law] def ran (R : A ⟶ B) : B ⟶ B := 𝟙 ⊓ R° ≫ R
-- the rows `dom`, `ran` as reify reads the words (`leafLaws`, keyed by `dom`, `ran`), before it unfolds them
theorem domRow_den (R : A ⟶ B) : Rel.Lang.Prim.den Rel.Lang.domRow A A [⟨A, B, R⟩] = dom R := Rel.Lang.Prim.den_domRow R
theorem ranRow_den (R : A ⟶ B) : Rel.Lang.Prim.den Rel.Lang.ranRow B B [⟨A, B, R⟩] = ran R := Rel.Lang.Prim.den_ranRow R
@[rel law] def elems : A.P ⟶ A.L := elemsDen
/-- `Λ(R) : A ⟶ P(B)`, AOP's power transpose (`doc/rel-architecture.zh.typ` §1): `a` to the set of its `R`-images,
    stored as their ascending array (`lamDen`), read as the set by `elems°`; `≫ elems` gives that array. -/
@[rel law] def Λ (R : A ⟶ B) : A ⟶ B.P := lamDen R ≫ elemsDen°
@[rel law] def L (S : A ⟶ B) : A.L ⟶ B.L := Core.listRelator.map S
@[rel law] def pair (R : C ⟶ A) (S : C ⟶ B) : C ⟶ A × B := Core.Rel.rpair R S
@[rel law] def junc (R : A ⟶ C) (S : B ⟶ C) : A + B ⟶ C := Core.Rel.junc R S
@[rel law] def prod (R : A ⟶ C) (S : B ⟶ D) : A × B ⟶ C × D := Core.Rel.rprodMap R S
@[rel law] def π₁ : A × B ⟶ A := Core.Rel.π₁
@[rel law] def π₂ : A × B ⟶ B := Core.Rel.π₂
-- a run term's projection denotes `graph Prod.fst`: `#rel_compile`'s simp unfolds the core projection to meet it
attribute [rel_hom] Core.Rel.π₁ Core.Rel.π₂
@[rel law] def inl : A ⟶ A + B := Core.Rel.inl
@[rel law] def inr : B ⟶ A + B := Core.Rel.inr
-- the shells unfold in `rel_step`'s normal form: its `rw` keys on head symbols, so a Core law (`rpair_swap`) then
-- closes on a program's `⟨R,S⟩ ⟨π₂,π₁⟩` inside any context, with no unfold list at the use
attribute [rel_norm] L pair junc prod π₁ π₂ inl inr
-- `gcongr` lemmas, so that `rel_step`'s `grw` applies an inclusion inside a junction, a pair or a product
@[gcongr] theorem junc_mono {R R' : A ⟶ C} {S S' : B ⟶ C} (hR : R ≤ R') (hS : S ≤ S') : junc R S ≤ junc R' S' :=
  Core.Rel.junc_mono hR hS
@[gcongr] theorem pair_mono {R R' : C ⟶ A} {S S' : C ⟶ B} (hR : R ≤ R') (hS : S ≤ S') : pair R S ≤ pair R' S' :=
  Core.Rel.rpair_mono hR hS
@[gcongr] theorem prod_mono {R R' : A ⟶ C} {S S' : B ⟶ D} (hR : R ≤ R') (hS : S ≤ S') : prod R S ≤ prod R' S' :=
  fun _ _ h => ⟨hR _ _ h.1, hS _ _ h.2⟩
@[gcongr] theorem domMono {R S : A ⟶ B} (h : R ≤ S) : dom R ≤ dom S := Core.Allegory.dom_mono (C := Core.RelObj) h

/-- `∋`: a list to each of its members. -/
@[rel law] def «∋» : A.L ⟶ A := memDen
/-- `cons`: `(x, xs) ↦ x :: xs`, the row `prim cons`. -/
@[rel law] def cons : A × A.L ⟶ A.L := Core.Rel.graph fun p => p.1 :: p.2
/-- `E(R)`: the existential image on sets, the prelude's `E` (`Λ(elems ∋ R)` read back as a set). -/
@[rel law] def E (R : A ⟶ B) : A.P ⟶ B.P := lamDen ((elemsDen ≫ memDen) ≫ R) ≫ elemsDen°
/-- `succ` at `A` given its universe `U` (`succOn`), read as `≤` reads its universe. -/
@[rel law] def succ (U : A ⟶ A) : A ⟶ A := U ≫ succOn A ≫ U
@[rel law] def plus : A × A ⟶ A := stepOn Kernel.Ew.add A
@[rel law] def minus : A × A ⟶ A := stepOn Kernel.Ew.sub A
/-- `obj X = lo…hi` is the object `Obj.long` (`Expand.objInfo` gives a range no atom of its own) with this universe,
    the coreflexive on `lo…hi`: what the rows bounded by a universe (`≤(X,X)`) read. -/
@[rel law] def range (lo hi : Int) : Obj.long ⟶ Obj.long := Core.Rel.corefl fun a => lo ≤ a.toInt ∧ a.toInt ≤ hi
/-- `≤(A,A)`: the row `cmpRelRow false` given the universe `U` of `A` (`Prim.den_cmpRelRow`); `𝟙` for an unbounded
    `obj X`. -/
@[rel law] def leq (U : A ⟶ A) : A ⟶ A := ordRelDen false A U
/-- `<(A,A)`: as `leq`, strict. -/
@[rel law] def «<» (U : A ⟶ A) : A ⟶ A := ordRelDen true A U
/-- `at(i)`: the `i`-th member. -/
@[rel law] def «at» (i : Nat) : A.L ⟶ A := fun l a => l[i]? = some a

/-- `fib F i : A ⟶ B`, the fibre at `i` of the family `F : I ⟶ A×B` (§e): currying under the index, an order
    isomorphism `Rel(I, A×B) ≃o (I → Rel(A, B))` for Mathlib's Pi order (`Laws/Fam.fibIso`). -/
@[rel law] def fib {I : Obj} (F : I ⟶ A × B) (i : I.El) : A ⟶ B := fun a b => F i (a, b)
/-- `fam G : I ⟶ A×B`, the family of the fibres `G i`, `fib`'s inverse: `f⟪F₁, …⟫` is `fam fun i => f (fib F₁ i) …`. -/
@[rel law] def fam {I : Obj} (G : I.El → (A ⟶ B)) : I ⟶ A × B := fun i p => G i p.1 p.2
/-- `famTest p : I ⟶ I`, the keys whose test `p i` holds: `h⟪F₁, …⟫` for a test `h` (a `Prop`). -/
@[rel law] def famTest {I : Obj} (p : I.El → Prop) : I ⟶ I := Core.Rel.corefl p

/-- `f⟪F₁, …, Fₙ⟫`: `f` applied to the families `Fᵢ : I ⟶ Aᵢ×Bᵢ` fibre by fibre (§e), `famRel` for a relation
    `f`, `famProp` for a test; one parse, the elaborator keeps the expansion that typechecks. -/
scoped syntax:max (name := famRel) term:max noWs "⟪" term,+ "⟫" : term
@[inherit_doc famRel] scoped syntax:max (name := famProp) term:max noWs "⟪" term,+ "⟫" : term
macro_rules (kind := famRel)
  | `($f⟪$Fs,*⟫) => do
    let args ← Fs.getElems.mapM fun F => `((fib $F i))
    `(fam fun i => $f $args*)
macro_rules (kind := famProp)
  | `($f⟪$Fs,*⟫) => do
    let args ← Fs.getElems.mapM fun F => `((fib $F i))
    `(famTest fun i => $f $args*)

scoped notation "∋" => «∋»
scoped notation "⟨" R ", " S "⟩" => pair R S
scoped notation "[" R ", " S "]" => junc R S
scoped infixr:35 " × " => prod

/-- `zip`: two lists to the list of their pairs, cut at the shorter. -/
@[rel law] def zip : A.L × B.L ⟶ (A × B).L := Core.Rel.graph fun p => List.zip p.1 p.2
/-- `toList`: a non-empty list read as a list; `toNonEmpty` its converse. -/
@[rel law] def toList : A.L⁺ ⟶ A.L := toListDen
@[rel law] def toNonEmpty : A.L ⟶ A.L⁺ := toListDen°
/-- `bagify` (B&dM p.256): a list to the bag of its members; `bagify°` gives every order of a bag. -/
@[rel law] def bagify : A.L ⟶ A.Bag := bagifyDen
/-- `bcons` (B&dM p.130): `(a, u) ↦` the bag `u` with `a` put in, Mathlib's `Multiset.cons`. -/
@[rel law] def bcons : A × A.Bag ⟶ A.Bag := Core.Rel.graph fun p => p.1 ::ₘ p.2
/-- `bnil` (B&dM p.130): the empty bag. -/
@[rel law] def bnil : Obj.one ⟶ A.Bag := Core.Rel.graph fun _ => 0

-- N2S
/-- `{(a, v)}`: the one pair `(a, v)` (note §3, relation literal); the pair's objects come from the expected type. -/
@[rel law] def lit {α β : Type} (p : α × β) : _root_.Rel α β := fun a b => (a, b) = p
-- Lean's own `{p, q, …}` reads the literal (`insert p (singleton q)`): several pairs are the join of one-pair literals.
-- At carriers, not objects: instance search reduces `A ⟶ B` to `Rel A.El B.El`, where `A.El` no longer matches a key.
scoped instance {α β : Type} : Singleton (α × β) (_root_.Rel α β) := ⟨lit⟩
scoped instance {α β : Type} : Insert (α × β) (_root_.Rel α β) := ⟨fun p R => lit p ⊔ R⟩
/-- A Char literal `'a'` is the byte of the `char` atom (`Carrier .char = UInt8`): `Char.ofNat` of its code point, as Lean
    reads it, taken to the byte, so a literal `{(0, 'a')}` elaborates at the carrier as a number does; Lean has no
    literal class for chars, and a coercion is not reached inside `{…}`, whose pairs elaborate before their type is
    known. `RelAttr.charLit?` admits this form only (owner A, 2026-12-17); a code point no byte holds is refused here. -/
scoped macro_rules
  | `($c:char) => do
    let k := c.getChar.toNat
    if k ≥ 256 then Lean.Macro.throwErrorAt c s!"the Char literal {c} is code point {k}: the char atom holds one byte (0–255)"
    `(Char.toUInt8 (Char.ofNat (nat_lit $(Lean.Syntax.mkNumLit (toString k)))))

attribute [rel law] Obj Obj.El Obj.atom Obj.prod Obj.arr Obj.sum Obj.one Obj.fix Obj.set Obj.nonEmpty Obj.vec Obj.bag
  Obj.long Singleton.singleton Insert.insert Prod Prod.mk List Unit Unit.unit PUnit PUnit.unit
-- the divisions `/` and `\` of a `.rel` body
attribute [rel law] Core.Rel.rdiv Core.Rel.ldiv
-- `μX : φ` is Lean's `mu fun X => φ`, `νX : φ` its `nu fun X => φ`
attribute [rel law] Core.Rel.mu Core.Rel.nu
-- `R∗` is Mathlib's Kleene star, `μX : 𝟙 ∪ R X` on the endo-relations (`Rel/Core/Fix.lean`)
attribute [rel law] KStar.kstar
-- a signed literal `-1` is `Neg.neg 1`, a decimal `2.5` is `OfScientific.ofScientific` (`Compile.tup` reads both)
attribute [rel law] OfNat.ofNat OfScientific.ofScientific Neg.neg List.cons List.nil Int64 Nat Int
-- the atom types `Obj.atom` takes: an object variable with no universe is printed at the atom the elaborator chose
attribute [rel law] QAtomicType.i64 QAtomicType.u1 QAtomicType.u8 QAtomicType.i8 QAtomicType.i16 QAtomicType.i32
  QAtomicType.f32 QAtomicType.f64 QAtomicType.char QAtomicType.sym QAtomicType.date QAtomicType.datetime QAtomicType.general
  QAtomicType.nat
-- `ℕ` (architecture row 6′) is an object a signature names, as `Obj.long` is
attribute [rel law] Obj.nat
-- `schema [k : K, …]` is `Schema.obj [("k", K), …]`, its column names string literals
attribute [rel law] Lang.Schema.obj String

/-- `schema [k : K, …]`: the row object of the columns `k : K`, left-nested (`Schema.obj`), as `.rel`'s
    `schema S = {k : K, …}`. -/
scoped syntax "schema " "[" (ident " : " term),+ "]" : term
macro_rules
  | `(schema [$[$ks : $ts],*]) => do
    let ps ← (ks.zip ts).mapM fun (k, t) => `(($(Lean.Syntax.mkStrLit (k.getId.toString (escape := false))), $t))
    `(Rel.Lang.Schema.obj [$ps,*])

/-- `F(A, X) = A + B × X` with `B` defaulting to `A`: the base functor of non-empty lists at `B = A` (`F(A, X)` in a
    program), of cons-lists with start object `A` and element object `B` otherwise (the §8.6 journeys). -/
@[rel law] abbrev _root_.Rel.Obj.F (A X : Obj) (B : Obj := A) : Obj := A.sum (B.prod X)

/-- `uni(U)`: the coreflexive on the values `U` lists, the universe a closed term reads (`Tm.uni`). -/
@[rel law] def uni {m : USize} (U : Vals A m) : A ⟶ A := (Core.Rel.graph U.row)° ≫ Core.Rel.graph U.row
-- a printed universe is its literal value, built as the elaborator builds it (`Gen.oneV`, `Gen.atom`)
attribute [rel law] Gen.oneV Gen.atom Gen.opt Gen.optV Gen.sumV Gen.pairV Gen.arrV Gen.setV Gen.nonEmptyV ValsB USize.ofNat
  Bool.false Bool.true Bool Prod.fst Prod.snd
/-- The unit's universe as `Expand.valsE` prints it, one row `()`, is `𝟙`: the guard `Tm.uni_comp_den` drops from a
    certified side, dropped from a printed one (`1` has one value, so a nonempty universe of it is this one). -/
@[rel_hom ↓ high] theorem uni_one : (uni (Gen.oneV false (USize.ofNat 1)).1 : Obj.one ⟶ Obj.one) = 𝟙 := by
  funext a b; apply propext; cases a; cases b
  simp only [uni, Function.flip_def, Core.Rel.graph]
  exact ⟨fun _ => trivial, fun _ => ⟨⟨0, by simp⟩, trivial, rfl⟩⟩
-- the division a `.rel` body's `/`, `\` elaborate to, given the universes of the objects they quantify over
attribute [rel law] rdivDen ldivDen
-- a fold whose seed is no point `ran(x)` of `1` is printed by its den (`LeanOut.tm`'s `fold`)
attribute [rel law] foldDen foldrDen

/-! The rows of `prims` (`rowDens`) a printed body names, each its row's meaning: `Row.succ`, `Row.at` take no
    universe or index, unlike the words `succ U`, `at(i)` a program writes. -/
namespace Row
@[rel law] def τ : A ⟶ A.L := Core.Rel.graph fun a => [a]
@[rel law] def nil : A ⟶ B.L := nilDen
@[rel law] def length : A.L ⟶ Obj.long :=
  Core.Rel.corefl (GT.gt (2 ^ 63) ∘ List.length) ≫ Core.Rel.graph fun xs => Int64.ofNat xs.length
@[rel law] def succ : A ⟶ A := succOn A
@[rel law] def «at» : A.L × B ⟶ A := atOn A B
@[rel law] def splitAt : A.L × B ⟶ A.L × A.L := splitOn false A B
@[rel law] def rsplitAt : A.L × B ⟶ A.L × A.L := splitOn true A B
@[rel law] def cat : A.L × A.L ⟶ A.L := Core.Rel.cat
@[rel law] def uncat : A.L ⟶ A.L × A.L := Core.Rel.cat°
@[rel law] def snoc : A.L × A ⟶ A.L := Core.Rel.graph fun p => p.1 ++ [p.2]
@[rel law] def unsnoc : A.L ⟶ A.L × A := (Core.Rel.graph fun p => p.1 ++ [p.2])°
@[rel law] def uncons : A.L ⟶ A × A.L := (Core.Rel.graph fun p => p.1 :: p.2)°
@[rel law] def concat : A.L.L ⟶ A.L := Core.Rel.graph fun xss => xss.flatten
open scoped Computability in
/-- `star(T) ≜ T∗ = μX : 𝟙 ∪ T X`, Mathlib's Kleene star as `rowDens` reads it. -/
@[rel law] def star (T : A ⟶ A) : A ⟶ A := T∗
/-- `est(T)`, `T` the pair test (`Prim.den_estRow`). -/
@[rel law] def est (T : A × A ⟶ A × A) : A.L ⟶ A := estDen T
@[rel law] def tails : A.L ⟶ A.L.L := Core.Rel.graph fun xs => (List.range (xs.length + 1)).map fun k => xs.drop k
@[rel law] def «prefix» : A.L ⟶ A.L := splitDen true A.El
/-- `setify ≜ Λ(∋)`: a list to the set of its members. -/
@[rel law] def setify : A.L ⟶ A.P := Λ «∋»
@[rel law] def loop (T : A × B ⟶ A) : A × B.L ⟶ A := loopDen T
@[rel law] def foldI (Te : A ⟶ B × B) (TS : (A × B) × C ⟶ A × B) : A × C.L ⟶ B := foldIDen Te TS
-- a printed body names the prim by its symbol `≤`, the program word by `leq`
@[rel law] abbrev «≤» (U : A ⟶ A) : A ⟶ A := leq U
/-- `pull(f, Q) ≜ dom(f Q)`, the row `pullRow` (`Prim.den_pullRow`). -/
@[rel law] def pull (f : A ⟶ B) (Q : B ⟶ B) : A ⟶ A := dom (f ≫ Q)
-- the rows whose `Rel.Prog` word already is the row's meaning, so a printed body names every row `Row.x`
export Rel.Prog (dom ran elems plus minus cons L zip toList toNonEmpty bagify «<»)
-- a row reading its argument as a test (`inDom`) decides it classically, as `rowDens` does
open Classical in
@[rel law] def filter (T : A ⟶ A) : A.L ⟶ A.L := Core.Rel.graph fun xs => xs.filter fun x => decide (inDom T x)
open Classical in
@[rel law] def takewhile (T : A ⟶ A) : A.L ⟶ A.L := Core.Rel.graph fun xs => xs.takeWhile fun x => decide (inDom T x)
open Classical in
@[rel law] def thinL (T : A × A ⟶ A × A) : A.L ⟶ A.L := Rep.thinLDen fun a b => decide (T (a, b) (a, b))
open Classical in
@[rel law] def merge (T : A × A ⟶ A × A) : A.L × A.L ⟶ A.L :=
  Core.Rel.graph fun p => List.merge p.1 p.2 fun a b => decide (T (a, b) (a, b))
open Classical in
@[rel law] def positions (T : A ⟶ A) : A.L ⟶ Obj.long.L := Core.Rel.graph (positionsL fun x => decide (inDom T x))
@[rel law] def asc (T : A ⟶ A) : Obj.long ⟶ A := ascDen A (inDom T)
@[rel law] def iasc (T : B ⟶ A) : Obj.long ⟶ B := asc (ran ⟨T, 𝟙⟩) ≫ π₂
@[rel law] def distinct (T : Obj.long ⟶ A) : Obj.long ⟶ A := distinctDen T
@[rel law] def lastBy (T : Obj.long ⟶ A) (V : Obj.long ⟶ B) : Obj.long ⟶ A × B := lastByDen T V
@[rel law] def sumBy (T : Obj.long ⟶ A) (V : Obj.long ⟶ B) : Obj.long ⟶ A × B := sumByDen T V
@[rel law] def groups (T : Obj.long ⟶ A) : Obj.long ⟶ A × Obj.long.L := groupsDen T
@[rel law] def sum : A.L ⟶ A := sumAt A
@[rel law] def sums {K P V : Obj} (T : K × P ⟶ V) : K × P ⟶ V := sumsAt K P V T
@[rel law] def inits : A.L ⟶ A.L.L := Core.Rel.graph fun xs => (List.range (xs.length + 1)).map fun k => xs.take k
@[rel law] def suffix : A.L ⟶ A.L := splitDen false A.El
@[rel law] def flat {I : Obj} (T : I ⟶ A × B) : I × A ⟶ B := flatDen T
@[rel law] def «$» : A ⟶ B := castDen A B
@[rel law] def ymd : A.L ⟶ B := ymdDen A.L B
@[rel law] def front (T : A × A ⟶ A × A) : A.L ⟶ A.L := frontDen T
@[rel law] def mix : A ⟶ A := mixOn A
end Row

/-- `R÷S`, symmetric division: its definition `R/S ∩ (S/R)°` (`Pre.symDiv`, architecture §1). -/
@[rel law] def symDiv (R : A ⟶ C) (S : B ⟶ C) : A ⟶ B := R / S ⊓ (S / R)°

/-- `⦇e, f⦈` on lists: start at `e`, step by `f` per member. -/
@[rel law] def foldL (e : Obj.one ⟶ B) (f : B × A ⟶ B) : A.L ⟶ B := foldDen (ran e) f
/-- `⦇e, f⦈ʳ`: the right fold, each list read from its end, `f` on `(x, acc)`. -/
@[rel law] def foldR (e : Obj.one ⟶ B) (f : A × B ⟶ B) : A.L ⟶ B := foldrDen (ran e) f
/-- The fold with a parameter on any initial algebra `M` (AOP §3.5 Thm 3.1): a fold `C : M ⟶ P × B` whose step keeps
    the `p` it was seeded with, met with the input's `p`. -/
@[rel law] def foldP {M P : Obj} (C : M ⟶ P × B) : M × P ⟶ B := (π₂ ≫ π₁° ⊓ π₁ ≫ C) ≫ π₂
/-- `⦇e, f⦈ʳₚ`: the right fold with a parameter `p` passed down unchanged (AOP §3.5 Thm 3.1): `([], p) ↦ e(p)`,
    `(x :: xs, p) ↦ f(x, ⦇e, f⦈ʳₚ(xs, p))`. It is `⦇e, f⦈ʳ` on `(p, acc)`, seeded at every `(p, e(p))`, its step keeping
    `p`, met with the input's `p` — `foldI`'s key, on the right fold. -/
@[rel law] def foldRP {P : Obj} (e : P ⟶ B) (f : A × B ⟶ B) : A.L × P ⟶ B :=
  foldP (foldR (⊤ ≫ ran ⟨𝟙, e⟩) ⟨π₂ ≫ π₁, (𝟙 × π₂) ≫ f⟩)
/-- `hylo(c, h)` at the list shape `F(X) = 1 + A × X`: the least `X = c F(X) h`; `hyloUP` gives its law where `c ∋ᶠ` is
    well-founded. -/
@[rel law] def hyloL {C : Obj} (c : C ⟶ Obj.one + (A × C)) (h : Obj.one + (A × B) ⟶ B) : C ⟶ B :=
  Core.Rel.mu fun (X : C ⟶ B) => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h
/-- `⦇e, S⦈` on `ℕ = μ(1 + X)`, the atom `Obj.nat` with `α = [0, succ]` (`natDen`): `0 ↦ e`, `m + 1 ↦ S(⦇e, S⦈ m)`. -/
@[rel law] def foldN (e : Obj.one ⟶ B) (S : B ⟶ B) : Obj.nat ⟶ B := natDen (Core.Rel.junc e S)
/-- `⦇e, S⦈ₚ` on `ℕ` (AOP §3.5 Thm 3.1, algebra `[e, S] : (1 + B) × P ⟶ B`): `(0, p) ↦ e((), p)`,
    `(m + 1, p) ↦ S(⦇e, S⦈ₚ(m, p), p)`. -/
@[rel law] def foldNP {P : Obj} (e : Obj.one × P ⟶ B) (S : B × P ⟶ B) : Obj.nat × P ⟶ B :=
  foldP (foldN (⊤ ≫ ran ⟨𝟙, ⟨⊤, 𝟙⟩ ≫ e⟩) ⟨π₁, ⟨π₂, π₁⟩ ≫ S⟩)
/-- `⦇S⦈` on non-empty lists, `S : F(A,B) ⟶ B`: the last member through `inl`, each earlier one through `inr`. -/
@[rel law] def fold (S : Obj.F A B ⟶ B) : A.L⁺ ⟶ B :=
  toListDen ≫ foldrDen (ran (inl : Obj.one ⟶ Obj.one + B))
    ((⟨π₁, π₂ ≫ inl°⟩ ≫ π₁ ≫ inl ≫ S ⊔ ⟨π₁, π₂ ≫ inr°⟩ ≫ inr ≫ S) ≫ inr) ≫ inr°

scoped notation "⦇" S "⦈" => fold S
scoped notation "⦇" e ", " f "⦈" => foldL e f
scoped notation "⦇" e ", " f "⦈" => fold [e, f]
scoped notation "⦇" e ", " f "⦈ʳ" => foldR e f
scoped notation "⦇" e ", " f "⦈ʳₚ" => foldRP e f
scoped notation "⦇" e ", " f "⦈" => foldN e f
scoped notation "⦇" e ", " f "⦈ₚ" => foldNP e f

/-- info: fun A n => (A.L⁺, A.N n) : Obj → ℕ → Obj × Obj -/
#guard_msgs in #check fun (A : Obj) (n : Nat) => (A.L⁺, Obj.vec n A)

namespace Row
/-- `α`: the non-empty list algebra `[τ, cons]` (`alphaNonEmptyEl`), and its converse. -/
@[rel law] def α : Obj.F A A.L⁺ ⟶ A.L⁺ := Core.Rel.graph alphaNonEmptyEl
@[rel law] def «α°» : A.L⁺ ⟶ Obj.F A A.L⁺ := (Core.Rel.graph alphaNonEmptyEl)°

/- The rows of the tables `arithOps`, `floatOps`, `cmpOps` (`rowDens`), one word per entry read off the table's own
   term, so a new entry has its word; an entry whose word exists (`plus`, a program word) keeps it. -/
open Lean Elab Command in
run_cmd do
  let entries (c : Name) : CommandElabM (List Lean.Expr) := do
    let some (_, es) := (← liftCoreM (getConstInfoDefn c)).value.listLit? | throwError "Hom: {c} is no list literal"
    return es
  let comp (e : Lean.Expr) (i : Nat) : CommandElabM Term := do
    let some x := e.getAppArgs[i]? | throwError "Hom: table entry {e} has no component {i}"
    liftTermElabM <| withOptions (pp.fullNames.set · true) <| PrettyPrinter.delab x
  let sym (e : Lean.Expr) : CommandElabM String := do
    let some (Lean.Expr.lit (.strVal s)) := e.getAppArgs[2]? | throwError "Hom: table entry {e} has no symbol"
    return s
  let fresh (s : String) : CommandElabM Bool := do
    return (← liftTermElabM (observing (realizeGlobalConstNoOverload (mkIdent (.mkStr `Row s))))) matches .error _
  let (a, b) := (mkIdent `A, mkIdent `B)
  for e in ← entries ``arithOps do
    let s ← sym e
    if ← fresh s then
      elabCommand (← `(@[rel law, rel_hom] def $(mkIdent (.mkSimple s)) : $a × $a ⟶ $a := stepOn $(← comp e 3) $a))
  for (e, _, o, _) in (← entries ``floatOps).zip floatOps do
    let some p := e.getAppArgs[3]? | throwError "Hom: table entry {e} has no verb"
    let s ← sym e
    let src ← if o.readsAcc then `($a × $a) else pure a
    if ← fresh s then
      elabCommand (← `(@[rel law, rel_hom] def $(mkIdent (.mkSimple s)) : $src ⟶ $b := floatDen $(← comp p 2) $src $b))
  for e in ← entries ``cmpOps do
    let s ← sym e
    if ← fresh s then
      elabCommand (← `(@[rel law, rel_hom] def $(mkIdent (.mkSimple s)) : $a × $a ⟶ $a × $a := ordDen $(← comp e 3) $a))
end Row

/- Every row of `prims` has its word `Row.x`: `LeanOut.tm` prints each row by its symbol, so a row without one fails
   only in the generated module of a program that uses it. -/
open Lean Elab Command in
run_cmd do
  let miss ← Rel.Lang.prims.filterM fun p => do
    return (← liftTermElabM (observing (realizeGlobalConstNoOverload (mkIdent (.mkStr `Row p.sym))))) matches .error _
  unless miss.isEmpty do
    throwError "Hom: rows of `prims` with no word `Row.x`: {miss.map (·.sym)}"

/-- The guard `ran ⟨dom R, ⊤ dom S⟩` a printed `R × S` puts before `⟨π₁R, π₂S⟩` is redundant (`dom R ≫ R = R` on each
    side), as `Tm.prodUni_dom_comp_den` drops it from `X.rel`. -/
theorem prodGuard (R : A ⟶ C) (S : B ⟶ D) :
    ((𝟙 ⊓ (Core.Rel.rpair (𝟙 ⊓ R ≫ R°) (⊤ ≫ (𝟙 ⊓ S ≫ S°)))° ≫ Core.Rel.rpair (𝟙 ⊓ R ≫ R°) (⊤ ≫ (𝟙 ⊓ S ≫ S°))) ≫
      Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S)) =
    Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S) := by
  funext p q; apply propext
  constructor
  · rintro ⟨_, ⟨rfl, -⟩, h⟩; exact h
  · rintro h
    obtain ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩ := h
    have hX : Core.Rel.rpair (𝟙 ⊓ R ≫ R°) (⊤ ≫ (𝟙 ⊓ S ≫ S°)) p.1 p := ⟨⟨rfl, _, ha, ha⟩, p.2, trivial, rfl, _, hb, hb⟩
    exact ⟨p, ⟨rfl, p.1, hX, hX⟩, ⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩⟩

section
variable {α β γ δ : Type}
-- `⟨R, π₂⟩ π₁ = R` (a printed `X`-threaded body, `knapSortDrop`) and `range° = range`: laws the certified side's
-- normal form has already applied, so the printed side needs them as rewrites

/-- `⟨R, g⟩ π₁ = R`: the product's `inl [R,S] = R`, at an entire right side (a function `g`, as `π₂`). -/
theorem rpair_graph_fst (R : _root_.Rel γ α) (g : γ → β) :
    Relation.Comp (Core.Rel.rpair R (Core.Rel.graph g)) (Core.Rel.graph Prod.fst) = R := by
  rw [Core.Rel.rpair_eq_pair]
  exact (Core.Allegory.pair_outl (C := Core.RelObj) Core.Rel.isProduct R (Core.Rel.graph g)).trans
    (by rw [Core.Rel.dom_graph]; exact CategoryTheory.Category.id_comp _)

/-- `⟨f, S⟩ π₂ = S`, at an entire left side. -/
theorem rpair_graph_snd (f : γ → α) (S : _root_.Rel γ β) :
    Relation.Comp (Core.Rel.rpair (Core.Rel.graph f) S) (Core.Rel.graph Prod.snd) = S := by
  rw [Core.Rel.rpair_eq_pair]
  exact (Core.Allegory.pair_outr (C := Core.RelObj) Core.Rel.isProduct (Core.Rel.graph f) S).trans
    (by rw [Core.Rel.dom_graph]; exact CategoryTheory.Category.id_comp _)

-- the reassociated forms: `comp_assoc` leaves the projection under a further `≫ T` in a chain
theorem rpair_graph_fst_comp (R : _root_.Rel γ α) (g : γ → β) (T : _root_.Rel α δ) :
    Relation.Comp (Core.Rel.rpair R (Core.Rel.graph g)) (Relation.Comp (Core.Rel.graph Prod.fst) T) =
      Relation.Comp R T := by rw [← Relation.comp_assoc, rpair_graph_fst]

theorem rpair_graph_snd_comp (f : γ → α) (S : _root_.Rel γ β) (T : _root_.Rel β δ) :
    Relation.Comp (Core.Rel.rpair (Core.Rel.graph f) S) (Relation.Comp (Core.Rel.graph Prod.snd) T) =
      Relation.Comp S T := by rw [← Relation.comp_assoc, rpair_graph_snd]

/-- `Λ(⊥)` is `nil`: the empty set's list is `[]`. Stated at the function space's `⊥` (`Pi.instBotForall`), the
    instance a program's `⊥ : A ⟶ B` elaborates to, so `rel_hom` matches it there. -/
theorem lamDen_bot {A B : Obj} : Lang.lamDen (⊥ : A.El → B.El → Prop) = Lang.nilDen := by
  funext a ys; apply propext; rw [Lang.lamDen_iff]
  simp only [Lang.nilDen, Core.Rel.graph]
  constructor
  · rintro ⟨-, h⟩; exact List.eq_nil_iff_forall_not_mem.2 fun b hb => (h b).1 hb
  · rintro rfl; simp
end

-- each word as its den term, and `denSimp`'s reassociation (`DenMemo.new`): the normal form `X.rel` is stated in
-- `⟨π₁, π₂⟩ = 𝟙`: a printed prelude body (`drop`) keeps the pair that the certified side's `denSimp` dropped
attribute [rel_hom] Core.Rel.rpair_fst_snd Core.Rel.inl_inr_union Prim.den_domRow_id
attribute [rel_hom] rpair_graph_fst rpair_graph_snd rpair_graph_fst_comp rpair_graph_snd_comp Core.Rel.corefl_recip lamDen_bot
  Core.Rel.ran_top_corefl Core.Rel.corefl_comp_self Core.Rel.corefl_comp_self_assoc
attribute [rel_hom] dom ran elems Λ L pair junc prod π₁ π₂ inl inr «∋» cons E succ plus minus range leq «<» «at» lit uni
  symDiv foldL foldR foldRP fold Row.τ Row.nil Row.length Row.succ Row.at Row.cat Row.uncat Row.snoc Row.tails Row.prefix Row.setify
  Row.loop Row.foldI Row.«≤» Row.unsnoc Row.uncons Row.concat Row.star Row.est Core.Rel.junc prodGuard KStar.kstar
  zip toList toNonEmpty Row.α Row.«α°» Row.filter Row.takewhile Row.thinL Row.merge Row.positions Row.asc Row.iasc Row.distinct Row.lastBy Row.sumBy Row.groups Row.sum
  Row.sums Row.inits Row.suffix Row.flat Row.«$» Row.ymd Row.front Row.mix Row.pull
  Relation.comp_assoc Relation.flip_comp Core.Rel.recip_union flip_flip Core.Rel.rpair_proj_recip
  Core.Rel.rpair_fst_recip Core.Rel.rpair_snd_recip Relation.eq_comp Relation.comp_eq rdivDen

/-- `Λ(R) elems` is `Λ`'s ascending array `lamDen R` (`lamDen_elems`): a pre-rule (`↓`), so it fires before `Λ` unfolds
    and `rel_den` rewrites `lamDen R`. `no_index`: a goal's `El (P B)`, `El (L B)` reduce to `Subtype`, `List`; the pattern's `El A` does not. -/
@[rel_hom ↓] theorem Λ_elems (R : A ⟶ B) : @Relation.Comp (no_index A.El) (no_index B.P.El) (no_index B.L.El) (Λ R) elems = lamDen R := by
  rw [Λ, elems, Relation.comp_assoc]; exact lamDen_elems R

end Prog
end Rel
