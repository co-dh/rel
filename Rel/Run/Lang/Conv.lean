module

public import Rel.Run.Lang.Tm

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # The converse a term runs as on demand (`convTm`), and the pair tests it builds

Read by the plan (`Tm.planConv`) as by the elaborator. The recursion is on `Tm.size`, a count of nodes, never `sizeOf`:
`sizeOf` of a word literal (`USize`) needs `System.Platform.numBits`, which the kernel cannot read, so `Kernel.whnf`
of a planned term (`Reify.go.fam`) would stop at the first converse. -/

namespace Rel.Lang

/-- The swap `A×B ⟶ B×A`, `⟨π₂,π₁⟩`. -/
def swapTm {A B : Obj} : Tm (.prod A B) (.prod B A) := .pair .outr .outl

/-- `τ(R) = dom(π₂ ∩ π₁R)` for `R` that runs: the pairs `(a,b)` in demand with `a R b`. -/
def pairTest {A B : Obj} (t : Tm A B) : Tm (.prod A B) (.prod A B) :=
  .dom (.meet .outr (.comp .outl t))

/-- `t°` read through one projection of its source `A₁×A₂`: `Zπ₁°` (`.inl Z`) or `Zπ₂°` (`.inr Z`), `Z` run
    on demand. It does not run alone, but a meet with the other projection does (`Proj.meet`). -/
abbrev Proj (B A₁ A₂ : Obj) := Tm B A₁ ⊕ Tm B A₂

/-- `P` before `Zπᵢ°`: `(PZ)πᵢ°`. -/
def Proj.pre {C B A₁ A₂ : Obj} (p : Tm C B) : Proj B A₁ A₂ → Proj C A₁ A₂
  | .inl z => .inl (.comp p z)
  | .inr z => .inr (.comp p z)

/-- `Xπᵢ° ∩ Yπⱼ°`: across the two projections the pair `⟨X,Y⟩`, which runs (`Gen.rpair_eq_meet_proj`); on
    one, `(X∩Y)πᵢ°` (`Gen.meet_comp_conv_graph`). -/
def Proj.meet {B A₁ A₂ : Obj} : Proj B A₁ A₂ → Proj B A₁ A₂ → Tm B (.prod A₁ A₂) ⊕ Proj B A₁ A₂
  | .inl x, .inr y => .inl (.pair x y)
  | .inr x, .inl y => .inl (.pair y x)
  | .inl x, .inl y => .inr (.inl (.meet x y))
  | .inr x, .inr y => .inr (.inr (.meet x y))

/-- `(f x)°` for a spine `f x` whose head has no converse row, given `x°` as `x'`: `r x°` where `f` is a row `r` that is
    its own converse at its relation's converse (`Prim.convArg`, `star(R)° = star(R°)`), else `(f x)°` lazily whole. -/
def convArgTm {A B C D : Obj} (f : Tm A B) (x : Tm C D) (x' : Except String (Tm D C)) : Tm B A :=
  match f, x' with
  | .prim r, .ok u => if r.convArg then .arg (.prim r) u else .conv (.arg f x)
  | _, _ => .conv (.arg f x)

/-- `t` runs first a row's lazy converse (`convTm`'s `(.prim r)°`, run on demand), which needs the side its context
    knows to be the row's domain, so it does not run from its own source. -/
def Tm.lazyHead {A B : Obj} (δ : Dem) : Tm A B → Bool
  | .conv t => (t matches .prim _) && t.dem δ []
  | .comp R _ => R.lazyHead δ
  -- a call's head is its entry's, which the term does not hold: taken to be lazy, so `convProj` refuses it (an error
  -- at elaboration, never a converse run from the wrong side)
  | .call .. => true
  | _ => false

mutual

/-- `R°` for `R` run on demand (§a), itself run on demand: pushed to the leaves by `(RS)° = S°R°`,
    `(R∩S)° = R°∩S°` (and `∪`, `−`), `⟨R,S⟩° = π₁R° ∩ π₂S°`, a coreflexive is its own converse, and a builtin
    by its named converse (`cons° = uncons`), and a call by its converse constant (`Tm.call`'s `cv`: `perm` its own,
    a theorem; any other the converse of its body). A side that reads
    its source through one projection is met with one through the other (`convProj`), so `(R×S)° = R°×S°`. A
    closed part is conversed whole. The error is the leaf whose converse does not run on demand. -/
def convTm {A B : Obj} (δ : Dem) (ds : List Bool) (t : Tm A B) : Except String (Tm B A) :=
  if t.dem δ ds = false then pure (.conv t) else
  match t with
  | .val R => pure (.conv (.val R))
  -- a parameter tested on pairs is a coreflexive, its own converse
  | .var k => pure (.var k)
  | .nu k S b => pure (.conv (.nu k S b))
  | .mu k w n b => pure (.conv (.mu k w n b))
  | .uni U => pure (.uni U)
  | .zero => pure .zero
  | .conv R => pure R
  | .ldiv R S U V => pure (.conv (.ldiv R S U V))
  | .rdiv R S U V => pure (.conv (.rdiv R S U V))
  | .id => pure .id
  | .comp R S => do let s ← convTm δ [] S; let r ← convTm δ [] R; pure (.comp s r)
  | .meet R S => match convTm δ [] R, convTm δ [] S with
    | .ok r, .ok s => pure (.meet r s)
    | r, s => do
      let l := match r, s with | .error l, _ => l | _, .error l => l | _, _ => ""
      match (dependent := true) A, R, S with
      | .prod _ _, R, S => match convProj δ R, convProj δ S with
        | .ok x, .ok y => match Proj.meet x y with | .inl p => pure p | .inr _ => throw l
        | _, _ => throw l
      | _, _, _ => throw l
  | .join R S => do let r ← convTm δ [] R; let s ← convTm δ [] S; pure (.join r s)
  | .diff R S => do let r ← convTm δ [] R; let s ← convTm δ [] S; pure (.diff r s)
  -- `⟨R,S⟩° = π₁R° ∩ π₂S°`; with one side's converse only, the other is tested on the pairs it gives:
  -- `⟨π₁R°,π₂⟩τ(S)π₁`, `⟨π₁,π₂S°⟩τ(R°)π₂`
  | .pair R S => match convTm δ [] R, convTm δ [] S with
    | .ok r, .ok s => pure (.meet (.comp .outl r) (.comp .outr s))
    | .ok r, .error _ => pure (.comp (.pair (.comp .outl r) .outr) (.comp (pairTest S) .outl))
    | .error _, .ok s =>
      pure (.comp (.pair .outl (.comp .outr s)) (.comp swapTm (.comp (pairTest R) (.comp swapTm .outr))))
    -- neither runs: each side read through one projection, `⟨π₁P, π₂Q⟩° = ⟨π₁P°, π₂Q°⟩`, i.e. `(P×Q)° = P°×Q°`
    | .error l, .error _ => match A, R, S with
      | .prod _ _, R, S => match convProj δ R, convProj δ S with
        | .ok x, .ok y => match Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
          | .inl p => pure p
          | .inr _ => throw l
        | _, _ => throw l
      | _, _, _ => throw l
  -- a row by its converse's row (`cons° = uncons`); any other row's converse is lazy (§0): `(c, a) ∈ r°` is `a r c`,
  -- run by `GenK.conv` on the side its context knows, as `<` is; `build` closes such a leaf with its source's universe
  -- (`buildLeaves`)
  | .prim r => match r.conv.bind Prim.find? with
    | some r' => pure (.prim r')
    | none => pure (.conv (.prim r))
  -- a constant's plan on demand: its converse constant at the same arguments; with none, read whole on its
  -- source's universe. `c° = c` is a theorem (`perm`); any other converse is the body's, `c'` its constant
  | .call c (some c') os =>
    -- a theorem `c° = c` at `B ≠ A` is ill-typed: an error, so `ConvOK`'s self clause is read only at `A = B`
    if c' = c then (if h : B = A then by obtain rfl := h; exact pure (.call c (some c) os) else throw s!"`{c}`")
    -- the converse's entry `(c', os)`, its body `convTm` of `c`'s, is the elaborator's (`Expand.convOf`)
    else pure (.call c' (some c) os)
  | .call c none .. => throw s!"`{c}`"
  -- a closed spine under a demand argument (a whole row, `Tm.whole`) has no converse spine: `convTm f` gives `f°`
  -- a spine whose row has no converse row is `r x°` where `r` is its own converse at its relation's (`convArgTm`),
  -- else conversed lazily whole, `(r x)°`, as `GenK.conv` runs it
  | .arg f x => let d := x.dem δ []; if f.dem δ (d :: ds) then do
      match ← convTm δ (d :: ds) f with | .conv _ => pure (convArgTm f x (convTm δ [] x)) | f' => pure (.arg f' x)
    else throw "a whole row's closed spine"
  | .top _ => throw "⊤"
  | .outl => throw "π₁"
  | .outr => throw "π₂"
  | .pi .. => throw "π(k)"
  | .lam _ => throw "Λ( )"
  | .mem => throw "∋"
  | .inl => pure (.conv .inl)
  | .inr => pure (.conv .inr)
  | .alpha F h => pure (.conv (.alpha F h))
  | .hylo .. => throw "hylo( )"
  | .foldr .. => throw "⦇e,S⦈ʳ"
  | .fold .. => throw "⦇e,S⦈"
termination_by t.size
decreasing_by all_goals simp only [Tm.size]; omega

/-- `t° = Zπᵢ°` (`Proj`): `π₁° = 𝟙π₁°`, `(RS)° = S°(Zπᵢ°)`, and a meet or pair of two on one projection
    (`Proj.meet`). The error is only that `t` is not of that form: the caller reports its own leaf. -/
def convProj {A₁ A₂ B : Obj} (δ : Dem) (t : Tm (.prod A₁ A₂) B) : Except String (Proj B A₁ A₂) :=
  match t with
  | .outl => pure (.inl .id)
  | .outr => pure (.inr .id)
  -- `s` runs from the projection's value alone: a lazy row converse first cannot (`sum°` in Tardy's `penalty°`), so the
  -- caller tests or reads the side whole
  | .comp R S => do
    let s ← convTm δ [] S
    if s.lazyHead δ then throw "a row's converse run on demand through a projection" else do
      let x ← convProj δ R; pure (Proj.pre s x)
  | .meet R S => do match Proj.meet (← convProj δ R) (← convProj δ S) with
    | .inr z => pure z
    | .inl _ => throw "a meet across both projections"
  | .pair R S => do match Proj.meet (Proj.pre .outl (← convProj δ R)) (Proj.pre .outr (← convProj δ S)) with
    | .inr z => pure z
    | .inl _ => throw "a pair across both projections"
  | _ => throw "not read through one projection"
termination_by t.size
decreasing_by all_goals simp only [Tm.size]; omega

end

/-- `τ(R/S) = 𝟙 − dom(⟨π₁,π₂S⟩(𝟙 − τ(R)))`, `R : A ⟶ C`, `S : B ⟶ C`: no `c` with `b S c` and not `a R c`. -/
def divTest {A B C : Obj} (c : Tm (.prod A C) (.prod A C)) (s : Tm B C) :
    Tm (.prod A B) (.prod A B) :=
  .diff .id (.dom (.comp (.pair .outl (.comp .outr s)) (.diff .id c)))

end Rel.Lang
