module


public import Rel.Run.Comp public import Rel.Kernel.Eval.Val

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The structural operators of the core term `Tm` (`Rel/Run/Lang/Tm.lean`) on `Tab`, as compositions of the five
kernels (PLAN 6.14 W3), in the style of `Rel/Run/Comp.lean`: `zero`, `id` (on the values `X` its context gives),
`top`, `outl`, `outr`, `pair`, `prod`, `inl`, `inr`, their converses `inlConv`, `inrConv` (on the sum values in
demand, which `[R,S] = inl° ≫ R ∪ inr° ≫ S` runs on), and `flat` from `outl`, `outr` and an equality test. Each law (`Rel/RepStruct.lean`) has the
constructor's denotation `Tm.den` (`Rel/Lang/Den.lean`) as its right-hand side. `Tm.join` is `Tab.union`
(`Rel/Run/SetOps.lean`). No column is decoded or re-encoded between the calls.

CROSS (`doc/finished/rel-kernels.md`): `n · m` rows, row `t` pairing row `t / m` of one side with row `t % m` of the other,
both index columns one `kscan` map (`colMap .div`, `.mod`) of the positions by the constant `m`. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- `n` zero words at the atom type `t`: one `kscan` of the positions through the post step `(.and, 0)`, written at
`t`; a constant operand is a post step, not a `colConst` scatter (`colMap_const_eq`). -/
def Arr.zeros (t : QAtomicType) (n : USize) : Except String (Arr t n) :=
  colArr .first n .pos .pos t .i64 [] [(.and, 0)]

/-- `wordsFoR` of `n` zero words with every row flagged is `Enc.WF` at every type with a width: the `u1` clause is vacuous,
every row being null (`bitAt_packOf`). Proved here so the writers below run no `Decidable (Enc.WF …)` instance, which
decodes the column. -/
theorem nulWords_wf {t : QAtomicType} {n : USize} (ht : t.width.isSome) :
    Enc.WF t n (wordsFoR (Array.replicate n.toNat 0) (packOf n.toNat fun _ => true) 1 t.unsigned t.forbidden) :=
  (wordsFoR_nul (a := t) _ _ (by simp)).2.2.2 ht fun _ i hi hb => by
    simp only [Array.size_replicate] at hi
    rw [bitAt_packOf _ _ _ hi] at hb; cases hb

/-- `n` nulls of `1+t` (each `inl ()`): `n` zero words with every row flagged, in `wordsFoR`'s form, whose null flags
`foRNuls_wordsFoR` reads back. Only a type with no width (`general`) has no such column, and is refused. -/
def Opt.nuls (t : QAtomicType) (n : USize) : Except String (Opt t n) :=
  if h : t.width.isSome then
    -- `wordsFoR` written out, so run calls the extern and `nulWords_wf` applies as it is
    .ok ⟨Coc.encode (USize.ofNat32 8 (by decide))
      ((Array.replicate n.toNat (0 : UInt64)).foldl (init := .empty) fun acc w => Column.pushBits acc w 8)
      (packOf n.toNat fun _ => true) 1 t.unsigned t.forbidden, nulWords_wf h,
      wordsFoR_noMin _ _ (by simp) fun i hi hb => by
        simp only [Array.size_replicate] at hi
        rw [bitAt_packOf _ _ _ hi] at hb; cases hb⟩
  else .error s!"inl: {repr t} has no width, so no flagged null column"

/-- `n` fillers of `1+t`, each null (`Opt.nuls`); `general` has no column, so it is refused. -/
def Opt.fill (t : QAtomicType) (n : USize) : Except String (Opt t n) := Opt.nuls t n

/-- `X` with every row owned as the summand column of a dense sum: each atom column `Opt.ofArr`, which leaves the storage
as it is and refuses the word `2^63`; `what` names the producer. -/
def Vals.lift (what : String) : {A : Obj} → {n : USize} → Vals A n → Except String (ValsB true A n)
  | .atom _, _, x => Opt.ofArr x what
  | .prod _ _, _, x => do pure (← Vals.lift what x.1, ← Vals.lift what x.2)
  | .arr _, _, ⟨m, lo, hi, f⟩ => do pure ⟨m, ← Opt.ofArr lo what, ← Opt.ofArr hi what, f⟩
  | .set _, _, ⟨m, lo, hi, f⟩ => do pure ⟨m, ← Opt.ofArr lo what, ← Opt.ofArr hi what, f⟩
  | .nonEmpty _, _, ⟨m, lo, hi, f⟩ | .vec _ _, _, ⟨m, lo, hi, f⟩ | .bag _, _, ⟨m, lo, hi, f⟩ =>
    do pure ⟨m, ← Opt.ofArr lo what, ← Opt.ofArr hi what, f⟩
  | .sum _ _, _, x => pure x
  | .one, _, _ => pure ()
  | .fix _, _, ⟨m, lo, hi, d, f⟩ => do pure ⟨m, ← Opt.ofArr lo what, ← Opt.ofArr hi what, d, f⟩

/-- A sum side's `n` rows of no value from the band atom: `Opt.nuls`, or the tag `false` over the summands `zl`, `zr`. -/
def sumNilOf {va vb : USize → Type} (bd : Option QAtomicType) (n : USize) (zl : Except String (va n))
    (zr : Except String (vb n)) : Except String (SumCols va vb n bd) :=
  match bd with
  | some t => Opt.nuls t n
  | .none => do pure ⟨← tagCol n false, ← zl, ← zr⟩

/-- The one-element column of an atom's default; `u1` apart, `Arr.ofFn` packing no bits. -/
def Arr.defaultRow (t : QAtomicType) : Except String (Arr t 1) :=
  if hu : t = .u1 then hu ▸ tagCol 1 false
  else if h : t ≠ .general then
    .ok (Arr.ofFn t 1 (fun _ => Column.bitsOf (Eval.nullAtom t h))
      ⟨hu, by cases t <;> first | rfl | exact absurd rfl h⟩)
  else .error "default row: general has no atom column"

mutual
/-- No row of `A`: no zero word per atom, an `arr` or `fix F` side of no cells over a payload of no row, a sum of no
rows (its summands `Vals.lift`ed). -/
def Vals.none : (A : Obj) → Except String (Vals A 0)
  | .atom t => Arr.zeros t 0
  | .prod a b => do pure (← Vals.none a, ← Vals.none b)
  | .arr b | .vec _ b | .bag b => do pure ⟨0, ← Arr.zeros .i64 0, ← Arr.zeros .i64 0, ← Vals.none b⟩
  | .set b => do pure ⟨0, ← Arr.zeros .i64 0, ← Arr.zeros .i64 0, ← Vals.none b⟩
  | .nonEmpty b => do
    let f ← Vals.defaultRow b
    ValsB.cellsOkK f
    -- one `z` for `lo` and `hi`: two equal final binds lose an `inc` in Lean 4.28 (see `Vals.rank`), and the column
    -- held twice at RC 1 is freed under the kernel reading it
    let z ← Arr.zeros .i64 0
    pure ⟨1, z, z, f⟩
  | .sum a b => match h : Obj.band a b with
    | some t => do pure (ValsB.ofOpt h (← Opt.nuls t 0))
    | .none => do
      pure (ValsB.ofGen h (← tagCol 0 false) (← Vals.lift "none" (← Vals.none a))
        (← Vals.lift "none" (← Vals.none b)))
  | .one => pure ()
  | .fix F => do pure ⟨0, ← Arr.zeros .i64 0, ← Arr.zeros .i64 0, ← Arr.zeros .i64 0, ← Lang.PF.none F⟩
/-- The columns of no shape row of `F`; a sum's summands are the null rows (`Lang.PF.zeros`) of no row. -/
def Lang.PF.none : {b : Bool} → (F : Lang.PF Obj b) → Except String (Lang.PF.Cols false F 0)
  | _, .one => pure ()
  | _, .const A => Vals.none A
  | _, .X _ => pure ()
  | _, .sum f g _ => sumNilOf _ 0 (Lang.PF.zeros f 0) (Lang.PF.zeros g 0)
  | _, .prod f g _ => do pure (← Lang.PF.none f, ← Lang.PF.none g)

/-- `n` rows of `A` all in-band null, the filler of the rows a summand of a dense sum does not own (`ValsB true`): `Opt.fill`
per atom column; an `arr` or `fix F` side of `n` null cells over no payload; a band sum `n` nulls; another `sum` side of
tag `0` over two such summands. -/
def Vals.zeros : (A : Obj) → (n : USize) → Except String (ValsB true A n)
  | .atom t, n => Opt.fill t n
  | .prod a b, n => do pure (← Vals.zeros a n, ← Vals.zeros b n)
  | .arr b, n | .vec _ b, n | .bag b, n => do pure ⟨0, ← Opt.fill .i64 n, ← Opt.fill .i64 n, ← Vals.none b⟩
  | .set b, n => do pure ⟨0, ← Opt.fill .i64 n, ← Opt.fill .i64 n, ← Vals.none b⟩
  | .nonEmpty b, n => do
    let f ← Vals.defaultRow b
    ValsB.cellsOkK f
    -- one `z` for `lo` and `hi`, as in `Vals.none`
    let z ← Opt.fill .i64 n
    pure ⟨1, z, z, f⟩
  | .sum a b, n => match h : Obj.band a b with
    | some t => do pure (ValsB.ofOpt h (← Opt.nuls t n))
    | .none => do pure (ValsB.ofGen h (← tagCol n false) (← Vals.zeros a n) (← Vals.zeros b n))
  | .one, _ => pure ()
  | .fix F, n => do pure ⟨0, ← Opt.fill .i64 n, ← Opt.fill .i64 n, ← Arr.zeros .i64 0, ← Lang.PF.none F⟩
/-- `n` null rows of the columns of `F`'s shape rows. -/
def Lang.PF.zeros : {b : Bool} → (F : Lang.PF Obj b) → (n : USize) → Except String (Lang.PF.Cols true F n)
  | _, .one, _ => pure ()
  | _, .const A, n => Vals.zeros A n
  | _, .X _, _ => pure ()
  | _, .sum f g _, n => sumNilOf _ n (Lang.PF.zeros f n) (Lang.PF.zeros g n)
  | _, .prod f g _, n => do pure (← Lang.PF.zeros f n, ← Lang.PF.zeros g n)

/-- One owned row of an object's default, for the payload of a non-empty list. -/
def Vals.defaultRow : (A : Obj) → Except String (Vals A 1)
  | .atom t => Arr.defaultRow t
  | .prod a b => do pure (← Vals.defaultRow a, ← Vals.defaultRow b)
  | .arr b | .bag b => do pure ⟨0, ← Arr.zeros .i64 1, ← Arr.zeros .i64 1, ← Vals.none b⟩
  | .set b => do pure ⟨0, ← Arr.zeros .i64 1, ← Arr.zeros .i64 1, ← Vals.none b⟩
  | .vec k b => do
    if 2 ^ 63 ≤ k then throw s!"default row: a tuple of {k} elements past 2^63"
    pure ⟨k.toUSize, ← Arr.zeros .i64 1, Arr.ofFn .i64 1 (fun _ => k.toUInt64),
      ← ValsB.gather k.toUSize (← colConst k.toUSize 0) (← Vals.defaultRow b)⟩
  | .nonEmpty b => do pure ⟨1, ← Arr.zeros .i64 1, Arr.ofFn .i64 1 (fun _ => 1), ← Vals.defaultRow b⟩
  | .sum a b => match h : Obj.band a b with
    | some t => do pure (ValsB.ofOpt h (← Opt.nuls t 1))
    | none => do
      pure (ValsB.ofGen h (← tagCol 1 false) (← Vals.lift "default row" (← Vals.defaultRow a)) (← Vals.zeros b 1))
  | .one => pure ()
  | .fix F => do
    let lo ← Arr.zeros .i64 1
    pure ⟨1, lo, Arr.ofFn .i64 1 (fun _ => 1), lo, ← Lang.PF.baseRow F rfl⟩

/-- The default tree's one shape row, which has no recursive places. -/
def Lang.PF.baseRow : {c : Bool} → (F : Lang.PF Obj c) → c = true → Except String (Lang.PF.Cols false F 1)
  | _, .one, _ => pure ()
  | _, .const A, _ => Vals.defaultRow A
  | _, .X _, h => nomatch h
  | _, .sum (a := a) f g _, h => match hb : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) with
    | some t => do
      let x ← if a then Opt.nuls t 1 else do Opt.ofArr (← Arr.defaultRow t) "default row"
      pure (SV.cols (.opt hb x))
    | none => do
      if ha : a = true then
        let x ← Lang.PF.baseRow f ha
        pure (SV.cols (.gen hb (← tagCol 1 false) (← Lang.PF.liftRow f x) (← Lang.PF.zeros g 1)))
      else
        have hg : _ = true := by cases a <;> simp_all
        let y ← Lang.PF.baseRow g hg
        pure (SV.cols (.gen hb (← tagCol 1 true) (← Lang.PF.zeros f 1) (← Lang.PF.liftRow g y)))
  | _, .prod (a := a) (b := b) f g _, h => do
    have ha : a = true := by cases a <;> simp_all
    have hb : b = true := by cases b <;> simp_all
    pure (← Lang.PF.baseRow f ha, ← Lang.PF.baseRow g hb)

/-- Embed an owned shape row in a dense sum. -/
def Lang.PF.liftRow : {c : Bool} → (F : Lang.PF Obj c) → Lang.PF.Cols false F 1 →
    Except String (Lang.PF.Cols true F 1)
  | _, .one, _ => pure ()
  | _, .const A, x => Vals.lift "default row" (A := A) x
  | _, .X _, _ => pure ()
  | _, .sum .., x => pure x
  | _, .prod f g _, x => do pure (← Lang.PF.liftRow f x.1, ← Lang.PF.liftRow g x.2)
end

/-- A summand column whose rows are all owned (`inl°`, `inr°` after the gather), as an `Arr` per atom: `Opt.toArr`
refuses a column holding a null, which no owned row is; `what` names the producer. -/
def Vals.unlift (what : String) : {A : Obj} → {n : USize} → ValsB true A n → Except String (Vals A n)
  | .atom _, _, x => Opt.toArr x what
  | .prod _ _, _, x => do pure (← Vals.unlift what x.1, ← Vals.unlift what x.2)
  | .arr _, _, ⟨m, lo, hi, f⟩ => do pure ⟨m, ← Opt.toArr lo what, ← Opt.toArr hi what, f⟩
  | .set _, _, ⟨m, lo, hi, f⟩ => do pure ⟨m, ← Opt.toArr lo what, ← Opt.toArr hi what, f⟩
  | .nonEmpty _, _, ⟨m, lo, hi, f⟩ | .vec _ _, _, ⟨m, lo, hi, f⟩ | .bag _, _, ⟨m, lo, hi, f⟩ =>
    do pure ⟨m, ← Opt.toArr lo what, ← Opt.toArr hi what, f⟩
  | .sum _ _, _, x => pure x
  | .one, _, _ => pure ()
  | .fix _, _, ⟨m, lo, hi, d, f⟩ => do pure ⟨m, ← Opt.toArr lo what, ← Opt.toArr hi what, d, f⟩

/-- The index columns of CROSS: `T = n · m` rows, `iR = pos / m`, `iS = pos % m` (`colMap` of the positions and
the post steps `(.rdiv, m)`, `(.rmod, m)`). `.rdiv`, `.rmod` read their words signed, so `n · m + m` stays below
`2^63`, and `T` fits a `USize`. -/
def crossIx (n m : USize) : Except String (USize × Enc × Enc) := do
  if 2 ^ 63 ≤ n.toNat * m.toNat + m.toNat ∨ USize.size ≤ n.toNat * m.toNat then
    throw s!"cross: {n} × {m} rows past 2^63 or USize"
  let T := (n.toNat * m.toNat).toUSize
  pure (T, ← colMap .first T .pos .pos .i64 .i64 [] [(.rdiv, m.toUInt64)],
    ← colMap .first T .pos .pos .i64 .i64 [] [(.rmod, m.toUInt64)])

/-- The most pairs `Vals.cross` builds, `2^28`: two `i64` columns of 4 GiB, a fifth of the memory cap. -/
def crossMax : Nat := 2 ^ 28

/-- **CROSS of two sides**, `x` and `y` side by side at every pair of their rows: `x` gathered at `iR`, `y` at `iS`
(`crossIx`). -/
def Vals.cross {A B : Obj} {n m : USize} (x : Vals A n) (y : Vals B m) :
    Except String ((T : USize) × Vals A T × Vals B T) := do
  -- checked here, not left to the allocator: past memory the Rust side aborts the process instead of returning
  if crossMax < n.toNat * m.toNat then
    throw s!"cross: {n} values of the left object by {m} of the right is {n.toNat * m.toNat} pairs, past the bound \
      {crossMax}: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; \
      meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`)"
  expandNote s!"a product of {n} × {m} values (Vals.cross)" (n.toNat * m.toNat) fun _ => do
    let (T, iR, iS) ← crossIx n m
    pure ⟨T, ← ValsB.gather T iR x, ← ValsB.gather T iS y⟩

/-- `Y`'s rows as the band column of `a + b`, each `inr`: the storage as it is (`Opt.ofArr`, which refuses the word
`2^63`). -/
def Vals.optInr {a b : Obj} {t : QAtomicType} {n : USize} (h : Obj.band a b = some t) (Y : Vals b n) :
    Except String (Opt t n) := by
  obtain ⟨rfl, rfl⟩ := Obj.band_some h; exact Opt.ofArr Y "inr"

/-- The one row of the unit side `1`, as a side `A` known to be `1`. -/
def Vals.unit {A : Obj} (h : A = .one) : Vals A 1 := by subst h; exact ()

namespace Tab
variable {A B C D I : Obj}

/-- **`𝟘`**: no row. -/
def zero : Except String (Tab A B) := do pure ⟨0, ← Vals.none A, ← Vals.none B⟩

/-- **`𝟙` on the values `X`**, `idU X`: the domain of `⟨n, X, X⟩` (`Tab.dom`), each value once, paired with itself. -/
def idU {n : USize} (X : Vals A n) : Except String (Tab A A) := Tab.dom ⟨n, X, X⟩

/-- **`X × Y`**, every pair `(X[i], Y[j])`: `Vals.cross`, no `canon` (decision J). -/
def cross {n m : USize} (X : Vals A n) (Y : Vals B m) : Except String (Tab A B) := do
  let ⟨T, x, y⟩ ← Vals.cross X Y
  pure ⟨T, x, y⟩

/-- **`⊤` between the known sides `K` and `L`**, `K ≫ ⊤ ≫ L = K × L`: every value of `K` beside every value of `L`
(`idU X ≫ ⊤ ≫ V` is `top X V.val`). -/
def top {n m : USize} (K : Vals A n) (L : Vals B m) : Except String (Tab A B) := cross K L

/-- **`π₁` on the pairs `X`**, `idU X ≫ π₁`: each pair beside its first component, no `canon` (decision J). -/
def outl {n : USize} (X : Vals (.prod A B) n) : Except String (Tab (.prod A B) A) := pure ⟨n, X, X.1⟩

/-- **`π₂` on the pairs `X`**, `idU X ≫ π₂`. -/
def outr {n : USize} (X : Vals (.prod A B) n) : Except String (Tab (.prod A B) B) := pure ⟨n, X, X.2⟩

/-- `L ≫ S` for `pair`, whose `L` has distinct rows, so `compGroups`' expansion (`compRows`) is the answer's row
count: where `L.n · S.n` passes `crossMax` it is counted first and refused past `crossMax`, as `Vals.cross` is, since
past memory the Rust side aborts the process; within it, `comp` (the same `compFrom` past `blockRows`). -/
def compPairs (L : Tab A B) (S : Tab B C) : Except String (Tab A C) :=
  if L.n.toNat * S.n.toNat ≤ crossMax then comp L S else do
    let x ← compGroups L S
    let k ← compRows x
    if crossMax < k then
      throw s!"pair: ⟨R, S⟩ is {k} pairs, past the bound {crossMax}: a product or pair of two relations read where \
        nothing bounds it to fewer pairs (`R × S` of two whole objects); meet it with a table or compose a smaller \
        table on its source"
    else compFrom blockRows L S x

/-- **`⟨R, S⟩`**: `L ≫ S` with `L = ⟨𝟙, R⟩°` on `R`'s rows (`((a, b), a)`), its rows `((a, b), c)` rebracketed as
`(a, (b, c))` — the join of `R` and `S` on equal keys that `Tab.comp` runs, `R.val` carried in the key. The
rebracketing keeps the column order, so the answer is `comp`'s canonical table. -/
def pair (R : Tab A B) (S : Tab A C) : Except String (Tab A (.prod B C)) :=
  (fun (T : Tab (.prod A B) C) => ⟨T.n, T.key.1, (T.key.2, T.val)⟩) <$>
    compPairs (⟨R.n, (R.key, R.val), R.key⟩ : Tab (.prod A B) A) S

/-- **`inl` on the values `X`**, `idU X ≫ inl`: row `k` is `X`'s row `k` beside the left summand's row `k`, the sum
side of tag `0` over `X` itself and a zero right column (`Vals.zeros`), no `canon` (decision J). -/
def inl {n : USize} (X : Vals A n) : Except String (Tab A (.sum A B)) := do
  match h : Obj.band A B with
  | some t => pure ⟨n, X, ValsB.ofOpt h (← Opt.nuls t n)⟩
  | none => do pure ⟨n, X, ValsB.ofGen h (← tagCol n false) (← Vals.lift "inl" X) (← Vals.zeros B n)⟩

/-- **`inr` on the values `Y`**, `idU Y ≫ inr`: the mirror of `inl`, tag `1`. -/
def inr {n : USize} (Y : Vals B n) : Except String (Tab B (.sum A B)) := do
  match h : Obj.band A B with
  | some _ => do pure ⟨n, Y, ValsB.ofOpt h (← Vals.optInr h Y)⟩
  | none => do pure ⟨n, Y, ValsB.ofGen h (← tagCol n true) (← Vals.zeros A n) (← Vals.lift "inr" Y)⟩

/-- **`inl°` on the sum values `X`**, `idU X ≫ inl°`: the rows of tag `0` (`whereCol` of the negated tags), each `X` row
beside its left column's row there: the selected rows, no `comp`, no `canon` (decision J). -/
def inlConv {n : USize} (X : Vals (.sum A B) n) : Except String (Tab (.sum A B) A) := do
  match X.view with
  -- a band column's one left row is the null `inl ()`, so `inl°` is `D ≫ (inl ())°` on `inl`'s one null row
  | .opt h _ => do (← idU X).comp (← (← inl (B := B) (Vals.unit (Obj.band_some h).1)).conv)
  | .gen _ tag x _ =>
    let (m, sel) ← whereCol n (← colMap .not n tag.enc tag.enc)
    pure ⟨m, ← ValsB.gather m sel X, ← Vals.unlift "inl°" (← ValsB.gather m sel x)⟩

/-- **`inr°` on a band column `x`** (`1 + t`, a null row the all-ones residual): `X ≫ inr°` keeps the rows that are no
null, each beside its value. The null test is a scan comparing with the residual (`kscan .null`, then `not`), `whereCol`
numbers the kept rows, and the key `X` and the value `x` are gathered there; `Opt.toArr` refuses a null, which none of
the kept rows is. No `canon`, as the dense `inrConv` (decision J). -/
def inrConvBand {a b : Obj} {t : QAtomicType} {n : USize} (h : Obj.band a b = some t) (x : Opt t n) :
    Except String (Tab (.sum a b) b) := by
  -- two `Eq` casts, not one `And.rec`: a `rfl` cast reduces, so a proof about a band column unfolds this to the body
  obtain rfl := (Obj.band_some h).1
  obtain rfl := (Obj.band_some h).2
  exact do
    let (m, sel) ← whereCol n (← kscan .null false t .u1 n none [(n, x.enc)] [] [(.not, 0)]).1
    pure ⟨m, ← ValsB.gather m sel (ValsB.ofOpt h x), ← (← Opt.gather m sel x).toArr "inr°"⟩

/-- **`inr°` on the sum values `X`**, `idU X ≫ inr°`: the mirror of `inlConv`, the rows of tag `1`. -/
def inrConv {n : USize} (X : Vals (.sum A B) n) : Except String (Tab (.sum A B) B) := do
  match X.view with
  | .opt h x => inrConvBand h x
  | .gen _ tag _ y =>
    let (m, sel) ← whereCol n tag.enc
    pure ⟨m, ← ValsB.gather m sel X, ← Vals.unlift "inr°" (← ValsB.gather m sel y)⟩

/-- **`Rᴵ` on the pairs `X`**, `idU X ≫ Rᴵ` = `((π₁ ≫ R) ∩ (π₂ ≫ π₁°)) ≫ π₂` (`flatDen_eq`): the rows `(i, a)` of `X`
beside `R`'s `(a', b)` at `i`, kept where the equality test `a = a'` holds (`∩` with `π₂ ≫ π₁°` on `R`'s values), then
`b`. -/
def flat {n : USize} (X : Vals (.prod I A) n) (R : Tab I (.prod A B)) : Except String (Tab (.prod I A) B) := do
  let L ← comp (← outl X) R
  let M ← comp (← outr X) (← conv (← outl R.val))
  comp (← inter L M) (← outr R.val)


end Tab

end Rel
