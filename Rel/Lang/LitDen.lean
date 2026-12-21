module public import Rel.Lang.Hom
public import Rel.Lang.DfnLaw
public import Rel.Run.Lang.Embed
 public meta import Rel.Lang.Hom public meta import Rel.Lang.DfnLaw public meta import Rel.Run.Lang.Embed public meta import Rel.RepTree @[expose] public section


/-! A literal of a body as the term the emitter prints for it (`Embed.LeanOut`): a table `Gen.relV` whose columns are
    literal words is the join of its one-pair literals `{(k, v), …}`. The rule `relVLit` is a simproc in `rel_hom`,
    since the pairs are read off the words, not off the left side's shape. -/

namespace Rel.Prog
open Rel.Lang

/-- The join of the one-pair literals `ps`, as Lean reads `{p, q, …}` (`insert p (singleton q)`). -/
def lits {α β : Type} : List (α × β) → _root_.Rel α β
  | [] => ⊥
  | [p] => {p}
  | p :: ps => insert p (lits ps)

theorem mem_lits {α β : Type} : ∀ ps : List (α × β), (fun a b => (a, b) ∈ ps) = lits ps
  | [] => by funext a b; simp [lits]
  | [p] => by funext a b; simp [lits, Singleton.singleton, lit]
  | p :: q :: ps => by
    show _ = insert p (lits (q :: ps))
    rw [← mem_lits (q :: ps)]; funext a b; simp [Insert.insert, lit]

/-- `xs` lists the rows of the column `c` front to back. -/
def RowsOf {o : Bool} {A : Obj} {n : USize} (c : ValsB o A n) (xs : List A.El) : Prop :=
  ∃ h : xs.length = n.toNat, ∀ i : Fin n.toNat, ValsB.row c i = xs[i.1]'(by have := i.2; omega)

/-- An atom literal's rows are its words read at `t` (`Gen.atom_get`); `h`, `hx` are decided on the text. -/
theorem atom_rowsOf {t : QAtomicType} {N : Nat} {ws : List Nat} {hw : t.width.isSome = true}
    (hN : N < 4294967296) (hg : t ≠ .general)
    (h : Gen.fits (64 * N) ws = true ∧ (t = .u1 → ∀ i (h : i < (Gen.words N ws).size), (Gen.words N ws)[i] < 2)) :
    RowsOf (o := false) (A := .atom t) (Gen.atom t (USize.ofNat N) ws hw).1
      ((List.range N).map fun i => t.ofBits (Gen.word ws i)) := by
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  refine ⟨by simp [hn], fun i => ?_⟩
  rw [Vals.row_atom, (Gen.atom_get (by rw [hn]; exact h) hg i).1]
  simp

/-- A run of consecutive words past one chunk (`Expand.atomE`'s `Gen.range` node): its rows are `lo + i` at `t`. -/
theorem range_rowsOf {t : QAtomicType} {N : Nat} {lo : UInt64} {hw : t.width.isSome = true}
    (hN : N < 4294967296) (hg : t ≠ .general)
    (h : t = .u1 → ∀ i (h : i < ((Array.range N).map fun k => lo + k.toUInt64).size),
      ((Array.range N).map fun k => lo + k.toUInt64)[i] < 2) :
    RowsOf (o := false) (A := .atom t) (Gen.range t (USize.ofNat N) lo hw).1
      ((List.range N).map fun i => t.ofBits (lo + i.toUInt64)) := by
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  refine ⟨by simp [hn], fun i => ?_⟩
  rw [Vals.row_atom, Gen.range_get (by rw [hn]; exact h) hg i]
  simp

theorem oneV_rowsOf {o : Bool} {N : Nat} (hN : N < 4294967296) :
    RowsOf (A := .one) (Gen.oneV o (USize.ofNat N)).1 (List.replicate N ()) :=
  ⟨by simp [USize.toNat_ofNat_of_lt_32 hN], fun _ => rfl⟩

/-- `Tm.uni_den` at the unit's one-row universe, the one a `⊤ : A ⟶ 1` leaf compiles to, with its side condition
    decided: `simp` cannot discharge `0 < (USize.ofNat 1).toNat` and would unfold the universe to its rows. -/
@[rel_den ↓ high] theorem _root_.Rel.Lang.Tm.uni_oneV_den (ρ : Rel.Lang.Val) :
    Tm.den ρ (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) = @Eq Obj.one.El :=
  Tm.uni_den _ (by simp) ρ

theorem pairV_rowsOf {o : Bool} {A B : Obj} {n : USize} {x : ValsB o A n × Bool} {y : ValsB o B n × Bool}
    {as : List A.El} {bs : List B.El} (hx : RowsOf x.1 as) (hy : RowsOf y.1 bs) :
    RowsOf (A := .prod A B) (Gen.pairV o A B n x y).1 (as.zip bs) := by
  obtain ⟨ha, hx⟩ := hx; obtain ⟨hb, hy⟩ := hy
  refine ⟨by simp [ha, hb], fun i => ?_⟩
  simp only [Gen.pairV, ValsB.row, hx, hy, List.getElem_zip]

/-- An array literal's rows are the slices `[lo, hi)` of its payload's rows (`sliceRows_eq`). -/
theorem arrV_rowsOf {o : Bool} {B : Obj} {n m : USize} {lo hi : ColB o .i64 n × Bool} {p : Vals B m × Bool}
    {ls hs : List Int64} {ps : List B.El} (hl : RowsOf (A := .atom .i64) lo.1 ls) (hh : RowsOf (A := .atom .i64) hi.1 hs)
    (hp : RowsOf p.1 ps) :
    RowsOf (A := .arr B) (Gen.arrV o B n m lo hi p).1
      ((ls.zip hs).map fun (a, b) => (ps.drop a.toInt.toNat).take (b.toInt.toNat - a.toInt.toNat)) := by
  obtain ⟨hla, hl⟩ := hl; obtain ⟨hha, hh⟩ := hh; obtain ⟨hpa, hp⟩ := hp
  have e : (Array.ofFn (ValsB.row p.1)).toList = ps :=
    List.ext_getElem (by simp [hpa]) fun j h _ => by simp [hp ⟨j, by simpa using h⟩]
  refine ⟨by simp [hla, hha], fun i => ?_⟩
  show sliceRows lo.1 hi.1 i (ValsB.row p.1) = _
  rw [sliceRows_eq, e]
  simp only [ColB.rowsImpl_eq, Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some, List.getElem_map,
    List.getElem_zip]
  rw [← hl i, ← hh i]; rfl

/-- **A table literal is its pairs**: `(Gen.relV A B n k v).1` is `{(k₀, v₀), …}` where `ks`, `vs` list its columns. -/
theorem relV_lits {A B : Obj} {n : USize} {k : Vals A n × Bool} {v : Vals B n × Bool}
    {ks : List A.El} {vs : List B.El} (hk : RowsOf k.1 ks) (hv : RowsOf v.1 vs) (ps : List (A.El × B.El))
    (hp : ks.zip vs = ps) : Rep.rep (Gen.relV A B n k v).1 = lits ps := by
  subst hp
  obtain ⟨hka, hk⟩ := hk; obtain ⟨hvb, hv⟩ := hv
  rw [← mem_lits]; funext a b; apply propext
  show (∃ i, ValsB.row k.1 i = a ∧ ValsB.row v.1 i = b) ↔ _
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i.1, by simp [hka, hvb], by simp [List.getElem_zip, hk, hv]⟩
  · rintro ⟨j, hj, he⟩
    have hj' : j < n.toNat := by simp [hka, hvb] at hj; omega
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    exact ⟨⟨j, hj'⟩, by simp [hk, he.1], by simp [hv, he.2]⟩

/-- **A universe of a run is its range**: a universe whose rows are `lo, lo + 1, …, hi` is the coreflexive `range lo hi`. -/
theorem uni_run {m : USize} {U : Vals Obj.long m} (lo hi : Int)
    (hv : ∀ i : Fin m.toNat, Int64.toInt (ValsB.row U i) = lo + i.1) (hhi : lo + m.toNat - 1 = hi) :
    (uni U : Obj.long ⟶ Obj.long) = range lo hi := by
  funext a b; apply propext
  simp only [uni, range, Core.Rel.corefl, Core.Rel.graph, Function.flip_def]
  constructor
  · rintro ⟨i, h1, h2⟩
    subst h1 h2
    have := hv i; have := i.2
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, h1, h2⟩
    have hk : (a.toInt - lo).toNat < m.toNat := by omega
    have e : ValsB.row U ⟨_, hk⟩ = a := by
      apply Int64.toInt_inj.mp; rw [hv]; simp only; omega
    exact ⟨⟨_, hk⟩, e.symm, e.symm⟩

/-- `uni_run` for the `i64` words `lo, lo + 1, …, hi` of a text (`Gen.atom`). -/
theorem uni_range {N : Nat} {ws : List Nat} {hw : QAtomicType.i64.width.isSome = true} (lo hi : Int)
    (hN : N < 4294967296)
    (h : Gen.fits (64 * N) ws = true ∧ (QAtomicType.i64 = .u1 → ∀ i (h : i < (Gen.words N ws).size), (Gen.words N ws)[i] < 2))
    (hr : ∀ i : Fin N, Int64.toInt (QAtomicType.i64.ofBits (Gen.word ws i)) = lo + i) (hhi : lo + N - 1 = hi) :
    (uni (Gen.atom .i64 (USize.ofNat N) ws hw).1 : Obj.long ⟶ Obj.long) = range lo hi := by
  obtain ⟨hl, hrow⟩ := atom_rowsOf (hw := hw) hN (by decide) h
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  refine uni_run lo hi (fun i => ?_) (by rw [hn]; exact hhi)
  rw [hrow i, List.getElem_map, List.getElem_range]; exact hr ⟨i.1, by have := i.2; omega⟩

/-- `uni_run` for a run built as one node (`Gen.range`): its words `lo + i` read as `lo' + i`, given as the bounds of
    `lo'…lo'+N-1` in `Int64`, so that the premises are decided in constant size whatever `N`. -/
theorem uni_range_run {N : Nat} {lo : UInt64} {hw : QAtomicType.i64.width.isSome = true} (lo' hi : Int)
    (hN : N < 4294967296) (hl : (Int64.ofInt lo').toUInt64 = lo) (h1 : -2 ^ 63 ≤ lo') (h2 : lo' + N ≤ 2 ^ 63)
    (hhi : lo' + N - 1 = hi) :
    (uni (Gen.range .i64 (USize.ofNat N) lo hw).1 : Obj.long ⟶ Obj.long) = range lo' hi := by
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  refine uni_run lo' hi (fun i => ?_) (by rw [hn]; exact hhi)
  rw [Vals.row_atom, Gen.range_get (fun h => absurd h (by decide)) (by decide)]
  subst hl
  have hi : i.1 < N := by have := i.2; omega
  simp only [Array.getElem_map, Array.getElem_range, QAtomicType.ofBits]
  rw [← Int64.toInt_toBitVec]
  simp [BitVec.toInt_add]
  rw [BitVec.toInt_ofNat', Int.add_bmod_bmod]; simp only [Int.bmod]; split <;> omega

open Kernel Verify in
/-- A row of a band column `Gen.opt`: null where its bitmap `nl` has the bit, else the word read at `t`. -/
theorem opt_get {t : QAtomicType} {n : USize} {ws nl : List Nat} {hw : t.width.isSome = true}
    (h : Gen.fits (64 * n.toNat) ws = true ∧ Gen.fits n.toNat nl = true ∧
      (t = .u1 → ∀ i (h : i < (Gen.words n.toNat ws).size),
        Column.bitAt (Gen.bytes (Gen.words ((n.toNat + 63) / 64) nl)) i = false → (Gen.words n.toNat ws)[i] < 2) ∧
      (∀ i (h : i < (Gen.words n.toNat ws).size), Column.bitAt (Gen.bytes (Gen.words ((n.toNat + 63) / 64) nl)) i = false →
        (Gen.words n.toNat ws)[i] ≠ t.forbidden.toUInt64))
    (hg : t ≠ .general) (i : Fin n.toNat) :
    (Gen.opt t n ws nl hw).1.get i =
      if Column.bitAt (Gen.bytes (Gen.words ((n.toNat + 63) / 64) nl)) i then none else some (t.ofBits (Gen.word ws i)) := by
  have he : (Gen.opt t n ws nl hw).1.enc =
      wordsFoR (Gen.words n.toNat ws) (Gen.bytes (Gen.words ((n.toNat + 63) / 64) nl)) 1 t.unsigned t.forbidden := by
    unfold Gen.opt; dsimp only; rw [dif_pos h]; rfl
  have hn : (Gen.words n.toNat ws).size = n.toNat := by simp [Gen.words]
  have hi : i.1 < (Gen.words n.toNat ws).size := by rw [hn]; exact i.2
  have hf := Verify.foRNuls_wordsFoR t (Gen.words n.toNat ws) (Gen.bytes (Gen.words ((n.toNat + 63) / 64) nl)) (n := n)
    hn.symm i hi fun hb => .inl (h.2.2.2 i hi hb)
  rw [Opt.get_ne _ i hg]
  cases hb : Column.bitAt (Gen.bytes (Gen.words ((n.toNat + 63) / 64) nl)) i
  · have h0 : (foRNuls n (Gen.opt t n ws nl hw).1.enc)[i.1]? = some 0 := by rw [he, hf, hb]; rfl
    rw [(Opt.isNul_eq_false _ i).2 h0]
    obtain ⟨a, ha, -, hga⟩ := Enc.get_raw_atom (Gen.opt t n ws nl hw).1.wf hg i h0
    rw [he, raw_wordsFoR_of_bit t _ _ hn i hi hb (.inl (h.2.2.2 i hi hb)), Option.some.injEq, Gen.words_getElem] at ha
    simp only [Bool.false_eq_true, if_false, hga, ← ha, ofBits_atomOfBits]
  · have h1 : (Gen.opt t n ws nl hw).1.isNul i = true := by
      cases hc : (Gen.opt t n ws nl hw).1.isNul i
      · have := (Opt.isNul_eq_false _ i).1 hc; rw [he, hf, hb] at this; cases this
      · rfl
    simp [h1]

/-- The rows of a band literal `1 + t` (`Gen.optV`): `inl ()` at a null, `inr` of the word elsewhere. -/
theorem optV_rowsOf {t : QAtomicType} {hb : Obj.band .one (.atom t) = some t} {N : Nat} {ws nl : List Nat}
    {hw : t.width.isSome = true} (hN : N < 4294967296) (hg : t ≠ .general)
    (h : Gen.fits (64 * N) ws = true ∧ Gen.fits N nl = true ∧
      (t = .u1 → ∀ i (h : i < (Gen.words N ws).size),
        Column.bitAt (Gen.bytes (Gen.words ((N + 63) / 64) nl)) i = false → (Gen.words N ws)[i] < 2) ∧
      (∀ i (h : i < (Gen.words N ws).size), Column.bitAt (Gen.bytes (Gen.words ((N + 63) / 64) nl)) i = false →
        (Gen.words N ws)[i] ≠ t.forbidden.toUInt64)) :
    RowsOf (o := false) (A := .sum .one (.atom t)) (Gen.optV false .one (.atom t) t hb (USize.ofNat N) ws nl hw).1
      ((List.range N).map fun i => (if Column.bitAt (Gen.bytes (Gen.words ((N + 63) / 64) nl)) i then .inl ()
        else .inr (t.ofBits (Gen.word ws i)) : Unit ⊕ El t)) := by
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  refine ⟨by simp [hn], fun i => ?_⟩
  simp only [Gen.optV, ValsB.row, ValsB.view_ofOpt, sumRowOf, List.getElem_map, List.getElem_range]
  rw [opt_get (by rw [hn]; exact h) hg]; simp only [hn]
  split <;> rfl

/-- The universe of a `1 + long` column is `[N ≫ inl, V ≫ inr]`: `N` whether a row is null, `V` the other rows. -/
theorem uni_band {m : USize} {U : Vals (.sum .one .long) m} {xs : List (Unit ⊕ Int64)}
    (hU : RowsOf (A := .sum .one .long) U xs) {N : Obj.one ⟶ Obj.one} {V : Obj.long ⟶ Obj.long}
    (hN : Core.Rel.corefl (fun _ => Sum.inl () ∈ xs) = N) (hV : Core.Rel.corefl (fun a => Sum.inr a ∈ xs) = V) :
    (uni U : Obj.sum .one .long ⟶ Obj.sum .one .long) = [N ≫ inl, V ≫ inr] := by
  subst hN hV
  obtain ⟨hl, hr⟩ := hU
  have hm : ∀ x, x ∈ xs ↔ ∃ i, ValsB.row U i = x := fun x => by
    rw [List.mem_iff_getElem]; constructor
    · rintro ⟨j, hj, e⟩; exact ⟨⟨j, by omega⟩, (hr _).trans e⟩
    · rintro ⟨i, e⟩; exact ⟨i.1, by omega, (hr i).symm.trans e⟩
  funext (a : Unit ⊕ Int64) (b : Unit ⊕ Int64); apply propext
  simp only [uni, junc, Core.Rel.junc, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Relation.Comp,
    Function.flip_def, flip, hm]
  rcases a with ⟨⟨⟩⟩ | a <;> rcases b with ⟨⟨⟩⟩ | b <;> simp [Rel.Core.Rel.corefl, Rel.Core.Rel.inl, Rel.Core.Rel.inr, Rel.Core.Rel.graph, inl, inr]
  · exact exists_congr fun k => eq_comm
  · intro k h1 h2; rw [← h1] at h2; cases h2
  · intro k h1 h2; rw [← h1] at h2; cases h2
  · constructor
    · rintro ⟨k, h1, h2⟩; exact And.intro (Sum.inr.inj (h1.trans h2.symm)) (Exists.intro k h1.symm)
    · rintro ⟨rfl, k, h⟩; exact Exists.intro k (And.intro h.symm h.symm)

/-- `uni_band`'s `N` where a row is null. -/
theorem corefl_inl_mem {xs : List (Unit ⊕ Int64)} (h : Sum.inl () ∈ xs) :
    Core.Rel.corefl (fun _ : Unit => Sum.inl () ∈ xs) = (𝟙 : Obj.one ⟶ Obj.one) := by
  funext a b; cases a; cases b; simp [Core.Rel.corefl, h]

/-- `uni_band`'s `N` where no row is null. -/
theorem corefl_inl_nmem {xs : List (Unit ⊕ Int64)} (h : Sum.inl () ∉ xs) :
    Core.Rel.corefl (fun _ : Unit => Sum.inl () ∈ xs) = (⊥ : Obj.one ⟶ Obj.one) := by
  funext a b; apply propext; show _ ∧ _ ↔ False; simp [h]

/-- `uni_band`'s `V` where every row is null. -/
theorem corefl_inr_none {xs : List (Unit ⊕ Int64)} (h : xs.filterMap Sum.getRight? = []) :
    Core.Rel.corefl (fun a => Sum.inr a ∈ xs) = (⊥ : Obj.long ⟶ Obj.long) := by
  funext a b; apply propext; show _ ∧ _ ↔ False; simp only [iff_false]
  rintro ⟨-, hm⟩
  have : a ∈ xs.filterMap Sum.getRight? := List.mem_filterMap.2 ⟨_, hm, rfl⟩
  simp [h] at this

/-- `uni_band`'s `V` where the non-null rows are the run `lo, lo + 1, …, hi`. -/
theorem corefl_inr_run {xs : List (Unit ⊕ Int64)} (lo hi : Int)
    (h : (xs.filterMap Sum.getRight?).map Int64.toInt = (List.range (hi + 1 - lo).toNat).map fun k : Nat => lo + k) :
    Core.Rel.corefl (fun a => Sum.inr a ∈ xs) = range lo hi := by
  funext a b; apply propext; simp only [range, Core.Rel.corefl]
  have : Sum.inr a ∈ xs ↔ a.toInt ∈ (xs.filterMap Sum.getRight?).map Int64.toInt := by
    rw [List.mem_map]; constructor
    · exact fun hm => ⟨a, List.mem_filterMap.2 ⟨_, hm, rfl⟩, rfl⟩
    · rintro ⟨c, hc, e⟩
      obtain ⟨x, hx, ex⟩ := List.mem_filterMap.1 hc
      cases x with
      | inl _ => cases ex
      | inr x => cases ex; rwa [Int64.toInt_inj.mp e] at hx
  rw [this, h, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨rfl, k, hk, e⟩; have := Int.lt_toNat.mp hk; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; refine ⟨rfl, (a.toInt - lo).toNat, ?_, ?_⟩
    · rw [Int.toNat_lt_toNat (by omega)]; omega
    · omega

/-! ### The rule: a literal's printed text (`Embed.LeanOut`) elaborated, proved by the theorems above -/

open Lean Meta Elab in
/-- The printed text `s` elaborated at `ty` under `open Rel Rel.Prog`, the scope the emitter prints a Hom word in: a
    `lean` row's section opens only `Rel.Core.Rel`, where `{(k, v)}` (`Rel.Prog`'s scoped `Singleton`) has no reading.
    A word another Rel namespace's notation also parses is read as `Rel.Prog`'s. -/
meta def elabText (s : String) (ty : Lean.Expr) : MetaM Lean.Expr := withoutModifyingEnv do
  activateScoped `Rel.Prog
  -- another Rel namespace's notation for a word (`Rel.Core.Rel`'s scoped `≫`, open where a `lean` row is proved) is
  -- not the printed one; a Lean reading (`[a, b]` a list) stays for the elaborator to choose by type
  let stx := (← ofExcept (Parser.runParserCategory (← getEnv) `term s)).rewriteBottomUp fun a =>
    if a.getKind != choiceKind then a else
    match a.getArgs.filter fun b => let p := b.getKind.getPrefix; p == `Rel.Prog || !(`Rel).isPrefixOf p with
    | #[b] => b | _ => a
  withTheReader Core.Context (fun c => { c with openDecls := .simple `Rel [] :: .simple `Rel.Prog [] :: c.openDecls }) <|
  Term.TermElabM.run' do
    let e ← Term.elabTermEnsuringType stx ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

open Lean Meta in
/-- `f` applied to a `decide` proof of each hypothesis it still takes: the side conditions on a literal's words. -/
meta partial def decideArgs (f : Lean.Expr) : MetaM Lean.Expr := do
  match ← whnfR (← inferType f) with
  | .forallE _ d _ _ => decideArgs (mkApp f (← mkDecideProof d))
  | _ => return f

open Lean Meta in
/-- A proof of `RowsOf c xs` for a rebuilt literal column `c` (`Gen.atom`, `Gen.range`, `oneV`, `pairV`, `arrV`); none
    for any other. -/
meta partial def rowsOf (c : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let n? (n : Lean.Expr) := match n with | .app (.const ``USize.ofNat _) k => some k | _ => none
  match c.getAppFn.constName?, c.getAppArgs with
  | some ``Gen.atom, #[t, n, l, hw] =>
    let some N := n? n | return none
    some <$> decideArgs (mkApp4 (mkConst ``atom_rowsOf) t N l hw)
  | some ``Gen.range, #[t, n, lo, hw] =>
    let some N := n? n | return none
    some <$> decideArgs (mkApp4 (mkConst ``range_rowsOf) t N lo hw)
  | some ``Gen.oneV, #[o, n] =>
    let some N := n? n | return none
    some <$> decideArgs (mkApp2 (mkConst ``oneV_rowsOf) o N)
  | some ``Gen.arrV, #[o, B, n, m, lo, hi, p] =>
    let (some pl, some ph, some pp) := (← rowsOf lo, ← rowsOf hi, ← rowsOf p) | return none
    return some (mkAppN (mkConst ``arrV_rowsOf) #[o, B, n, m, lo, hi, p, ← rowsList pl, ← rowsList ph, ← rowsList pp,
      pl, ph, pp])
  | some ``Gen.pairV, #[o, A, B, n, x, y] =>
    let (some px, some py) := (← rowsOf x, ← rowsOf y) | return none
    return some (mkAppN (mkConst ``pairV_rowsOf) #[o, A, B, n, x, y, ← rowsList px, ← rowsList py, px, py])
  | _, _ => return none
where rowsList (p : Lean.Expr) : MetaM Lean.Expr := do
  let .app _ xs ← inferType p | throwError "rowsOf: the proof {p} states no `RowsOf c xs`"
  return xs

open Lean Meta Simp in
/-- A table literal `Rep.rep (Gen.relV A B n k v).1` is the set `{(k₀, v₀), …}` the emitter prints (`relV_lits`). -/
simproc ↓ [rel_hom] relVLit (Rep.rep _) := fun e => do
  let .app _ R := e | return .continue
  let_expr Prod.fst _ _ c := R | return .continue
  let some (A, B, n, k, v) := (match c.getAppFn.constName?, c.getAppArgs with
    | some ``Gen.relV, #[A, B, n, k, v] => some (A, B, n, k, v) | _, _ => none) | return .continue
  let (some hk, some hv, some s) := (← rowsOf k, ← rowsOf v, ← Embed.LeanOut.tlit R) | return .continue
  let rhs ← elabText s (← inferType e)
  let (.app _ ks, .app _ vs) := (← inferType hk, ← inferType hv) | throwError "relVLit: {hk} or {hv} states no `RowsOf c xs`"
  let ps ← mkAppM ``List.zip #[ks, vs]
  let pf := mkAppN (mkConst ``relV_lits) #[A, B, n, k, v, ks, vs, hk, hv, ps, ← mkEqRefl ps]
  return .done { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

open Lean Meta Simp in
/-- A float literal (`3`, `3.0`, `30e-1` at `F64Bits` or `F32Bits`) as the word it reads to (`floatBits`), so two
    texts of one float meet: the emitter prints the shortest (`floatText`), a definition any. -/
meta def floatLit (e : Lean.Expr) : SimpM Step := do
  let n? (n : Lean.Expr) := n.rawNatLit? <|> n.nat?
  let some (i, m, s, k) := (match e.getAppFn.constName?, e.getAppArgs with
    | some ``OfNat.ofNat, #[_, n, i] => (n? n).map (i, ·, false, 0)
    | some ``OfScientific.ofScientific, #[_, i, m, s, k] => match n? m, n? k with
      | some m, some k => some (i, m, s.isConstOf ``Bool.true, k)
      | _, _ => none
    | _, _ => none) | return .continue
  let w ← match i.getAppFn.constName? with
    | some ``Dep.instOfNatF64Bits | some ``Dep.instOfScientificF64Bits => pure 8
    | some ``Dep.instOfNatF32Bits | some ``Dep.instOfScientificF32Bits => pure 4
    | _ => return .continue
  let b := floatBits w false m s k
  let r := if w == 8 then toExpr b else toExpr b.toUInt32
  return .done { expr := r, proof? := some (← mkDecideProof (← mkEq e r)) }

-- pre (`↓`): simp reduces the instance's projection (`(Float.ofNat 3).toBits`) before a post simproc sees the numeral
simproc ↓ [rel_hom] floatNat (OfNat.ofNat _) := floatLit
simproc ↓ [rel_hom] floatSci (OfScientific.ofScientific _ _ _) := floatLit

/-- `uni U` unfolded inside a chain, as a den term states it: `(graph U.row)° ≫ (graph U.row ≫ Y)`. -/
-- `Y` a plain relation: the den term's codomain is a Lean type, and no `Obj` `B` is read back from `B.El`
theorem uni_comp {A : Obj} {β : Type} {m : USize} {U : Vals A m} {R : A ⟶ A} (h : uni U = R) (Y : A.El → β → Prop) :
    (Core.Rel.graph (ValsB.row U))° ≫ (Core.Rel.graph (ValsB.row U) ≫ Y) = R ≫ Y := by
  rw [← h, uni]; funext a b; apply propext
  exact ⟨fun ⟨c, h1, d, h2, h3⟩ => ⟨d, ⟨c, h1, h2⟩, h3⟩, fun ⟨d, ⟨c, h1, h2⟩, h3⟩ => ⟨c, h1, d, h2, h3⟩⟩

open Lean Meta in
/-- `uni U = [N ≫ inl, V ≫ inr]` for the band `1 + i64` literal `U = (Gen.optV false 1 (atom .i64) …).1` (`uni_band`), the
    text the emitter prints (`Embed.LeanOut.univ`); none for any other band. -/
meta def uniBandOf (U c : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let #[o, A, _, t, hb, n, l, nl, hw] := c.getAppArgs | return none
  let .app (.const ``USize.ofNat _) k := n | return none
  unless o.isConstOf ``Bool.false && A.isConstOf ``Obj.one && t.isConstOf ``QAtomicType.i64 do return none
  let some s ← Embed.LeanOut.univ U | return none
  let ty ← mkAppM ``Obj.sum #[mkConst ``Obj.one, mkConst ``Obj.long]
  let rhs ← elabText s (← mkAppM ``Hom #[ty, ty])
  let #[_, _, _, R, S] := rhs.getAppArgs | throwError "uniBandOf: {s} elaborated to {rhs}, not `[N ≫ inl, V ≫ inr]`"
  let (some N, some V) := (R.getAppArgs[3]?, S.getAppArgs[3]?) | throwError "uniBandOf: {s} elaborated to {rhs}, not `[N ≫ inl, V ≫ inr]`"
  let hU ← decideArgs (mkAppN (mkConst ``optV_rowsOf) #[t, hb, k, l, nl, hw])
  let .app _ xs ← inferType hU | throwError "uniBandOf: {hU} states no `RowsOf c xs`"
  let hN ← decideArgs (mkApp (mkConst (if N.isAppOf ``Bot.bot then ``corefl_inl_nmem else ``corefl_inl_mem)) xs)
  let hV ← if V.isAppOf ``Bot.bot then decideArgs (mkApp (mkConst ``corefl_inr_none) xs) else do
    let_expr range lo hi := V | throwError "uniBandOf: {s}'s non-null part {V} is neither `range lo hi` nor `⊥`"
    decideArgs (mkApp3 (mkConst ``corefl_inr_run) xs lo hi)
  return some (rhs, ← mkAppM ``uni_band #[hU, hN, hV])

open Lean Meta in
/-- `uni U = range lo hi` for the `i64` run `U = (Gen.atom .i64 n ws _).1` (`uni_range`), `range lo hi` the text the
    emitter prints; none for any other `U`. -/
meta def uniRangeOf (U : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let_expr Prod.fst _ _ c := U | return none
  if c.isAppOfArity ``Gen.optV 9 then return ← uniBandOf U c
  -- the run's text and the theorem that reads it, by how the column was built (a text of words, or one node)
  let r : Option (String × Lean.Expr) ← match_expr c with
    | Gen.atom t n l hw => do
      let .app (.const ``USize.ofNat _) N := n | return none
      unless t.isConstOf ``QAtomicType.i64 do return none
      let some ws ← Embed.LeanOut.words n l | return none
      pure ((Embed.LeanOut.run? ws).map (·, mkApp3 (mkConst ``uni_range) N l hw))
    | Gen.range t n lo hw => do
      let .app (.const ``USize.ofNat _) N := n | return none
      unless t.isConstOf ``QAtomicType.i64 do return none
      let (some k, some w) := (← Meta.evalNat N, ← Meta.getUInt64Value? lo) | return none
      pure ((Embed.LeanOut.run? ((Array.range k).map fun i => w + i.toUInt64)).map
        (·, mkApp3 (mkConst ``uni_range_run) N lo hw))
    | _ => pure none
  let some (s, thm) := r | return none
  let rhs ← elabText s (← mkAppM ``Hom #[mkConst ``Obj.long, mkConst ``Obj.long])
  let_expr range lo hi := rhs | throwError "uniRangeOf: {s} elaborated to {rhs}, not `range lo hi`"
  return some (rhs, ← decideArgs (mkApp2 thm lo hi))

open Lean Meta Simp in
/-- A universe of an `i64` run is the `range lo hi` the emitter prints, as `uni U` or unfolded in a chain. -/
simproc ↓ [rel_hom] uniRange (uni _) := fun e => do
  let .app _ U := e | return .continue
  let some (rhs, pf) ← uniRangeOf U | return .continue
  return .done { expr := rhs, proof? := some pf }

open Lean Meta Simp in
/-- `uniRange` where a den term unfolded `uni U` inside a chain (`uni_comp`). -/
simproc ↓ [rel_hom] uniRangeComp ((Core.Rel.graph _)° ≫ _) := fun e => do
  let .app (.app _ r) p := e | return .continue
  let some U := (do let g ← r.getAppArgs.back?; let f ← g.getAppArgs.back?; f.getAppArgs.back?) | return .continue
  let some (_, h) ← uniRangeOf U | return .continue
  let .app _ ra := r | return .continue
  let p' := match p with | .app (.app _ q) _ => q | _ => p
  let pf ← if ← isDefEq p ra then pure h else match p with
    | .app _ pa => if ← isDefEq p' ra then mkAppM ``uni_comp #[h, pa] else return .continue
    | _ => return .continue
  let .app _ rhs ← inferType pf | throwError "uniRangeComp: {pf} states no equation"
  return .done { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

end Rel.Prog

namespace Rel.Lang

/-! ### A call's arguments read back: `Val.args` binds them, the body reads each at its own variable -/

/-- The variable `k` read at its own objects is what `ρ.bind k X` bound: a call's argument, a fold's seed. -/
@[rel_den] theorem Val.bind_self (ρ : Val) (k : Nat) {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) :
    ρ.bind k X k A B = X := by
  simp [Val.bind]

/-- Another variable `j` reads through the binder of `k`, `j ≠ k` decided on the numerals. -/
@[rel_den] theorem Val.bind_of_ne {ρ : Val} {k j : Nat} {A B A' B' : Obj} {X : _root_.Rel (Obj.El A) (Obj.El B)}
    (h : j ≠ k) : ρ.bind k X j A' B' = ρ j A' B' := by
  rw [Val.bind_ne h]

end Rel.Lang
