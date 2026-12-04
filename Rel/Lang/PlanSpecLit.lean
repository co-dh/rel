module

public import Rel.Lang.PlanSpecGather
public import Rel.RepCols

-- The literal recipe emits file metadata and Enc values, then selects the registers of a plan side.
-- The pure readback gives a witness for both the emitter and the literal table's layout check.
public section

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

open Rel Rel.Kernel

private abbrev LiteralFiles := List (String × Array Val)

private def literalFile (p : String) : SideCol → Except String (Option (Array Val))
  | .inl _ => pure none
  | c@(.inr ⟨_, _, x⟩) => do
    return (← ownFile p c).map fun f =>
      #[.u8 f.code, .u8 f.kind, .size f.count, .parts f.parts, Reg.put x.enc]

private def literalFiles : List (String × SideCol) → Except String LiteralFiles
  | [] => pure []
  | (p, c) :: cs => do
    let v ← literalFile p c
    let tail ← literalFiles cs
    return match v with | none => tail | some a => (p, a) :: tail

private def LiteralFilesHold (s : Side) (vs : LiteralFiles) (rs : Array Val) : Prop :=
  ∀ p, Option.Rel (fun (regs : Array Nat) (vals : Array Val) =>
    ∀ i : Nat, Option.Rel (fun (j : Nat) v => rs[j]? = some v) regs[i]? vals[i]?) (s.lookup p) (vs.lookup p)

private theorem optionRel_imp {r t : α → β → Prop} {x : Option α} {y : Option β}
    (h : Option.Rel r x y) (f : ∀ a b, r a b → t a b) : Option.Rel t x y := by
  cases h with
  | none => exact .none
  | some h => exact .some (f _ _ h)

private theorem LiteralFilesHold.mono {s : Side} {vs : LiteralFiles} {rs R : Array Val}
    (h : LiteralFilesHold s vs rs) (he : Extends rs R) : LiteralFilesHold s vs R :=
  fun p => optionRel_imp (h p) fun _ _ hv i => optionRel_imp (hv i) fun _ _ hj => he hj

private theorem LiteralFilesHold.cons {s : Side} {vs : LiteralFiles} {rs : Array Val}
    {p : String} {regs : Array Nat} {vals : Array Val} (h : LiteralFilesHold s vs rs)
    (hr : ∀ i : Nat, Option.Rel (fun (j : Nat) v => rs[j]? = some v) regs[i]? vals[i]?) :
    LiteralFilesHold ((p, regs) :: s) ((p, vals) :: vs) rs := by
  intro q
  by_cases hp : q = p
  · subst q
    simpa only [List.lookup, BEq.refl, Bool.true_eq] using
      (Option.Rel.some hr : Option.Rel _ (some regs) (some vals))
  · simpa [List.lookup, beq_eq_false_iff_ne.mpr hp] using h q

private def litColumn (p : String) : SideCol → Bld (Option (String × Array Nat))
  | .inl _ => pure none
  | c@(.inr ⟨_, _, x⟩) => do
    let some f ← ownFile p c | return none
    let rs := Side.regs (← lit (.u8 f.code)) (← lit (.u8 f.kind)) (← lit (.size f.count)) (← lit (.parts f.parts))
    return some (p, rs.push (← lit (Reg.put x.enc)))

private theorem litSide_eq {A : Obj} {n : USize} (x : Vals A n) :
    litSide x = (cols A x "").filterMapM (fun (p, c) => litColumn p c) := by
  unfold litSide
  congr 1
  funext z
  obtain ⟨p, c⟩ := z
  cases c <;> rfl

theorem Builds.litExists {fg : Array Fun × Array Fun} {rs out : Array Val} {v : Val} {kk : Nat → Bld (Array Nat)}
    (h : ∃ fg', Builds abiOf I fg fg' (kk rs.size) (rs.push v) out) :
    ∃ fg', Builds abiOf I fg fg' (Plan.lit v >>= kk) rs out := by
  obtain ⟨fg', h⟩ := h
  exact ⟨fg', Builds.lit h⟩

private theorem litColumn_builds {p : String} {c : SideCol} {vs : Option (Array Val)}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Option (String × Array Nat) → Bld (Array Nat)}
    (hv : literalFile p c = .ok vs)
    (hk : ∀ o R, Extends rs R →
      Option.Rel (fun (pr : String × Array Nat) (vals : Array Val) =>
        pr.1 = p ∧ ∀ i : Nat, Option.Rel (fun (j : Nat) v => R[j]? = some v) pr.2[i]? vals[i]?) o vs →
      ∃ fg', Builds abiOf I fg fg' (kk o) R out) :
    ∃ fg', Builds abiOf I fg fg' (litColumn p c >>= kk) rs out := by
  rcases c with n | ⟨t, n, x⟩
  · cases hv
    simpa [litColumn] using hk none rs (fun h => h) Option.Rel.none
  cases h : ownFile p (.inr ⟨t, n, x⟩) with
  | error e => simp [literalFile, h, Functor.map, Except.map] at hv
  | ok o =>
    cases o with
    | none =>
      simp [literalFile, h, Functor.map, Except.map] at hv
      subst vs
      simpa [litColumn, h] using hk none rs (fun h => h) Option.Rel.none
    | some f =>
      simp [literalFile, h, Functor.map, Except.map] at hv
      subst vs
      have hLift : (liftM (Except.ok (some f) : Except String _) : Bld _) = pure (some f) := rfl
      simp only [litColumn, h, hLift, pure_bind, bind_assoc]
      refine Builds.litExists ?_
      refine Builds.litExists ?_
      refine Builds.litExists ?_
      refine Builds.litExists ?_
      refine Builds.litExists ?_
      refine hk _ _ (fun h => get_push (get_push (get_push (get_push (get_push h))))) (.some ⟨rfl, ?_⟩)
      intro i
      rcases i with _ | _ | _ | _ | _ | i
      · exact .some (get_push (get_push (get_push (get_push (by simp [Side.regs, Array.getElem_push])))))
      · exact .some (get_push (get_push (get_push (by simp [Side.regs, Array.getElem_push]))))
      · exact .some (get_push (get_push (by simp [Side.regs, Array.getElem_push])))
      · exact .some (get_push (by simp [Side.regs, Array.getElem_push]))
      · exact .some (by simp [Side.regs, Array.getElem_push])
      · exact .none

private theorem litFiles_builds {cs : List (String × SideCol)} {vs : LiteralFiles}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Side → Bld (Array Nat)}
    (hv : literalFiles cs = .ok vs)
    (hk : ∀ s R, Extends rs R → LiteralFilesHold s vs R → ∃ fg', Builds abiOf I fg fg' (kk s) R out) :
    ∃ fg', Builds abiOf I fg fg' (cs.filterMapM (fun (p, c) => litColumn p c) >>= kk) rs out := by
  induction cs generalizing rs vs kk with
  | nil =>
    cases hv
    simpa [List.filterMapM] using hk [] rs (fun h => h) (fun _ => Option.Rel.none)
  | cons z cs ih =>
    obtain ⟨p, c⟩ := z
    obtain ⟨o, ho, hv'⟩ := except_bind_ok hv
    obtain ⟨tail, ht, hv'⟩ := except_bind_ok hv'
    cases hv'
    simp only [List.filterMapM_cons, bind_assoc]
    refine litColumn_builds ho fun r R er hr => ?_
    cases hr with
    | none => exact ih ht fun s S es hs => hk s S (fun h => es (er h)) hs
    | some hr =>
      obtain ⟨rfl, hr⟩ := hr
      simp only [bind_assoc, pure_bind]
      exact ih ht fun s S es hs => hk _ S (fun h => es (er h)) (hs.cons fun i => optionRel_imp (hr i) fun _ _ hj => es hj)

private theorem lookupField_rel {s : Side} {vs : LiteralFiles} {rs : Array Val}
    (h : LiteralFilesHold s vs rs) (p : String) (i : Nat) :
    Option.Rel (fun (j : Nat) v => rs[j]? = some v)
      ((s.lookup p).bind (·[i]?)) ((vs.lookup p).bind (·[i]?)) := by
  have hp := h p
  generalize s.lookup p = a at hp ⊢
  generalize vs.lookup p = b at hp ⊢
  cases hp with
  | none => exact .none
  | some h => exact h i

private theorem findSome_rel {f : α → Option β} {g : α → Option γ} {r : β → γ → Prop}
    (h : ∀ a, Option.Rel r (f a) (g a)) :
    ∀ as : List α, Option.Rel r (as.findSome? f) (as.findSome? g)
  | [] => .none
  | a :: as => by
    rw [List.findSome?_cons, List.findSome?_cons]
    have ha := h a
    generalize f a = x at ha ⊢
    generalize g a = y at ha ⊢
    cases ha with
    | none => exact findSome_rel h as
    | some h => exact .some h

private def literalAtom (vs : LiteralFiles) (p : String) : Option (List Val) :=
  match vs.lookup p with
  | none => some [Reg.put (Enc.pos : Enc)]
  | some xs => xs[Side.enc]?.map (fun x => [x])

private def literalLayout (vs : LiteralFiles) : Obj → String → Option (List Val)
  | .atom _, p => literalAtom vs p
  | .prod a b, p => do
    return (← literalLayout vs a (p ++ ".1")) ++ (← literalLayout vs b (p ++ ".2"))
  | .arr b, p => do
    let reg (q : String) (i : Nat) := (vs.lookup q).bind (·[i]?)
    let m ← (objCols b (p ++ ".e")).findSome? (reg ·.1 Side.count)
    let lo ← reg (p ++ ".lo") Side.enc
    let hi ← reg (p ++ ".hi") Side.enc
    return m :: lo :: hi :: (← literalLayout vs b (p ++ ".e"))
  | .sum a b, p => match Obj.band a b with
    | some _ => literalAtom vs p
    | none => do
      let tag ← (vs.lookup (p ++ ".tag")).bind (·[Side.enc]?)
      return tag :: ((← literalLayout vs a (p ++ ".l")) ++ (← literalLayout vs b (p ++ ".r")))
  | .one, _ => some []
  | .fix _, _ | .set _, _ | .nonEmpty _, _ => none

private theorem colsAtom_builds_literal {s : Side} {vs : LiteralFiles} {rs out : Array Val}
    {p : String} {t : QAtomicType} {fg : Array Fun × Array Fun} {kk : Cols → Bld (Array Nat)} {vals : List Val}
    (hf : LiteralFilesHold s vs rs) (hl : literalAtom vs p = some vals)
    (hk : ∀ cs R, Extends rs R → ColsOf (.atom t) cs →
      (Cols.regs cs).mapM (fun i => R[i]?) = some vals → ∃ fg', Builds abiOf I fg fg' (kk cs) R out) :
    ∃ fg', Builds abiOf I fg fg' (colsAtom s p t >>= kk) rs out := by
  unfold colsAtom
  unfold literalAtom at hl
  have hp := hf p
  generalize s.lookup p = a at hp ⊢
  generalize vs.lookup p = b at hp hl
  cases hp with
  | none =>
    cases hl
    simp only [posB, bind_assoc, pure_bind]
    refine Builds.litExists ?_
    exact hk _ _ (fun h => get_push h) ⟨p, rs.size, rfl⟩ (omapM_cons.mpr ⟨_, [], by simp, rfl, rfl⟩)
  | some h =>
    rename_i a b
    have he := h Side.enc
    dsimp only at hl ⊢
    generalize a[Side.enc]? = i at he ⊢
    generalize b[Side.enc]? = v at he hl
    cases he with
    | none => cases hl
    | some hr =>
      cases hl
      simp only [pure_bind]
      exact hk _ rs (fun h => h) ⟨_, _, rfl⟩ (omapM_cons.mpr ⟨_, [], hr, rfl, rfl⟩)

private theorem colsOf_builds_literal {s : Side} {vs : LiteralFiles} {fg : Array Fun × Array Fun}
    {out : Array Val} (A : Obj) (p : String) {rs : Array Val} {vals : List Val} {kk : Cols → Bld (Array Nat)}
    (hf : LiteralFilesHold s vs rs) (hl : literalLayout vs A p = some vals)
    (hk : ∀ cs R, Extends rs R → ColsOf A cs →
      (Cols.regs cs).mapM (fun i => R[i]?) = some vals → ∃ fg', Builds abiOf I fg fg' (kk cs) R out) :
    ∃ fg', Builds abiOf I fg fg' (colsOf A s p >>= kk) rs out := by
  cases A with
  | atom t => exact colsAtom_builds_literal hf hl hk
  | prod a b =>
    simp only [literalLayout] at hl
    cases ha : literalLayout vs a (p ++ ".1") with
    | none => rw [ha] at hl; cases hl
    | some va =>
      cases hb : literalLayout vs b (p ++ ".2") with
      | none => rw [ha, hb] at hl; cases hl
      | some vb =>
        rw [ha, hb] at hl
        cases hl
        simp only [colsOf, bind_assoc, pure_bind]
        refine colsOf_builds_literal a _ hf ha fun cs R er hc hr => ?_
        refine colsOf_builds_literal b _ ?_ hb fun ds S es hd hs => ?_
        · exact hf.mono er
        · refine hk _ S (fun h => es (er h)) ⟨cs, ds, rfl, hc, hd⟩ ?_
          rw [Cols.regs_append, List.mapM_append, mapM_extends es hr, hs]
          rfl
  | arr b =>
    simp only [literalLayout] at hl
    simp only [colsOf]
    have hm := findSome_rel (fun (q : String × QAtomicType) => lookupField_rel hf q.1 Side.count) (objCols b (p ++ ".e"))
    have hlo := lookupField_rel hf (p ++ ".lo") Side.enc
    have hhi := lookupField_rel hf (p ++ ".hi") Side.enc
    generalize (objCols b (p ++ ".e")).findSome? (fun q => (s.lookup q.1).bind (·[Side.count]?)) = m at hm ⊢
    generalize (objCols b (p ++ ".e")).findSome? (fun q => (vs.lookup q.1).bind (·[Side.count]?)) = mv at hm hl
    generalize (s.lookup (p ++ ".lo")).bind (·[Side.enc]?) = lo at hlo ⊢
    generalize (vs.lookup (p ++ ".lo")).bind (·[Side.enc]?) = lov at hlo hl
    generalize (s.lookup (p ++ ".hi")).bind (·[Side.enc]?) = hi at hhi ⊢
    generalize (vs.lookup (p ++ ".hi")).bind (·[Side.enc]?) = hiv at hhi hl
    cases hm with
    | none => cases hl
    | some hm =>
      cases hlo with
      | none => cases hl
      | some hlo =>
        cases hhi with
        | none => cases hl
        | some hhi =>
          cases hb : literalLayout vs b (p ++ ".e") with
          | none => rw [hb] at hl; cases hl
          | some vb =>
            rw [hb] at hl
            cases hl
            simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse_some, bind_assoc, pure_bind]
            refine colsOf_builds_literal b _ hf hb fun fs R er hfs hrs => ?_
            refine hk _ R er ⟨_, _, _, _, fs, rfl, hfs⟩ ?_
            simp only [Cols.regs, List.append_nil]
            exact omapM_cons.mpr ⟨_, _, er hm, omapM_cons.mpr ⟨_, _, er hlo, omapM_cons.mpr ⟨_, _, er hhi, hrs, rfl⟩, rfl⟩, rfl⟩
  | sum a b =>
    simp only [literalLayout] at hl
    simp only [colsOf, ColsOf] at hk ⊢
    cases hband : Obj.band a b with
    | some t =>
      rw [hband] at hl hk
      exact colsAtom_builds_literal hf hl hk
    | none =>
      rw [hband] at hl hk
      have htag := lookupField_rel hf (p ++ ".tag") Side.enc
      generalize (s.lookup (p ++ ".tag")).bind (·[Side.enc]?) = tag at htag ⊢
      generalize (vs.lookup (p ++ ".tag")).bind (·[Side.enc]?) = tv at htag hl
      cases htag with
      | none => cases hl
      | some htag =>
        cases ha : literalLayout vs a (p ++ ".l") with
        | none => rw [ha] at hl; cases hl
        | some va =>
          cases hb : literalLayout vs b (p ++ ".r") with
          | none => rw [ha, hb] at hl; cases hl
          | some vb =>
            rw [ha, hb] at hl
            cases hl
            simp only [bind_assoc, pure_bind]
            refine colsOf_builds_literal a _ hf ha fun cs R er hc hr => ?_
            refine colsOf_builds_literal b _ ?_ hb fun ds S es hd hs => ?_
            · exact hf.mono er
            · refine hk _ S (fun h => es (er h)) ⟨_, _, cs, ds, rfl, hc, hd⟩ (omapM_cons.mpr ⟨_, _, es (er htag), ?_, rfl⟩)
              change ((cs.regs ++ ds.regs) ++ []).mapM _ = _
              rw [List.append_nil]
              rw [List.mapM_append, mapM_extends es hr, hs]
              rfl
  | one =>
    cases hl
    simpa only [colsOf, pure_bind] using hk [] rs (fun h => h) rfl rfl
  | fix _ | set _ | nonEmpty _ => cases hl
termination_by sizeOf A

/-- The file fields selected by `colsOf` for a literal, in register order. -/
def literalRegVals {A : Obj} {n : USize} (x : Vals A n) : Except String (List Val) := do
  let files ← literalFiles (cols A x "")
  match literalLayout files A "" with
  | none => .error "literal columns have no plan layout"
  | some vals => .ok vals

/-- A literal's file registers are available for `colsOf` to select. -/
def LiteralCols (A : Obj) (s : Side) (vals : List Val) (rs : Array Val) : Prop :=
  ∃ files, LiteralFilesHold s files rs ∧ literalLayout files A "" = some vals

theorem LiteralCols.mono {A : Obj} {s : Side} {vals : List Val} {rs R : Array Val}
    (h : LiteralCols A s vals rs) (he : Extends rs R) : LiteralCols A s vals R := by
  obtain ⟨files, hf, hl⟩ := h
  exact ⟨files, hf.mono he, hl⟩

theorem LiteralCols.builds {A : Obj} {s : Side} {rs out : Array Val} {vals : List Val}
    {fg : Array Fun × Array Fun} {kk : Cols → Bld (Array Nat)}
    (h : LiteralCols A s vals rs)
    (hk : ∀ cs R, Extends rs R → ColsOf A cs →
      (Cols.regs cs).mapM (fun i => R[i]?) = some vals → ∃ fg', Builds abiOf I fg fg' (kk cs) R out) :
    ∃ fg', Builds abiOf I fg fg' (colsOf A s >>= kk) rs out := by
  obtain ⟨files, hf, hl⟩ := h
  exact colsOf_builds_literal A "" hf hl hk

/-- Emit a literal's files before selecting its columns, as the table literal does for each side. -/
theorem litSide_builds {A : Obj} {n : USize} {x : Vals A n}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Side → Bld (Array Nat)} {vals : List Val}
    (h : literalRegVals x = .ok vals)
    (hk : ∀ s R, Extends rs R → LiteralCols A s vals R → ∃ fg', Builds abiOf I fg fg' (kk s) R out) :
    ∃ fg', Builds abiOf I fg fg' (litSide x >>= kk) rs out := by
  obtain ⟨files, hf, h⟩ := except_bind_ok h
  have hl : literalLayout files A "" = some vals := by
    cases e : literalLayout files A "" <;> rw [e] at h <;> cases h <;> rfl
  rw [litSide_eq]
  exact litFiles_builds hf fun s R er hs => hk s R er ⟨files, hs, hl⟩

/-- The literal recipe builds the register values determined by its files and column layout. -/
theorem litSide_colsOf_builds {A : Obj} {n : USize} {x : Vals A n}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Cols → Bld (Array Nat)} {vals : List Val}
    (h : literalRegVals x = .ok vals)
    (hk : ∀ cs R, Extends rs R → ColsOf A cs →
      (Cols.regs cs).mapM (fun i => R[i]?) = some vals → ∃ fg', Builds abiOf I fg fg' (kk cs) R out) :
    ∃ fg', Builds abiOf I fg fg' ((litSide x >>= colsOf A) >>= kk) rs out := by
  rw [bind_assoc]
  exact litSide_builds h fun s R er hs => hs.builds fun cs S es => hk cs S (fun h => es (er h))

private def GrowsTyped (I : Array Fun × Array Fun → Prop) {α : Type} (b : Bld α) : Prop :=
  Grows I b ∧ ∀ m, Typed m (fun _ => True) b

private theorem GrowsTyped.pure {α : Type} (a : α) : GrowsTyped I (pure a : Bld α) :=
  ⟨Grows.pure _, fun _ => Typed.pure trivial⟩

private theorem GrowsTyped.lit (v : Val) : GrowsTyped I (Plan.lit v) :=
  ⟨Grows.lit _, fun _ => (Typed.lit _).mono fun _ _ => trivial⟩

private theorem GrowsTyped.throw {α : Type} (e : BErr) : GrowsTyped I (throwThe BErr e : Bld α) :=
  ⟨Grows.throw _, fun _ => Typed.throw _⟩

private theorem GrowsTyped.bind {α β : Type} {b : Bld α} {kk : α → Bld β}
    (h : GrowsTyped I b) (hk : ∀ a, GrowsTyped I (kk a)) : GrowsTyped I (b >>= kk) :=
  ⟨h.1.bind fun a => (hk a).1, fun m => (h.2 m).bind fun a _ => (hk a).2 m⟩

private theorem growsTyped_litColumn (p : String) (c : SideCol) : GrowsTyped I (litColumn p c) := by
  rcases c with _ | ⟨t, n, x⟩
  · exact GrowsTyped.pure _
  have hlift (o : Except String (Option Db.OwnFile)) : GrowsTyped I (liftM o : Bld _) := by
    cases o with
    | error e => exact GrowsTyped.throw ⟨e, false⟩
    | ok o => exact GrowsTyped.pure o
  exact (hlift _).bind fun o => by
    cases o with
    | none => exact GrowsTyped.pure _
    | some f =>
      exact (GrowsTyped.lit _).bind fun _ => (GrowsTyped.lit _).bind fun _ =>
        (GrowsTyped.lit _).bind fun _ => (GrowsTyped.lit _).bind fun _ =>
        (GrowsTyped.lit _).bind fun _ => GrowsTyped.pure _

private theorem growsTyped_litSide {A : Obj} {n : USize} (x : Vals A n) : GrowsTyped I (litSide x) := by
  rw [litSide_eq]
  induction cols A x "" with
  | nil => exact GrowsTyped.pure _
  | cons z zs ih =>
    obtain ⟨p, c⟩ := z
    rw [List.filterMapM_cons]
    exact (growsTyped_litColumn p c).bind fun o => by
      cases o with
      | none => exact ih
      | some r => exact ih.bind fun _ => GrowsTyped.pure _

private theorem growsTyped_colsAtom (s : Side) (p : String) (t : QAtomicType) : GrowsTyped I (colsAtom s p t) := by
  unfold colsAtom
  split
  · exact (GrowsTyped.lit _).bind fun _ => GrowsTyped.pure _
  · split
    · exact GrowsTyped.pure _
    · exact GrowsTyped.throw _

private theorem growsTyped_colsOf (A : Obj) (s : Side) (p : String) : GrowsTyped I (colsOf A s p) := by
  cases A with
  | atom t => exact growsTyped_colsAtom s p t
  | prod a b =>
    exact (growsTyped_colsOf a s _).bind fun _ => (growsTyped_colsOf b s _).bind fun _ => GrowsTyped.pure _
  | one => exact GrowsTyped.pure _
  | fix _ => exact GrowsTyped.throw _
  | sum a b =>
    simp only [colsOf]
    split
    · exact growsTyped_colsAtom s p _
    · split
      · exact (growsTyped_colsOf a s _).bind fun _ => (growsTyped_colsOf b s _).bind fun _ => GrowsTyped.pure _
      · exact GrowsTyped.throw _
  | arr b | set b | nonEmpty b =>
    simp only [colsOf]
    split
    · split
      · exact (growsTyped_colsOf b s _).bind fun _ => GrowsTyped.pure _
      · exact GrowsTyped.throw _
    · exact GrowsTyped.throw _
termination_by sizeOf A

theorem Grows.litSide {A : Obj} {n : USize} (x : Vals A n) : Grows I (Plan.litSide x) :=
  (growsTyped_litSide x).1

theorem Typed.litSide {A : Obj} {n : USize} {m : Nat} (x : Vals A n) :
    Typed m (fun _ => True) (Plan.litSide x) :=
  (growsTyped_litSide (I := fun _ => True) x).2 m

theorem Grows.colsOf (A : Obj) (s : Side) (p : String := "") : Grows I (Plan.colsOf A s p) :=
  (growsTyped_colsOf A s p).1

theorem Typed.colsOf {m : Nat} (A : Obj) (s : Side) (p : String := "") :
    Typed m (fun _ => True) (Plan.colsOf A s p) :=
  (growsTyped_colsOf (I := fun _ => True) A s p).2 m

/-- Check that the literal has a plan layout and that its selected fields hold the input side. -/
def checkLiteral {A : Obj} {n : USize} (x : Vals A n) : Except String Unit := do
  let vals ← literalRegVals x
  if vals = x.regVals ∧ ValsB.cellsOk x = true then
    pure ()
  else
    .error "literal column readback or well-formedness check failed"

theorem checkLiteral_ok {A : Obj} {n : USize} {x : Vals A n} (h : checkLiteral x = .ok ()) :
    literalRegVals x = .ok x.regVals ∧ Vals.WF x := by
  obtain ⟨vs, hv, h⟩ := except_bind_ok h
  split at h
  · rename_i e
    exact ⟨e.1 ▸ hv, Vals.cellsOk_wf e.2⟩
  · cases h

end Rel.Lang.Plan
