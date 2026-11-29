module

public import Rel.Lang.PlanSpecDiv
public import Rel.Lang.PlanSpecBits
public import Rel.Lang.PlanSpecBitsWin

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `compTB` builds `Tab.compSel` (PLAN-THM-E12)

`compTB R s ds ran` is `compSelB bits R S` for the table `S` that `s` builds, read at `nub R.val` (`ds`) or closed. The spec
of `compSelB` itself (`CompSelSpec`: `iteT` of `compBitsB` and `compFromB` under `bitsWinB`) is owed, as `LdivSelSpec`
is for `ldivSelB`: the untaken branch of `iteT` is only built, and no lemma yet proves a builder's run succeeds. `s` is
specified by `SSpec`: the table it builds from a context `D` the caller establishes. -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel Rel.Verify

/-! ### `Runs` and `Pushes` of `compFromWithB`: what `compSelB`'s plan-function branch needs -/

/-- A `BranchRuns` branch's block runs, answering the `w + 1` registers of `iteFlat`. -/
theorem BranchRuns.block {ks vs : Cols} {b : Bld TabB} (h : BranchRuns ks vs b) (c : Nat) :
    Runs (fun p : List Instr × Array Nat => p.2.size = (Cols.regs (ks ++ vs)).length + 1)
      (Plan.block (Plan.iteFlat c ks vs (Cols.regs (ks ++ vs)).length (Plan.funT [] fun _ => b))) :=
  fun ⟨is, n, fs, gs⟩ => by
  obtain ⟨re, je, n', fg2, hr, -, hg⟩ := h c n (fs, gs)
  exact ⟨_, _, block_ok hr, hg, iteFlat_size hr⟩

/-- `compFromWithB` pushes at least two instructions (a `lit` and a `call1` before its `iteT`), so it is never spliced. -/
theorem Pushes.compFromWithB (bound : Nat) (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Pushes 2 (Plan.compFromWithB bound R S x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  rw [compFromWithB_eq]
  split
  · exact Pushes.compFromB _ _ _
  · refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.prefixB (lv := 0) (z _) (z _))) fun q => ?_).le (by omega)
    obtain ⟨_, T⟩ := q
    refine (Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun l => ?_)
    refine (Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun c => ?_).le (by omega)
    exact Pushes.typed (Typed.iteT (Nat.zero_le _)
      (Typed.compGroupsT (fun a _ => z a) (fun a _ => z a) (fun a _ => z a)
        fun _ _ _ hR hS hx => Typed.compCutBlocksB hR hS hx)
      (Typed.compGroupsT (fun a _ => z a) (fun a _ => z a) (fun a _ => z a)
        fun _ _ _ hR hS hx => Typed.compFromB hR hS hx))

/-- **`compFromWithB` runs** on tables of `R`'s, `S`'s shapes, answering `R`'s key and `S`'s value shape. -/
theorem Runs.compFromWithB {A B C : Obj} {R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) (bound : Nat) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Runs (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
      (Plan.compFromWithB bound R S x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  rw [compFromWithB_eq]
  split
  · exact Runs.compFromB _ _ _
  · refine (Runs.prefixB _ _ _).bind fun q _ => ?_
    obtain ⟨_, T⟩ := q
    refine (Runs.lit _).bind fun l _ => (Runs.call1 _ (by rfl)).bind fun c _ => Runs.iteT_of_block
      (BranchRuns.block (BranchRuns.compGroupsT (fun R' S' y h1 h2 h3 h4 =>
        Runs.compCutBlocksB (ColsOf.shape A hRk h1) (ColsOf.shape B hRv h2) (ColsOf.shape B hSk h3)
          (ColsOf.shape C hSv h4) bound y)
        (fun m R' S' y hR hS hy => Typed.compCutBlocksB hR hS hy)
        (fun R' S' y n fg U s' h => Pushes.ns (Pushes.compCutBlocksB bound R' S' y) h)) c)
      (BranchRuns.block (BranchRuns.compGroupsT (fun R' S' y _ _ _ _ => Runs.compFromB R' S' y)
        (fun m R' S' y hR hS hy => Typed.compFromB hR hS hy)
        (fun R' S' y n fg U s' h => Pushes.ns (Pushes.compFromB R' S' y) h)) c)

/-! ### `Grows`, `Typed` of `compBitsB` and of `compSelB`'s plan function -/

theorem Grows.compBitsB (R S : TabB) : Grows (Plan.compBitsB R S) := by
  rw [compBitsB_eq]; exact Grows.funT fun Us => by
    rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> first | exact Grows.throw _ | exact Grows.compBitsBody R S

theorem Typed.compBitsB {m : Nat} {R S : TabB} (hR : AllGe m R.regs) (hS : AllGe m S.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.compBitsB R S) := by
  rw [compBitsB_eq]
  refine Typed.funTNS (fun Us hU => ?_) (fun Us n fg U s' h => ?_)
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.compBitsBody (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))).mono fun _ _ => trivial
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> dsimp only at h <;> try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.compBitsBody _ _) h

/-- `compSelB`'s plan function on the sides `R`, `S`, named. -/
def compSelBody (bits : Nat) (R S : TabB) : Bld TabB := do
  let x ← groupsB R S
  let (_, _, _, _, K, _, _, w) := x
  let T := (← prefixB .add K w).2
  let big ← call1 (kernel% USize.decLt)
    #[← call1 (kernel% USize.div) #[← call1 (kernel% USize.add) #[K, ← lit (.size 1)], ← lit (.size Tab.rowBits.toUSize)], T]
  let win ← andB big do bitsWinB bits T K (← codeB R.n R.key).1 (← codeB S.n S.val).1
  iteT win R.key S.val (compBitsB R S) (compGroupsT R S x (compFromWithB Tab.blockRows))

theorem compSelB_eq (bits : Nat) (R S : TabB) :
    compSelB bits R S = funT [R, S] (fun | [R, S] => compSelBody bits R S | _ => throw "compSel: not two tables") := rfl

theorem Grows.compSelBody (bits : Nat) (R S : TabB) : Grows (Plan.compSelBody bits R S) := by
  unfold Plan.compSelBody
  refine (Grows.groupsB R S).bind fun x => ?_
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  refine (Grows.prefixB _ _ _).bind fun ⟨_, T⟩ => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.call1 _ _).bind fun _ => ?_
  refine (Grows.andB ((Grows.codeB _ _).bind fun _ => (Grows.codeB _ _).bind fun _ => Grows.bitsWinB _ _ _ _ _)).bind
    fun _ => Grows.iteT (Grows.compBitsB _ _) (Grows.compGroupsT (fun _ _ _ => Grows.compFromWithB _ _ _ _) _ _ _)

theorem Typed.compSelBody {m : Nat} (bits : Nat) {R S : TabB} (hR : AllGe m R.regs) (hS : AllGe m S.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.compSelBody bits R S) := by
  have hRn : m ≤ R.n := hR _ (by simp [TabB.regs])
  have hSn : m ≤ S.n := hS _ (by simp [TabB.regs])
  have hRk : AllGe m (Cols.regs R.key) := fun a ha => hR a (by simp [TabB.regs, Cols.regs_append, ha])
  have hSv : AllGe m (Cols.regs S.val) := fun a ha => hS a (by simp [TabB.regs, Cols.regs_append, ha])
  unfold Plan.compSelBody
  refine (Typed.groupsB hR hS).bind fun x hx => ?_
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  have hK : m ≤ K := hx K (by simp [reg8])
  have hw : m ≤ w := hx w (by simp [reg8])
  refine (Typed.prefixB (lv := m) hK hw).bind fun ⟨_, T⟩ hT => (Typed.lit _).bind fun l1 h1 => ?_
  refine (Typed.call1 (by simp; omega)).bind fun a1 h2 => (Typed.lit _).bind fun l2 h3 => ?_
  refine (Typed.call1 (by simp; omega)).bind fun a2 h4 => (Typed.call1 (by simp; omega)).bind fun big hbig => ?_
  refine (Typed.andB hbig ?_).bind fun win hwin => Typed.iteT hwin (Typed.compBitsB hR hS)
    (Typed.compGroupsT hR hS hx fun _ _ _ hR hS hx => Typed.compFromWithB hR hS hx)
  refine (Typed.codeB _ hRn hRk).bind fun a ha => (Typed.codeB _ hSn hSv).bind fun b hb => ?_
  exact Typed.bitsWinB (by simp at hT; omega) hK ha.1 hb.1

/-- **A plan builder `compSelB bits` of two tables builds `Tab.compSel bits`** (under the facts `Tot` of `R`, `S`): the tables
    `R'`, `S'` hold `R`, `S`, `R.compSel bits S = T'`; `kk` continues with a table of `R'`'s key shape and `S'`'s value
    shape whose registers hold `T'`. The owed spec of `compSelB`. -/
def CompSelSpec (A B C : Obj) (Tot : Tab A B → Tab B C → Prop) (bits : Nat) : Prop :=
  ∀ {R : Tab A B} {S : Tab B C} {T' : Tab A C} {R' S' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val},
    ColsOf A R'.key → ColsOf B R'.val → ColsOf B S'.key → ColsOf C S'.val →
    R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
    S'.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
    R.compSel bits S = .ok T' → Tot R S → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.val →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T'.n :: (T'.key.regVals ++ T'.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf fg fg' (compSelB bits R' S' >>= kk) rs out

/-- **A table builder `s` of a context builds the table `S`**: in any registers `rs'` where the context `D d` holds, `s d`
    builds a table `S'` of the columns of `S` whose registers hold `S`, and `kk'` continues from it. -/
def SSpec {B C : Obj} (S : Tab B C) (s : Dom → Bld TabB) (D : Dom → Array Val → Prop) : Prop :=
  ∀ {d : Dom} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val},
    D d rs → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (S' : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf B S'.key → ColsOf C S'.val →
      S'.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk S') (rs ++ ys) out) →
    ∃ fg', Builds abiOf fg fg' (s d >>= kk) rs out

/-- A `tryCatch` whose body builds is the body: the handler never runs. -/
theorem Builds.tryCatch {α : Type} {fg fg' : Array Fun × Array Fun} {rs out : Array Val} {b : Bld α}
    {h : BErr → Bld α} {k : α → Bld (Array Nat)} (hb : Builds abiOf fg fg' (b >>= k) rs out) :
    Builds abiOf fg fg' (tryCatchThe BErr b h >>= k) rs out := by
  refine Builds.congr (b' := b >>= k) (fun is => ?_) hb
  obtain ⟨js, xs, r, hr, -⟩ := hb.2.2 is
  simp only [StateT.run_bind] at hr ⊢
  cases hx : b.run (is, rs.size, fg) with
  | error e => rw [hx] at hr; cases hr
  | ok p =>
    have : (tryCatchThe BErr b h).run (is, rs.size, fg) = .ok p := by
      have hx' : b (is, rs.size, fg) = .ok p := hx
      simp only [tryCatchThe, MonadExceptOf.tryCatch, StateT.run]
      rw [hx']
      rfl
    rw [this]

/-- The continuation of `compTB`: `compSelB` on `R'` and the table `S'` that `s` built (`hsel`), then `kk`. The two
    forms of `compTB` (`ds`, closed) differ only in how `S'` is built. -/
theorem compSel_cont {A B C : Obj} {Tot : Tab A B → Tab B C → Prop} (hsel : CompSelSpec A B C Tot Tab.bitsMax)
    {R : Tab A B} {S : Tab B C} {T' : Tab A C} {R' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val)
    (hR : R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)))
    (hT : R.compSel Tab.bitsMax S = .ok T') (hTot : Tot R S)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T'.n :: (T'.key.regVals ++ T'.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) :
    ∀ (fg2 : Array Fun × Array Fun) (S' : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf B S'.key → ColsOf C S'.val →
      S'.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (compSelB Tab.bitsMax R' S' >>= kk) (rs ++ ys) out := by
  intro fg2 S' ys he hf ho hSk hSv hS'
  refine hsel hRk hRv hSk hSv (mapM_extends (fun h => get_app h) hR) hS' hT hTot ho ?_
  intro fg3 W ys3 he3 hf3 ho3 hWk hWv hW
  have := hkk fg3 W (ys ++ ys3) (FExt.trans he he3) (hf.trans hf3) ho3 (ColsOf.shape _ hRk hWk)
    (ColsOf.shape _ hSv hWv) (by simpa [Array.append_assoc] using hW)
  simpa [Array.append_assoc] using this

/-- **`compTB` with `ds` builds `Tab.compSel`**: `nubB` of `R'.val` (`nubB_builds`, `hnub`, `hpre` its premises),
    `s` at the context `D` that `hD` reads off the `nub` registers (`SSpec`), then `compSelB` (`CompSelSpec`). -/
theorem compTB_builds_ds {A B C : Obj} {Tot : Tab A B → Tab B C → Prop} (hsel : CompSelSpec A B C Tot Tab.bitsMax)
    {s : Dom → Bld TabB} {ran : Option (Nat × Cols)} {D : Dom → Array Val → Prop} {R : Tab A B} {S : Tab B C}
    {T' : Tab A C} {mv : USize} {y : Vals B mv} {R' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hs : SSpec S s D)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val)
    (hR : R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)))
    (hnub : Vals.nub R.val = .ok ⟨mv, y⟩) (hpre : AscPre R.val)
    (hD : ∀ (k : Nat) (cs' : Cols) (ys : Array Val), ColsOf B cs' →
      (k :: Cols.regs cs').mapM (fun i => (rs ++ ys)[i]?) = some (.size mv :: y.regVals) →
      D { dom := some (k, cs'), ran } (rs ++ ys))
    (hT : R.compSel Tab.bitsMax S = .ok T') (hTot : Tot R S) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T'.n :: (T'.key.regVals ++ T'.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (compTB R' s true ran >>= kk) rs out := by
  have hRe : R'.regs = R'.n :: (Cols.regs R'.key ++ Cols.regs R'.val) := by simp [TabB.regs, Cols.regs_append]
  have hR0 := hR
  rw [hRe] at hR
  obtain ⟨hRn, hR⟩ := mapM_get_cons hR
  obtain ⟨-, hRv'⟩ := mapM_split (ColsOf.regs_length hRk R.key) hR
  obtain ⟨z, hz, hsc⟩ := hpre
  unfold compTB
  simp only [if_true, bind_assoc]
  refine nubB_builds B h63 hRv hRv' hRn hnub hz hsc hfo ?_
  intro fg2 k cs' ys he hf ho hshape hr
  have hcs := ColsOf.shape B hRv hshape
  refine hs (hD k cs' ys hcs hr) ho ?_
  have hc := compSel_cont hsel hRk hRv hR0 hT hTot hkk
  intro fg3 S' ys2 he2 hf2 ho2 hSk hSv hS'
  have := hc fg3 S' (ys ++ ys2) (FExt.trans he he2) (hf.trans hf2) ho2 hSk hSv (by simpa [Array.append_assoc] using hS')
  simpa [Array.append_assoc] using this

/-- **`compTB` of a closed `S` builds `Tab.compSel`**, where `s {}` builds (not its fallback): `s` at the context `D {}`
    (`SSpec`), then `compSelB`. -/
theorem compTB_builds_closed {A B C : Obj} {Tot : Tab A B → Tab B C → Prop}
    (hsel : CompSelSpec A B C Tot Tab.bitsMax) {s : Dom → Bld TabB} {ran : Option (Nat × Cols)}
    {D : Dom → Array Val → Prop} {R : Tab A B} {S : Tab B C} {T' : Tab A C} {R' : TabB} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val} (hs : SSpec S s D) (hRk : ColsOf A R'.key)
    (hRv : ColsOf B R'.val) (hR : R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)))
    (hD : D {} rs) (hT : R.compSel Tab.bitsMax S = .ok T') (hTot : Tot R S) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T'.n :: (T'.key.regVals ++ T'.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (compTB R' s false ran >>= kk) rs out := by
  unfold compTB
  simp only [Bool.false_eq_true, if_false, bind_assoc]
  obtain ⟨fg', h⟩ := hs hD hfo (compSel_cont hsel hRk hRv hR hT hTot hkk)
  exact ⟨fg', Builds.tryCatch h⟩

/-! ### `andB` whose operand defines functions (`codeB`), the big bit -/

/-- `ite1_builds` where the taken branch `t` may define functions (`fg → fg1`). -/
theorem ite1_buildsG {fg fg1 : Array Fun × Array Fun} {rs : Array Val} {c : Nat} {bt : Bool} {t e : Bld Nat}
    {vt ve : Val} (hc : rs[c]? = some (.bit bt)) (ht : Builds abiOf fg fg1 (do let r ← t; Pure.pure #[r]) rs #[vt])
    (he : Builds abiOf fg1 fg1 (do let r ← e; Pure.pure #[r]) rs #[ve]) :
    Builds abiOf fg fg1 (do let r ← ite1 c t e; Pure.pure #[r]) rs #[if bt then vt else ve] := by
  unfold ite1
  simp only [bind_assoc]
  refine Builds.bindG (Builds.ite hc ht he rfl) fun a R h m => ?_
  cases bt <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
  · obtain ⟨p, hp, hpR⟩ := holds_at h (i := 0) rfl
    rw [nth_of (by simpa using hp), pure_bind]
    exact Builds.pure fun who => by simp [reg, hpR]; rfl

/-- `andB_builds` where the operand `d` may define functions. -/
theorem andB_buildsG {fg fg1 : Array Fun × Array Fun} {rs : Array Val} {c : Nat} {d : Bld Nat} {vd : Val}
    (hc : rs[c]? = some (.bit true)) (hd : Builds abiOf fg fg1 (do let r ← d; Pure.pure #[r]) rs #[vd]) :
    Builds abiOf fg fg1 (do let r ← andB c d; Pure.pure #[r]) rs #[vd] :=
  ite1_buildsG hc hd (Builds.litG fun r R hr m => Builds.pure fun who => by simp [reg, hr]; rfl)

/-- **`andB` of a clear bit builds `false`**: `d` is only built (it must run, `Runs`), never executed; the functions it
    defines stay (`Grows`). -/
theorem andB_false_builds {fg : Array Fun × Array Fun} {rs : Array Val} {c : Nat} {d : Bld Nat}
    (hc : rs[c]? = some (.bit false)) (hd : Runs (fun _ => True) d) (hg : Grows d) (hfo : Ordered fg.1) :
    ∃ fg1, (∃ a, fg1.1 = fg.1 ++ a) ∧ GExt fg.2 fg1.2 ∧ Ordered fg1.1 ∧
      Builds abiOf fg fg1 (do let r ← andB c d; Pure.pure #[r]) rs #[.bit false] := by
  obtain ⟨f0, g0⟩ := fg
  have hR : Runs (fun a : Array Nat => a.size = 1) (do let r ← d; Pure.pure #[r]) := hd.bind fun _ _ => Runs.pure rfl
  obtain ⟨rt, ⟨jt, n', f1, g1⟩, hrun, -, hsz⟩ := hR (#[], rs.size, f0, g0)
  obtain ⟨ho1, -, he1, hg1⟩ := (hg.bind fun _ => Grows.pure _) _ _ _ hrun hfo (by simp [Instr.callsB])
  refine ⟨(f1, g1), he1, hg1, ho1, ?_⟩
  unfold andB ite1
  simp only [bind_assoc]
  refine Builds.bindG (Builds.ite_false hc hrun
    (Builds.litG fun r R hr m => Builds.pure (out := #[.bit false]) fun who => by simp [reg, hr]; rfl) hsz ⟨he1, hg1⟩)
    fun a R h m => ?_
  obtain ⟨p, hp, hpR⟩ := holds_at h (i := 0) rfl
  rw [nth_of (by simpa using hp), pure_bind]
  exact Builds.pure fun who => by simp [reg, hpR]; rfl

/-- **`prefixB .add` of the groups' counts builds `compRows`' row count `y`**: `K` holds the group count, `w` the
    per-group counts; `kk` continues with `l` holding `y` (below `2^63` by `hlt`, the same premise `compFromWithB` takes). -/
theorem prefixB_rows_builds {fg : Array Fun × Array Fun} {rs : Array Val} {K w : Nat} {Nv Kv : USize}
    {pv gv fv cRv cSv wv : Enc} {y : Nat} {kk : Nat × Nat → Bld (Array Nat)} {out : Array Val}
    (hK : rs[K]? = some (.size Kv)) (hw : rs[w]? = some (Reg.put wv))
    (hy : Tab.compRows (Nv, pv, gv, fv, Kv, cRv, cSv, wv) = .ok y)
    (hlt : ∀ P, colPrefix .add Kv wv = .ok P → 0 < Kv.toNat → ((P.raw .i64 Kv)[Kv.toNat - 1]?.getD 0).toNat < 2 ^ 63)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (p l : Nat) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → y < 2 ^ 63 → (rs ++ ys)[l]? = some (.size y.toUSize) →
      ∃ fg', Builds abiOf fg2 fg' (kk (p, l)) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (prefixB .add K w >>= kk) rs out := by
  unfold Tab.compRows at hy
  dsimp only at hy
  split at hy
  · cases hy
  rename_i P hPw
  have hcl := colPrefix_closed hPw
  have hy : lastCount Kv P hcl.2.1 hcl.2.2 = y := Except.ok.inj hy
  obtain ⟨z0, r0, hz0, hk0, hr0e⟩ := colPrefix_kscan hPw
  have hr0 : Kv ≠ 0 → r0.2.isSome :=
    kscan_last_isSome (w := 8) rfl (Rel.Verify.kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inl rfl)) hk0
  -- the plan's last word of the prefix sum is `compRows`' `lastCount`
  have hy63 : y < 2 ^ 63 ∧ (if Kv = 0 then 0 else (r0.2.getD 0).toUSize + 0) = y.toUSize := by
    have hf : ∃ md pk, P = .foR md pk := hr0e ▸ kscan_foR hk0
    by_cases h0 : Kv = 0
    · have := lastCount_eq hcl.2.1 hcl.2.2 hf (x := 0) (by omega) (fun h => by simp [h0] at h) (fun _ => rfl)
      rw [hy] at this; subst this; simp [h0]; rfl
    · have hk : 0 < Kv.toNat := by
        have : Kv.toNat ≠ 0 := fun h => h0 (USize.toNat_inj.mp (by simpa using h))
        omega
      have hl := kscan_last (w := 8) rfl (Rel.Verify.kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inl rfl)) hk0
      rw [hr0e] at hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      have := lastCount_eq hcl.2.1 hcl.2.2 hf (x := ((Enc.raw .i64 Kv P)[Kv.toNat - 1]?.getD 0).toNat)
        (hlt P hPw hk) (fun _ => by simp) (fun h => absurd h (by omega))
      rw [hy] at this
      refine ⟨by rw [this]; exact hlt P hPw hk, ?_⟩
      rw [if_neg h0, hl, this, USize.add_zero, ← USize.ofNat_uInt64ToNat, Nat.toUSize]
  exact prefixB_builds (by rop) hK hw hz0 hk0 hr0 hfo fun fg2 p l ys he hf ho _ hl =>
    hkk fg2 p l ys he hf ho hy63.1 (hy63.2 ▸ hl)

end Rel.Lang.Plan
