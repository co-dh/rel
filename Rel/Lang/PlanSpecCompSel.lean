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

theorem Typed.compBitsB {m : Nat} {R S : TabB} :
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
  refine (Typed.andB hbig ?_).bind fun win hwin => Typed.iteT hwin Typed.compBitsB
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

theorem Free.andB (c : Nat) (d : Bld Nat) : Free (Plan.andB c d) := by
  unfold Plan.andB ite1; exact Free.bind (Free.ite _ _ _) fun _ => Free.nth _ _ _

/-- The kernel facts `compSelB_builds` takes of `R ≫ S`: both tables well formed, the premises of the `compFrom
    blockRows` branch (`CompPre`, `CompWithPre`, `CompPost` of its answer) and of the bit-matrix branch (`CompBitsPre`). -/
def CompSelTot (A B C : Obj) (R : Tab A B) (S : Tab B C) : Prop :=
  R.WF ∧ S.WF ∧ CompPre A B C R S ∧ CompWithPre A B C Tab.blockRows R S ∧
    (∀ T, (R.compGroups S >>= Tab.compFrom Tab.blockRows R S) = .ok T → CompPost A B C R T) ∧ CompBitsPre R S

/-- **`compSelB bits` builds `Tab.compSel bits`** under `CompSelTot` (the owed `CompSelSpec`): `groupsB_builds`,
    `prefixB_rows_builds`, the bit `rowBits · T > K + 1` (the model's first test), `andB` of `bitsWinB` over the two
    `codeB`s, then `iteT` of `compBitsB_builds` or of `compFromWithB_builds` under `compGroupsT`; the other branch runs. -/
theorem compSelB_builds (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h64 : System.Platform.numBits = 64) {bits : Nat} (hbits : bits < 2 ^ 32) (A B C : Obj)
    (hP : TabSpecWF A C Tab.pack (fun T => packT T)) : CompSelSpec A B C (CompSelTot A B C) bits := by
  intro R S T' R' S' fg rs kk out hRk hRv hSk hSv hR hS hsel htot hfo hkk
  obtain ⟨hRW, hSW, hpre, hw, hpost, hbp⟩ := htot
  have hs63 : 2 ^ 63 < USize.size := by have := USize.toNat_lt_size (2 ^ 63 : USize); omega
  have htn : ∀ k, k < 2 ^ 63 → k.toUSize.toNat = k := fun k hk => USize.toNat_ofNat_of_lt' (by omega)
  unfold Tab.compSel at hsel
  obtain ⟨m, hm, hsel⟩ := except_bind_ok hsel
  unfold Tab.compSelM at hm
  obtain ⟨⟨Nv, pv, gv, fv, Kv, cRv, cSv, wv⟩, hG, hm⟩ := except_bind_ok hm
  obtain ⟨y, hy, hm⟩ := except_bind_ok hm
  obtain ⟨hz, hn, hwn, hlt⟩ := hpre _ _ _ _ _ _ _ _ hG
  have hK := compGroups_K hG
  have hbl := hw _ _ _ _ _ _ _ _ hG
  dsimp only at hm
  rw [compSelB_eq]
  refine funT2_builds (body := compSelBody bits) (nm := "compSel: not two tables") (E := A) (F := C) (K := R'.key)
    (V := S'.val) (Grows.compSelBody bits) (fun hR hS => Typed.compSelBody bits hR hS) hRk hSv hR hS hfo ?_ hkk
  intro R1 S1 rs' kk' out' s1k s1v s2k s2v hR1 hS1 hk'
  have hA1k := ColsOf.shape A hRk s1k
  have hA1v := ColsOf.shape B hRv s1v
  have hB2k := ColsOf.shape B hSk s2k
  have hC2v := ColsOf.shape C hSv s2v
  unfold compSelBody
  simp only [bind_assoc]
  refine groupsB_builds hc h63 A B C hA1k hA1v hB2k hC2v hR1 hS1 hG hz hn hfo ?_
  intro fg2 Rn x1 x2 x3 x4 x5 x6 x7 x8 he2 hf2 ho2 hext hread
  obtain ⟨-, hx'⟩ := mapM_get_cons hread
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hx5, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hx8, -⟩ := mapM_get_cons hx'
  dsimp only
  -- the `compFrom blockRows` branch, taken where either test fails, from any registers past the groups
  have hElse : ∀ (fgw : Array Fun × Array Fun) (Rw : Array Val) (wn : Nat), (∃ x, fgw.1 = fg.1 ++ x) →
      GExt fg.2 fgw.2 → Ordered fgw.1 → Extends Rn Rw → Rw[wn]? = some (.bit false) →
      Tab.compFrom Tab.blockRows R S (Nv, pv, gv, fv, Kv, cRv, cSv, wv) = .ok T' →
      ∃ fg', Builds abiOf fgw fg' (iteT wn R1.key S1.val (compBitsB R1 S1)
        (compGroupsT R1 S1 (x1, x2, x3, x4, x5, x6, x7, x8) (compFromWithB Tab.blockRows)) >>= kk') Rw out' := by
    intro fgw Rw wn hew hfw how hEw hwn' hT'
    have hTo : (R.compGroups S >>= Tab.compFrom Tab.blockRows R S) = .ok T' := by rw [hG]; exact hT'
    have hE : Extends rs' Rw := fun h => hEw (hext h)
    obtain ⟨re, je, n', fg3, hr, h31, h32⟩ := BranchRuns.compBitsB hA1v hB2k wn Rw.size fgw
    have hot : Ordered fg3.1 :=
      ((Grows.iteFlat (Grows.funT fun _ => Grows.compBitsB _ _)) _ _ _ hr how (by simp [Instr.callsB])).1
    refine iteT_false_builds (T := T') hA1k hC2v hwn' hr ⟨h31, h32⟩ (fun kt ot hc' => ?_)
      fun fg4 U ys e4 g4 u1 u2 hu => hk' fg4 U (Rw ++ ys) (fun h => get_app (hE h)) (FExt.trans hew e4)
        (hfw.trans g4) (u1.trans s1k) (u2.trans s2v) hu
    refine funTab0_builds (Y := T') hA1k hC2v hot
      (fun _ => Grows.compGroupsT (fun _ _ _ => Grows.compFromWithB _ _ _ _) _ _ _)
      ((Typed.funTNS (fun Us hU => Typed.compGroupsBody (fun _ _ _ hR hS hx =>
        (Typed.compFromWithB hR hS hx).mono fun _ _ => trivial) hU)
        (compGroupsBody_ns fun R S x _ _ _ _ h => Pushes.ns (Pushes.compFromWithB _ R S x) h)).mono fun _ _ => trivial)
      (fun kt' ot' h' => ?_)
      fun fg5 U ys5 _ _ _ u1 u2 hu => ⟨fg5, hc' fg5 U (Rw ++ ys5) (fun h => get_app h) u1 u2 hu⟩
    refine compGroupsT_builds hA1k hA1v hB2k hC2v (mapM_extends hE hR1) (mapM_extends hE hS1) (mapM_extends hEw hread)
      hot (fun _ _ _ => Grows.compFromWithB _ _ _ _)
      (fun _ _ _ _ hR hS hx => (Typed.compFromWithB hR hS hx).mono fun _ _ => trivial)
      ?_ fun fg5 U ys5 _ _ _ u1 u2 hu => ⟨fg5, h' fg5 U (Rw ++ ys5) (fun h => get_app h) u1 u2 hu⟩
    intro R2 S2 y1 y2 y3 y4 y5 y6 y7 y8 Rn2 _ a1 a2 a3 a4 hR2 hS2 hy2 kt2 ot2 hc2
    have hrt := BranchRuns.compGroupsT (R1 := R2) (S1 := S2) (x := (y1, y2, y3, y4, y5, y6, y7, y8))
      (fun _ _ z c1 c2 c3 c4 => Runs.compCutBlocksB (ColsOf.shape A hA1k (c1.trans a1))
        (ColsOf.shape B hA1v (c2.trans a2)) (ColsOf.shape B hB2k (c3.trans a3)) (ColsOf.shape C hC2v (c4.trans a4))
        Tab.blockRows z)
      (fun _ _ _ _ hR hS hy => Typed.compCutBlocksB hR hS hy)
      fun R S z _ _ _ _ h => Pushes.ns (Pushes.compCutBlocksB Tab.blockRows R S z) h
    have hre := BranchRuns.compGroupsT (R1 := R2) (S1 := S2) (x := (y1, y2, y3, y4, y5, y6, y7, y8))
      (fun R S z _ _ _ _ => Runs.compFromB R S z) (fun _ _ _ _ hR hS hy => Typed.compFromB hR hS hy)
      fun R S z _ _ _ _ h => Pushes.ns (Pushes.compFromB R S z) h
    exact compFromWithB_builds hc h63 A B C hP hRW hSW (ColsOf.shape A hA1k a1) (ColsOf.shape B hA1v a2)
      (ColsOf.shape B hB2k a3) (ColsOf.shape C hC2v a4) hR2 hS2 hy2 hT' hK hwn hlt (hpost _ hTo).1
      (fun _ => (hpost _ hTo).2) hbl hrt hre hot
      fun fg6 W Rn6 ext _ _ u1 u2 hu => ⟨fg6, hc2 fg6 W Rn6 ext (u1.trans a1) (u2.trans a4) hu⟩
  refine prefixB_rows_builds hx5 hx8 hy hlt ho2 ?_
  intro fg3 p0 l0 ys he3 hf3 ho3 hy63 hl0
  dsimp only
  refine litE fun l1 Q1 hl1 m1 => ?_
  refine Builds.bind1F (Free.call1 _ _) (addB_builds (m1 (get_app hx5)) hl1) fun a1 Q2 ha1 m2 => ?_
  refine litE fun l2 Q3 hl2 m3 => ?_
  refine Builds.bind1F (Free.call1 _ _) (divB_builds (m3 ha1) hl2) fun a2 Q4 ha2 m4 => ?_
  refine Builds.bind1F (Free.call1 _ _) (ltB_builds ha2 (m4 (m3 (m2 (m1 hl0))))) fun big Q5 hbig m5 => ?_
  have X5 : Extends Rn Q5 := fun h => m5 (m4 (m3 (m2 (m1 (get_app h)))))
  have he3' : ∃ x, fg3.1 = fg.1 ++ x := FExt.trans he2 he3
  -- the model's first test, `rowBits · T ≤ K + 1`, as the plan's `(K + 1) / rowBits < T` in `USize`
  have hbv : decide ((Kv + 1) / Tab.rowBits.toUSize < y.toUSize) = decide ¬ (Tab.rowBits * y ≤ Kv.toNat + 1) := by
    have hrb : Tab.rowBits.toUSize.toNat = 64 := by
      rw [Nat.toUSize, USize.toNat_ofNat', h64]; exact Nat.mod_eq_of_lt (by unfold Tab.rowBits; omega)
    have hk1 : (Kv + 1).toNat = Kv.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by rw [h64]; omega)
    simp only [decide_eq_decide, USize.lt_iff_toNat_lt, USize.toNat_div, hrb, hk1, htn y hy63,
      Nat.div_lt_iff_lt_mul (by omega : 0 < 64)]
    unfold Tab.rowBits; omega
  rw [hbv] at hbig
  have hdR : Runs (fun _ => True) (codeB R1.n R1.key >>= fun a => codeB S1.n S1.val >>= fun b =>
      bitsWinB bits l0 x5 a.1 b.1) :=
    (Runs.codeB _ _).bind fun _ _ => (Runs.codeB _ _).bind fun _ _ => Runs.bitsWinB hbits _ _ _ _
  have hdG : Grows (codeB R1.n R1.key >>= fun a => codeB S1.n S1.val >>= fun b => bitsWinB bits l0 x5 a.1 b.1) :=
    (Grows.codeB _ _).bind fun _ => (Grows.codeB _ _).bind fun _ => Grows.bitsWinB _ _ _ _ _
  by_cases hsm : Tab.rowBits * y ≤ Kv.toNat + 1
  · rw [if_pos hsm] at hm
    obtain ⟨t, ht, hm⟩ := except_bind_ok hm
    obtain rfl := Except.ok.inj hm
    dsimp only at hsel
    obtain rfl := Except.ok.inj hsel
    have hb5 : Q5[big]? = some (.bit false) := by simpa [hsm] using hbig
    obtain ⟨fg4, he4, hf4, ho4, hB4⟩ := andB_false_builds hb5 hdR hdG ho3
    refine Builds.bind1F (Free.andB _ _) hB4 fun win Q6 hwin m6 => ?_
    exact hElse fg4 Q6 win (FExt.trans he3' he4) (hf2.trans (hf3.trans hf4)) ho4 (fun h => m6 (X5 h)) hwin ht
  rw [if_neg hsm] at hm
  have hb5 : Q5[big]? = some (.bit true) := by simpa [hsm] using hbig
  obtain ⟨⟨kA', cA', dA'⟩, hcA, hm⟩ := except_bind_ok hm
  obtain ⟨⟨kC', cC', dC'⟩, hcC, hm⟩ := except_bind_ok hm
  dsimp only at hm
  unfold Vals.code at hcA hcC
  obtain ⟨esA, hesA, hcA⟩ := except_bind_ok hcA
  obtain ⟨⟨vsA, pA⟩, haA, hcA⟩ := except_bind_ok hcA
  obtain ⟨⟨kA, gA, fA⟩, hkA, hcA⟩ := except_bind_ok hcA
  obtain ⟨cA, hcA1, hcA⟩ := except_bind_ok hcA
  obtain ⟨dA, hdA, hcA⟩ := except_bind_ok hcA
  have hi3 := Except.ok.inj hcA
  simp only [Prod.mk.injEq] at hi3
  obtain ⟨rfl, rfl, rfl⟩ := hi3
  obtain ⟨esC, hesC, hcC⟩ := except_bind_ok hcC
  obtain ⟨⟨vsC, pC⟩, haC, hcC⟩ := except_bind_ok hcC
  obtain ⟨⟨kC, gC, fC⟩, hkC, hcC⟩ := except_bind_ok hcC
  obtain ⟨cC, hcC1, hcC⟩ := except_bind_ok hcC
  obtain ⟨dC, hdC, hcC⟩ := except_bind_ok hcC
  have hi4 := Except.ok.inj hcC
  simp only [Prod.mk.injEq] at hi4
  obtain ⟨rfl, rfl, rfl⟩ := hi4
  obtain ⟨zA, hzA, rA, hrA⟩ := hbp.2.2.1 esA vsA pA kA gA fA hesA haA hkA
  obtain ⟨zC, hzC, rC, hrC⟩ := hbp.2.2.2.1 esC vsC pC kC gC fC hesC haC hkC
  have hNR : R.n.toNat ≤ 2 ^ 63 := by have := hbp.1; omega
  have hNS : S.n.toNat ≤ 2 ^ 63 := by have := hbp.1; omega
  have hRe : R1.regs = R1.n :: (Cols.regs R1.key ++ Cols.regs R1.val) := by simp [TabB.regs, Cols.regs_append]
  have hSe : S1.regs = S1.n :: (Cols.regs S1.key ++ Cols.regs S1.val) := by simp [TabB.regs, Cols.regs_append]
  have hR1' := hR1
  have hS1' := hS1
  rw [hRe] at hR1'
  rw [hSe] at hS1'
  obtain ⟨hRn, hR1'⟩ := mapM_get_cons hR1'
  obtain ⟨hSn, hS1'⟩ := mapM_get_cons hS1'
  obtain ⟨hRk', -⟩ := mapM_split (ColsOf.regs_length hA1k R.key) hR1'
  obtain ⟨-, hSv'⟩ := mapM_split (ColsOf.regs_length hB2k S.key) hS1'
  have X5' : Extends rs' Q5 := fun h => X5 (hext h)
  -- `andB`'s second operand: the two codes, then `bitsWinB` of the five counts
  have hD : ∃ fg5, Builds abiOf fg3 fg5 ((codeB R1.n R1.key >>= fun a => codeB S1.n S1.val >>= fun b =>
      bitsWinB bits l0 x5 a.1 b.1) >>= fun r => pure #[r]) Q5
      #[.bit (Tab.bitsWin bits y Kv.toNat kA.toUSize.toNat kC.toUSize.toNat)] := by
    simp only [bind_assoc]
    refine codeB_builds A (x := R.key) (cs := R1.key) (L := Cols.regs R1.key) (n := R1.n) hA1k (regsOf_eq _)
      (mapM_extends X5' hRk') (X5' hRn) hesA hNR haA hkA hzA hrA hcA1 hdA ho3 ?_
    intro fg6 Q6 a6 b6 e6 _ _ ho6 m6 hr6
    obtain ⟨hka6, -⟩ := mapM_get_cons hr6
    dsimp only
    refine codeB_builds C (x := S.val) (cs := S1.val) (L := Cols.regs S1.val) (n := S1.n) hC2v (regsOf_eq _)
      (mapM_extends (fun h => m6 (X5' h)) hSv') (m6 (X5' hSn)) hesC hNS haC hkC hzC hrC hcC1 hdC ho6 ?_
    intro fg7 Q7 a7 b7 e7 _ _ _ m7 hr7
    obtain ⟨hkc7, -⟩ := mapM_get_cons hr7
    dsimp only
    have hwb := bitsWinB_builds (fg := fg7) (bits := bits) (m7 (m6 (m5 (m4 (m3 (m2 (m1 hl0)))))))
      (m7 (m6 (X5 hx5))) (m7 hka6) hkc7 hbits h64
    rw [htn y hy63] at hwb
    exact ⟨fg7, hwb⟩
  obtain ⟨fg5, hD⟩ := hD
  have ho5 : Ordered fg5.1 := Builds.ordered hD (hdG.bind fun _ => Grows.pure _) ho3
  have he5 : ∃ x, fg5.1 = fg.1 ++ x := FExt.trans he3' hD.1
  have hf5 : GExt fg.2 fg5.2 := hf2.trans (hf3.trans hD.2.1)
  refine Builds.bind1F (Free.andB _ _) (andB_buildsG hb5 hD) fun win Q6 hwin m6 => ?_
  by_cases hwn2 : Tab.bitsWin bits y Kv.toNat kA.toUSize.toNat kC.toUSize.toNat = true
  · rw [if_pos hwn2] at hm
    obtain ⟨⟨ka, kc, o, ra, rc⟩, hmm, hm⟩ := except_bind_ok hm
    obtain rfl := Except.ok.inj hm
    dsimp only at hsel
    have hcb : R.compBits S = .ok T' := by unfold Tab.compBits; rw [hmm]; exact hsel
    rw [hwn2] at hwin
    refine iteT_true_builds (T := T') hA1k hC2v hwin (fun kt ot hc' => ?_)
      (fun fg1 _ _ => BranchRuns.compGroupsT (R1 := R1) (S1 := S1) (x := (x1, x2, x3, x4, x5, x6, x7, x8))
        (fun _ _ z c1 c2 c3 c4 => Runs.compFromWithB (ColsOf.shape A hA1k c1) (ColsOf.shape B hA1v c2)
          (ColsOf.shape B hB2k c3) (ColsOf.shape C hC2v c4) Tab.blockRows z)
        (fun _ _ _ _ hR hS hy => Typed.compFromWithB hR hS hy)
        (fun R S z _ _ _ _ h => Pushes.ns (Pushes.compFromWithB _ R S z) h) win Q6.size fg1)
      fun fg4 U ys4 e4 g4 u1 u2 hu => hk' fg4 U (Q6 ++ ys4) (fun h => get_app (m6 (X5' h))) (FExt.trans he5 e4)
        (hf5.trans g4) (u1.trans s1k) (u2.trans s2v) hu
    refine funTab0_builds (Y := T') hA1k hC2v ho5 (fun _ => Grows.compBitsB _ _)
      (Typed.compBitsB.mono fun _ _ => trivial) (fun kt' ot' h' => ?_)
      fun fg7 U ys7 _ _ _ u1 u2 hu => ⟨fg7, hc' fg7 U (Q6 ++ ys7) (fun h => get_app h) u1 u2 hu⟩
    exact compBitsB_builds hT h63 hA1k hA1v hB2k hC2v (mapM_extends (fun h => m6 (X5' h)) hR1)
      (mapM_extends (fun h => m6 (X5' h)) hS1) hcb hbp ho5
      fun fg7 W ys7 _ _ _ u1 u2 hu => ⟨fg7, h' fg7 W (Q6 ++ ys7) (fun h => get_app h) u1 u2 hu⟩
  rw [if_neg hwn2] at hm
  obtain ⟨t, ht, hm⟩ := except_bind_ok hm
  obtain rfl := Except.ok.inj hm
  dsimp only at hsel
  obtain rfl := Except.ok.inj hsel
  rw [Bool.not_eq_true] at hwn2
  rw [hwn2] at hwin
  exact hElse fg5 Q6 win he5 hf5 ho5 (fun h => m6 (X5 h)) hwin ht

end Rel.Lang.Plan
