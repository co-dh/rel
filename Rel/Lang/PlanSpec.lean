module

public import Rel.Run.Lang.EmitC
public import Rel.KernelSpec.SeenCount

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # A builder's plan means its def (`doc/rel-native-design.md` §13, stage 1b)

`Builds abi I fg fg' b rs out`: `b`, built while the plan's functions and globals grow from `fg` to `fg'`, appends
instructions which, run after the registers `rs` under any meaning of `fg'` (`Env`), answer `out`. One lemma per
builder primitive — `emit1` (so `lit`), `emit` (so `call`, `apply`), `ite`, `defFun`, `global` — and one per
instruction run (`runI_call`, `runI_apply`) say what each does; a builder's theorem is a rewrite through them, never
an unfolding of `runB`. -/

namespace Rel.Lang.Plan

open Tab Rel.Kernel

/-! ### Reading registers -/

/-- `Except`'s bind on a success, which `simp` does not reduce by itself. -/
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- What `emit` appends: `i`, defining the next `nres` registers. -/
theorem emit_run (i : Instr) (nres : Nat) (is : Array Instr) (n : Nat) (fg : Array Fun × Array Fun × Pre) :
    (emit i nres).run (is, n, fg) = .ok ((List.range' n nres).toArray, is.push i, n + nres, fg) := rfl

theorem reg_of {rs : Array Val} {a : Nat} {v : Val} (h : rs[a]? = some v) (who : String) :
    reg rs who a = .ok v := by unfold reg; rw [h]; rfl

theorem mapM_ok_length {α β : Type} {f : α → Except String β} :
    ∀ (l : List α) {bs : List β}, l.mapM f = .ok bs → bs.length = l.length
  | [], bs, h => by rw [List.mapM_nil] at h; injection h with h; subst h; rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      cases hl : l.mapM f with
      | error e => rw [ha, hl] at h; cases h
      | ok cs => rw [ha, hl] at h; injection h with h; subst h; simp [mapM_ok_length l hl]

theorem mapM_ok_size {α β : Type} {f : α → Except String β} {as : Array α} {bs : Array β}
    (h : as.mapM f = .ok bs) : bs.size = as.size := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : as.toList.mapM f with
  | error e => rw [hl] at h; cases h
  | ok cs => rw [hl] at h; injection h with h; subst h; simp [mapM_ok_length _ hl]

/-- The registers `xs` defined after `rs`, read back by their numbers. -/
theorem mapM_reg_range (rs xs : Array Val) (who : String) :
    (List.range' rs.size xs.size).toArray.mapM (reg (rs ++ xs) who) = .ok xs := by
  have key : ∀ (l : List Val) k, (∀ i (h : i < l.length), (rs ++ xs)[k + i]? = some l[i]) →
      (List.range' k l.length).mapM (reg (rs ++ xs) who) = .ok l := by
    intro l; induction l with
    | nil => intro k _; rfl
    | cons a l ih =>
      intro k h
      have h0 : (rs ++ xs)[k]? = some a := by simpa using h 0 (by simp)
      have h1 : ∀ i (hi : i < l.length), (rs ++ xs)[k + 1 + i]? = some l[i] := fun i hi => by
        rw [show k + 1 + i = k + (i + 1) by omega]; simpa using h (i + 1) (by simp; omega)
      rw [List.length_cons, List.range'_succ, List.mapM_cons, reg_of h0, ih (k + 1) h1]; rfl
  rw [List.mapM_toArray, ← Array.length_toList (xs := xs), key xs.toList rs.size ?_]
  · rfl
  · intro i h; rw [Array.getElem?_append_right (by omega)]; simp

/-! ### What the plan's functions and globals mean -/

/-- An invariant of the build state that appending functions keeps (`funB` appends and leaves the globals). -/
class FunsClosed (I : Array Fun × Array Fun → Prop) : Prop where
  funs : ∀ {F G : Array Fun} (a : Array Fun), I (F, G) → I (F ++ a, G)

instance : FunsClosed fun _ => True := ⟨fun _ _ => trivial⟩

/-- The functions and globals `fg` grow to `fg'`: every slot of `fg.2` is empty (no `res` and no failure, as the
    `default` that `shareB` fills below a higher slot) or kept, and the invariant `I` of the state is kept. An append,
    which `Builds` of a function does, is the case that keeps every slot. -/
def GExt (I : Array Fun × Array Fun → Prop) (fg fg' : Array Fun × Array Fun) : Prop :=
  fg.2.size ≤ fg'.2.size ∧
    (∀ i (h : i < fg.2.size), (fg.2[i].res = #[] ∧ fg.2[i].failure? = none) ∨ fg'.2[i]? = some fg.2[i]) ∧
    (I fg → I fg')

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

theorem GExt.refl (fg : Array Fun × Array Fun) : GExt I fg fg := ⟨Nat.le_refl _, fun i h => Or.inr (by simp [h]), id⟩

theorem GExt.trans {fg fg' fg'' : Array Fun × Array Fun} (h : GExt I fg fg') (h' : GExt I fg' fg'') :
    GExt I fg fg'' :=
  ⟨Nat.le_trans h.1 h'.1, fun i hi => by
    rcases h.2.1 i hi with e | e
    · exact Or.inl e
    · have hi' : i < fg'.2.size := by
        rcases Nat.lt_or_ge i fg'.2.size with h1 | h1
        · exact h1
        · rw [Array.getElem?_eq_none h1] at e; cases e
      have e2 : fg'.2[i] = fg.2[i] := Option.some.inj ((Array.getElem?_eq_getElem hi').symm.trans e)
      rcases h'.2.1 i hi' with e' | e'
      · exact Or.inl (e2 ▸ e')
      · exact Or.inr (e2 ▸ e'), h'.2.2 ∘ h.2.2⟩

/-- The functions grow, the globals stay: `funB`'s step. -/
theorem GExt.funs {fg fg' : Array Fun × Array Fun} (hf : ∃ a, fg'.1 = fg.1 ++ a)
    (hg : fg'.2 = fg.2) : GExt I fg fg' := by
  obtain ⟨F, G⟩ := fg; obtain ⟨F', G'⟩ := fg'; obtain ⟨a, ha⟩ := hf
  simp only at ha hg; subst ha hg
  exact ⟨Nat.le_refl _, fun i h => Or.inr (by simp [h]), FunsClosed.funs a⟩

/-- `fs` means the functions `F`: each entry is its function's meaning over the entries before it, as `sems` makes. -/
def FEnv (abi : String → Option Kernel) (fs : Array Sem) (F : Array Fun) : Prop :=
  ∀ i (h : i < F.size), fs[i]? = some (F[i].sem abi (fs.extract 0 i))

/-- `fs`, `gs` mean the functions and globals `fg`: a built global (nonempty `res`) holds what its body answers,
    writing nothing, under some meaning of the functions — any, as a built body answers the same under each. An unbuilt
    slot (empty `res`, the filler below a higher slot) constrains nothing. -/
def Env (abi : String → Option Kernel) (fs : Array Sem) (gs : Array (Array Val)) (fg : Array Fun × Array Fun) :
    Prop :=
  FEnv abi fs fg.1 ∧ ∀ i (h : i < fg.2.size), fg.2[i].res ≠ #[] → ∃ v, gs[i]? = some v ∧
    ∃ fs', FEnv abi fs' fg.1 ∧ ∀ ws, fg.2[i].sem abi fs' (gs.extract 0 i) #[] ws = .ok (v, ws)

variable {abi : String → Option Kernel}

theorem FEnv.mono {fs : Array Sem} {F a : Array Fun} (h : FEnv abi fs (F ++ a)) : FEnv abi fs F := fun i hi => by
  have := h i (by simp; omega); rwa [Array.getElem_append_left hi] at this

/-- A function's meaning reads only the entries before it, so a prefix of `fs` means a prefix of the functions. -/
theorem FEnv.extract {fs : Array Sem} {F a : Array Fun} (h : FEnv abi fs (F ++ a)) :
    FEnv abi (fs.extract 0 F.size) F := fun i hi => by
  have h1 := h i (by simp; omega)
  have hs : i < fs.size := by
    rcases Nat.lt_or_ge i fs.size with hs | hs
    · exact hs
    · rw [Array.getElem?_eq_none hs] at h1; cases h1
  rw [Array.getElem_append_left hi] at h1
  rw [Array.getElem?_extract, if_pos (by simp; omega), Array.extract_extract]
  simpa [Nat.min_eq_left (Nat.le_of_lt hi)] using h1

/-- A prefix of the functions and the globals `G` (grown to `G'`), under any meaning `fs'` of those functions and
    globals `gs'` agreeing with `gs` on the first `m` slots, of which every built slot of `G` is one. -/
theorem Env.restrict {fs fs' : Array Sem} {gs gs' : Array (Array Val)} {F a F0 F0' G G' : Array Fun}
    (h : Env abi fs gs (F ++ a, G')) (hG : GExt I (F0, G) (F0', G')) (hf : FEnv abi fs' F) (m : Nat)
    (hm : ∀ i (h : i < G.size), m ≤ i → G[i].res = #[]) (hg : gs'.extract 0 m = gs.extract 0 m) :
    Env abi fs' gs' (F, G) := by
  refine ⟨hf, fun i hi hne => ?_⟩
  simp only at hi hne
  have hi' : i < G'.size := Nat.lt_of_lt_of_le hi hG.1
  have hG1 : G'[i] = G[i] := by
    rcases hG.2.1 i hi with e | e
    · exact absurd e.1 hne
    · exact Option.some.inj ((Array.getElem?_eq_getElem hi').symm.trans e)
  have him : i < m := (Nat.lt_or_ge i m).resolve_right fun hc => hne (hm i hi hc)
  obtain ⟨v, hv, fs'', h1, h2⟩ := h.2 i hi' (by simpa only [hG1] using hne)
  have ex : ∀ x : Array (Array Val), (x.extract 0 m)[i]? = x[i]? := fun x => by
    rw [Array.getElem?_extract]; split
    · simp
    · rw [Array.getElem?_eq_none (by omega)]
  have e1 : gs'[i]? = gs[i]? := by rw [← ex gs', hg, ex gs]
  have e2 : gs'.extract 0 i = gs.extract 0 i := by
    have := congrArg (·.extract 0 i) hg; simpa [Array.extract_extract, Nat.min_eq_left (Nat.le_of_lt him)] using this
  refine ⟨v, e1.trans hv, fs'', FEnv.mono h1, fun ws => ?_⟩
  rw [e2]; simpa only [hG1] using h2 ws

theorem Env.mono {fs : Array Sem} {gs : Array (Array Val)} {fg fg' : Array Fun × Array Fun}
    (h1 : ∃ a, fg'.1 = fg.1 ++ a) (h2 : GExt I fg fg') (h : Env abi fs gs fg') : Env abi fs gs fg := by
  obtain ⟨F, G⟩ := fg; obtain ⟨F', G'⟩ := fg'
  obtain ⟨a, rfl⟩ := h1
  exact h.restrict h2 (FEnv.mono h.1) G.size (fun i hi hm => absurd hi (by omega)) rfl

/-! ### The primitives -/

/-- `Builds` after the one block `is`: all a function body needs (`funB` builds it after `#[]`). -/
def BuildsAt (abi : String → Option Kernel) (fg fg' : Array Fun × Array Fun) (b : Bld (Array Nat)) (rs out : Array Val)
    (is : Array Instr) : Prop :=
  ∃ js xs r, b.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok (r, is ++ js, (rs ++ xs).size, fg'.1, fg'.2, fun _ => Pure.pure none) ∧
    (∀ fs gs, Env abi fs gs fg' → ∀ ws, runB abi fs gs js.toList rs ws = .ok (rs ++ xs, ws)) ∧
    ∀ who, r.mapM (reg (rs ++ xs) who) = .ok out

/-- `b`, built after the registers `rs` while the functions and globals grow from `fg` to `fg'`, appends
    instructions which, run after `rs` and any writes under any meaning of `fg'`, define the registers `xs` and write
    nothing, and answers registers holding `out`. -/
def Builds (abi : String → Option Kernel) (I : Array Fun × Array Fun → Prop) (fg fg' : Array Fun × Array Fun) (b : Bld (Array Nat))
    (rs out : Array Val) : Prop :=
  (∃ a, fg'.1 = fg.1 ++ a) ∧ GExt I fg fg' ∧ ∀ is, BuildsAt abi fg fg' b rs out is

variable {fs : Array Sem} {gs : Array (Array Val)}

/-- A kernel call: its arguments read, its pure answer appended. -/
theorem runI_call {sym : String} {as : Array Nat} {k : Kernel} {f : Array Val → Except String (Array Val)}
    {vs out rs : Array Val} {ws : Writes} (hk : abi sym = some k) (hf : k.run = .inl f)
    (ha : as.mapM (reg rs sym) = .ok vs) (ho : f vs = .ok out) (hs : out.size = k.res.size) :
    runI abi fs gs (.call sym as) rs ws = .ok (rs ++ out, ws) := by
  simp [runI, hk, hf, ha, ho, hs, ok_bind, pure, Except.pure]

/-- A function application: its arguments read, its answer appended. -/
theorem runI_apply {f : Nat} {as : Array Nat} {g : Sem} {vs out rs : Array Val} {ws : Writes}
    (hf : fs[f]? = some g) (ha : as.mapM (reg rs s!"apply f{f}") = .ok vs) (ho : g gs vs ws = .ok (out, ws)) :
    runI abi fs gs (.apply f as) rs ws = .ok (rs ++ out, ws) := by
  simp [runI, hf, ha, ho, ok_bind, pure, Except.pure]

/-- Nothing built: `r` read. -/
theorem Builds.pure {fg : Array Fun × Array Fun} {r : Array Nat} {rs out : Array Val}
    (hm : ∀ who, r.mapM (reg rs who) = .ok out) : Builds abi I fg fg (Pure.pure r) rs out :=
  ⟨⟨#[], by simp⟩, GExt.refl _, fun is => ⟨#[], #[], r, by simp only [Array.append_empty]; rfl,
    fun _ _ _ ws => by rw [Array.append_empty]; rfl, by simpa using hm⟩⟩

/-- One register defined by `i`, then `k` on it. `lit v` is `emit1 (.lit v)`. -/
theorem Builds.emit1 {fg fg' : Array Fun × Array Fun} {i : Instr} {v : Val} {k : Nat → Bld (Array Nat)}
    {rs out : Array Val} (hi : ∀ fs gs, Env abi fs gs fg' → ∀ ws, runI abi fs gs i rs ws = .ok (rs.push v, ws))
    (hk : Builds abi I fg fg' (k rs.size) (rs.push v) out) : Builds abi I fg fg' (Plan.emit1 i >>= k) rs out := by
  obtain ⟨h1, h2, hk⟩ := hk
  refine ⟨h1, h2, fun is => ?_⟩
  obtain ⟨js, xs, r, hr, hb, hm⟩ := hk (is.push i)
  refine ⟨#[i] ++ js, #[v] ++ xs, r, ?_, fun fs gs hE ws => ?_, fun who => ?_⟩
  · show (k rs.size).run (is.push i, rs.size + 1, fg.1, fg.2, fun _ => Pure.pure none) = _
    rw [← Array.size_push (xs := rs) v, hr]; simp [← Array.append_assoc]
  · rw [Array.toList_append, show (#[i] : Array Instr).toList = [i] from rfl, List.singleton_append,
      runB.eq_2, hi fs gs hE]
    exact (hb fs gs hE ws).trans (by simp [← Array.append_assoc])
  · simpa [← Array.append_assoc] using hm who

/-- An instruction defining `o`, then `k` on its registers. `call`, `apply` are `emit`s. -/
theorem Builds.emit_bind {fg fg' : Array Fun × Array Fun} {i : Instr} {o : Array Val} {k : Array Nat → Bld (Array Nat)}
    {rs out : Array Val} (hi : ∀ fs gs, Env abi fs gs fg' → ∀ ws, runI abi fs gs i rs ws = .ok (rs ++ o, ws))
    (hk : Builds abi I fg fg' (k (List.range' rs.size o.size).toArray) (rs ++ o) out) :
    Builds abi I fg fg' (Plan.emit i o.size >>= k) rs out := by
  obtain ⟨h1, h2, hk⟩ := hk
  refine ⟨h1, h2, fun is => ?_⟩
  obtain ⟨js, xs, r, hr, hb, hm⟩ := hk (is.push i)
  refine ⟨#[i] ++ js, o ++ xs, r, ?_, fun fs gs hE ws => ?_, fun who => ?_⟩
  · show (k _).run (is.push i, rs.size + o.size, fg.1, fg.2, fun _ => Pure.pure none) = _
    rw [show rs.size + o.size = (rs ++ o).size by simp, hr]; simp [← Array.append_assoc]
  · rw [Array.toList_append, show (#[i] : Array Instr).toList = [i] from rfl, List.singleton_append,
      runB.eq_2, hi fs gs hE]
    exact (hb fs gs hE ws).trans (by simp [← Array.append_assoc])
  · simpa [← Array.append_assoc] using hm who

/-- An instruction defining `out`, last. -/
theorem Builds.emit {fg : Array Fun × Array Fun} {i : Instr} {nres : Nat} {rs out : Array Val}
    (hi : ∀ fs gs, Env abi fs gs fg → ∀ ws, runI abi fs gs i rs ws = .ok (rs ++ out, ws)) (hn : out.size = nres) :
    Builds abi I fg fg (Plan.emit i nres) rs out := by
  subst hn
  have := Builds.emit_bind (I := I) (k := Pure.pure) hi (Builds.pure (mapM_reg_range rs out))
  rwa [bind_pure] at this

/-- `apply` of an earlier function (`f < fs.size`, the check it makes) is the `emit` of the instruction. -/
theorem apply_run {f : Nat} {as : Array Nat} {nres m : Nat} {is : Array Instr} {fs gs : Array Fun} {pre : Pre}
    (hf : f < fs.size) :
    (Plan.apply f as nres).run (is, m, fs, gs, pre) = (Plan.emit (.apply f as) nres).run (is, m, fs, gs, pre) := by
  simp [Plan.apply, StateT.run_bind, StateT.run_get, hf]

/-- Builders agreeing at the states `Builds` runs them from build alike. -/
theorem Builds.congr {fg fg' : Array Fun × Array Fun} {b b' : Bld (Array Nat)} {rs out : Array Val}
    (h : ∀ is, b.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) =
      b'.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none))
    (hb : Builds abi I fg fg' b' rs out) : Builds abi I fg fg' b rs out := by
  obtain ⟨h1, h2, hk⟩ := hb
  refine ⟨h1, h2, fun is => ?_⟩
  obtain ⟨js, xs, r, hr, rest⟩ := hk is
  exact ⟨js, xs, r, by rw [h]; exact hr, rest⟩

/-- `apply f(as)` of the earlier function `f` answering `o` on the arguments `vs`, then `k` on its registers. -/
theorem Builds.apply {fg fg' : Array Fun × Array Fun} {f : Nat} {as : Array Nat} {vs o : Array Val}
    {k : Array Nat → Bld (Array Nat)} {rs out : Array Val} (hlt : f < fg.1.size)
    (hf : ∀ fs gs, Env abi fs gs fg' → ∀ ws, ∃ g, fs[f]? = some g ∧ g gs vs ws = .ok (o, ws))
    (ha : as.mapM (reg rs s!"apply f{f}") = .ok vs)
    (hk : Builds abi I fg fg' (k (List.range' rs.size o.size).toArray) (rs ++ o) out) :
    Builds abi I fg fg' (Plan.apply f as o.size >>= k) rs out :=
  Builds.congr (fun is => by simp only [StateT.run_bind, apply_run (as := as) (nres := o.size) hlt])
    (Builds.emit_bind (fun fs gs hE ws => let ⟨_, hg, ho⟩ := hf fs gs hE ws; runI_apply hg ha ho) hk)

/-- `if c then t else e`: the branch the bit in `c` names; the other must build, as many registers wide. -/
theorem Builds.ite {fg fg1 fg2 : Array Fun × Array Fun} {c : Nat} {bt : Bool} {t e : Bld (Array Nat)}
    {rs ot oe : Array Val} (hc : rs[c]? = some (.bit bt)) (ht : Builds abi I fg fg1 t rs ot)
    (he : Builds abi I fg1 fg2 e rs oe) (hs : ot.size = oe.size) :
    Builds abi I fg fg2 (Plan.ite c t e) rs (if bt then ot else oe) := by
  obtain ⟨⟨a1, ha1⟩, hb1, ht⟩ := ht
  obtain ⟨⟨a2, ha2⟩, hb2, he⟩ := he
  obtain ⟨jt, xt, rt, hrt, hbt, hmt⟩ := ht #[]
  obtain ⟨je, xe, re, hre, hbe, hme⟩ := he #[]
  have st : ot.size = rt.size := mapM_ok_size (hmt "")
  have se : oe.size = re.size := mapM_ok_size (hme "")
  have ho : (if bt then ot else oe).size = rt.size := by cases bt <;> simp <;> omega
  refine ⟨⟨a1 ++ a2, by rw [ha2, ha1, Array.append_assoc]⟩, hb1.trans hb2,
    fun is => ⟨#[.ite c jt.toList rt je.toList re], if bt then ot else oe, (List.range' rs.size rt.size).toArray,
    ?_, fun fs gs hE ws => ?_, fun who => ho ▸ mapM_reg_range rs _ who⟩⟩
  · have hrs : rt.size = re.size := by omega
    simp only [Plan.ite, block, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self, hrt, hre,
      ok_bind, pure_bind, bind_assoc]
    simp [hrs, emit_run, ho]
  · have hE1 : Env abi fs gs fg1 := Env.mono ⟨a2, ha2⟩ hb2 hE
    rw [show (#[Instr.ite c jt.toList rt je.toList re] : Array Instr).toList = [.ite c jt.toList rt je.toList re]
      from rfl, runB.eq_2]
    cases bt <;> simp [runI, reg_of hc, hbt fs gs hE1, hbe fs gs hE, hmt, hme, runB.eq_1, ok_bind,
      Functor.map, Except.map]

/-- `defFun ps b`, then `k` on its number. `Q pv o` says what the function answers: `o` on the parameters `pv`;
    `pv₀` is one such, from which the body is built. `k` may apply the function at any later table. -/
theorem Builds.defFun {fg fg1 fg' : Array Fun × Array Fun} {ps : Array Ty} {b : Array Nat → Bld (Array Nat)}
    {k : Nat → Bld (Array Nat)} {Q : Array Val → Array Val → Prop} {pv₀ o₀ rs out : Array Val}
    (hq : ∀ pv o, Q pv o → pv.size = ps.size) (h₀ : Q pv₀ o₀)
    (hb : ∀ pv o, Q pv o → Builds abi I fg fg1 (b (List.range ps.size).toArray) pv o)
    (hk : ∀ F : Fun, (∀ fs gs F' G', (∃ a, F' = fg1.1.push F ++ a) → GExt I (fg1.1.push F, fg1.2) (F', G') →
        Env abi fs gs (F', G') → ∀ pv o ws, Q pv o → ∃ g, fs[fg1.1.size]? = some g ∧ g gs pv ws = .ok (o, ws)) →
      Builds abi I (fg1.1.push F, fg1.2) fg' (k fg1.1.size) rs out) :
    Builds abi I fg fg' (Plan.defFun ps b >>= k) rs out := by
  obtain ⟨F0, G0⟩ := fg; obtain ⟨F1, G1⟩ := fg1
  obtain ⟨⟨a1, ha1⟩, hb1, hb₀⟩ := hb pv₀ o₀ h₀
  obtain ⟨body, xs₀, r, hrun, -, -⟩ := hb₀ #[]
  rw [hq _ _ h₀, Array.empty_append] at hrun
  have hF : ∀ fs gs F' G', (∃ a, F' = F1.push ⟨ps, body.toList, r⟩ ++ a) → GExt I (F1.push ⟨ps, body.toList, r⟩, G1) (F', G') →
      Env abi fs gs (F', G') → ∀ pv o ws, Q pv o → ∃ g, fs[F1.size]? = some g ∧ g gs pv ws = .ok (o, ws) := by
    rintro fs gs F' G' ⟨a, rfl⟩ hG hE pv o ws hpo
    rw [Array.push_eq_append, Array.append_assoc] at hE
    refine ⟨Fun.sem abi (fs.extract 0 F1.size) ⟨ps, body.toList, r⟩, by simpa using hE.1 F1.size (by simp; omega), ?_⟩
    obtain ⟨-, -, h⟩ := hb pv o hpo
    obtain ⟨js, xs, r', hr', hrun', hm'⟩ := h #[]
    rw [hq _ _ hpo, Array.empty_append, hrun] at hr'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl, -⟩ := hr'
    have hE' : Env abi (fs.extract 0 F1.size) gs (F1, G1) := hE.restrict hG (FEnv.extract hE.1) G1.size (fun i hi hm => absurd hi (by omega)) rfl
    simp [Fun.sem, hrun' _ gs hE' ws, hm' "result", ok_bind, Functor.map, Except.map]
  obtain ⟨⟨a2, ha2⟩, hb2, hk₀⟩ := hk _ hF
  refine ⟨⟨a1 ++ #[⟨ps, body.toList, r⟩] ++ a2, ?_⟩, (hb1.trans (GExt.funs (fg' := (F1.push ⟨ps, body.toList, r⟩, G1)) ⟨_, Array.push_eq_append⟩ rfl)).trans hb2, fun is => ?_⟩
  · rw [ha2]; simp only at ha1 ⊢; subst ha1; simp only [Array.push_eq_append, Array.append_assoc]
  obtain ⟨js, xs, r2, hr2, hbk, hm2⟩ := hk₀ is
  refine ⟨js, xs, r2, ?_, hbk, hm2⟩
  simp only [Plan.defFun, StateT.run_bind, StateT.run_get, StateT.run_set, liftM, StateT.run_monadLift,
    monadLift_self, pure_bind, bind_assoc, hrun, ok_bind]
  exact hr2


/-- A block of two parts runs as the first, then the second on what it left. -/
theorem runB_append (l1 l2 : List Instr) (rs : Array Val) (ws : Writes) :
    runB abi fs gs (l1 ++ l2) rs ws = (runB abi fs gs l1 rs ws >>= fun p => runB abi fs gs l2 p.1 p.2) := by
  induction l1 generalizing rs ws with
  | nil => rfl
  | cons i l ih =>
    rw [List.cons_append, runB.eq_2, runB.eq_2]
    cases runI abi fs gs i rs ws with
    | error e => rfl
    | ok p => exact ih p.1 p.2

/-- `b`, then `k` on its registers: `k` built after whatever `b` defined, holding `b`'s answer at `b`'s
    registers. -/
theorem Builds.bind {fg fg1 fg' : Array Fun × Array Fun} {b : Bld (Array Nat)} {k : Array Nat → Bld (Array Nat)}
    {rs o out : Array Val} (hb : Builds abi I fg fg1 b rs o)
    (hk : ∀ r xs, (∀ who, r.mapM (reg (rs ++ xs) who) = .ok o) → Builds abi I fg1 fg' (k r) (rs ++ xs) out) :
    Builds abi I fg fg' (b >>= k) rs out := by
  obtain ⟨⟨a1, ha1⟩, hb1, hb⟩ := hb
  obtain ⟨_, xs0, r0, -, -, hm0⟩ := hb #[]
  obtain ⟨⟨a2, ha2⟩, hb2, -⟩ := hk r0 xs0 hm0
  refine ⟨⟨a1 ++ a2, by rw [ha2, ha1, Array.append_assoc]⟩, hb1.trans hb2,
    fun is => ?_⟩
  obtain ⟨js, xs, r, hr, hs, hm⟩ := hb is
  obtain ⟨-, -, hk'⟩ := hk r xs hm
  obtain ⟨js2, xs2, r2, hr2, hs2, hm2⟩ := hk' (is ++ js)
  refine ⟨js ++ js2, xs ++ xs2, r2, ?_, fun fs gs hE ws => ?_, fun who => by simpa [Array.append_assoc] using hm2 who⟩
  · simp only [StateT.run_bind, hr, ok_bind]; simpa [Array.append_assoc] using hr2
  · rw [Array.toList_append, runB_append, hs fs gs (Env.mono ⟨a2, ha2⟩ hb2 hE) ws, ok_bind]
    simpa [Array.append_assoc] using hs2 fs gs hE ws


/-- `guard c` with the bit in `c` set defines no register: `k` runs after the registers so far. -/
theorem Builds.guard {fg fg' : Array Fun × Array Fun} {c : Nat} {msg : String} {as : Array Nat} {k : Bld (Array Nat)}
    {rs out : Array Val} (hc : rs[c]? = some (.bit true)) (hk : Builds abi I fg fg' k rs out) :
    Builds abi I fg fg' (Plan.guard c msg as >>= fun _ => k) rs out := by
  have e : (Plan.guard c msg as >>= fun _ => k) =
      (Plan.emit (.ite c [] #[] [.fail msg as] #[]) (#[] : Array Val).size >>= fun _ => k) := by
    funext st; rfl
  rw [e]
  refine Builds.emit_bind (fun _ _ _ ws => ?_) (by simpa using hk)
  simp only [runI, reg_of hc, ok_bind, runB.eq_1]
  simp; rfl

/-! ### Straight-line builders -/

/-- A one-register kernel call: its arguments read, its one answer pushed. -/
theorem runI_call1 {k : Kernel} {f : Array Val → Except String (Array Val)} {as : Array Nat} {vs rs : Array Val}
    {v : Val} {ws : Writes} (hk : abi k.sym = some k) (hf : k.run = .inl f) (ha : as.mapM (reg rs k.sym) = .ok vs)
    (ho : f vs = .ok #[v]) (hs : k.res.size = 1) : runI abi fs gs (.call k.sym as) rs ws = .ok (rs.push v, ws) := by
  rw [Array.push_eq_append]; exact runI_call hk hf ha ho (by simp [hs])

/-- `call1 k as`, then the rest: the kernel `k` of the ABI answers one register from the registers `as` read. -/
theorem Builds.call1 {fg fg' : Array Fun × Array Fun} {k : Kernel} {f : Array Val → Except String (Array Val)}
    {as : Array Nat} {vs rs out : Array Val} {v : Val} {c : Nat → Bld (Array Nat)} (hk : abiOf k.sym = some k)
    (hf : k.run = .inl f) (ha : as.mapM (reg rs k.sym) = .ok vs) (ho : f vs = .ok #[v]) (hs : k.res.size = 1)
    (hc : Builds abiOf I fg fg' (c rs.size) (rs.push v) out) : Builds abiOf I fg fg' (Plan.call1 k as >>= c) rs out := by
  rw [show Plan.call1 k as = Plan.emit1 (.call k.sym as) by simp [Plan.call1, hs]]
  exact Builds.emit1 (fun _ _ _ _ => runI_call1 hk hf ha ho hs) hc

/-- `lit x`, then the rest: the literal is pushed. -/
theorem Builds.lit {fg fg' : Array Fun × Array Fun} {x : Val} {rs out : Array Val} {c : Nat → Bld (Array Nat)}
    (hc : Builds abi I fg fg' (c rs.size) (rs.push x) out) : Builds abi I fg fg' (Plan.lit x >>= c) rs out :=
  Builds.emit1 (fun _ _ _ _ => rfl) hc

/-- The registers `as` read from concrete registers: each a literal index into a known array. -/
macro "reads" : tactic => `(tactic| (rw [List.mapM_toArray]; simp only [List.mapM_cons, List.mapM_nil]; rfl))

/-- One step of a straight-line builder: an `if` of the builder, a literal, a kernel call of one result, or the
answer. Each lemma is matched by its head only (reducible), so a step that is not its case fails at once. -/
macro "build_step" : tactic => `(tactic| ((try simp only [bind_assoc, pure_bind]); (first
  | split
  | with_reducible refine Builds.lit ?_
  | with_reducible refine Builds.call1 (by with_unfolding_all simp [abiOf, Rel.Lang.Plan.abi, List.find?])
                          (by with_unfolding_all rfl) (by with_unfolding_all reads) (by with_unfolding_all rfl) rfl ?_
  | (with_reducible refine Builds.pure ?_); intro; reads)))

/-! ### `whereB`: primitives its recipe uses beyond `lit`/`call1` -/

/-- `ctorB`, then the rest: the constructor of `os`, `ss` (the registers `objs`, `scal` read) is pushed. -/
theorem Builds.ctorB {fg fg' : Array Fun × Array Fun} {tag : Nat} {objs scal : Array Nat} {os ss rs out : Array Val}
    {c : Nat → Bld (Array Nat)} (ho : objs.mapM (reg rs "ctor") = .ok os) (hs : scal.mapM (reg rs "ctor") = .ok ss)
    (hc : Builds abi I fg fg' (c rs.size) (rs.push (.ctor tag os ss)) out) :
    Builds abi I fg fg' (Plan.ctorB tag objs scal >>= c) rs out :=
  Builds.emit1 (fun _ _ _ ws => by simp [runI, ho, hs, ok_bind]; rfl) hc

/-- `projB`, then the rest: field `i` of the constructor `tag` in register `x`, a `v` of type `t`, is pushed. -/
theorem Builds.projB {fg fg' : Array Fun × Array Fun} {x tag i : Nat} {t : Ty} {os ss rs out : Array Val} {v : Val}
    {c : Nat → Bld (Array Nat)} (hx : rs[x]? = some (.ctor tag os ss)) (hv : os[i]? = some v) (ht : v.ty = t)
    (hc : Builds abi I fg fg' (c rs.size) (rs.push v) out) : Builds abi I fg fg' (Plan.projB x tag i t >>= c) rs out :=
  Builds.emit1 (fun _ _ _ ws => by
    have e : (t == t) = true := by cases t <;> rfl
    simp [runI, reg_of hx, hv, ht, e, ok_bind]; rfl) hc

/-- `callK k as`, then the rest: the kernel `k` answers all its registers `o` from the registers `as` read. -/
theorem Builds.callK {fg fg' : Array Fun × Array Fun} {k : Kernel} {f : Array Val → Except String (Array Val)}
    {as : Array Nat} {vs o rs out : Array Val} {c : Array Nat → Bld (Array Nat)} (hk : abiOf k.sym = some k)
    (hf : k.run = .inl f) (ha : as.mapM (reg rs k.sym) = .ok vs) (ho : f vs = .ok o) (hs : o.size = k.res.size)
    (hc : Builds abiOf I fg fg' (c (List.range' rs.size o.size).toArray) (rs ++ o) out) :
    Builds abiOf I fg fg' (Plan.callK k as >>= c) rs out := by
  rw [show Plan.callK k as = Plan.emit (.call k.sym as) o.size by simp [Plan.callK, Plan.call, hs]]
  exact Builds.emit_bind (fun _ _ _ _ => runI_call hk hf ha ho hs) hc

/-- `nth rs i` of a register list that holds `r` at `i` is `r`, building nothing. -/
theorem nth_of {rs : Array Nat} {i r : Nat} {who : String} (h : rs[i]? = some r) : nth rs i who = Pure.pure r := by
  simp [nth, h]

/-- `if c then t else e` with the bit in `c` set: `t` builds and runs, and `e` is only built — its instructions never
    run, so it need not succeed (`whereB`'s `else` reads a fold that is `none` exactly where `then` is taken). -/
theorem Builds.ite_true {fg fg1 fg2 : Array Fun × Array Fun} {c : Nat} {t e : Bld (Array Nat)} {rs ot : Array Val}
    {je : Array Instr} {n' : Nat} {re' : Array Nat} (hc : rs[c]? = some (.bit true)) (ht : Builds abi I fg fg1 t rs ot)
    (he : e.run (#[], rs.size, fg1.1, fg1.2, fun _ => Pure.pure none) = .ok (re', je, n', fg2.1, fg2.2, fun _ => Pure.pure none))
    (hs : ot.size = re'.size)
    (h2 : (∃ a, fg2.1 = fg1.1 ++ a) ∧ GExt I fg1 fg2) :
    Builds abi I fg fg2 (Plan.ite c t e) rs ot := by
  obtain ⟨⟨a1, ha1⟩, hb1, ht⟩ := ht
  obtain ⟨⟨a2, ha2⟩, hb2⟩ := h2
  obtain ⟨jt, xt, rt, hrt, hbt, hmt⟩ := ht #[]
  have st : ot.size = rt.size := mapM_ok_size (hmt "")
  refine ⟨⟨a1 ++ a2, by rw [ha2, ha1, Array.append_assoc]⟩, hb1.trans hb2,
    fun is => ⟨#[.ite c jt.toList rt je.toList re'], ot, (List.range' rs.size rt.size).toArray, ?_, fun fs gs hE ws => ?_,
    fun who => st ▸ mapM_reg_range rs _ who⟩⟩
  · have hrs : rt.size = re'.size := by omega
    simp only [Plan.ite, block, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self, hrt,
      he, ok_bind, pure_bind, bind_assoc]
    simp [hrs, emit_run, st]
  · have hE1 : Env abi fs gs fg1 := Env.mono ⟨a2, ha2⟩ hb2 hE
    rw [show (#[Instr.ite c jt.toList rt je.toList re'] : Array Instr).toList = [.ite c jt.toList rt je.toList re']
      from rfl, runB.eq_2]
    simp [runI, reg_of hc, hbt fs gs hE1, hmt, runB.eq_1, ok_bind, Functor.map, Except.map]
/-! ### Recipes on the kernels: `constB`, `scanB` -/

/-- A `foR` column is a register that reads back as itself (`Reg Enc` writes its parts and reads them back). -/
theorem foR_get_put (m p : ByteArray) : (Reg.get? (Reg.put (Enc.foR m p : Enc)) : Option Enc) = some (.foR m p) := by
  have hp : (Reg.put (Enc.foR m p : Enc) : Val) = .ctor 0 (#[m, p].map .bytes) #[] := by with_unfolding_all rfl
  rw [hp]
  dsimp only [Reg.get?]
  conv => lhs; whnf
  rw [Array.mapM_eq_mapM_toList]
  have c4 : ((0 : Nat) == (Enc.pos : Enc).ctorIdx) = false := by with_unfolding_all rfl
  simp [c4]
  with_unfolding_all rfl

/-- A `wordsFoR` is a register that reads back as itself. -/
theorem wordsFoR_get_put (ws : Array UInt64) :
    (Reg.get? (Reg.put (wordsFoR ws)) : Option Enc) = some (wordsFoR ws) := foR_get_put _ _

/-- `constB n fill`, `n` holding the row count `nv` and `fill` the word `fv`: its register holds the column
    `kscatter .last 0 e e nv fv` answers (`e` the empty column: no row is scattered). -/
theorem constB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n fill : Nat} {nv : USize} {fv : UInt64} {c : Enc}
    (hn : rs[n]? = some (.size nv)) (hf : rs[fill]? = some (.u64 fv))
    (hk : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv fv = .ok c) :
    Builds abiOf I fg fg (do let r ← constB n fill; Pure.pure #[r]) rs #[Reg.put c] := by
  have hn1 : n < rs.size := by
    rcases Nat.lt_or_ge n rs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hn; cases hn
  have hf1 : fill < rs.size := by
    rcases Nat.lt_or_ge fill rs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hf; cases hf
  unfold constB; simp only [bind_assoc]
  with_reducible refine Builds.lit ?_
  with_reducible refine Builds.lit ?_
  with_reducible refine Builds.lit ?_
  refine Builds.call1 (vs := #[Reg.put Kernel.Op.last, .size 0, Reg.put (wordsFoR #[]), Reg.put (wordsFoR #[]),
      .size nv, .u64 fv]) (v := Reg.put c) (by with_unfolding_all simp [abiOf, Rel.Lang.Plan.abi, List.find?])
    (by with_unfolding_all rfl) ?_ ?_ rfl ?_
  · rw [List.mapM_toArray]
    simp [reg, Array.getElem?_push, Array.getElem_push, hn, hf, show n ≠ rs.size by omega, show n ≠ rs.size + 1 by omega, show n ≠ rs.size + 1 + 1 by omega, show fill ≠ rs.size by omega, show fill ≠ rs.size + 1 by omega, show fill ≠ rs.size + 1 + 1 by omega, show rs.size ≠ rs.size + 1 + 1 by omega]
    rfl
  · have hop : (Reg.get? (Reg.put Kernel.Op.last) : Option Kernel.Op) = some .last := by with_unfolding_all rfl
    have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
    have hu : ∀ x : UInt64, (Reg.get? (Val.u64 x) : Option UInt64) = some x := fun _ => rfl
    simp [arg, hop, hsz, hu, wordsFoR_get_put, hk, Out.out]
    rfl
  · with_reducible refine Builds.pure ?_
    intro who
    simp [reg, Array.size_push, Array.getElem_push]
    rfl


/-! ### `scanB`: its arguments as lists and pairs -/

/-- A register stays where it was after more are appended. -/
theorem get_app {rs xs : Array Val} {i : Nat} {v : Val} (h : rs[i]? = some v) : (rs ++ xs)[i]? = some v := by
  rcases Nat.lt_or_ge i rs.size with h1 | h1
  · rw [Array.getElem?_append_left h1, h]
  · rw [Array.getElem?_eq_none h1] at h; cases h

theorem get_push {rs : Array Val} {x : Val} {i : Nat} {v : Val} (h : rs[i]? = some v) : (rs.push x)[i]? = some v := by
  rw [Array.push_eq_append]; exact get_app h

/-- `Option`'s `mapM` over a cons answers a cons exactly when the head and the tail answer. -/
theorem omapM_cons {α β : Type} {f : α → Option β} {x : α} {l : List α} {ws : List β} :
    (x :: l).mapM f = some ws ↔ ∃ v vs, f x = some v ∧ l.mapM f = some vs ∧ ws = v :: vs := by
  rw [List.mapM_cons]
  cases hx : f x <;> cases hl : l.mapM f <;> simp [eq_comm]

/-- The registers `l`, holding `vs`, still hold them after more are appended. -/
theorem mapM_get_app {rs xs : Array Val} : ∀ {l : List Nat} {vs : List Val},
    l.mapM (fun x => rs[x]?) = some vs → l.mapM (fun x => (rs ++ xs)[x]?) = some vs
  | [], _, h => h
  | _ :: _, _, h => by
    obtain ⟨v, vs, hx, hl, rfl⟩ := omapM_cons.mp h
    exact omapM_cons.mpr ⟨v, vs, get_app hx, mapM_get_app hl, rfl⟩

/-- The registers `l`, holding `vs`, read. -/
theorem reads_of {rs : Array Val} {who : String} {l : List Nat} {vs : List Val}
    (h : l.mapM (fun x => rs[x]?) = some vs) : l.toArray.mapM (reg rs who) = .ok vs.toArray := by
  rw [List.mapM_toArray]
  suffices e : l.mapM (reg rs who) = .ok vs by rw [e]; rfl
  induction l generalizing vs with
  | nil => simp at h; subst h; rfl
  | cons x l ih =>
    obtain ⟨v, vs, hx, hl, rfl⟩ := omapM_cons.mp h
    rw [List.mapM_cons, reg_of hx, ih hl]; rfl

/-- Registers each reading as an `α`: the values they hold. -/
theorem mapM_bind_split {α : Type} [Reg α] {rs : Array Val} : ∀ {es : List Nat} {xs : List α},
    es.mapM (fun x => rs[x]?.bind Reg.get?) = some xs →
    ∃ bs, es.mapM (fun x => rs[x]?) = some bs ∧ bs.mapM Reg.get? = some xs
  | [], xs, h => ⟨[], rfl, h⟩
  | _ :: _, _, h => by
    obtain ⟨a, as, ha, hl, rfl⟩ := omapM_cons.mp h
    obtain ⟨v, hv, hg⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨bs, hbs, hgs⟩ := mapM_bind_split hl
    exact ⟨v :: bs, omapM_cons.mpr ⟨v, bs, hv, hbs, rfl⟩, omapM_cons.mpr ⟨a, as, hg, hgs, rfl⟩⟩

/-- The list `Reg (List α)` lays out of the cells `vs` reads back as the cells read. -/
theorem listGet?_foldr {α : Type} [Reg α] (vs : List Val) :
    (Reg.get? (vs.foldr (fun v c => .ctor 1 #[v, c] #[]) (.ctor 0 #[] #[])) : Option (List α)) = vs.mapM Reg.get? := by
  show listGet? _ = _
  induction vs with
  | nil => rw [listGet?.eq_def]; rfl
  | cons v vs ih =>
    rw [listGet?.eq_def]
    change (do pure ((← Reg.get? v) :: (← listGet? (vs.foldr (fun v c => Val.ctor 1 #[v, c] #[]) (.ctor 0 #[] #[])))))
      = _
    rw [ih, List.mapM_cons]

/-- Pairs of `v` (reading `a`) and each of `bs` (reading `xs`) read as the pairs of `a` and each of `xs`. -/
theorem mapM_pair {α β : Type} [Reg α] [Reg β] {v : Val} {a : α} (hv : Reg.get? v = some a) :
    ∀ (bs : List Val) {xs : List β}, bs.mapM Reg.get? = some xs →
      (bs.map fun b => Val.ctor 0 #[v, b] #[]).mapM (Reg.get? (α := α × β)) = some (xs.map (a, ·))
  | [], xs, h => by simp at h; subst h; rfl
  | b :: bs, _, h => by
    obtain ⟨x, ys, hb, hl, rfl⟩ := omapM_cons.mp h
    have hp : (Reg.get? (Val.ctor 0 #[v, b] #[]) : Option (α × β)) = some (a, x) := by
      show (do pure (← Reg.get? v, ← Reg.get? b)) = _; rw [hv, hb]; rfl
    exact omapM_cons.mpr ⟨_, _, hp, mapM_pair hv bs hl, rfl⟩

/-- `es.mapM (srcB n)`, then `k` on its registers: each the pair of `a` (register `n`) and its column. -/
theorem Builds.srcs {fg fg' : Array Fun × Array Fun} {n : Nat} {a : Val} {out : Array Val} :
    ∀ (es : List Nat) {bs : List Val} {rs : Array Val} {k : List Nat → Bld (Array Nat)}, rs[n]? = some a →
    es.mapM (fun x => rs[x]?) = some bs →
    (∀ xs rl, rl.mapM (fun r => (rs ++ xs)[r]?) = some (bs.map fun b => Val.ctor 0 #[a, b] #[]) →
      Builds abi I fg fg' (k rl) (rs ++ xs) out) →
    Builds abi I fg fg' (es.mapM (srcB n) >>= k) rs out
  | [], _, rs, k, _, h, hk => by
    simp at h; subst h; simpa using hk #[] [] rfl
  | x :: es, _, rs, k, hn, h, hk => by
    obtain ⟨b, bs, hx, h1, rfl⟩ := omapM_cons.mp h
    rw [List.mapM_cons]; simp only [bind_assoc, pure_bind]; unfold srcB
    refine Builds.ctorB (reads_of (l := [n, x]) (vs := [a, b]) (by simp [hn, hx])) (reads_of (l := []) (vs := []) rfl) ?_
    have e : ∀ xs, rs.push (Val.ctor 0 #[a, b] #[]) ++ xs = rs ++ (#[Val.ctor 0 #[a, b] #[]] ++ xs) := fun xs => by
      simp only [Array.push_eq_append, Array.append_assoc]
    refine Builds.srcs es (get_push hn) (by rw [Array.push_eq_append]; exact mapM_get_app h1) fun xs rl hrl => ?_
    rw [e] at hrl ⊢
    exact hk _ _ (omapM_cons.mpr ⟨_, _, by rw [← Array.append_assoc]; exact get_app (by simp), hrl, rfl⟩)

/-- The cells `l` (holding `vs`) consed onto the list in `acc`, then `k` on the list's register. -/
theorem Builds.cells {fg fg' : Array Fun × Array Fun} {out rs : Array Val} {acc : Nat} {av : Val}
    (ha : rs[acc]? = some av) : ∀ (l : List Nat) {vs : List Val} {k : Nat → Bld (Array Nat)},
    l.mapM (fun x => rs[x]?) = some vs →
    (∀ xs r, (rs ++ xs)[r]? = some (vs.foldr (fun v c => .ctor 1 #[v, c] #[]) av) →
      Builds abi I fg fg' (k r) (rs ++ xs) out) →
    Builds abi I fg fg' (l.foldrM (fun x c => Plan.ctorB 1 #[x, c] #[]) acc >>= k) rs out
  | [], _, k, h, hk => by simp at h; subst h; simpa using hk #[] acc (by simpa using ha)
  | x :: l, _, k, h, hk => by
    obtain ⟨v, vs, hx, h1, rfl⟩ := omapM_cons.mp h
    rw [List.foldrM_cons, bind_assoc]
    refine Builds.cells ha l h1 fun xs r hr => Builds.ctorB
      (reads_of (l := [x, r]) (vs := [v, vs.foldr (fun v c => .ctor 1 #[v, c] #[]) av]) (by simp [get_app hx, hr]))
      (reads_of (l := []) (vs := []) rfl) ?_
    have e : (rs ++ xs).push (Val.ctor 1 #[v, vs.foldr (fun v c => .ctor 1 #[v, c] #[]) av] #[]) =
        rs ++ xs.push (Val.ctor 1 #[v, vs.foldr (fun v c => .ctor 1 #[v, c] #[]) av] #[]) := by
      simp only [Array.push_eq_append, Array.append_assoc]
    rw [e]; exact hk _ _ (by rw [← e]; simp)

/-- `listB l` of the registers `l` holding `vs`, then `k` on its register: the list `Reg (List α)` lays out. -/
theorem Builds.listB {fg fg' : Array Fun × Array Fun} {out rs : Array Val} {l : List Nat} {vs : List Val}
    {k : Nat → Bld (Array Nat)} (h : l.mapM (fun x => rs[x]?) = some vs)
    (hk : ∀ xs r, (rs ++ xs)[r]? = some (vs.foldr (fun v c => .ctor 1 #[v, c] #[]) (.ctor 0 #[] #[])) →
      Builds abi I fg fg' (k r) (rs ++ xs) out) : Builds abi I fg fg' (Plan.listB l >>= k) rs out := by
  unfold Plan.listB; rw [bind_assoc]
  refine Builds.ctorB (reads_of (l := []) (vs := []) rfl) (reads_of (l := []) (vs := []) rfl) ?_
  have e : ∀ xs, rs.push (Val.ctor 0 #[] #[]) ++ xs = rs ++ (#[Val.ctor 0 #[] #[]] ++ xs) := fun xs => by
    simp only [Array.push_eq_append, Array.append_assoc]
  refine Builds.cells (av := .ctor 0 #[] #[]) (by simp) l (by rw [Array.push_eq_append]; exact mapM_get_app h) fun xs r hr => ?_
  rw [e] at hr ⊢; exact hk _ _ hr

/-- `scanB op t n seg es`, the registers holding: the row count `nv` (`n`), the segment-start column `sg` (`seg`,
    `none`: every row, a map) and the columns `xs` (`es`), each read as `Reg.get?` reads it: its two registers are
    the pair `kscan op false t t nv sg (xs.map (nv, ·)) [] []` answers. -/
theorem scanB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {op : Kernel.Op} {t : QAtomicType} {n : Nat}
    {nv : USize} {seg : Option Nat} {sg : Option Enc} {es : List Nat} {xs : List Enc} {r : Enc × Option UInt64}
    (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op) (hn : rs[n]?.bind Reg.get? = some nv)
    (hseg : seg.mapM (fun s => rs[s]?.bind Reg.get?) = some sg)
    (hes : es.mapM (fun x => rs[x]?.bind Reg.get?) = some xs)
    (hk : kscan op false t t nv sg (xs.map (nv, ·)) [] [] = .ok r) :
    Builds abiOf I fg fg (scanB op t n seg es) rs #[Reg.put r.1, Reg.put r.2] := by
  obtain ⟨vn, hvn, hgn⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨bs, hbs, hgb⟩ := mapM_bind_split hes
  have ht : (Reg.get? (Reg.put t) : Option QAtomicType) = some t := by cases t <;> rfl
  have hl : (Reg.get? ((bs.map fun b => Val.ctor 0 #[vn, b] #[]).foldr (fun v c => .ctor 1 #[v, c] #[])
      (.ctor 0 #[] #[])) : Option (List (USize × Enc))) = some (xs.map (nv, ·)) := by
    rw [listGet?_foldr, mapM_pair hgn bs hgb]
  have hnil : (Reg.get? (Val.ctor 0 #[] #[]) : Option (List (Kernel.Op × UInt64))) = some [] := by
    show listGet? _ = _; rw [listGet?.eq_def]; rfl
  unfold scanB
  -- the segment register `gv`; then the same steps for either `seg`
  cases seg
  case' none =>
    simp at hseg; subst hseg; dsimp only
    refine Builds.ctorB (reads_of (l := []) (vs := []) rfl) (reads_of (l := []) (vs := []) rfl) ?_
    have hgv : (Reg.get? (Val.ctor 0 #[] #[]) : Option (Option Enc)) = some none := rfl
    generalize Val.ctor 0 #[] #[] = gv at hgv ⊢
  case' some s =>
    obtain ⟨e, he, rfl⟩ : ∃ e : Enc, rs[s]?.bind Reg.get? = some e ∧ sg = some e := by
      cases h : rs[s]?.bind (Reg.get? (α := Enc)) <;> simp [h] at hseg; exact ⟨_, rfl, hseg.symm⟩
    obtain ⟨v, hv, hge⟩ := Option.bind_eq_some_iff.mp he
    dsimp only
    refine Builds.ctorB (reads_of (l := [s]) (vs := [v]) (by simp [hv])) (reads_of (l := []) (vs := []) rfl) ?_
    have hgv : (Reg.get? (Val.ctor 1 #[v] #[]) : Option (Option Enc)) = some (some e) := by
      show some <$> Reg.get? v = _; rw [hge]; rfl
    generalize Val.ctor 1 #[v] #[] = gv at hgv ⊢
  all_goals
    refine Builds.lit (Builds.lit (Builds.lit (Builds.lit ?_)))
    refine Builds.srcs es (get_push (get_push (get_push (get_push (get_push hvn)))))
      (by simp only [Array.push_eq_append]; exact mapM_get_app (mapM_get_app (mapM_get_app (mapM_get_app
        (mapM_get_app hbs))))) fun xs1 rl hrl => ?_
    refine Builds.listB hrl fun xs2 r1 hr1 => ?_
    refine Builds.listB (l := []) rfl fun xs3 r2 hr2 => ?_
    refine Builds.listB (l := []) rfl fun xs4 r3 hr3 => ?_
    rw [← bind_pure (Plan.callK (kernel% kscan) _)]
    refine Builds.callK (o := #[Reg.put r.1, Reg.put r.2])
      (by with_unfolding_all simp [abiOf, Rel.Lang.Plan.abi]) rfl
      (reads_of (vs := [Reg.put op, .bit false, Reg.put t, Reg.put t, vn, gv,
        (bs.map fun b => Val.ctor 0 #[vn, b] #[]).foldr (fun v c => .ctor 1 #[v, c] #[]) (.ctor 0 #[] #[]),
        .ctor 0 #[] #[], .ctor 0 #[] #[]]) ?_) ?_ rfl (Builds.pure (mapM_reg_range _ _))
    · refine omapM_cons.mpr ⟨_, _, ?_, omapM_cons.mpr ⟨_, _, ?_, omapM_cons.mpr ⟨_, _, ?_, omapM_cons.mpr ⟨_, _, ?_,
        omapM_cons.mpr ⟨_, _, ?_, omapM_cons.mpr ⟨_, _, ?_, omapM_cons.mpr ⟨_, _, ?_, omapM_cons.mpr ⟨_, _, ?_,
        omapM_cons.mpr ⟨_, _, ?_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · exact get_app (get_app (get_app (get_app (by simp [Array.getElem_push]))))
      · exact get_app (get_app (get_app (get_app (by simp [Array.getElem_push]))))
      · exact get_app (get_app (get_app (get_app (by simp [Array.getElem_push]))))
      · exact get_app (get_app (get_app (get_app (by simp [Array.getElem_push]))))
      · exact get_app (get_app (get_app (get_app (get_push (get_push (get_push (get_push (get_push hvn))))))))
      · exact get_app (get_app (get_app (get_app (get_push (get_push (get_push (get_push (by simp))))))))
      · exact get_app (get_app hr1)
      · exact get_app hr2
      · exact hr3
    · (simp [arg, hop, ht, hgn, hgv, hl, hnil, hk, Out.out]) <;> rfl

/-! ### `whereB`: its kernel chain, registers named by what they hold -/

/-- Registers `a` that `reg` reads as `o` hold `o`. -/
theorem holds_of_reg {R : Array Val} {who : String} {a : Array Nat} {o : Array Val} (h : a.mapM (reg R who) = .ok o) :
    a.toList.mapM (fun x => R[x]?) = some o.toList := by
  have key : ∀ (l : List Nat) {os : List Val}, l.mapM (reg R who) = .ok os → l.mapM (fun x => R[x]?) = some os := by
    intro l; induction l with
    | nil => intro os h; rw [List.mapM_nil] at h; injection h with h; subst h; rfl
    | cons x l ih =>
      intro os h
      rw [List.mapM_cons] at h
      cases hx : reg R who x with
      | error e => rw [hx] at h; cases h
      | ok v =>
        cases hl : l.mapM (reg R who) with
        | error e => rw [hx, hl] at h; cases h
        | ok vs =>
          rw [hx, hl] at h; injection h with h; subst h
          have hv : R[x]? = some v := by unfold reg at hx; split at hx <;> cases hx <;> simp_all
          exact omapM_cons.mpr ⟨v, vs, hv, ih hl, rfl⟩
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : a.toList.mapM (reg R who) with
  | error e => rw [hl] at h; cases h
  | ok os => rw [hl] at h; injection h with h; subst h; simpa using key _ hl

/-- Register `i` of registers holding `vs`: it holds `vs[i]`. -/
theorem holds_at {R : Array Val} : ∀ {l : List Nat} {vs : List Val}, l.mapM (fun x => R[x]?) = some vs →
    ∀ {i : Nat} {v : Val}, vs[i]? = some v → ∃ p, l[i]? = some p ∧ R[p]? = some v
  | [], vs, h, i, v, hv => by simp at h; subst h; simp at hv
  | x :: l, _, h, i, v, hv => by
    obtain ⟨w, ws, hx, hl, rfl⟩ := omapM_cons.mp h
    cases i with
    | zero => simp at hv; subst hv; exact ⟨x, rfl, hx⟩
    | succ i => simpa using holds_at hl (by simpa using hv)

/-- `R1` holds every register `R` holds. -/
abbrev Extends (R R1 : Array Val) : Prop := ∀ {i : Nat} {v : Val}, R[i]? = some v → R1[i]? = some v

/-- `lit x`, then `c` on a register holding `x`, in registers extending `rs`. -/
theorem Builds.litG {fg fg' : Array Fun × Array Fun} {x : Val} {rs out : Array Val} {c : Nat → Bld (Array Nat)}
    (hc : ∀ r R, R[r]? = some x → Extends rs R → Builds abi I fg fg' (c r) R out) : Builds abi I fg fg' (Plan.lit x >>= c) rs out :=
  Builds.lit (hc _ _ (by simp) fun h => get_push h)

/-- `call1 k as`, then `c` on a register holding its one value `v`, in registers extending `rs`. -/
theorem Builds.call1G {fg fg' : Array Fun × Array Fun} {k : Kernel} {f : Array Val → Except String (Array Val)}
    {as : Array Nat} {vs rs out : Array Val} {v : Val} {c : Nat → Bld (Array Nat)} (hk : abiOf k.sym = some k)
    (hf : k.run = .inl f) (ha : as.mapM (reg rs k.sym) = .ok vs) (ho : f vs = .ok #[v]) (hs : k.res.size = 1)
    (hc : ∀ r R, R[r]? = some v → Extends rs R → Builds abiOf I fg fg' (c r) R out) :
    Builds abiOf I fg fg' (Plan.call1 k as >>= c) rs out :=
  Builds.call1 hk hf ha ho hs (hc _ _ (by simp) fun h => get_push h)

/-- `b`, then `k` on its registers, holding `o`, in registers extending `rs`. -/
theorem Builds.bindG {fg fg1 fg' : Array Fun × Array Fun} {b : Bld (Array Nat)} {k : Array Nat → Bld (Array Nat)}
    {rs o out : Array Val} (hb : Builds abi I fg fg1 b rs o)
    (hk : ∀ a R, a.toList.mapM (fun x => R[x]?) = some o.toList → Extends rs R → Builds abi I fg1 fg' (k a) R out) :
    Builds abi I fg fg' (b >>= k) rs out :=
  Builds.bind hb fun a _ h => hk a _ (holds_of_reg (h "")) fun h => get_app h

/-- A one-register builder `b` (its theorem stated of `do let r ← b; pure #[r]`), then `k` on its register. -/
theorem Builds.bind1G {fg fg1 fg' : Array Fun × Array Fun} {b : Bld Nat} {k : Nat → Bld (Array Nat)}
    {rs out : Array Val} {o : Val} (hb : Builds abi I fg fg1 (do let r ← b; Pure.pure #[r]) rs #[o])
    (hk : ∀ r R, R[r]? = some o → Extends rs R → Builds abi I fg1 fg' (k r) R out) :
    Builds abi I fg fg' (b >>= k) rs out := by
  have e : b >>= k = (do let r ← b; Pure.pure #[r]) >>= fun a => k (a[0]?.getD 0) := by simp
  rw [e]
  refine Builds.bindG hb fun a R h m => ?_
  obtain ⟨r, hr, hR⟩ := holds_at h (i := 0) (v := o) rfl
  rw [show a[0]?.getD 0 = r by simp at hr; simp [hr]]
  exact hk r R hR m

/-- The `kernel%` value `k` is the ABI's entry under its own symbol. -/
macro "abiK" : tactic => `(tactic| with_unfolding_all simp [abiOf, Rel.Lang.Plan.abi])

/-- `whereB n keep` builds, and its two registers hold the count `K` of kept rows and their positions `w`: the
    results of its own kernel chain (`kscatter` zeros, `kscan` running sum of `keep`, its fold, `kscan` product,
    `kscatter` to `pos`, `kgather` of the cut points), each named by a hypothesis. -/
theorem whereB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n keep : Nat} {nv K : USize}
    {kc zc pc ixc ix1c zrc onec cutc w : Enc} {fo ixf cutf : Option UInt64} {f : UInt64}
    (hn : rs[n]? = some (.size nv)) (hkeep : rs[keep]?.bind Reg.get? = some kc)
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok zc)
    (hp : kscan .add false .i64 .i64 nv (some zc) [(nv, zc), (nv, kc)] [] [] = .ok (pc, fo))
    (hf : nv ≠ 0 → fo = some f) (hK : (if nv = 0 then (0 : UInt64) else f).toUSize = K)
    (hix : kscan .mul false .i64 .i64 nv none [(nv, kc), (nv, pc)] [] [] = .ok (ixc, ixf))
    (hs : kscatter .last nv ixc .pos (K + 1) 0 = .ok ix1c)
    (hzr : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) K 0 = .ok zrc)
    (hone : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) K 1 = .ok onec)
    (hcut : kscan .add false .i64 .i64 K (some zrc) [(K, zrc), (K, onec)] [] [] = .ok (cutc, cutf))
    (hg : kgather K cutc (K + 1) ix1c = .ok w)
    (hrt : ∀ e ∈ [zc, pc, ixc, ix1c, zrc, onec, cutc, .pos], (Reg.get? (Reg.put e) : Option Enc) = some e) :
    Builds abiOf I fg fg (whereB n keep >>= fun (r, p) => Pure.pure #[r, p]) rs #[.size K, Reg.put w] := by
  obtain ⟨kv, hkv, hgk⟩ := Option.bind_eq_some_iff.mp hkeep
  have hadd : (Reg.get? (Reg.put Kernel.Op.add) : Option Kernel.Op) = some .add := by with_unfolding_all rfl
  have hmul : (Reg.get? (Reg.put Kernel.Op.mul) : Option Kernel.Op) = some .mul := by with_unfolding_all rfl
  have hlast : (Reg.get? (Reg.put Kernel.Op.last) : Option Kernel.Op) = some .last := by with_unfolding_all rfl
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  have hu : ∀ x : UInt64, (Reg.get? (Val.u64 x) : Option UInt64) = some x := fun _ => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hrt
  obtain ⟨rz, rp, rix, rix1, rzr, rone, rcut, hpos⟩ := hrt
  unfold whereB
  simp only [bind_assoc, pure_bind]
  refine Builds.litG fun c0 R0 h0 m0 => ?_
  refine Builds.bind1G (constB_builds (m0 hn) h0 hz) fun z R1 hz1 m1 => ?_
  refine Builds.bindG (scanB_builds hadd (by rw [m1 (m0 hn)]; rfl) (seg := some z) (sg := some zc)
    (by simp [hz1, rz]) (es := [z, keep]) (xs := [zc, kc])
    (by simp [hz1, rz, m1 (m0 hkv), hgk]) hp) fun ps R2 hps m2 => ?_
  obtain ⟨p, hp0, hpR⟩ := holds_at hps (i := 0) rfl
  obtain ⟨fl, hf0, hfR⟩ := holds_at hps (i := 1) rfl
  rw [nth_of (by simpa using hp0), pure_bind, nth_of (by simpa using hf0), pure_bind]
  refine Builds.litG fun c1 R3 h1 m3 => ?_
  refine Builds.call1G (v := .bit (decide (nv = 0))) (by abiK) rfl
    (reads_of (l := [n, c1]) (vs := [.size nv, .size 0]) (by simp [h1, m3 (m2 (m1 (m0 hn)))])) ?_ rfl
    fun e R4 he m4 => ?_
  · simp [arg, hsz, Out.out]; rfl
  -- the `if`: one register holding the fold's word, `0` when there are no rows
  have hite : Builds abiOf I fg fg (Plan.ite e (do pure #[← Plan.lit (.u64 0)]) (do pure #[← Plan.projB fl 1 0 .u64]))
      R4 #[.u64 (if nv = 0 then 0 else f)] := by
    have ht : Builds abiOf I fg fg (do pure #[← Plan.lit (.u64 0)]) R4 #[.u64 0] :=
      Builds.litG fun r R hr _ => Builds.pure fun _ => reads_of (l := [r]) (vs := [.u64 0]) (by simp [hr])
    by_cases h0 : nv = 0
    · rw [if_pos h0]
      exact Builds.ite_true (by simpa [h0] using he) ht rfl rfl ⟨⟨#[], by simp⟩, GExt.refl _⟩
    · rw [if_neg h0]
      have hfl : R4[fl]? = some (.ctor 1 #[.u64 f] #[]) := by
        rw [m4 (m3 hfR), hf h0]; rfl
      exact Builds.ite (bt := false) (by simpa [h0] using he) ht
        (Builds.projB hfl rfl rfl (Builds.pure fun _ =>
          reads_of (l := [_]) (vs := [.u64 f]) (by simp))) rfl
  refine Builds.bindG hite fun a R5 ha m5 => ?_
  obtain ⟨x0, hx0, hX⟩ := holds_at ha (i := 0) rfl
  rw [nth_of (by simpa using hx0), pure_bind]
  refine Builds.call1G (v := .size K) (by abiK) rfl
    (reads_of (l := [x0]) (vs := [.u64 (if nv = 0 then 0 else f)]) (by simp [hX])) ?_ rfl fun r R6 hr m6 => ?_
  · simp [arg, hu, Out.out, hK]; rfl
  have M6 : Extends rs R6 := fun h => m6 (m5 (m4 (m3 (m2 (m1 (m0 h))))))
  refine Builds.bindG (scanB_builds hmul (by rw [M6 hn]; rfl) (seg := none) (sg := none) rfl
    (es := [keep, p]) (xs := [kc, pc]) (by simp [M6 hkv, hgk, m6 (m5 (m4 (m3 hpR))), rp]) hix)
    fun ixs R7 hixs m7 => ?_
  obtain ⟨ix, hix0, hixR⟩ := holds_at hixs (i := 0) rfl
  rw [nth_of (by simpa using hix0), pure_bind]
  refine Builds.litG fun c2 R8 h2 m8 => ?_
  refine Builds.call1G (v := .size (K + 1)) (by abiK) rfl
    (reads_of (l := [r, c2]) (vs := [.size K, .size 1]) (by simp [h2, m8 (m7 hr)])) ?_ rfl fun r1 R9 hr1 m9 => ?_
  · simp [arg, hsz, Out.out]; rfl
  refine Builds.litG fun cl R10 hcl m10 => ?_
  refine Builds.litG fun cp R11 hcp m11 => ?_
  refine Builds.litG fun c3 R12 h3 m12 => ?_
  have N12 : Extends R6 R12 := fun h => m12 (m11 (m10 (m9 (m8 (m7 h)))))
  refine Builds.call1G (v := Reg.put ix1c) (by abiK) rfl
    (reads_of (l := [cl, n, ix, cp, r1, c3])
      (vs := [Reg.put Kernel.Op.last, .size nv, Reg.put ixc, Reg.put (Enc.pos : Enc), .size (K + 1), .u64 0])
      (by simp [h3, m12 hcp, m12 (m11 hcl), m12 (m11 (m10 hr1)), N12 (M6 hn), m12 (m11 (m10 (m9 (m8 hixR))))]))
    ?_ rfl fun ix1 R13 hix1 m13 => ?_
  · simp [arg, hlast, hsz, rix, hpos, hu, hs, Out.out]; rfl
  refine Builds.litG fun c4 R14 h4 m14 => ?_
  refine Builds.bind1G (constB_builds (m14 (m13 (N12 hr))) h4 hzr) fun zr R15 hzr1 m15 => ?_
  refine Builds.litG fun c5 R16 h5 m16 => ?_
  have N16 : Extends R6 R16 := fun h => m16 (m15 (m14 (m13 (N12 h))))
  refine Builds.bind1G (constB_builds (N16 hr) h5 hone) fun one R17 hone1 m17 => ?_
  refine Builds.bindG (scanB_builds hadd (by rw [m17 (N16 hr)]; rfl) (seg := some zr) (sg := some zrc)
    (by simp [m17 (m16 hzr1), rzr]) (es := [zr, one]) (xs := [zrc, onec])
    (by simp [m17 (m16 hzr1), rzr, hone1, rone]) hcut) fun cs R18 hcs m18 => ?_
  obtain ⟨cut, hc0, hcR⟩ := holds_at hcs (i := 0) rfl
  rw [nth_of (by simpa using hc0), pure_bind]
  refine Builds.call1G (v := Reg.put w) (by abiK) rfl
    (reads_of (l := [r, cut, r1, ix1]) (vs := [.size K, Reg.put cutc, .size (K + 1), Reg.put ix1c])
      (by simp [m18 (m17 (N16 hr)), hcR, m18 (m17 (m16 (m15 (m14 (m13 (m12 (m11 (m10 hr1)))))))),
        m18 (m17 (m16 (m15 (m14 hix1))))]))
    ?_ rfl fun wr R19 hw m19 => ?_
  · simp [arg, hsz, rcut, rix1, hg, Out.out]; rfl
  exact Builds.pure fun _ => reads_of (l := [r, wr]) (vs := [.size K, Reg.put w])
    (by simp [hw, m19 (m18 (m17 (N16 hr)))])

/-! ### `groupIdsB`: its kernel chain, registers named by what they hold -/

/-- `ctorB`, then `c` on a register holding the constructor, in registers extending `rs`. -/
theorem Builds.ctorBG {fg fg' : Array Fun × Array Fun} {tag : Nat} {objs scal : Array Nat} {os ss rs out : Array Val}
    {c : Nat → Bld (Array Nat)} (ho : objs.mapM (reg rs "ctor") = .ok os) (hs : scal.mapM (reg rs "ctor") = .ok ss)
    (hc : ∀ r R, R[r]? = some (.ctor tag os ss) → Extends rs R → Builds abi I fg fg' (c r) R out) :
    Builds abi I fg fg' (Plan.ctorB tag objs scal >>= c) rs out :=
  Builds.ctorB ho hs (hc _ _ (by simp) fun h => get_push h)

/-- `projB`, then `c` on a register holding the field, in registers extending `rs`. -/
theorem Builds.projBG {fg fg' : Array Fun × Array Fun} {x tag i : Nat} {t : Ty} {os ss rs out : Array Val} {v : Val}
    {c : Nat → Bld (Array Nat)} (hx : rs[x]? = some (.ctor tag os ss)) (hv : os[i]? = some v) (ht : v.ty = t)
    (hc : ∀ r R, R[r]? = some v → Extends rs R → Builds abi I fg fg' (c r) R out) :
    Builds abi I fg fg' (Plan.projB x tag i t >>= c) rs out :=
  Builds.projB hx hv ht (hc _ _ (by simp) fun h => get_push h)

/-- `callK k as`, then `c` on registers holding the answers `o`, in registers extending `rs`. -/
theorem Builds.callKG {fg fg' : Array Fun × Array Fun} {k : Kernel} {f : Array Val → Except String (Array Val)}
    {as : Array Nat} {vs o rs out : Array Val} {c : Array Nat → Bld (Array Nat)} (hk : abiOf k.sym = some k)
    (hf : k.run = .inl f) (ha : as.mapM (reg rs k.sym) = .ok vs) (ho : f vs = .ok o) (hs : o.size = k.res.size)
    (hc : ∀ a R, a.toList.mapM (fun x => R[x]?) = some o.toList → Extends rs R → Builds abiOf I fg fg' (c a) R out) :
    Builds abiOf I fg fg' (Plan.callK k as >>= c) rs out :=
  Builds.callK hk hf ha ho hs (hc _ _ (holds_of_reg (mapM_reg_range rs o "")) fun h => get_app h)

/-- `listB l`, then `k` on a register holding the list, in registers extending `rs`. -/
theorem Builds.listBG {fg fg' : Array Fun × Array Fun} {out rs : Array Val} {l : List Nat} {vs : List Val}
    {k : Nat → Bld (Array Nat)} (h : l.mapM (fun x => rs[x]?) = some vs)
    (hk : ∀ r R, R[r]? = some (vs.foldr (fun v c => .ctor 1 #[v, c] #[]) (.ctor 0 #[] #[])) → Extends rs R →
      Builds abi I fg fg' (k r) R out) : Builds abi I fg fg' (Plan.listB l >>= k) rs out :=
  Builds.listB h fun _ _ hr => hk _ _ hr fun h => get_app h

/-- Every `Enc` is a register that reads back as itself (`foR` its parts, `pos` none). -/
theorem enc_get_put : ∀ e : Enc, (Reg.get? (Reg.put e) : Option Enc) = some e
  | .foR m p => foR_get_put m p
  | .pos => by
    have hp : (Reg.put (Enc.pos : Enc) : Val) = .ctor (Enc.pos : Enc).ctorIdx #[] #[] := by with_unfolding_all rfl
    rw [hp]
    dsimp only [Reg.get?]
    conv => lhs; whnf
    rw [Array.mapM_eq_mapM_toList]
    simp

theorem qtype_get_put (t : QAtomicType) : (Reg.get? (Reg.put t) : Option QAtomicType) = some t := by
  cases t <;> rfl

theorem ascKey_get (v : Val) : (Reg.get? v : Option AscKey) = ascGet? v := rfl

theorem ascGet?_atom (t : QAtomicType) : (Reg.get? (Val.ctor 0 #[] #[Reg.put t]) : Option AscKey) = some (.atom t) := by
  rw [ascKey_get, ascGet?.eq_def]
  simp [qtype_get_put]

theorem groupIdsB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {t n c : Nat} {nv : USize} {ty : QAtomicType}
    {cc s0 pe g1 g2 out : Enc} {sl : List Enc} {cnt : Nat}
    (hn : rs[n]? = some (.size nv)) (ht : rs[t]? = some (Reg.put ty)) (hc : rs[c]?.bind Reg.get? = some cc)
    (hs : kasc nv [(.atom ty, cc)] = .ok (s0 :: sl, pe))
    (hg : kseen nv [(.atom ty, s0)] = .ok (cnt, g1, g2))
    (hk : kscatter .last nv pe g1 nv 0 = .ok out) :
    Builds abiOf I fg fg (do let r ← groupIdsB t n c; Pure.pure #[r]) rs #[Reg.put out] := by
  obtain ⟨cv, hcv, hgc⟩ := Option.bind_eq_some_iff.mp hc
  have rs0 := enc_get_put s0
  have rpe := enc_get_put pe
  have rg1 := enc_get_put g1
  have hpair : ∀ (a : Enc) (v : Val), Reg.get? v = some a →
      (Reg.get? (Val.ctor 0 #[Val.ctor 0 #[] #[Reg.put ty], v] #[]) : Option (AscKey × Enc)) = some (.atom ty, a) := by
    intro a v hv
    show (do pure (← Reg.get? (Val.ctor 0 #[] #[Reg.put ty]), ← Reg.get? v)) = _
    rw [ascGet?_atom, hv]; rfl
  have hlist : ∀ (pv : Val) (x : AscKey × Enc), Reg.get? pv = some x →
      (Reg.get? (Val.ctor 1 #[pv, Val.ctor 0 #[] #[]] #[]) : Option (List (AscKey × Enc))) = some [x] := by
    intro pv x h; exact (listGet?_foldr [pv]).trans (by simp [h])
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  have hu : ∀ x : UInt64, (Reg.get? (Val.u64 x) : Option UInt64) = some x := fun _ => rfl
  have hlast : (Reg.get? (Reg.put Kernel.Op.last) : Option Kernel.Op) = some .last := by with_unfolding_all rfl
  unfold groupIdsB
  simp only [bind_assoc]
  refine Builds.ctorBG (reads_of (l := []) (vs := []) rfl) (reads_of (l := [t]) (vs := [Reg.put ty]) (by simp [ht]))
    fun a R1 ha m1 => ?_
  refine Builds.ctorBG (reads_of (l := [a, c]) (vs := [Val.ctor 0 #[] #[Reg.put ty], cv]) (by simp [ha, m1 hcv]))
    (reads_of (l := []) (vs := []) rfl) fun p R2 hp m2 => ?_
  refine Builds.listBG (l := [p]) (vs := [Val.ctor 0 #[Val.ctor 0 #[] #[Reg.put ty], cv] #[]]) (by simp [hp])
    fun l1 R3 hl1 m3 => ?_
  have M3 : Extends rs R3 := fun h => m3 (m2 (m1 h))
  refine Builds.callKG (o := #[Reg.put (s0 :: sl), Reg.put pe]) (by abiK) rfl
    (reads_of (l := [n, l1]) (vs := [.size nv, [Val.ctor 0 #[Val.ctor 0 #[] #[Reg.put ty], cv] #[]].foldr
      (fun v c => Val.ctor 1 #[v, c] #[]) (Val.ctor 0 #[] #[])]) (by simp [hl1, M3 hn])) ?_ rfl fun sp R4 hsp m4 => ?_
  · simp [arg, hsz, hlist _ _ (hpair _ _ hgc), hs, Out.out]; rfl
  obtain ⟨p0, hp0, hpR⟩ := holds_at hsp (i := 0) rfl
  obtain ⟨p1, hp1, hpR1⟩ := holds_at hsp (i := 1) rfl
  have e : (Reg.put (s0 :: sl) : Val) = .ctor 1 #[Reg.put s0, Reg.put sl] #[] := by with_unfolding_all rfl
  rw [e] at hpR
  rw [nth_of (by simpa using hp0), pure_bind]
  have M4 : Extends rs R4 := fun h => m4 (M3 h)
  refine Builds.projBG (os := #[Reg.put s0, Reg.put sl]) (ss := #[]) (v := Reg.put s0) hpR rfl
    (by with_unfolding_all rfl) fun so R5 hso m5 => ?_
  refine Builds.ctorBG (reads_of (l := []) (vs := []) rfl)
    (reads_of (l := [t]) (vs := [Reg.put ty]) (by simp [m5 (M4 ht)])) fun a2 R6 ha2 m6 => ?_
  refine Builds.ctorBG (reads_of (l := [a2, so]) (vs := [Val.ctor 0 #[] #[Reg.put ty], Reg.put s0])
    (by simp [ha2, m6 hso])) (reads_of (l := []) (vs := []) rfl) fun p2 R7 hp2 m7 => ?_
  refine Builds.listBG (l := [p2]) (vs := [Val.ctor 0 #[Val.ctor 0 #[] #[Reg.put ty], Reg.put s0] #[]])
    (by simp [hp2]) fun l2 R8 hl2 m8 => ?_
  have M8 : Extends rs R8 := fun h => m8 (m7 (m6 (m5 (M4 h))))
  refine Builds.callKG (o := #[.nat cnt, Reg.put g1, Reg.put g2]) (by abiK) rfl
    (reads_of (l := [n, l2]) (vs := [.size nv, [Val.ctor 0 #[Val.ctor 0 #[] #[Reg.put ty], Reg.put s0] #[]].foldr
      (fun v c => Val.ctor 1 #[v, c] #[]) (Val.ctor 0 #[] #[])]) (by simp [hl2, M8 hn])) ?_ rfl fun kg R9 hkg m9 => ?_
  · simp [arg, hsz, hlist _ _ (hpair _ _ rs0), hg, Out.out]; rfl
  obtain ⟨q1, hq1, hqR⟩ := holds_at hkg (i := 1) rfl
  refine Builds.litG fun cl R10 hcl m10 => ?_
  rw [nth_of (by simpa using hp1), pure_bind, nth_of (by simpa using hq1), pure_bind]
  refine Builds.litG fun c0 R11 hc0 m11 => ?_
  refine Builds.call1G (v := Reg.put out) (by abiK) rfl
    (reads_of (l := [cl, n, p1, q1, n, c0]) (vs := [Reg.put Kernel.Op.last, .size nv, Reg.put pe, Reg.put g1, .size nv, .u64 0])
      (by simp [hc0, m11 hcl, m11 (m10 (m9 (M8 hn))), m11 (m10 (m9 (m8 (m7 (m6 (m5 hpR1)))))), m11 (m10 hqR)])) ?_ rfl
    fun r R12 hr m12 => ?_
  · simp [arg, hlast, hsz, rpe, rg1, hu, hk, Out.out]; rfl
  exact Builds.pure fun _ => reads_of (l := [r]) (vs := [Reg.put out]) (by simp [hr])

/-! ### `seenB`: `kseen`, and its count read off the groups -/

/-- `lastB n fold d`, `n` holding the row count `nv` and `fold` a `kscan` fold `o` (`some` where a row exists): its
    register holds the fold's word plus `d`, `0` at `nv = 0`. -/
theorem lastB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n fold : Nat} {nv d : USize} {o : Option UInt64}
    (hn : rs[n]? = some (.size nv)) (hf : rs[fold]? = some (Reg.put o)) (ho : nv ≠ 0 → o.isSome) :
    Builds abiOf I fg fg (do let r ← lastB n fold d; Pure.pure #[r]) rs
      #[.size (if nv = 0 then 0 else (o.getD 0).toUSize + d)] := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  have hu : ∀ x : UInt64, (Reg.get? (Val.u64 x) : Option UInt64) = some x := fun _ => rfl
  unfold lastB
  simp only [bind_assoc]
  refine Builds.litG fun c0 R0 h0 m0 => ?_
  refine Builds.call1G (v := .bit (decide (nv = 0))) (by abiK) rfl
    (reads_of (l := [n, c0]) (vs := [.size nv, .size 0]) (by simp [h0, m0 hn])) ?_ rfl fun e R1 he m1 => ?_
  · simp [arg, hsz, Out.out]; rfl
  refine Builds.bindG (fg1 := fg) (o := #[.size (if nv = 0 then 0 else (o.getD 0).toUSize + d)]) ?_
    fun a R2 ha m2 => ?_
  · have ht : Builds abiOf I fg fg (do pure #[← Plan.lit (.size 0)]) R1 #[.size 0] :=
      Builds.litG fun r R hr _ => Builds.pure fun _ => reads_of (l := [r]) (vs := [.size 0]) (by simp [hr])
    by_cases h0 : nv = 0
    · rw [if_pos h0]
      exact Builds.ite_true (by simpa [h0] using he) ht rfl rfl ⟨⟨#[], by simp⟩, GExt.refl _⟩
    · rw [if_neg h0]
      obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp (ho h0)
      have hx : R1[fold]? = some (.ctor 1 #[.u64 x] #[]) := by rw [m1 (m0 hf)]; rfl
      refine Builds.ite (bt := false) (by simpa [h0] using he) ht ?_ rfl
      refine Builds.projBG hx rfl rfl fun p R3 hp m3 => ?_
      refine Builds.call1G (v := .size x.toUSize) (by abiK) rfl (reads_of (l := [p]) (vs := [.u64 x]) (by simp [hp]))
        ?_ rfl fun t R4 ht' m4 => ?_
      · simp [arg, hu, Out.out]; rfl
      refine Builds.litG fun c R5 hc m5 => ?_
      refine Builds.call1G (v := .size (x.toUSize + d)) (by abiK) rfl
        (reads_of (l := [t, c]) (vs := [.size x.toUSize, .size d]) (by simp [hc, m5 ht'])) ?_ rfl fun s R6 hs _ => ?_
      · simp [arg, hsz, Out.out]; rfl
      exact Builds.pure fun _ => reads_of (l := [s]) (vs := [.size (x.toUSize + d)]) (by simp [hs])
  obtain ⟨x0, hx0, hX⟩ := holds_at ha (i := 0) rfl
  rw [nth_of (by simpa using hx0), pure_bind]
  exact Builds.pure fun _ => reads_of (l := [x0]) (vs := [_]) (by simp [hX])

/-- `seenB n es`, the registers `es` holding the `kasc`-ordered columns `cs` (each an `AscKey` beside its column): its
    three registers hold the count `k` `kseen` answers (read off the groups, `kseen_count_max`), the groups `g` and the
    first rows `f`. -/
theorem seenB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {es : List Nat} {nv : USize}
    {cs : List (AscKey × Enc)} {k : Nat} {g f z : Enc} {r : Enc × Option UInt64} (hN : nv.toNat ≤ 2 ^ 63)
    (hn : rs[n]? = some (.size nv)) (hes : es.mapM (fun x => rs[x]?.bind Reg.get?) = some cs)
    (hk : kseen nv cs = .ok (k, g, f)) (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok z)
    (hsc : kscan .max false .i64 .i64 nv (some z) [(nv, z), (nv, g)] [] [] = .ok r)
    (hrt : ∀ e ∈ [g, f, z], (Reg.get? (Reg.put e) : Option Enc) = some e) :
    Builds abiOf I fg fg (do let (k', g', f') ← seenB n es; Pure.pure #[k', g', f']) rs
      #[.size k.toUSize, Reg.put g, Reg.put f] := by
  obtain ⟨bs, hbs, hgb⟩ := mapM_bind_split hes
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hrt
  obtain ⟨rg, -, rz⟩ := hrt
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  have hmax : (Reg.get? (Reg.put Kernel.Op.max) : Option Kernel.Op) = some .max := by with_unfolding_all rfl
  have hl : (Reg.get? (bs.foldr (fun v c => Val.ctor 1 #[v, c] #[]) (.ctor 0 #[] #[])) :
      Option (List (AscKey × Enc))) = some cs := (listGet?_foldr bs).trans hgb
  obtain ⟨hc0, hc1⟩ := Verify.kseen_count_max hN hk hz hsc
  unfold seenB
  simp only [bind_assoc, pure_bind]
  refine Builds.listBG hbs fun l R0 hl0 m0 => ?_
  refine Builds.callKG (o := #[.nat k, Reg.put g, Reg.put f]) (by abiK) rfl
    (reads_of (l := [n, l]) (vs := [.size nv, bs.foldr (fun v c => Val.ctor 1 #[v, c] #[]) (.ctor 0 #[] #[])])
      (by simp [hl0, m0 hn])) ?_ rfl fun kg R1 hkg m1 => ?_
  · simp [arg, hsz, hl, hk, Out.out]; rfl
  obtain ⟨q1, hq1, hqR⟩ := holds_at hkg (i := 1) rfl
  obtain ⟨q2, hq2, hq2R⟩ := holds_at hkg (i := 2) rfl
  rw [nth_of (by simpa using hq1), pure_bind]
  unfold wordsB
  simp only [bind_assoc]
  refine Builds.litG fun c0 R2 h0 m2 => ?_
  refine Builds.bind1G (constB_builds (m2 (m1 (m0 hn))) h0 hz) fun zr R3 hz1 m3 => ?_
  refine Builds.bindG (scanB_builds hmax (by rw [m3 (m2 (m1 (m0 hn)))]; rfl) (seg := some zr) (sg := some z)
    (by simp [hz1, rz]) (es := [zr, q1]) (xs := [z, g]) (by simp [hz1, rz, m3 (m2 hqR), rg]) hsc)
    fun ps R4 hps m4 => ?_
  obtain ⟨p1, hp1, hpR⟩ := holds_at hps (i := 1) rfl
  rw [nth_of (by simpa using hp1), pure_bind]
  have hcount : (if nv = 0 then 0 else (r.2.getD 0).toUSize + 1) = k.toUSize := by
    by_cases h0 : nv = 0
    · rw [if_pos h0, (hc0 (by simp [h0])).1]; rfl
    · obtain ⟨hk0, hr2⟩ := hc1 (fun h => h0 (USize.toNat_inj.mp (by simpa using h)))
      rw [if_neg h0, hr2]
      apply USize.toNat_inj.mp
      rcases System.Platform.numBits_eq with h | h <;>
        simp [USize.toNat_add, USize.toNat_ofNat, h] <;> omega
  refine Builds.bind1G (lastB_builds (m4 (m3 (m2 (m1 (m0 hn))))) hpR
    (fun h0 => by rw [(hc1 (fun h => h0 (USize.toNat_inj.mp (by simpa using h)))).2]; rfl)) fun kr R5 hkr m5 => ?_
  rw [hcount] at hkr
  rw [nth_of (by simpa using hq2), pure_bind]
  exact Builds.pure fun _ => reads_of (l := [kr, q1, q2]) (vs := [.size k.toUSize, Reg.put g, Reg.put f])
    (by simp [hkr, m5 (m4 (m3 (m2 hqR))), m5 (m4 (m3 (m2 hq2R)))])

/-- Registers holding `vs` hold them in registers extending these. -/
theorem mapM_extends {rs R : Array Val} (m : Extends rs R) :
    ∀ {l : List Nat} {vs : List Val}, l.mapM (fun x => rs[x]?) = some vs → l.mapM (fun x => R[x]?) = some vs
  | [], _, h => h
  | _ :: _, _, h => by
    obtain ⟨v, vs, hx, hl, rfl⟩ := omapM_cons.mp h
    exact omapM_cons.mpr ⟨v, vs, m hx, mapM_extends m hl, rfl⟩

/-- `sortedB l ks`, `l` holding the sorted columns `vs` `kasc` answers and the keys of `ks` holding `kv`, one per
    column, then `c` on its registers: each holds a key beside its sorted column, as `kseen` reads them. -/
theorem sortedB_builds {fg fg' : Array Fun × Array Fun} {out : Array Val} :
    ∀ (ks : List (Nat × Nat)) {kv : List Val} {vs : List Enc} {rs : Array Val} {l : Nat}
      {c : List Nat → Bld (Array Nat)}, rs[l]? = some (Reg.put vs) →
    (ks.map (·.1)).mapM (fun x => rs[x]?) = some kv → kv.length = vs.length →
    (∀ ps R, ps.mapM (fun x => R[x]?) = some ((kv.zip vs).map fun p => Val.ctor 0 #[p.1, Reg.put p.2] #[]) →
      Extends rs R → Builds abiOf I fg fg' (c ps) R out) →
    Builds abiOf I fg fg' (sortedB l ks >>= c) rs out
  | [], kv, vs, rs, l, c, _, hk, _, hc => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hk; subst hk
    simpa [sortedB] using hc [] rs rfl fun h => h
  | (k, e) :: ks, _, vs, rs, l, c, hl, hk, hlen, hc => by
    obtain ⟨a, kv, ha, hk', rfl⟩ := omapM_cons.mp (by rw [List.map_cons] at hk; exact hk)
    match vs, hlen with
    | v :: vs, hlen =>
    have e : (Reg.put (v :: vs) : Val) = .ctor 1 #[Reg.put v, Reg.put vs] #[] := by with_unfolding_all rfl
    rw [e] at hl
    simp only [sortedB, bind_assoc, pure_bind]
    refine Builds.projBG hl rfl (by with_unfolding_all rfl) fun h R1 hh m1 => ?_
    refine Builds.ctorBG (reads_of (l := [k, h]) (vs := [a, Reg.put v]) (by simp [hh, m1 ha]))
      (reads_of (l := []) (vs := []) rfl) fun p R2 hp m2 => ?_
    refine Builds.projBG (m2 (m1 hl)) rfl (by cases vs <;> with_unfolding_all rfl) fun t R3 ht m3 => ?_
    refine sortedB_builds ks ht (mapM_extends (fun h => m3 (m2 (m1 h))) hk') (by simpa using hlen)
      fun ps R hps m => ?_
    exact hc (p :: ps) R (omapM_cons.mpr ⟨_, _, m (m3 hp), hps, rfl⟩) fun h => m (m3 (m2 (m1 h)))

/-! ### `arithB`: its kernel chain, registers named by what they hold -/

/-- The column `o a b` answers: the map `kscan o` (every row a segment) over the `i64` columns `a`, `b` of `nv` rows. -/
def MapCol (o : Kernel.Op) (nv : USize) (a b r : Enc) : Prop :=
  ∃ f, kscan o false .i64 .i64 nv none [(nv, a), (nv, b)] [] [] = .ok (r, f)

/-- The column "`s = u op v` did not wrap" that `arithB` computes, each map of its chain named by its column: for
    `add` and `sub` the sign of `v` against the side of `u` that `s` lies on, for `mul` `u = 0` or `s / u = v`. -/
def ArithExact (op : Kernel.Op) (nv : USize) (zc uc vc sc ec : Enc) : Prop := match op with
  | .add => ∃ g1 g2, MapCol .ge nv vc zc g1 ∧ MapCol .ge nv sc uc g2 ∧ MapCol .eq nv g1 g2 ec ∧
      (Reg.get? (Reg.put g1) : Option Enc) = some g1 ∧ (Reg.get? (Reg.put g2) : Option Enc) = some g2
  | .sub => ∃ g1 g2, MapCol .ge nv vc zc g1 ∧ MapCol .le nv sc uc g2 ∧ MapCol .eq nv g1 g2 ec ∧
      (Reg.get? (Reg.put g1) : Option Enc) = some g1 ∧ (Reg.get? (Reg.put g2) : Option Enc) = some g2
  | .mul => ∃ g0 g1 g2 g3, MapCol .eq nv uc zc g0 ∧ MapCol .add nv uc g0 g1 ∧ MapCol .div nv sc g1 g2 ∧
      MapCol .eq nv g2 vc g3 ∧ MapCol .or nv g0 g3 ec ∧ (Reg.get? (Reg.put g0) : Option Enc) = some g0 ∧
      (Reg.get? (Reg.put g1) : Option Enc) = some g1 ∧ (Reg.get? (Reg.put g2) : Option Enc) = some g2 ∧
      (Reg.get? (Reg.put g3) : Option Enc) = some g3
  | _ => False



/-- `m o a b` (one `kscan` map, its first answer taken), then `c` on a register holding the column `rc`. -/
theorem Builds.mB {fg fg' : Array Fun × Array Fun} {rs out : Array Val} {o : Kernel.Op} {n a b : Nat} {nv : USize}
    {ua ub : Val} {ca cb rc : Enc} {c : Nat → Bld (Array Nat)}
    (hop : (Reg.get? (Reg.put o) : Option Kernel.Op) = some o) (hn : rs[n]? = some (.size nv))
    (ha : rs[a]? = some ua) (hga : Reg.get? ua = some ca) (hb : rs[b]? = some ub) (hgb : Reg.get? ub = some cb)
    (hk : MapCol o nv ca cb rc)
    (hc : ∀ r R, R[r]? = some (Reg.put rc) → Extends rs R → Builds abiOf I fg fg' (c r) R out) :
    Builds abiOf I fg fg' (scanB o .i64 n none [a, b] >>= fun x => nth x 0 "kscan" >>= c) rs out := by
  obtain ⟨f, hk⟩ := hk
  refine Builds.bindG (scanB_builds hop (by rw [hn]; rfl) (seg := none) (sg := none) rfl (es := [a, b])
    (xs := [ca, cb]) (by simp [ha, hga, hb, hgb]) hk) fun ps R hps m => ?_
  obtain ⟨p, hp0, hpR⟩ := holds_at hps (i := 0) rfl
  rw [nth_of (by simpa using hp0), pure_bind]
  exact hc p R hpR m

/-- `whereB n keep`, then `k` on its two registers holding `o0`, `o1`, in registers extending `rs`. -/
theorem Builds.whereG {fg : Array Fun × Array Fun} {rs out : Array Val} {n keep : Nat} {o0 o1 : Val}
    (hb : Builds abiOf I fg fg (whereB n keep >>= fun (r, p) => Pure.pure #[r, p]) rs #[o0, o1])
    {k : Nat × Nat → Bld (Array Nat)}
    (hk : ∀ r p R, R[r]? = some o0 → R[p]? = some o1 → Extends rs R → Builds abiOf I fg fg (k (r, p)) R out) :
    Builds abiOf I fg fg (whereB n keep >>= k) rs out := by
  have e : whereB n keep >>= k = (whereB n keep >>= fun (r, p) => Pure.pure #[r, p]) >>= fun a =>
      k (a[0]?.getD 0, a[1]?.getD 0) := by simp
  rw [e]
  refine Builds.bindG hb fun a R h m => ?_
  obtain ⟨r, hr, hR⟩ := holds_at h (i := 0) (v := o0) rfl
  obtain ⟨p, hp, hP⟩ := holds_at h (i := 1) (v := o1) rfl
  rw [show a[0]?.getD 0 = r by simp at hr; simp [hr], show a[1]?.getD 0 = p by simp at hp; simp [hp]]
  exact hk r p R hR hP m


set_option hygiene false in
/-- After a step whose registers extend the old ones through `m`, the listed facts about registers hold in the new. -/
macro "up " m:ident " [" hs:ident* "]" : tactic => do
  let rs ← hs.mapM fun h => `(tactic| replace $h:ident := $m:ident $h:ident)
  `(tactic| ($[$rs];*))

/-- The `Op` a `kscan` map takes reads back from its register. -/
macro "rop" : tactic => `(tactic| with_unfolding_all rfl)

theorem out_decLt {a b : USize} (h : a < b) : Out.out (a.decLt b) = .ok #[Val.bit true] := by
  rw [Subsingleton.elim (a.decLt b) (isTrue h)]
  rfl

theorem out_decLt_not {a b : USize} (h : ¬ a < b) : Out.out (a.decLt b) = .ok #[Val.bit false] := by
  rw [Subsingleton.elim (a.decLt b) (isFalse h)]
  rfl

/-- `Extends rs R` is `R = rs ++ ys`. -/
theorem Extends.exists_app {rs R : Array Val} (h : Extends rs R) : ∃ ys, R = rs ++ ys := by
  refine ⟨(R.toList.drop rs.size).toArray, Array.ext_getElem? fun i => ?_⟩
  by_cases hi : i < rs.size
  · have := h (Array.getElem?_eq_getElem hi)
    rw [Array.getElem?_append_left hi, this]
    exact (Array.getElem?_eq_getElem hi).symm
  · rw [Array.getElem?_append_right (by omega)]
    simp [List.getElem?_drop, show rs.size + (i - rs.size) = i by omega]

theorem arithTail_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n u v s nul ex : Nat} {nv K : USize}
    {uv vv : Val} {uc vc zc nc sc ec k1 k2 k3 k4 k5 kc pc ixc ix1c zrc onec cutc w gu gv gs : Enc}
    {fo ixf cutf : Option UInt64} {f : UInt64}
    (hn : rs[n]? = some (.size nv)) (hu : rs[u]? = some uv) (hgu : Reg.get? uv = some uc)
    (hv : rs[v]? = some vv) (hgv : Reg.get? vv = some vc)
    (hsr : rs[s]? = some (Reg.put sc)) (hnr : rs[nul]? = some (Reg.put nc)) (her : rs[ex]? = some (Reg.put ec))
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok zc)
    (hk1 : MapCol .ne nv uc nc k1) (hk2 : MapCol .ne nv vc nc k2) (hk3 : MapCol .and nv k1 k2 k3)
    (hk4 : MapCol .ne nv sc nc k4) (hk5 : MapCol .and nv k4 ec k5) (hk6 : MapCol .and nv k3 k5 kc)
    (hwp : kscan .add false .i64 .i64 nv (some zc) [(nv, zc), (nv, kc)] [] [] = .ok (pc, fo))
    (hwf : nv ≠ 0 → fo = some f) (hwK : (if nv = 0 then (0 : UInt64) else f).toUSize = K)
    (hwix : kscan .mul false .i64 .i64 nv none [(nv, kc), (nv, pc)] [] [] = .ok (ixc, ixf))
    (hws : kscatter .last nv ixc .pos (K + 1) 0 = .ok ix1c)
    (hwzr : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) K 0 = .ok zrc)
    (hwone : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) K 1 = .ok onec)
    (hwcut : kscan .add false .i64 .i64 K (some zrc) [(K, zrc), (K, onec)] [] [] = .ok (cutc, cutf))
    (hwg : kgather K cutc (K + 1) ix1c = .ok w)
    (hgu' : kgather K w nv uc = .ok gu) (hgv' : kgather K w nv vc = .ok gv) (hgs' : kgather K w nv sc = .ok gs)
    (hrt : ∀ e ∈ [zc, nc, sc, ec, k1, k2, k3, k4, k5, kc, w, pc, ixc, ix1c, zrc, onec, cutc, .pos],
      (Reg.get? (Reg.put e) : Option Enc) = some e) :
    Builds abiOf I fg fg (arithTail n u v s nul ex) rs #[.size K, Reg.put gu, Reg.put gv, Reg.put gs] := by
  have hrtw : ∀ e ∈ [zc, pc, ixc, ix1c, zrc, onec, cutc, (.pos : Enc)], (Reg.get? (Reg.put e) : Option Enc) = some e :=
    fun e he => hrt e (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      rcases he with h | h | h | h | h | h | h | h <;> simp [h])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hrt
  obtain ⟨rz, rnl, rsc, rex, rk1, rk2, rk3, rk4, rk5, rkc, rw, rp, rix, rix1, rzr, rone, rcut, rpos⟩ := hrt
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  unfold arithTail
  simp only [bind_assoc]
  refine Builds.mB (by rop) hn hu hgu hnr rnl hk1 fun a1 R h1 m => ?_
  up m [hn hu hv hsr hnr her]
  refine Builds.mB (by rop) hn hv hgv hnr rnl hk2 fun a2 R h2 m => ?_
  up m [hn hu hv hsr hnr her h1]
  refine Builds.mB (by rop) hn h1 rk1 h2 rk2 hk3 fun a3 R h3 m => ?_
  up m [hn hu hv hsr hnr her]
  refine Builds.mB (by rop) hn hsr rsc hnr rnl hk4 fun a4 R h4 m => ?_
  up m [hn hu hv hsr hnr her h3]
  refine Builds.mB (by rop) hn h4 rk4 her rex hk5 fun a5 R h5 m => ?_
  up m [hn hu hv hsr hnr h3]
  refine Builds.mB (by rop) hn h3 rk3 h5 rk5 hk6 fun keep R hkp m => ?_
  up m [hn hu hv hsr]
  refine Builds.whereG (whereB_builds hn (by simp [hkp, rkc]) hz hwp hwf hwK hwix hws hwzr hwone hwcut hwg hrtw)
    fun r p R hr hp m => ?_
  dsimp only
  up m [hn hu hv hsr]
  refine Builds.call1G (v := Reg.put gu) (by abiK) rfl
    (reads_of (l := [r, p, n, u]) (vs := [.size K, Reg.put w, .size nv, uv]) (by simp [hr, hp, hn, hu])) ?_ rfl
    fun x1 R h1 m => ?_
  · simp [arg, hsz, rw, hgu, hgu', Out.out]; rfl
  up m [hn hu hv hsr hr hp]
  refine Builds.call1G (v := Reg.put gv) (by abiK) rfl
    (reads_of (l := [r, p, n, v]) (vs := [.size K, Reg.put w, .size nv, vv]) (by simp [hr, hp, hn, hv])) ?_ rfl
    fun x2 R h2 m => ?_
  · simp [arg, hsz, rw, hgv, hgv', Out.out]; rfl
  up m [hn hu hv hsr hr hp h1]
  refine Builds.call1G (v := Reg.put gs) (by abiK) rfl
    (reads_of (l := [r, p, n, s]) (vs := [.size K, Reg.put w, .size nv, Reg.put sc])
      (by simp [hr, hp, hn, hsr])) ?_ rfl
    fun x3 R h3 m => ?_
  · simp [arg, hsz, rw, rsc, hgs', Out.out]; rfl
  up m [hr h1 h2]
  exact Builds.pure fun _ => reads_of (l := [r, x1, x2, x3])
    (vs := [.size K, Reg.put gu, Reg.put gv, Reg.put gs]) (by simp [hr, h1, h2, h3])

theorem arithB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {op : Kernel.Op} {n u v : Nat} {nv K : USize}
    {uv vv : Val} {uc vc zc nc sc ec k1 k2 k3 k4 k5 kc pc ixc ix1c zrc onec cutc w gu gv gs : Enc}
    {fo ixf cutf : Option UInt64} {f : UInt64}
    (hn : rs[n]? = some (.size nv)) (hu : rs[u]? = some uv) (hgu : Reg.get? uv = some uc)
    (hv : rs[v]? = some vv) (hgv : Reg.get? vv = some vc)
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok zc)
    (hnl : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv Alg.nul.toUInt64 = .ok nc)
    (hs : MapCol op nv uc vc sc) (hex : ArithExact op nv zc uc vc sc ec)
    (hk1 : MapCol .ne nv uc nc k1) (hk2 : MapCol .ne nv vc nc k2) (hk3 : MapCol .and nv k1 k2 k3)
    (hk4 : MapCol .ne nv sc nc k4) (hk5 : MapCol .and nv k4 ec k5) (hk6 : MapCol .and nv k3 k5 kc)
    (hwp : kscan .add false .i64 .i64 nv (some zc) [(nv, zc), (nv, kc)] [] [] = .ok (pc, fo))
    (hwf : nv ≠ 0 → fo = some f) (hwK : (if nv = 0 then (0 : UInt64) else f).toUSize = K)
    (hwix : kscan .mul false .i64 .i64 nv none [(nv, kc), (nv, pc)] [] [] = .ok (ixc, ixf))
    (hws : kscatter .last nv ixc .pos (K + 1) 0 = .ok ix1c)
    (hwzr : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) K 0 = .ok zrc)
    (hwone : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) K 1 = .ok onec)
    (hwcut : kscan .add false .i64 .i64 K (some zrc) [(K, zrc), (K, onec)] [] [] = .ok (cutc, cutf))
    (hwg : kgather K cutc (K + 1) ix1c = .ok w)
    (hgu' : kgather K w nv uc = .ok gu) (hgv' : kgather K w nv vc = .ok gv) (hgs' : kgather K w nv sc = .ok gs)
    (hrt : ∀ e ∈ [zc, nc, sc, ec, k1, k2, k3, k4, k5, kc, w, pc, ixc, ix1c, zrc, onec, cutc, .pos],
      (Reg.get? (Reg.put e) : Option Enc) = some e) :
    Builds abiOf I fg fg (arithB op n u v) rs #[.size K, Reg.put gu, Reg.put gv, Reg.put gs] := by
  have tail := fun {R : Array Val} {s nul ex : Nat} (hn : R[n]? = some (.size nv)) (hu : R[u]? = some uv)
    (hv : R[v]? = some vv) (hsr : R[s]? = some (Reg.put sc)) (hnr : R[nul]? = some (Reg.put nc))
    (her : R[ex]? = some (Reg.put ec)) => arithTail_builds (I := I) (fg := fg) (n := n) (u := u) (v := v) hn hu hgu hv hgv hsr hnr her
      hz hk1 hk2 hk3 hk4 hk5 hk6 hwp hwf hwK hwix hws hwzr hwone hwcut hwg hgu' hgv' hgs' hrt
  have rsc : (Reg.get? (Reg.put sc) : Option Enc) = some sc := hrt sc (by simp)
  have rnl : (Reg.get? (Reg.put nc) : Option Enc) = some nc := hrt nc (by simp)
  have rz : (Reg.get? (Reg.put zc) : Option Enc) = some zc := hrt zc (by simp)
  have key : op = .add ∨ op = .sub ∨ op = .mul := by
    revert hex
    cases op <;> first
      | (intro h; simp only [ArithExact] at h; done)
      | (intro _; left; rfl)
      | (intro _; right; left; rfl)
      | (intro _; right; right; rfl)
  unfold arithB
  simp only [bind_assoc]
  rcases key with rfl | rfl | rfl
  all_goals
    refine Builds.litG fun c0 R h0 m => ?_
    up m [hn hu hv]
    refine Builds.bind1G (constB_builds hn h0 hz) fun z R hz2 m => ?_
    up m [hn hu hv]
    refine Builds.litG fun c1 R h1 m => ?_
    up m [hn hu hv hz2]
    refine Builds.bind1G (constB_builds hn h1 hnl) fun nul R hnul m => ?_
    up m [hn hu hv hz2]
    refine Builds.mB (by rop) hn hu hgu hv hgv hs fun s R hsr m => ?_
    up m [hn hu hv hz2 hnul]
  case' inl =>
    obtain ⟨g1, g2, hm1, hm2, hm3, rg1, rg2⟩ := hex
    refine Builds.mB (by rop) hn hv hgv hz2 rz hm1 fun x1 R hx1 m => ?_
    up m [hn hu hv hz2 hnul hsr]
    refine Builds.mB (by rop) hn hsr rsc hu hgu hm2 fun x2 R hx2 m => ?_
    up m [hn hu hv hnul hsr hx1]
    refine Builds.mB (by rop) hn hx1 rg1 hx2 rg2 hm3 fun ex R hex' m => ?_
    up m [hn hu hv hnul hsr]
  case' inr.inl =>
    obtain ⟨g1, g2, hm1, hm2, hm3, rg1, rg2⟩ := hex
    refine Builds.mB (by rop) hn hv hgv hz2 rz hm1 fun x1 R hx1 m => ?_
    up m [hn hu hv hz2 hnul hsr]
    refine Builds.mB (by rop) hn hsr rsc hu hgu hm2 fun x2 R hx2 m => ?_
    up m [hn hu hv hnul hsr hx1]
    refine Builds.mB (by rop) hn hx1 rg1 hx2 rg2 hm3 fun ex R hex' m => ?_
    up m [hn hu hv hnul hsr]
  case' inr.inr =>
    obtain ⟨g0, g1, g2, g3, hm0, hm1, hm2, hm3, hm4, rg0, rg1, rg2, rg3⟩ := hex
    refine Builds.mB (by rop) hn hu hgu hz2 rz hm0 fun x0 R hx0 m => ?_
    up m [hn hu hv hnul hsr]
    refine Builds.mB (by rop) hn hu hgu hx0 rg0 hm1 fun x1 R hx1 m => ?_
    up m [hn hu hv hnul hsr hx0]
    refine Builds.mB (by rop) hn hsr rsc hx1 rg1 hm2 fun x2 R hx2 m => ?_
    up m [hn hu hv hnul hsr hx0]
    refine Builds.mB (by rop) hn hx2 rg2 hv hgv hm3 fun x3 R hx3 m => ?_
    up m [hn hu hv hnul hsr hx0]
    refine Builds.mB (by rop) hn hx0 rg0 hx3 rg3 hm4 fun ex R hex' m => ?_
    up m [hn hu hv hnul hsr]
  all_goals
    exact tail hn hu hv hsr hnul hex'

/-! ### A function of a body: closure conversion and splicing (`funB`) -/

mutual
/-- The plan functions an instruction applies, its nested blocks' included. -/
def Instr.calls : Instr → List Nat
  | .apply f _ => [f]
  | .ite _ t _ e _ => Instr.callsB t ++ Instr.callsB e
  | .loop _ _ b .. => Instr.callsB b
  | _ => []
/-- `Instr.calls` of a block. -/
def Instr.callsB : List Instr → List Nat
  | [] => []
  | i :: is => i.calls ++ Instr.callsB is
end

/-- Each function applies only earlier ones (`Plan`'s invariant): its meaning over the entries before it is then its
    meaning over all, so an equal earlier function (`funB`'s `findIdx?`) means what the new one would. -/
def Ordered (F : Array Fun) : Prop := ∀ i (h : i < F.size), ∀ j ∈ Instr.callsB F[i].body, j < i

/-- `cloTys` throws only for a register no reader and no result slot types: it never reaches `defTy`'s walk, so it does
    not depend on the enclosing block `is` (nor on `Ordered`: the walk's bounds only matter for the registers that fall
    through to the definition, which `hty` of `funB_builds` quantifies over as any `is`). -/
theorem cloTys_ok (fs gs : Array Fun) (body : Array Instr) (n : Nat) (r : Array Nat) (rtys : List Ty)
    (cs : List Nat)
    (h : ∀ a ∈ cs, ∃ t, (useTyB fs a body.toList <|> (r.toList.idxOf? a).bind (rtys[·]?)) = some t) :
    ∃ ts, ∀ is, cloTys fs gs is body n r rtys cs = .ok ts := by
  induction cs with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons a cs ih =>
    obtain ⟨t, ht⟩ := h a (by simp)
    obtain ⟨ts, hts⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨t :: ts, fun is => ?_⟩
    have e := hts is
    unfold cloTys at e ⊢
    dsimp only at e ⊢
    rw [List.mapM_cons, ht]
    simp only [bind, Except.bind, e]
    rfl

/-- `h` moves the registers `E0` to `E0'`: each `a < E0.size` with `P a` reads alike at `h a`, and a register after
    `E0` is shifted to the same place after `E0'`. -/
def Moves (h : Nat → Nat) (P : Nat → Prop) (E0 E0' : Array Val) : Prop :=
  (∀ a, a < E0.size → P a → E0'[h a]? = E0[a]?) ∧ ∀ a, E0.size ≤ a → h a = a - E0.size + E0'.size

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

section moves
variable {h : Nat → Nat} {P : Nat → Prop} {E0 E0' : Array Val}

theorem Moves.get (hm : Moves h P E0 E0') (X : Array Val) {a : Nat} (hp : P a) :
    (E0' ++ X)[h a]? = (E0 ++ X)[a]? := by
  rcases Nat.lt_or_ge a E0.size with ha | ha
  · have e := hm.1 a ha hp
    have hl : h a < E0'.size := by
      rcases Nat.lt_or_ge (h a) E0'.size with hl | hl
      · exact hl
      · rw [Array.getElem?_eq_none hl, Array.getElem?_eq_getElem ha] at e; cases e
    rw [Array.getElem?_append_left hl, Array.getElem?_append_left ha, e]
  · rw [hm.2 a ha, Array.getElem?_append_right (by omega), Array.getElem?_append_right ha]
    congr 1; omega

theorem Moves.reg (hm : Moves h P E0 E0') (X : Array Val) {who : String} {a : Nat} {v : Val} (hp : P a)
    (hr : reg (E0 ++ X) who a = .ok v) : reg (E0' ++ X) who (h a) = .ok v := by
  unfold Plan.reg at hr ⊢; rw [hm.get X hp]
  cases e : (E0 ++ X)[a]? with
  | none => rw [e] at hr; cases hr
  | some w => rw [e] at hr; exact hr

theorem Moves.mapM (hm : Moves h P E0 E0') (X : Array Val) (who : String) :
    ∀ (as : List Nat) {vs : List Val}, (∀ a ∈ as, P a) → as.mapM (Plan.reg (E0 ++ X) who) = .ok vs →
      (as.map h).mapM (Plan.reg (E0' ++ X) who) = .ok vs
  | [], _, _, hr => hr
  | a :: as, _, hp, hr => by
    rw [List.mapM_cons] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    obtain ⟨l, hl, hr⟩ := bind_ok hr
    rw [List.map_cons, List.mapM_cons, hm.reg X (hp a (by simp)) hv,
      hm.mapM X who as (fun b hb => hp b (by simp [hb])) hl]
    exact hr

theorem Moves.mapMA (hm : Moves h P E0 E0') (X : Array Val) (who : String) {as : Array Nat} {vs : Array Val}
    (hp : ∀ a ∈ as.toList, P a) (hr : as.mapM (Plan.reg (E0 ++ X) who) = .ok vs) :
    (as.map h).mapM (Plan.reg (E0' ++ X) who) = .ok vs := by
  rw [Array.mapM_eq_mapM_toList] at hr ⊢
  rw [Array.toList_map]
  obtain ⟨l, hl, hr⟩ := bind_ok hr
  rw [hm.mapM X who _ hp hl]; exact hr

end moves

theorem P_of_filter {P : Nat → Prop} {base : Nat} {L : List Nat} (hP : ∀ a ∈ L.filter (· < base), P a)
    (hb : ∀ a, base ≤ a → P a) : ∀ a ∈ L, P a := fun a ha => by
  rcases Nat.lt_or_ge a base with h | h
  · exact hP a (List.mem_filter.2 ⟨ha, by simpa using h⟩)
  · exact hb a h

theorem rounds_moves {h : Nat → Nat} {P : Nat → Prop} {E0 E0' X : Array Val}
    {step step' : Array Val → Writes → Except String (Array Val × Writes)} {out : Array Nat} {d : Nat}
    {msg : String} (hm : Moves h P E0 E0') (hp : ∀ a ∈ out.toList ++ [d], P a)
    (hs : ∀ s ws p, step s ws = .ok p → ∃ Y, p.1 = E0 ++ (X ++ s ++ Y) ∧ step' s ws = .ok (E0' ++ (X ++ s ++ Y), p.2)) :
    ∀ c s ws q, rounds step out d msg c s ws = .ok q → rounds step' (out.map h) (h d) msg c s ws = .ok q
  | 0, _, _, _, hr => by cases hr
  | c + 1, s, ws, q, hr => by
    unfold rounds at hr ⊢
    obtain ⟨⟨xs, ws1⟩, hst, hr⟩ := bind_ok hr
    obtain ⟨Y, hY, hst'⟩ := hs s ws _ hst
    simp only at hY; subst hY
    rw [hst', ok_bind]; dsimp only
    obtain ⟨s', ho, hr⟩ := bind_ok hr
    rw [hm.mapMA _ _ (fun a ha => hp a (by simp [ha])) ho, ok_bind]
    obtain ⟨v, hd, hr⟩ := bind_ok hr
    rw [hm.reg _ (hp d (by simp)) hd, ok_bind]
    split at hr
    · exact hr
    · exact rounds_moves hm hp hs c s' ws1 q hr
    · cases hr

section sim
variable {h : Nat → Nat} {P : Nat → Prop} {E0 E0' : Array Val} {base : Nat}
  {fs' : Array Sem}

mutual
/-- An instruction run after `E0 ++ X` that reads only registers `P` holds of, renamed by `h`, runs alike after
    `E0' ++ X`: it appends the same registers and writes. -/
theorem runI_moves (hm : Moves h P E0 E0') (hb : ∀ a, base ≤ a → P a) :
    ∀ (i : Instr) (X : Array Val) (ws : Writes) (p : Array Val × Writes), (∀ a ∈ reads base i, P a) →
      (∀ j ∈ i.calls, fs'[j]? = fs[j]?) → runI abi fs gs i (E0 ++ X) ws = .ok p →
      ∃ Y, p.1 = E0 ++ X ++ Y ∧ runI abi fs' gs (i.rename h) (E0' ++ X) ws = .ok (E0' ++ X ++ Y, p.2)
  | .lit v, X, ws, p, _, _, hr => by
    simp only [runI] at hr; cases hr
    exact ⟨#[v], by simp, by rw [← Array.push_eq_append]; rfl⟩
  | .call sym as, X, ws, p, hp, _, hr => by
    have hv' := fun {vs} => hm.mapMA (vs := vs) X sym (as := as) (fun a ha => hp a (by simpa [reads] using ha))
    simp only [runI] at hr
    cases hk : abi sym with
    | none => rw [hk] at hr; cases hr
    | some k =>
      rw [hk] at hr; simp only at hr
      obtain ⟨vs, hv, hr⟩ := bind_ok hr
      cases hkr : k.run with
      | inl f =>
        rw [hkr] at hr; simp only at hr
        obtain ⟨out, hf, hr⟩ := bind_ok hr
        split at hr
        · rename_i hs; cases hr
          exact ⟨out, rfl, runI_call hk hkr (hv' hv) hf (by simpa using hs)⟩
        · cases hr
      | inr act =>
        rw [hkr] at hr; simp only at hr
        split at hr
        · rename_i hs; cases hr
          exact ⟨#[], by simp, by simp [Instr.rename, runI, hk, hv' hv, hkr, hs, ok_bind, pure, Except.pure]⟩
        · cases hr
  | .readOpt .., X, ws, p, _, _, hr => by simp only [runI] at hr; cases hr
  | .fail msg as, X, ws, p, _, _, hr => by
    simp only [runI] at hr
    obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨_, _, hr⟩ := bind_ok hr
    cases hr
  | .apply f as, X, ws, p, hp, hc, hr => by
    simp only [runI] at hr
    cases hg : fs[f]? with
    | none => rw [hg] at hr; cases hr
    | some g =>
      rw [hg] at hr; simp only at hr
      obtain ⟨vs, hv, hr⟩ := bind_ok hr
      obtain ⟨⟨o, ws1⟩, ho, hr⟩ := bind_ok hr
      cases hr
      refine ⟨o, rfl, ?_⟩
      simp only [Instr.rename, runI, (hc f (by simp [Instr.calls])).trans hg,
        hm.mapMA X _ (fun a ha => hp a (by simpa [reads] using ha)) hv, ok_bind, ho]
      rfl
  | .global g, X, ws, p, _, _, hr => by
    simp only [runI] at hr
    cases hg : gs[g]? with
    | none => rw [hg] at hr; cases hr
    | some v =>
      rw [hg] at hr; cases hr
      exact ⟨v, rfl, by simp [Instr.rename, runI, hg, pure, Except.pure]⟩
  | .ctor tag os ss, X, ws, p, hp, _, hr => by
    simp only [runI] at hr
    obtain ⟨a, ha, hr⟩ := bind_ok hr
    obtain ⟨b, hb', hr⟩ := bind_ok hr
    cases hr
    refine ⟨#[.ctor tag a b], by simp, ?_⟩
    simp only [Instr.rename, runI, hm.mapMA X _ (fun x hx => hp x (by simp [reads, hx])) ha,
      hm.mapMA X _ (fun x hx => hp x (by simp [reads, hx])) hb', ok_bind]
    simp [pure, Except.pure]
  | .proj x tag i t, X, ws, p, hp, _, hr => by
    simp only [runI] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    simp only [Instr.rename, runI, hm.reg X (hp x (by simp [reads])) hv, ok_bind]
    cases v
    all_goals try (cases hr; done)
    rename_i tag' os ss
    dsimp only at hr ⊢
    split at hr
    · rename_i htag
      rw [if_pos htag]; simp only [pure_bind] at hr ⊢
      cases hoi : os[i]? with
      | none => rw [hoi] at hr; cases hr
      | some w =>
        rw [hoi] at hr; dsimp only at hr ⊢
        split at hr
        · rename_i hty; cases hr
          exact ⟨#[w], by simp, by rw [if_pos hty]; simp [pure, Except.pure]⟩
        · cases hr
    · cases hr
  | .isTag x tag, X, ws, p, hp, _, hr => by
    simp only [runI] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    simp only [Instr.rename, runI, hm.reg X (hp x (by simp [reads])) hv, ok_bind]
    cases v
    all_goals try (cases hr; done)
    rename_i tag' os ss
    cases hr
    exact ⟨#[.bit (tag' == tag)], by simp, by simp [pure, Except.pure]⟩
  | .sproj x tag nobj ss i, X, ws, p, hp, _, hr => by
    simp only [runI] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    simp only [Instr.rename, runI, hm.reg X (hp x (by simp [reads])) hv, ok_bind]
    cases v
    all_goals try (cases hr; done)
    rename_i tag' os vs
    dsimp only at hr ⊢
    split at hr
    · rename_i htag
      rw [if_pos htag]; simp only [pure_bind] at hr ⊢
      cases hoi : vs[i]? with
      | none => rw [hoi] at hr; cases hr
      | some w =>
        rw [hoi] at hr; cases hr
        exact ⟨#[w], by simp, by simp [pure, Except.pure]⟩
    · cases hr
  | .part x i, X, ws, p, hp, _, hr => by
    simp only [runI] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    simp only [Instr.rename, runI, hm.reg X (hp x (by simp [reads])) hv, ok_bind]
    cases v
    all_goals try (cases hr; done)
    rename_i bs
    dsimp only at hr ⊢
    cases hoi : bs[i]? with
    | none => rw [hoi] at hr; cases hr
    | some w =>
      rw [hoi] at hr; cases hr
      exact ⟨#[.bytes w], by simp, by simp [pure, Except.pure]⟩
  | .ite c t rt e re, X, ws, p, hp, hc, hr => by
    have hpl : ∀ a ∈ readsB base t ++ rt.toList ++ readsB base e ++ re.toList, P a :=
      P_of_filter (fun a ha => hp a (by simp only [reads]; exact List.mem_cons_of_mem _ ha)) hb
    simp only [runI] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    simp only [Instr.rename, runI, hm.reg X (hp c (by simp [reads])) hv, ok_bind]
    cases v
    all_goals try (cases hr; done)
    rename_i bt
    cases bt
    all_goals
      dsimp only at hr ⊢
      obtain ⟨⟨xs, ws1⟩, hrun, hr⟩ := bind_ok hr
      obtain ⟨Y, hY, hrun'⟩ := runB_moves hm hb _ X ws _ (fun a ha => hpl a (by simp [ha]))
        (fun j hj => hc j (by simp [Instr.calls, hj])) hrun
      simp only at hY; subst hY
      dsimp only at hr
      obtain ⟨o, ho, hr⟩ := bind_ok hr
      cases hr
      refine ⟨o, rfl, ?_⟩
      rw [hrun', ok_bind]; dsimp only
      rw [Array.append_assoc] at ho
      have ho' := hm.mapMA (X ++ Y) _ (fun a ha => hpl a (by simp [ha])) ho
      rw [← Array.append_assoc] at ho'
      simp only [ho', ok_bind]; rfl
  | .loop k init b out d msg, X, ws, p, hp, hc, hr => by
    have hpl : ∀ a ∈ readsB base b ++ out.toList ++ [d], P a :=
      P_of_filter (fun a ha => hp a (by simp only [reads]; exact List.mem_append_right _ ha)) hb
    simp only [runI] at hr
    obtain ⟨v, hv, hr⟩ := bind_ok hr
    simp only [Instr.rename, runI, hm.reg X (hp k (by simp [reads])) hv, ok_bind]
    cases v
    all_goals try (cases hr; done)
    rename_i cap
    obtain ⟨s0, hs0, hr⟩ := bind_ok hr
    obtain ⟨⟨s, ws1⟩, hro, hr⟩ := bind_ok hr
    cases hr
    refine ⟨s, rfl, ?_⟩
    dsimp only
    rw [hm.mapMA X _ (fun a ha => hp a (by simp [reads, ha])) hs0, ok_bind]
    have hro' := rounds_moves (X := X) (step' := fun s ws => runB abi fs' gs (Instr.renameB h b) (E0' ++ X ++ s) ws)
      hm (fun a ha => hpl a (by simp at ha ⊢; rcases ha with ha | ha <;> simp [ha]))
      (fun s ws q hq => by
        rw [Array.append_assoc] at hq
        obtain ⟨Y, hY, hq'⟩ := runB_moves hm hb b (X ++ s) ws q (fun a ha => hpl a (by simp [ha]))
          (fun j hj => hc j (by simp [Instr.calls, hj])) hq
        refine ⟨Y, by rw [hY]; simp [Array.append_assoc], ?_⟩
        show runB abi fs' gs (Instr.renameB h b) (E0' ++ X ++ s) ws = _
        rw [Array.append_assoc, hq']; simp [Array.append_assoc]) _ _ _ _ hro
    rw [hro', ok_bind]; rfl

/-- `runI_moves` of a block. -/
theorem runB_moves (hm : Moves h P E0 E0') (hb : ∀ a, base ≤ a → P a) :
    ∀ (l : List Instr) (X : Array Val) (ws : Writes) (p : Array Val × Writes), (∀ a ∈ readsB base l, P a) →
      (∀ j ∈ Instr.callsB l, fs'[j]? = fs[j]?) → runB abi fs gs l (E0 ++ X) ws = .ok p →
      ∃ Y, p.1 = E0 ++ X ++ Y ∧ runB abi fs' gs (Instr.renameB h l) (E0' ++ X) ws = .ok (E0' ++ X ++ Y, p.2)
  | [], X, ws, p, _, _, hr => by
    simp only [runB] at hr; cases hr
    exact ⟨#[], by simp, by simp [Instr.renameB, runB, pure, Except.pure]⟩
  | i :: l, X, ws, p, hp, hc, hr => by
    simp only [runB] at hr
    obtain ⟨⟨xs, ws1⟩, hi, hr⟩ := bind_ok hr
    obtain ⟨Y, hY, hi'⟩ := runI_moves hm hb i X ws _ (fun a ha => hp a (by simp [readsB, ha]))
      (fun j hj => hc j (by simp [Instr.callsB, hj])) hi
    simp only at hY; subst hY
    rw [Array.append_assoc] at hr
    obtain ⟨Z, hZ, hl'⟩ := runB_moves hm hb l (X ++ Y) ws1 p (fun a ha => hp a (by simp [readsB, ha]))
      (fun j hj => hc j (by simp [Instr.callsB, hj])) hr
    refine ⟨Y ++ Z, by rw [hZ]; simp [Array.append_assoc], ?_⟩
    simp only [Instr.renameB, runB, hi', ok_bind]
    rw [Array.append_assoc, hl']; simp [Array.append_assoc]
end

end sim

mutual
theorem calls_rename (f : Nat → Nat) : ∀ i : Instr, (i.rename f).calls = i.calls
  | .lit _ | .call .. | .readOpt .. | .fail .. | .apply .. | .global _ | .ctor .. | .proj .. | .isTag .. | .sproj .. | .part .. =>
    rfl
  | .ite _ t _ e _ => by simp only [Instr.rename, Instr.calls, callsB_rename f t, callsB_rename f e]
  | .loop _ _ b .. => by simp only [Instr.rename, Instr.calls, callsB_rename f b]
theorem callsB_rename (f : Nat → Nat) : ∀ l : List Instr, Instr.callsB (Instr.renameB f l) = Instr.callsB l
  | [] => rfl
  | i :: l => by simp only [Instr.renameB, Instr.callsB, calls_rename f i, callsB_rename f l]
end

theorem renameB_eq (f : Nat → Nat) : ∀ l : List Instr, Instr.renameB f l = l.map (·.rename f)
  | [] => rfl
  | i :: l => by simp only [Instr.renameB, List.map_cons, renameB_eq f l]

theorem mapM_reg_getD {rs : Array Val} {who : String} : ∀ {as : List Nat} {vs : List Val},
    as.mapM (reg rs who) = .ok vs → ∀ i, i < as.length → ∀ d, rs[as.getD i d]? = vs[i]?
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | a :: as, vs, h, i, hi, d => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨l, hl, h⟩ := bind_ok h
    cases h
    cases i with
    | zero =>
      unfold reg at hv
      cases e : rs[a]? with
      | none => rw [e] at hv; cases hv
      | some w => rw [e] at hv; cases hv; simp [e]
    | succ i => simpa using mapM_reg_getD hl i (by simp at hi; omega) d

theorem mapM_reg_lt {rs : Array Val} {who : String} : ∀ (l : List Nat), (∀ c ∈ l, c < rs.size) →
    l.mapM (reg rs who) = .ok (l.map (rs[·]?.getD default))
  | [], _ => rfl
  | c :: l, h => by
    have hc : reg rs who c = .ok (rs[c]?.getD default) := by
      unfold reg; rw [Array.getElem?_eq_getElem (h c (by simp))]; rfl
    rw [List.mapM_cons, hc, mapM_reg_lt l (fun d hd => h d (by simp [hd]))]; rfl

theorem getElem?_idxOf {a : Nat} : ∀ {l : List Nat}, a ∈ l → l[l.idxOf a]? = some a
  | b :: l, h => by
    rw [List.idxOf_cons]
    cases hb : (b == a) with
    | true => simp at hb; subst hb; simp
    | false =>
      simp only [cond_false]; simp at hb
      have : a ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      simpa using getElem?_idxOf this

theorem mem_eraseDups_loop {a : Nat} : ∀ (as bs : List Nat),
    a ∈ List.eraseDupsBy.loop (fun x y => x == y) as bs ↔ a ∈ as ∨ a ∈ bs
  | [], bs => by simp [List.eraseDupsBy.loop]
  | c :: as, bs => by
    simp only [List.eraseDupsBy.loop]
    split
    · rename_i h
      have hc : c ∈ bs := by simpa using h
      rw [mem_eraseDups_loop as bs]; simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1) <;> simp [h1]
      · rintro ((h1 | h1) | h1)
        · subst h1; exact Or.inr hc
        · exact Or.inl h1
        · exact Or.inr h1
    · rw [mem_eraseDups_loop as (c :: bs)]; simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1 | h1) <;> simp [h1]
      · rintro ((h1 | h1) | h1) <;> simp [h1]

theorem mem_eraseDups {a : Nat} {l : List Nat} : a ∈ l.eraseDups ↔ a ∈ l := by
  simp only [List.eraseDups, List.eraseDupsBy]; rw [mem_eraseDups_loop]; simp

/-- A builder `m` answering `(r', y)` and appending `js`, which define `ys`, then `kk` on its answer. -/
theorem Builds.of_run {abi : String → Option Kernel} {β : Type} {m : Bld (Array Nat × β)}
    {kk : Array Nat × β → Bld (Array Nat)} {fg fg2 fg' : Array Fun × Array Fun} {rs ys out : Array Val}
    {r' : Array Nat} {y : β} {js : Array Instr}
    (hm : ∀ is, m.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok ((r', y), is ++ js, (rs ++ ys).size, fg2.1, fg2.2, fun _ => Pure.pure none))
    (h1 : ∃ a, fg2.1 = fg.1 ++ a) (h2 : GExt I fg fg2)
    (hs : ∀ fs gs, Env abi fs gs fg2 → ∀ ws, runB abi fs gs js.toList rs ws = .ok (rs ++ ys, ws))
    (hk : Builds abi I fg2 fg' (kk (r', y)) (rs ++ ys) out) : Builds abi I fg fg' (m >>= kk) rs out := by
  obtain ⟨⟨a2, ha2⟩, hb2, hk⟩ := hk
  obtain ⟨a1, ha1⟩ := h1; have hb1 := h2
  refine ⟨⟨a1 ++ a2, by rw [ha2, ha1, Array.append_assoc]⟩, hb1.trans hb2,
    fun is => ?_⟩
  obtain ⟨js2, xs2, r2, hr2, hs2, hm2⟩ := hk (is ++ js)
  refine ⟨js ++ js2, ys ++ xs2, r2, ?_, fun fs gs hE ws => ?_, fun who => by simpa [Array.append_assoc] using hm2 who⟩
  · simp only [StateT.run_bind, hm, ok_bind]; simpa [Array.append_assoc] using hr2
  · rw [Array.toList_append, runB_append, hs fs gs (Env.mono ⟨a2, ha2⟩ hb2 hE) ws, ok_bind]
    simpa [Array.append_assoc] using hs2 fs gs hE ws

theorem moves_splice {rs : Array Val} {args : List Nat} {l : List Val} {who : String}
    (hl : args.mapM (reg rs who) = .ok l) :
    Moves (spliceReg rs.size args.length args) (fun _ => True) (rs ++ l.toArray) rs := by
  have hlen := mapM_ok_length args hl
  refine ⟨fun a ha _ => ?_, fun a ha => ?_⟩
  · simp only [Array.size_append, List.size_toArray] at ha
    unfold spliceReg
    by_cases h1 : a < rs.size
    · rw [if_pos h1, Array.getElem?_append_left h1]
    · rw [if_neg h1, if_pos (by omega), Array.getElem?_append_right (by omega), mapM_reg_getD hl _ (by omega)]
      simp
  · simp only [Array.size_append, List.size_toArray] at ha ⊢
    unfold spliceReg; rw [if_neg (by omega), if_neg (by omega)]; omega

theorem moves_clo {rs pv : Array Val} {cs : List Nat} :
    Moves (cloReg rs.size pv.size cs) (fun a => a < rs.size → a ∈ cs) (rs ++ pv)
      (pv ++ (cs.map (rs[·]?.getD default)).toArray) := by
  refine ⟨fun a ha hp => ?_, fun a ha => ?_⟩
  · simp only [Array.size_append] at ha
    unfold cloReg
    by_cases h1 : a < rs.size
    · rw [if_pos h1, Array.getElem?_append_left h1, Array.getElem?_append_right (by omega),
        show pv.size + cs.idxOf a - pv.size = cs.idxOf a by omega]
      simp [List.getElem?_map, getElem?_idxOf (hp h1), Array.getElem?_eq_getElem h1]
    · rw [if_neg h1, if_pos (by omega), Array.getElem?_append_left (by omega),
        Array.getElem?_append_right (by omega)]
  · simp only [Array.size_append, List.size_toArray, List.length_map] at ha ⊢
    unfold cloReg; rw [if_neg (by omega), if_neg (by omega)]; omega

theorem addFun_spec (fs : Array Fun) (F : Fun) :
    ((addFun fs F).2 = fs ∧ ∃ h : (addFun fs F).1 < fs.size, fs[(addFun fs F).1] = F) ∨
      ((addFun fs F).2 = fs.push F ∧ (addFun fs F).1 = fs.size) := by
  unfold addFun
  cases e : fs.findIdx? (· == F) with
  | none => exact Or.inr ⟨rfl, rfl⟩
  | some i =>
    obtain ⟨h, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 e
    dsimp only
    exact Or.inl ⟨rfl, h, by simpa using hp⟩

/-- Pushing a function that applies only functions already there keeps the functions `Ordered`. -/
theorem Ordered.push {fs : Array Fun} {F : Fun} (ho : Ordered fs) (hF : ∀ j ∈ Instr.callsB F.body, j < fs.size) :
    Ordered (fs.push F) := fun i h j hj => by
  simp only [Array.size_push] at h
  by_cases hi : i < fs.size
  · rw [Array.getElem_push_lt hi] at hj; exact ho i hi j hj
  · obtain rfl : i = fs.size := by omega
    rw [Array.getElem_push_eq] at hj; exact hF j hj

/-- `addFun` keeps the functions `Ordered` and only appends, given that `F` applies only functions already there. -/
theorem addFun_ordered {fs : Array Fun} {F : Fun} (ho : Ordered fs) (hF : ∀ j ∈ Instr.callsB F.body, j < fs.size) :
    Ordered (addFun fs F).2 ∧ ∃ a, (addFun fs F).2 = fs ++ a := by
  rcases addFun_spec fs F with ⟨e2, -⟩ | ⟨e2, -⟩
  · rw [e2]; exact ⟨ho, #[], by simp⟩
  · rw [e2]; exact ⟨ho.push hF, #[F], by simp⟩

theorem addFun_lt (fs : Array Fun) (F : Fun) : (addFun fs F).1 < (addFun fs F).2.size := by
  rcases addFun_spec fs F with ⟨e2, h, -⟩ | ⟨e2, e1⟩
  · rw [e2]; exact h
  · rw [e2, e1]; simp

/-! ### Builders only grow the functions and globals `Ordered` (`Grows`) -/

theorem callsB_append (l₁ l₂ : List Instr) : Instr.callsB (l₁ ++ l₂) = Instr.callsB l₁ ++ Instr.callsB l₂ := by
  induction l₁ with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, Instr.callsB, ih, List.append_assoc]

/-- The builder state `s` to `s'`: if the functions are `Ordered` and the block applies only them, so they are after,
    the block likewise, and the functions and globals only gain entries at the end. -/
def GStep (I : Array Fun × Array Fun → Prop) (s s' : Array Instr × Nat × Array Fun × Array Fun × Pre) : Prop :=
  Ordered s.2.2.1 → (∀ j ∈ Instr.callsB s.1.toList, j < s.2.2.1.size) →
    Ordered s'.2.2.1 ∧ (∀ j ∈ Instr.callsB s'.1.toList, j < s'.2.2.1.size) ∧ (∃ a, s'.2.2.1 = s.2.2.1 ++ a) ∧
      GExt I (s.2.2.1, s.2.2.2.1) (s'.2.2.1, s'.2.2.2.1) ∧ s'.2.2.2.2 = s.2.2.2.2

/-- Every run of `b` that succeeds is a `GStep`: it keeps the plan's functions `Ordered` (`Plan`'s invariant) and only
    appends to them and the globals. It holds for the builders made of the primitives, which `apply` (checking its
    function is earlier) makes true of `funB` and everything built on it. -/
def Grows (I : Array Fun × Array Fun → Prop) {α : Type} (b : Bld α) : Prop := ∀ s x s', b.run s = .ok (x, s') → GStep I s s'

theorem GStep.refl (s : Array Instr × Nat × Array Fun × Array Fun × Pre) : GStep I s s := fun ho hc =>
  ⟨ho, hc, ⟨#[], by simp⟩, GExt.refl _, rfl⟩

theorem GStep.trans {s s₁ s₂ : Array Instr × Nat × Array Fun × Array Fun × Pre} (h₁ : GStep I s s₁) (h₂ : GStep I s₁ s₂) :
    GStep I s s₂ := fun ho hc => by
  obtain ⟨o1, c1, ⟨a1, e1⟩, d1, p1⟩ := h₁ ho hc
  obtain ⟨o2, c2, ⟨a2, e2⟩, d2, p2⟩ := h₂ o1 c1
  exact ⟨o2, c2, ⟨a1 ++ a2, by rw [e2, e1, Array.append_assoc]⟩, d1.trans d2, p2.trans p1⟩

/-- Pushing `i` whose applied functions are already there. -/
theorem GStep.push (is : Array Instr) (n : Nat) (fs gs : Array Fun) (pre : Pre) (i : Instr) (n' : Nat)
    (h : ∀ j ∈ i.calls, j < fs.size) : GStep I (is, n, fs, gs, pre) (is.push i, n', fs, gs, pre) := fun ho hc =>
  ⟨ho, fun j hj => by
    simp only [Array.toList_push, callsB_append, Instr.callsB, List.append_nil, List.mem_append] at hj
    exact hj.elim (hc j) (h j), ⟨#[], by simp⟩, GExt.refl _, rfl⟩

theorem Grows.pure {α : Type} (x : α) : Grows I (Pure.pure x : Bld α) := fun s y s' h => by
  simp [StateT.run_pure] at h
  obtain ⟨-, rfl⟩ := h; exact GStep.refl _

theorem Grows.bind {α β : Type} {m : Bld α} {f : α → Bld β} (hm : Grows I m) (hf : ∀ a, Grows I (f a)) :
    Grows I (m >>= f) := fun s x s' h => by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := bind_ok h
  exact (hm _ _ _ h₁).trans (hf a _ _ _ h₂)

theorem Grows.throw {α : Type} (e : BErr) : Grows I (throwThe BErr e : Bld α) := fun s x s' h => by
  simp [throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h

theorem Grows.mapM {α β : Type} {f : α → Bld β} (hf : ∀ a, Grows I (f a)) : ∀ l : List α, Grows I (l.mapM f)
  | [] => Grows.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun _ => (Grows.mapM hf l).bind fun _ => Grows.pure _

theorem Grows.emit {i : Instr} (hi : i.calls = []) (nres : Nat) : Grows I (Plan.emit i nres) :=
    fun ⟨is, n, fs, gs, pre⟩ x s' h => by
  have : (Plan.emit i nres).run (is, n, fs, gs, pre) = .ok ((List.range' n nres).toArray, (is.push i, n + nres, fs, gs, pre)) := rfl
  rw [this] at h
  obtain ⟨-, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
  exact GStep.push _ _ _ _ _ _ _ (by simp [hi])

theorem err_bind_eq {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl

theorem emit_ok (i : Instr) (nres : Nat) (is : Array Instr) (n : Nat) (fs gs : Array Fun) (pre : Pre) :
    (Plan.emit i nres).run (is, n, fs, gs, pre) = .ok ((List.range' n nres).toArray, (is.push i, n + nres, fs, gs, pre)) := rfl

theorem block_ok {b : Bld (Array Nat)} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre} {r : Array Nat}
    {is' : Array Instr} {n' : Nat} {fs' gs' : Array Fun} {pre' : Pre}
    (hr : b.run (#[], n, fs, gs, pre) = .ok (r, is', n', fs', gs', pre')) :
    (block b).run (is, n, fs, gs, pre) = .ok ((is'.toList, r), (is, n, fs', gs', pre')) := by
  simp [block, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, liftM, monadLift_self, hr,
    ok_bind, Functor.map, Except.map] <;> rfl

theorem block_err {b : Bld (Array Nat)} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre} {e : BErr}
    (hr : b.run (#[], n, fs, gs, pre) = .error e) : (block b).run (is, n, fs, gs, pre) = .error e := by
  simp [block, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hr, err_bind_eq,
    Functor.map, Except.map]

/-- What `block b` leaves: the block `is` as it was, the functions and globals `b` grew, and the new block's calls
    inside them. -/
theorem block_spec {b : Bld (Array Nat)} (hb : Grows I b) {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre}
    {x : List Instr × Array Nat} {s' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    (h : (block b).run (is, n, fs, gs, pre) = .ok (x, s')) (ho : Ordered fs) :
    s'.1 = is ∧ s'.2.1 = n ∧ Ordered s'.2.2.1 ∧ (∀ j ∈ Instr.callsB x.1, j < s'.2.2.1.size) ∧
      (∃ a, s'.2.2.1 = fs ++ a) ∧ GExt I (fs, gs) (s'.2.2.1, s'.2.2.2.1) ∧ s'.2.2.2.2 = pre := by
  cases hr : b.run (#[], n, fs, gs, pre) with
  | error e => rw [block_err hr] at h; cases h
  | ok p =>
    obtain ⟨r, is', n', fs', gs', pre'⟩ := p
    obtain ⟨o1, c1, ⟨a1, e1⟩, d1, p1⟩ := hb _ _ _ hr ho (by simp [Instr.callsB])
    rw [block_ok hr] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, rfl, o1, c1, ⟨a1, e1⟩, d1, p1⟩

theorem Grows.block {b : Bld (Array Nat)} (hb : Grows I b) : Grows I (block b) := fun ⟨is, n, fs, gs, pre⟩ x s' h ho hc => by
  obtain ⟨e1, e2, o, -, ⟨a, ea⟩, ec, ep⟩ := block_spec hb h ho
  refine ⟨o, fun j hj => ?_, ⟨a, ea⟩, ec, ep⟩
  rw [e1] at hj; have := hc j hj; simp only at this; rw [ea]; simp; omega

theorem Grows.ite {c : Nat} {t e : Bld (Array Nat)} (ht : Grows I t) (he : Grows I e) : Grows I (Plan.ite c t e) :=
    fun ⟨is, n, fs, gs, pre⟩ x s' h ho hc => by
  cases h1 : (Plan.block t).run (is, n, fs, gs, pre) with
  | error _ => simp only [Plan.ite, StateT.run_bind, h1, err_bind_eq] at h; cases h
  | ok p1 =>
    obtain ⟨⟨ti, rt⟩, is₁, n₁, fs₁, gs₁, pre₁⟩ := p1
    obtain ⟨e1, e2, o1, c1, ⟨a1, ea1⟩, eb1, ep1⟩ := block_spec ht h1 ho
    simp only at e1 e2 o1 c1 ea1 eb1 ep1; subst e1 e2 ep1
    cases h2 : (Plan.block e).run (is₁, n₁, fs₁, gs₁, pre₁) with
    | error _ => simp only [Plan.ite, StateT.run_bind, h1, h2, ok_bind, err_bind_eq] at h; cases h
    | ok p2 =>
      obtain ⟨⟨ei, re⟩, is₂, n₂, fs₂, gs₂, pre₂⟩ := p2
      obtain ⟨e1, e2, o2, c2, ⟨a2, ea2⟩, eb2, ep2⟩ := block_spec he h2 o1
      simp only at e1 e2 o2 c2 ea2 eb2 ep2; subst e1 e2 ep2
      by_cases hs : rt.size = re.size
      · simp [Plan.ite, StateT.run_bind, h1, h2, ok_bind, hs, emit_ok] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨o2, fun j hj => ?_, ⟨a1 ++ a2, ?_⟩, ?_, rfl⟩
        · simp only [Array.toList_push, callsB_append, Instr.callsB, Instr.calls, List.append_nil, List.mem_append] at hj
          rcases hj with hj | hj | hj
          · have := hc j hj; rw [ea2, ea1]; simp at this ⊢; omega
          · have := c1 j hj; rw [ea2]; simp; omega
          · exact c2 j hj
        · rw [ea2, ea1, Array.append_assoc]
        · exact eb1.trans eb2
      · simp [Plan.ite, StateT.run_bind, h1, h2, ok_bind, hs, throwThe, MonadExceptOf.throw, MonadExcept.throw,
          Functor.map, Except.map, err_bind_eq] at h

theorem Grows.apply (f : Nat) (args : Array Nat) (nres : Nat) : Grows I (Plan.apply f args nres) :=
    fun ⟨is, n, fs, gs, pre⟩ x s' h => by
  by_cases hf : f < fs.size
  · rw [apply_run hf, emit_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact GStep.push _ _ _ _ _ _ _ (by simp [Instr.calls, hf])
  · simp [Plan.apply, StateT.run_bind, StateT.run_get, hf, throwThe, MonadExceptOf.throw, MonadExcept.throw,
      err_bind_eq, Functor.map, Except.map] at h

theorem Grows.loop {k : Nat} {init : Array Nat} {msg : String} {b : Array Nat → Bld (Array Nat × Nat)}
    (hb : ∀ ps, Grows I (b ps)) : Grows I (Plan.loop k init msg b) := fun ⟨is, n, fs, gs, pre⟩ x s' h ho hc => by
  cases hr : (b (Array.range' n init.size)).run (#[], n + init.size, fs, gs, pre) with
  | error _ => simp [Plan.loop, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hr,
      err_bind_eq, Functor.map, Except.map] at h
  | ok p =>
    obtain ⟨⟨out, d⟩, is', n', fs', gs', pre'⟩ := p
    obtain ⟨o1, c1, ⟨a1, e1⟩, d1, p1⟩ := hb _ _ _ _ hr ho (by simp [Instr.callsB])
    simp only at o1 c1 e1 d1 p1; subst p1
    by_cases hs : out.size = init.size
    · simp [Plan.loop, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hr, hs,
        ok_bind, emit_ok, Functor.map, Except.map] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨o1, fun j hj => ?_, ⟨a1, e1⟩, d1, rfl⟩
      simp only [Array.toList_push, callsB_append, Instr.callsB, Instr.calls, List.append_nil, List.mem_append] at hj
      rcases hj with hj | hj
      · have := hc j hj; simp only at this; rw [e1]; simp; omega
      · exact c1 j hj
    · simp [Plan.loop, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hr, hs,
        ok_bind, throwThe, MonadExceptOf.throw, MonadExcept.throw, err_bind_eq, Functor.map, Except.map] at h

theorem Grows.defFun {ps : Array Ty} {b : Array Nat → Bld (Array Nat)} (hb : ∀ qs, Grows I (b qs)) :
    Grows I (Plan.defFun ps b) := fun ⟨is, n, fs, gs, pre⟩ x s' h ho hc => by
  cases hr : (b (Array.range ps.size)).run (#[], ps.size, fs, gs, fun _ => Pure.pure none) with
  | error _ => simp [Plan.defFun, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hr,
      err_bind_eq, Functor.map, Except.map] at h
  | ok p =>
    obtain ⟨r, body, n', fs', gs', pre'⟩ := p
    obtain ⟨o1, c1, ⟨a1, e1⟩, d1, -⟩ := hb _ _ _ _ hr ho (by simp [Instr.callsB])
    simp only at o1 c1 e1 d1
    simp [Plan.defFun, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hr, ok_bind,
      Functor.map, Except.map] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨o1.push c1, fun j hj => ?_, ⟨a1 ++ #[⟨ps, body.toList, r⟩], ?_⟩,
      d1.trans (GExt.funs (fg' := (fs'.push ⟨ps, body.toList, r⟩, gs')) ⟨_, Array.push_eq_append⟩ rfl), rfl⟩
    · have := hc j hj; simp only at this ⊢; rw [e1]; simp; omega
    · rw [e1]; simp

theorem callsB_map_rename (f : Nat → Nat) (l : List Instr) : Instr.callsB (l.map (·.rename f)) = Instr.callsB l := by
  rw [← renameB_eq, callsB_rename]

theorem Grows.funB {α : Type} {tys : List Ty} {args : List Nat} {b : List Nat → Bld (Array Nat × List Ty × α)}
    (hb : ∀ ps, Grows I (b ps)) : Grows I (Plan.funB tys args b) := fun ⟨is, n, fs, gs, pre⟩ x s' h ho hc => by
  by_cases hk : args.length = tys.length
  · cases hr : (b (List.range' n tys.length)).run (#[], n + tys.length, fs, gs, fun _ => Pure.pure none) with
    | error _ => simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr,
        err_bind_eq, Functor.map, Except.map] at h
    | ok p =>
      obtain ⟨⟨r, rtys, x0⟩, body, m, fs1, gs1, pre1⟩ := p
      obtain ⟨o1, c1, ⟨a1, e1⟩, d1, -⟩ := hb _ _ _ _ hr ho (by simp [Instr.callsB])
      simp only at o1 c1 e1 d1
      by_cases hC : spliceable body = true
      · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
          ok_bind, Functor.map, Except.map] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨o1, fun j hj => ?_, ⟨a1, e1⟩, d1, rfl⟩
        simp only [Array.toList_append, Array.toList_map, callsB_append, callsB_map_rename, List.mem_append] at hj
        rcases hj with hj | hj
        · have := hc j hj; simp only at this; rw [e1]; simp; omega
        · exact c1 j hj
      · have key : ∀ F : Fun, (∀ j ∈ Instr.callsB F.body, j < fs1.size) →
            GStep I (is, n, fs, gs, pre) (is, n, (addFun fs1 F).2, gs1, pre) := fun F hF _ hc' => by
          obtain ⟨hO, a2, e2⟩ := addFun_ordered o1 hF
          refine ⟨hO, fun j hj => ?_, ⟨a1 ++ a2, by rw [e2, e1, Array.append_assoc]⟩,
            d1.trans (GExt.funs (fg' := ((addFun fs1 F).2, gs1)) ⟨a2, e2⟩ rfl), rfl⟩
          have := hc' j hj; simp only at this ⊢; rw [e2, e1]; simp; omega
        simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
          ok_bind, -List.filter_append] at h
        obtain ⟨ctys, hty, h⟩ := bind_ok h
        simp only [Functor.map, Except.map] at h
        split at h
        · cases h
        · rename_i v hv
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          have g2 := Grows.apply (I := I) _ _ _ _ _ _ hv
          exact GStep.trans (key _ (by intro j hj; simp only [callsB_map_rename] at hj; exact c1 j hj)) g2 ho hc
  · simp [Plan.funB, StateT.run_bind, StateT.run_get, hk, throwThe, MonadExceptOf.throw, MonadExcept.throw,
      err_bind_eq, Functor.map, Except.map] at h

/-- `funB tys args b`, then `kk` on its registers and `b`'s value `x`: the body `b` builds after `rs` and the
    parameters `pv` (`args` read), defining `xs` and answering `o`, is spliced in place (`spliceable`) or becomes a
    function (closure conversion, `cloReg`) applied after `rs`; either way `o` follows `rs`. The function may be an
    earlier equal one (`addFun`), which `Ordered` makes mean the same; `hty` says the closure's types do not depend on
    the enclosing block. -/
theorem funB_builds {α : Type} {fg fg1 : Array Fun × Array Fun} {tys : List Ty}
    {args : List Nat} {b : List Nat → Bld (Array Nat × List Ty × α)} {kk : Array Nat × α → Bld (Array Nat)}
    {rs pv xs o out : Array Val} {r : Array Nat} {rtys ctys : List Ty} {x : α} {body : Array Instr}
    (hn : args.length = tys.length) (ha : ∀ who, args.toArray.mapM (reg rs who) = .ok pv)
    (hrun : (b (List.range' rs.size tys.length)).run (#[], rs.size + tys.length, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok ((r, rtys, x), body, (rs ++ pv ++ xs).size, fg1.1, fg1.2, fun _ => Pure.pure none))
    (hbody : ∀ fs gs, Env abi fs gs fg1 → ∀ ws, runB abi fs gs body.toList (rs ++ pv) ws = .ok (rs ++ pv ++ xs, ws))
    (hres : ∀ who, r.mapM (reg (rs ++ pv ++ xs) who) = .ok o) (hfo : Ordered fg.1)
    (hG : Grows I (b (List.range' rs.size tys.length)))
    (hty : ∀ is, cloTys fg1.1 fg1.2 is body rs.size r rtys
      ((readsB rs.size body.toList ++ r.toList).filter (· < rs.size)).eraseDups = .ok ctys)
    (hk : ∀ fg2 r' ys, (∃ a, fg2.1 = fg1.1 ++ a) → fg2.2 = fg1.2 → Ordered fg2.1 →
      (∀ who, r'.mapM (reg (rs ++ ys) who) = .ok o) →
      ∃ fg', Builds abi I fg2 fg' (kk (r', x)) (rs ++ ys) out) :
    ∃ fg', Builds abi I fg fg' (funB tys args b >>= kk) rs out := by
  obtain ⟨F0, G0⟩ := fg; obtain ⟨F1, G1⟩ := fg1
  obtain ⟨hord, hcb, hext1, hext2, -⟩ := hG _ _ _ hrun hfo (by simp [Instr.callsB])
  simp only at hty hord hcb hext1 hext2 hk
  -- the parameters' values, as a list read under any name
  have ha0 := ha ""
  rw [Array.mapM_eq_mapM_toList] at ha0
  obtain ⟨l, hl, hpv⟩ := bind_ok ha0
  cases hpv
  have hlw : ∀ who, args.mapM (reg rs who) = .ok l := fun who => by
    have h := ha who
    rw [Array.mapM_eq_mapM_toList] at h
    obtain ⟨l', hl', e⟩ := bind_ok h
    injection e with e
    have e2 := congrArg Array.toList e; simp at e2; subst e2; exact hl'
  have hlen : l.length = tys.length := (mapM_ok_length args hl).trans hn
  by_cases hC : spliceable body = true
  · -- spliced: the body's instructions renamed by `spliceReg`, after `rs`
    have hm := moves_splice hl
    rw [hn] at hm
    have hsim : ∀ fs gs, Env abi fs gs (F1, G1) → ∀ ws, runB abi fs gs
        (Instr.renameB (spliceReg rs.size tys.length args) body.toList) rs ws = .ok (rs ++ xs, ws) := by
      intro fs gs hE ws
      have h0 : runB abi fs gs body.toList (rs ++ l.toArray ++ #[]) ws = .ok (rs ++ l.toArray ++ xs, ws) := by
        rw [Array.append_empty]; exact hbody fs gs hE ws
      obtain ⟨Y, hY, h'⟩ := runB_moves (base := 0) (fs' := fs) hm (fun _ _ => trivial) body.toList #[] ws _
        (fun _ _ => trivial) (fun _ _ => rfl) h0
      simp only [Array.append_empty] at hY; rw [Array.append_right_inj] at hY; subst hY
      simpa using h'
    have hres' : ∀ who, (r.map (spliceReg rs.size tys.length args)).mapM (reg (rs ++ xs) who) = .ok o :=
      fun who => by simpa using hm.mapMA xs who (fun _ _ => trivial) (hres who)
    obtain ⟨fg', hk'⟩ := hk (F1, G1) _ xs ⟨#[], by simp⟩ rfl hord hres'
    refine ⟨fg', Builds.of_run (fg2 := (F1, G1)) (js := body.map (·.rename (spliceReg rs.size tys.length args)))
      (fun is => ?_) hext1 hext2 (fun fs gs hE ws => ?_) hk'⟩
    · simp [funB, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, liftM, monadLift_self, hn,
        hrun, hC, ok_bind, hlen]
      rw [show rs.size + (tys.length + xs.size) - tys.length = rs.size + xs.size by omega]; rfl
    · rw [Array.toList_map, ← renameB_eq]; exact hsim fs gs hE ws
  · -- applied: the body as a function of the parameters and the enclosing registers `cs` it reads
    let cs := ((readsB rs.size body.toList ++ r.toList).filter (· < rs.size)).eraseDups
    have hcs : ∀ c ∈ cs, c < rs.size := fun c hc => by
      have := (List.mem_filter.1 (mem_eraseDups.1 hc)).2; simpa using this
    let cvs : Array Val := (cs.map (rs[·]?.getD default)).toArray
    let f := cloReg rs.size tys.length cs
    let F : Fun := ⟨(tys ++ ctys).toArray, body.toList.map (·.rename f), r.map f⟩
    have hm : Moves f (fun a => a < rs.size → a ∈ cs) (rs ++ l.toArray) (l.toArray ++ cvs) := by
      have := moves_clo (rs := rs) (pv := l.toArray) (cs := cs); rwa [show l.toArray.size = tys.length by simp [hlen]] at this
    have hP : ∀ a ∈ readsB rs.size body.toList, a < rs.size → a ∈ cs := fun a ha h1 =>
      mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_append_left _ ha, by simpa using h1⟩)
    have hres' : ∀ who, (r.map f).mapM (reg (l.toArray ++ cvs ++ xs) who) = .ok o := fun who =>
      hm.mapMA xs who (fun a ha h1 => mem_eraseDups.2 (List.mem_filter.2
        ⟨List.mem_append_right _ ha, by simpa using h1⟩)) (hres who)
    have ho : o.size = r.size := mapM_ok_size (hres "")
    have hargs : ∀ who, (args ++ cs).toArray.mapM (reg rs who) = .ok (l.toArray ++ cvs) := fun who => by
      rw [Array.mapM_eq_mapM_toList, List.toList_toArray, List.mapM_append, hlw who, mapM_reg_lt cs hcs]
      simp [cvs, pure, Except.pure, Functor.map, Except.map, ok_bind]
    have hadd : (∃ a, (addFun F1 F).2 = F1 ++ a) ∧ (addFun F1 F).2[(addFun F1 F).1]? = some F ∧
        ∀ fs : Array Sem, ∀ j ∈ Instr.callsB body.toList,
          (fs.extract 0 (addFun F1 F).1)[j]? = (fs.extract 0 F1.size)[j]? := by
      rcases addFun_spec F1 F with ⟨e2, hlt, hget⟩ | ⟨e2, e1⟩
      · refine ⟨⟨#[], by simp [e2]⟩, by rw [e2, Array.getElem?_eq_getElem hlt, hget], fun fs j hj => ?_⟩
        have hj' : j < (addFun F1 F).1 := hord _ hlt j (by
          rw [hget]; show j ∈ Instr.callsB (body.toList.map (·.rename f)); rw [← renameB_eq, callsB_rename]; exact hj)
        rw [Array.getElem?_extract, Array.getElem?_extract]
        by_cases hjs : j < fs.size
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · exact ⟨⟨#[F], by simp [e2]⟩, by simp [e2, e1], fun fs j _ => by rw [e1]⟩
    have hlt : (addFun F1 F).1 < (addFun F1 F).2.size := by
      have := hadd.2.1
      rcases Nat.lt_or_ge (addFun F1 F).1 (addFun F1 F).2.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at this; cases this
    obtain ⟨fg', hk'⟩ := hk ((addFun F1 F).2, G1) (List.range' rs.size r.size).toArray o hadd.1 rfl
      (addFun_ordered hord fun j hj => hcb j (by rwa [callsB_map_rename] at hj)).1 (fun who => by rw [← ho]; exact mapM_reg_range rs o who)
    refine ⟨fg', Builds.of_run (fg2 := ((addFun F1 F).2, G1))
      (js := #[.apply (addFun F1 F).1 (args ++ cs).toArray]) (fun is => ?_)
      (let ⟨a, e⟩ := hext1; let ⟨a2, e2⟩ := hadd.1
        ⟨a ++ a2, by show (addFun F1 F).2 = F0 ++ (a ++ a2); rw [e2, e, Array.append_assoc]⟩)
      (hext2.trans (GExt.funs (fg' := ((addFun F1 F).2, G1)) hadd.1 rfl)) (fun fs gs hE ws => ?_) hk'⟩
    · simp [funB, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, liftM, monadLift_self, hn,
        hrun, hC, hty, ok_bind, hlen, -List.filter_append]
      have hlift : ∀ {β : Type} (v : β), (monadLift (Except.ok v : Except String β) : Except BErr β) = .ok v := fun _ => rfl
      simp [hlift, ok_bind, apply_run, addFun_lt, emit, StateT.run_modifyGet, cs]
      simp only [Functor.map, Except.map, F, f, cs, List.filter_append, (mapM_ok_size (hres "")).symm]
    · obtain ⟨a, ha2⟩ := hadd.1
      have hE' : Env abi fs gs (F1 ++ a, G1) := by rw [← ha2]; exact hE
      have hE1 : Env abi (fs.extract 0 F1.size) gs (F1, G1) := hE'.restrict (GExt.refl (I := fun _ => True) (F1, G1)) (FEnv.extract hE'.1) G1.size (fun i hi hm => absurd hi (by omega)) rfl
      have h0 : runB abi (fs.extract 0 F1.size) gs body.toList (rs ++ l.toArray ++ #[]) ws =
          .ok (rs ++ l.toArray ++ xs, ws) := by rw [Array.append_empty]; exact hbody _ gs hE1 ws
      obtain ⟨Y, hY, h'⟩ := runB_moves (base := rs.size) (fs' := fs.extract 0 (addFun F1 F).1) hm
        (fun a h1 h2 => absurd h2 (by omega)) body.toList #[] ws _ hP (hadd.2.2 fs) h0
      simp only [Array.append_empty] at hY; rw [Array.append_right_inj] at hY; subst hY
      simp only [Array.append_empty] at h'
      have hget : (addFun F1 F).2[(addFun F1 F).1] = F := by
        have := hadd.2.1; rw [Array.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
      have hf : fs[(addFun F1 F).1]? = some (F.sem abi (fs.extract 0 (addFun F1 F).1)) := by
        rw [hE.1 _ hlt, hget]
      have hsem : F.sem abi (fs.extract 0 (addFun F1 F).1) gs (l.toArray ++ cvs) ws = .ok (o, ws) := by
        show (do let (xs, ws) ← runB abi _ gs (body.toList.map (Instr.rename f)) (l.toArray ++ cvs) ws
                 pure (← (r.map f).mapM (reg xs "result"), ws)) = _
        rw [← renameB_eq, h', ok_bind]; dsimp only; rw [hres' "result", ok_bind]; rfl
      rw [show (#[Instr.apply (addFun F1 F).1 (args ++ cs).toArray] : Array Instr).toList =
        [.apply (addFun F1 F).1 (args ++ cs).toArray] from rfl, runB.eq_2, runI_apply hf (hargs _) hsem, ok_bind]
      rfl

/-! ### Table functions (`funT`, `funV`): the parameters and the answer are `tabsRegs`, read back by `tabsAt` -/

theorem pure_inj {α : Type} {x y : α} (h : (Pure.pure x : Bld α) = Pure.pure y) : x = y := by
  have := congrArg (fun m : Bld α => m.run (#[], 0, #[], #[], fun _ => Pure.pure none)) h
  simp [StateT.run_pure] at this
  exact (Prod.mk.inj (Except.ok.inj this)).1

theorem Grows.of_pure {α : Type} {b : Bld α} {x : α} (h : b = Pure.pure x) : Grows I b := h ▸ Grows.pure x

theorem Grows.foldlM {α β : Type} {f : β → α → Bld β} (hf : ∀ b a, Grows I (f b a)) :
    ∀ (l : List α) (init : β), Grows I (l.foldlM f init)
  | [], init => by rw [List.foldlM_nil]; exact Grows.pure _
  | a :: l, init => by
    rw [List.foldlM_cons]
    exact (hf init a).bind fun b => Grows.foldlM hf l b

mutual
/-- A column with its registers dropped: what `withRegs` keeps of it (`regsOf_spec`). -/
def Col.shape : Col → Col
  | .atom p t _ => .atom p t 0
  | .arr p _ _ _ f => .arr p 0 0 0 (Cols.shape f)
  | .sum p _ x y => .sum p 0 (Cols.shape x) (Cols.shape y)
/-- `Col.shape` of each column. -/
def Cols.shape : Cols → Cols
  | [] => []
  | c :: cs => Col.shape c :: Cols.shape cs
end

theorem Cols.shape_eq_map : ∀ cs : Cols, Cols.shape cs = cs.map Col.shape
  | [] => rfl
  | c :: cs => by rw [Cols.shape, Cols.shape_eq_map cs]; rfl

mutual
/-- `regsOf`, `tysOf` of `cs` are pure, of one length, and `withRegs` takes any registers of that length. -/
theorem regsOf_spec : ∀ cs : Cols, ∃ L T, regsOf cs = Pure.pure L ∧ tysOf cs = Pure.pure T ∧ L.length = T.length ∧
    ∀ ps rest, ps.length = L.length → ∃ cs', withRegs cs (ps ++ rest) = Pure.pure (cs', rest) ∧
      regsOf cs' = Pure.pure ps ∧ tysOf cs' = Pure.pure T ∧ Cols.shape cs' = Cols.shape cs
  | [] => ⟨[], [], rfl, rfl, rfl, fun ps rest h => by
      obtain rfl : ps = [] := List.length_eq_zero_iff.1 h
      exact ⟨[], rfl, rfl, rfl, rfl⟩⟩
  | c :: cs => by
    obtain ⟨L1, T1, h1, h2, h3, h4⟩ := regsC_spec c
    obtain ⟨L2, T2, g1, g2, g3, g4⟩ := regsOf_spec cs
    refine ⟨L1 ++ L2, T1 ++ T2, ?_, ?_, by simp [h3, g3], fun ps rest hp => ?_⟩
    · rw [regsOf, h1, g1]; rfl
    · rw [tysOf, h2, g2]; rfl
    · simp only [List.length_append] at hp
      obtain ⟨c', e1, e2, e3, e4⟩ := h4 (ps.take L1.length) (ps.drop L1.length ++ rest) (by simp; omega)
      obtain ⟨cs', f1, f2, f3, f4⟩ := g4 (ps.drop L1.length) rest (by simp; omega)
      refine ⟨c' :: cs', ?_, ?_, ?_, ?_⟩
      · rw [withRegs, show ps ++ rest = ps.take L1.length ++ (ps.drop L1.length ++ rest) from
        by rw [← List.append_assoc, List.take_append_drop], e1]
        simp only [pure_bind]; rw [f1]; rfl
      · rw [regsOf, e2, f2]; simp
      · rw [tysOf, e3, f3]; rfl
      · rw [Cols.shape, Cols.shape, e4, f4]
theorem regsC_spec : ∀ c : Col, ∃ L T, regsC c = Pure.pure L ∧ tysC c = Pure.pure T ∧ L.length = T.length ∧
    ∀ ps rest, ps.length = L.length → ∃ c', withReg c (ps ++ rest) = Pure.pure (c', rest) ∧
      regsC c' = Pure.pure ps ∧ tysC c' = Pure.pure T ∧ Col.shape c' = Col.shape c
  | .atom p t e => ⟨[e], [Ty.obj], rfl, rfl, rfl, fun ps rest h => by
      match ps, h with
      | [e'], _ => exact ⟨.atom p t e', rfl, rfl, rfl, by simp [Col.shape]⟩⟩
  | .arr p m lo hi f => by
    obtain ⟨L, T, h1, h2, h3, h4⟩ := regsOf_spec f
    refine ⟨[m, lo, hi] ++ L, [.size, .obj, .obj] ++ T, ?_, ?_, by simp [h3], fun ps rest hp => ?_⟩
    · rw [regsC, h1]; rfl
    · rw [tysC, h2]; rfl
    · match ps, hp with
      | m' :: lo' :: hi' :: ps, hp =>
        obtain ⟨f', e1, e2, e3, e4⟩ := h4 ps rest (by simpa using hp)
        refine ⟨.arr p m' lo' hi' f', ?_, ?_, ?_, ?_⟩
        · rw [List.cons_append, List.cons_append, List.cons_append, withReg, e1]; rfl
        · rw [regsC, e2]; rfl
        · rw [tysC, e3]; rfl
        · simp [Col.shape, e4]
  | .sum p tag x y => by
    obtain ⟨Lx, Tx, h1, h2, h3, h4⟩ := regsOf_spec x
    obtain ⟨Ly, Ty', g1, g2, g3, g4⟩ := regsOf_spec y
    refine ⟨[tag] ++ Lx ++ Ly, [Ty.obj] ++ Tx ++ Ty', ?_, ?_, by simp [h3, g3], fun ps rest hp => ?_⟩
    · rw [regsC, h1, g1]; rfl
    · rw [tysC, h2, g2]; rfl
    · match ps, hp with
      | t' :: ps, hp =>
        have hp' : ps.length = Lx.length + Ly.length := by simp at hp; omega
        obtain ⟨x', e1, e2, e3, e4⟩ := h4 (ps.take Lx.length) (ps.drop Lx.length ++ rest) (by simp; omega)
        obtain ⟨y', f1, f2, f3, f4⟩ := g4 (ps.drop Lx.length) rest (by simp; omega)
        refine ⟨.sum p t' x' y', ?_, ?_, ?_, ?_⟩
        · rw [List.cons_append, withReg, show ps ++ rest = ps.take Lx.length ++ (ps.drop Lx.length ++ rest) from
            by rw [← List.append_assoc, List.take_append_drop], e1]
          simp only [pure_bind]; rw [f1]; rfl
        · rw [regsC, e2, f2]; simp
        · rw [tysC, e3, f3]; rfl
        · simp [Col.shape, e4, f4]
end

theorem tabsRegs_append (Ts Us : List TabB) :
    tabsRegs (Ts ++ Us) = (do let a ← tabsRegs Ts; let b ← tabsRegs Us; pure (a ++ b)) := by
  simp only [tabsRegs, List.mapM_append, bind_assoc, pure_bind, List.flatten_append]

theorem tabsAt_append (Ts : List TabB) (T : TabB) (rs : List Nat) :
    tabsAt (Ts ++ [T]) rs = (do
      let (Us, rs') ← tabsAt Ts rs; let (V, r'') ← tabsAt [T] rs'; pure (Us ++ V, r'')) := by
  simp only [tabsAt, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
  congr; funext ⟨Us, rs'⟩
  cases rs' with
  | nil => simp; rfl
  | cons n rs => simp

theorem tab_spec (T : TabB) : ∃ A Y, tabsRegs [T] = Pure.pure A ∧ tysTab T = Pure.pure Y ∧ A.length = Y.length ∧
    ∀ ps rest, ps.length = A.length → ∃ V, tabsAt [T] (ps ++ rest) = Pure.pure ([V], rest) ∧
      tabsRegs [V] = Pure.pure ps ∧ tysTab V = Pure.pure Y ∧
      Cols.shape V.key = Cols.shape T.key ∧ Cols.shape V.val = Cols.shape T.val := by
  obtain ⟨L, Tt, h1, h2, h3, h4⟩ := regsOf_spec (T.key ++ T.val)
  refine ⟨T.n :: L, Ty.size :: Tt, ?_, ?_, by simp [h3], fun ps rest hp => ?_⟩
  · simp [tabsRegs, h1]
  · simp [tysTab, h2]
  · match ps, hp with
    | n' :: ps, hp =>
      obtain ⟨cs, e1, e2, e3, e4⟩ := h4 ps rest (by simpa using hp)
      rw [Cols.shape_eq_map, Cols.shape_eq_map, List.map_append] at e4
      refine ⟨⟨n', cs.take T.key.length, cs.drop T.key.length⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [tabsAt, e1]
      · simp [tabsRegs, e2]
      · simp [tysTab, e3]
      · rw [Cols.shape_eq_map, Cols.shape_eq_map, List.map_take, e4, List.take_left' (by simp)]
      · rw [Cols.shape_eq_map, Cols.shape_eq_map, List.map_drop, e4, List.drop_left' (by simp)]

/-- The registers and parameter types of the tables `Ts` are pure and of one length, and `tabsAt` takes any registers
    of that length, answering tables of the same shapes (`tysTab`) holding exactly them (`tabsRegs`). -/
theorem tabs_spec (Ts : List TabB) : ∃ A Y, tabsRegs Ts = Pure.pure A ∧ Ts.mapM tysTab = Pure.pure Y ∧
    A.length = Y.flatten.length ∧ ∀ ps rest, ps.length = A.length → ∃ Us, tabsAt Ts (ps ++ rest) = Pure.pure (Us, rest) ∧
      tabsRegs Us = Pure.pure ps ∧ Us.mapM tysTab = Pure.pure Y := by
  induction hn : Ts.length generalizing Ts with
  | zero =>
    obtain rfl : Ts = [] := List.length_eq_zero_iff.1 hn
    refine ⟨[], [], by simp [tabsRegs], rfl, rfl, fun ps rest hp => ?_⟩
    obtain rfl : ps = [] := List.length_eq_zero_iff.1 hp
    exact ⟨[], by simp [tabsAt], by simp [tabsRegs], rfl⟩
  | succ k ih =>
    obtain rfl | ⟨Ts, T, rfl⟩ := List.eq_nil_or_concat Ts
    · simp at hn
    rw [List.concat_eq_append] at hn ⊢
    obtain ⟨A, Y, h1, h2, h3, h4⟩ := ih Ts (by simpa using hn)
    obtain ⟨A1, Y1, g1, g2, g3, g4⟩ := tab_spec T
    refine ⟨A ++ A1, Y ++ [Y1], ?_, ?_, by simp [h3, g3], fun ps rest hp => ?_⟩
    · rw [tabsRegs_append, h1, g1]; rfl
    · simp [List.mapM_append, h2, g2]
    · simp only [List.length_append] at hp
      obtain ⟨Us, e1, e2, e3⟩ := h4 (ps.take A.length) (ps.drop A.length ++ rest) (by rw [List.length_take]; omega)
      obtain ⟨V, f1, f2, f3⟩ := g4 (ps.drop A.length) rest (by rw [List.length_drop]; omega)
      refine ⟨Us ++ [V], ?_, ?_, ?_⟩
      · rw [tabsAt_append, show ps ++ rest = ps.take A.length ++ (ps.drop A.length ++ rest) from
          by rw [← List.append_assoc, List.take_append_drop], e1]
        simp only [pure_bind]; rw [f1]; simp
      · rw [tabsRegs_append, e2, f2]; simp
      · simp [List.mapM_append, e3, f3]

theorem Grows.tabsRegs (Ts : List TabB) : Grows I (tabsRegs Ts) :=
  let ⟨_, _, h, _⟩ := tabs_spec Ts; Grows.of_pure h

theorem Grows.tysOf (cs : Cols) : Grows I (tysOf cs) :=
  let ⟨_, _, _, h, _⟩ := regsOf_spec cs; Grows.of_pure h

-- `withRegs` on any registers, not only `regsOf_spec`'s length: `funB` hands its body registers of any count.
mutual
theorem Grows.withRegs : ∀ (cs : Cols) (rs : List Nat), Grows I (withRegs cs rs)
  | [], rs => by unfold Rel.Lang.Plan.withRegs; exact Grows.pure _
  | c :: cs, rs => by
    unfold Rel.Lang.Plan.withRegs
    exact (Grows.withReg c rs).bind fun _ => (Grows.withRegs cs _).bind fun _ => Grows.pure _
theorem Grows.withReg : ∀ (c : Col) (rs : List Nat), Grows I (withReg c rs)
  | .atom p t e, r :: rs => by unfold Rel.Lang.Plan.withReg; exact Grows.pure _
  | .atom p t e, [] => by unfold Rel.Lang.Plan.withReg; exact Grows.throw _
  | .arr p m lo hi f, a :: b :: d :: rs => by
    unfold Rel.Lang.Plan.withReg; exact (Grows.withRegs f rs).bind fun _ => Grows.pure _
  | .arr p m lo hi f, [] => by unfold Rel.Lang.Plan.withReg; exact Grows.throw _
  | .arr p m lo hi f, [_] => by unfold Rel.Lang.Plan.withReg; exact Grows.throw _
  | .arr p m lo hi f, [_, _] => by unfold Rel.Lang.Plan.withReg; exact Grows.throw _
  | .sum p tag x y, a :: rs => by
    unfold Rel.Lang.Plan.withReg
    exact (Grows.withRegs x rs).bind fun _ => (Grows.withRegs y _).bind fun _ => Grows.pure _
  | .sum p tag x y, [] => by unfold Rel.Lang.Plan.withReg; exact Grows.throw _
end

theorem Grows.tabsAt (Ts : List TabB) (rs : List Nat) : Grows I (tabsAt Ts rs) := by
  unfold Rel.Lang.Plan.tabsAt
  refine Grows.foldlM (fun ⟨Us, rs⟩ T => ?_) Ts _
  match rs with
  | n :: rs => exact (Grows.withRegs _ rs).bind fun _ => Grows.pure _
  | [] => exact Grows.throw _

theorem Grows.tysTab (T : TabB) : Grows I (tysTab T) := (Grows.tysOf _).bind fun _ => Grows.pure _

/-- A table function grows the plan as its body does: `hb` of `funT_builds` for a body that itself calls `funT`. -/
theorem Grows.funT {Ts : List TabB} {b : List TabB → Bld TabB} (hb : ∀ Us, Grows I (b Us)) : Grows I (funT Ts b) := by
  unfold Rel.Lang.Plan.funT
  refine (Grows.mapM Grows.tysTab Ts).bind fun _ => (Grows.tabsRegs Ts).bind fun _ => Grows.bind ?_ fun x => ?_
  · exact Grows.funB fun ps => (Grows.tabsAt Ts ps).bind fun _ => (hb _).bind fun U =>
      (Grows.tabsRegs [U]).bind fun _ => (Grows.tysTab U).bind fun _ => Grows.pure _
  · rcases x with ⟨_, _⟩
    refine (Grows.tabsAt _ _).bind fun _ => ?_
    split
    · exact Grows.pure _
    · exact Grows.throw _

theorem Grows.funV {n : Nat} {X : Cols} {Ts : List TabB} {b : Nat → Cols → List TabB → Bld TabB}
    (hb : ∀ n X Ts, Grows I (b n X Ts)) : Grows I (funV n X Ts b) := by
  unfold Rel.Lang.Plan.funV
  exact Grows.funT fun | T :: Ts => hb _ _ _ | [] => Grows.throw _

/-! ### `Grows` of the recipes on the primitives (`Plan.lean`'s builders, `EmitC`'s keys, gather and `asc`) -/

theorem Grows.emit1 {i : Instr} (hi : i.calls = []) : Grows I (Plan.emit1 i) := fun ⟨is, n, fs, gs, pre⟩ x s' h => by
  have : (Plan.emit1 i).run (is, n, fs, gs, pre) = .ok (n, (is.push i, n + 1, fs, gs, pre)) := rfl
  rw [this] at h
  obtain ⟨-, rfl⟩ := Except.ok.inj h |> Prod.mk.inj
  exact GStep.push _ _ _ _ _ _ _ (by simp [hi])

theorem Grows.lit (v : Val) : Grows I (Plan.lit v) := Grows.emit1 rfl

theorem Grows.call1 (k : Kernel) (args : Array Nat) : Grows I (Plan.call1 k args) := by
  unfold Plan.call1
  dsimp only
  split
  · exact (Grows.pure _).bind fun _ => Grows.emit1 rfl
  · exact (Grows.throw _).bind fun _ => Grows.emit1 rfl
theorem Grows.callK (k : Kernel) (args : Array Nat) : Grows I (Plan.callK k args) := Grows.emit rfl _


theorem Grows.nth (rs : Array Nat) (i : Nat) (who : String) : Grows I (Plan.nth rs i who) := by
  unfold Plan.nth
  split
  · exact Grows.pure _
  · exact Grows.throw _

theorem Grows.ctorB (tag : Nat) (objs scal : Array Nat) : Grows I (Plan.ctorB tag objs scal) := Grows.emit1 rfl

theorem Grows.projB (x tag i : Nat) (t : Ty) : Grows I (Plan.projB x tag i t) := Grows.emit1 rfl

theorem Grows.isTagB (x tag : Nat) : Grows I (Plan.isTagB x tag) := Grows.emit1 rfl

theorem Grows.partB (x i : Nat) : Grows I (Plan.partB x i) := Grows.emit1 rfl

theorem Grows.foldrM {α β : Type} {f : α → β → Bld β} (hf : ∀ a b, Grows I (f a b)) (l : List α) (init : β) :
    Grows I (l.foldrM f init) := Grows.foldlM (fun b a => hf a b) _ _

/-- A builder made of binds, `ite`s, `mapM`s and the primitives: the goals left are its other builders' `Grows`. -/
local macro "grows" : tactic => `(tactic| repeat' first
  | exact Grows.pure _ | exact Grows.throw _ | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
  | (with_reducible refine Grows.ite ?_ ?_) | (with_reducible refine Grows.mapM (fun _ => ?_) _)
  | exact Grows.lit _ | exact Grows.call1 _ _ | exact Grows.callK _ _ | exact Grows.nth _ _ _
  | exact Grows.ctorB _ _ _ | exact Grows.projB _ _ _ _ | exact Grows.isTagB _ _ | exact Grows.partB _ _
  | exact Grows.emit1 rfl | dsimp only | split)

theorem Grows.sortedB (l : Nat) (ks : List (Nat × Nat)) : Grows I (Plan.sortedB l ks) := by
  induction ks generalizing l with
  | nil => exact Grows.pure _
  | cons k ks ih => simp only [Plan.sortedB]; grows; exact ih _

theorem Grows.listB (rs : List Nat) : Grows I (Plan.listB rs) := by
  unfold Plan.listB
  refine (Grows.ctorB _ _ _).bind fun _ => Grows.foldrM (fun x l => Grows.ctorB _ _ _) _ _

theorem Grows.srcB (n x : Nat) : Grows I (Plan.srcB n x) := Grows.ctorB _ _ _

theorem Grows.constB (n fill : Nat) : Grows I (Plan.constB n fill) := by
  unfold Plan.constB; grows

theorem Grows.scanB (op : Kernel.Op) (t : QAtomicType) (n : Nat) (seg : Option Nat) (es : List Nat) :
    Grows I (Plan.scanB op t n seg es) := by
  unfold Plan.scanB
  cases seg <;> grows <;> first | exact Grows.listB _ | exact Grows.srcB _ _

theorem Grows.posB : Grows I Plan.posB := Grows.lit _

theorem Grows.lastB (n fold : Nat) (d : USize) : Grows I (Plan.lastB n fold d) := by
  unfold Plan.lastB; grows

theorem Grows.wordsB (n : Nat) (w : UInt64) : Grows I (Plan.wordsB n w) := by
  unfold Plan.wordsB; grows
  exact Grows.constB _ _

theorem Grows.mapB (op : Kernel.Op) (n a b : Nat) (t s : QAtomicType) (pre post : List (Kernel.Op × UInt64)) :
    Grows I (Plan.mapB op n a b t s pre post) := by
  unfold Plan.mapB; grows
  all_goals first | exact Grows.listB _ | exact Grows.srcB _ _

mutual
theorem Grows.keysB (n : Nat) : ∀ c : Col, Grows I (Plan.keysB n c)
  | .sum _ tag x y => by
    unfold Rel.Lang.Plan.keysB; grows
    all_goals first | exact Grows.keysL n x | exact Grows.keysL n y
  | .atom _ t e => by unfold Rel.Lang.Plan.keysB; grows
  | .arr _ m lo hi f => by
    unfold Rel.Lang.Plan.keysB; grows
    all_goals first | exact Grows.keysL m f | exact Grows.listB _ | exact Grows.posB
theorem Grows.keysL (n : Nat) : ∀ cs : Cols, Grows I (Plan.keysL n cs)
  | [] => by unfold Rel.Lang.Plan.keysL; exact Grows.pure _
  | c :: cs => by
    unfold Rel.Lang.Plan.keysL; grows
    all_goals first | exact Grows.keysB n c | exact Grows.keysL n cs
end

theorem Grows.seenB (n : Nat) (es : List Nat) : Grows I (Plan.seenB n es) := by
  unfold Plan.seenB; grows
  all_goals first | exact Grows.listB _ | exact Grows.wordsB _ _ | exact Grows.scanB _ _ _ _ _ | exact Grows.lastB _ _ _

theorem Grows.gatherB (m ix n x : Nat) : Grows I (Plan.gatherB m ix n x) := Grows.call1 _ _

theorem Grows.funC {xs : List (Nat × Col)} {b : List (Nat × Col) → Bld (Nat × Col)} (hb : ∀ ys, Grows I (b ys)) :
    Grows I (Plan.funC xs b) := by
  unfold Plan.funC
  refine (Grows.funT fun Us => ?_).bind fun T => ?_
  · grows
    all_goals first | exact hb _
  · grows

/-- Induction on `Col.sizes`, the measure `gatherCols` terminates by: a sum's summands are smaller than the sum. -/
theorem Grows.gatherCols (m ix : Nat) : ∀ (n : Nat) (cs : Cols), Grows I (Plan.gatherCols m ix n cs) := by
  intro n cs
  induction hs : Col.sizes cs using Nat.strongRecOn generalizing n cs with
  | _ s ih =>
    unfold Plan.gatherCols
    refine Grows.mapM (fun ⟨c, hc⟩ => Grows.funC fun ys => ?_) _
    split <;> grows
    all_goals first | exact Grows.gatherB _ _ _ _ | skip
    all_goals subst hs
    all_goals exact ih _ (by have := Col.size_le_of_mem hc; simp [Col.size] at *; omega) _ _ rfl

theorem Grows.ascSeenOnB (n : Nat) (cs : Cols) : Grows I (Plan.ascSeenB.ascSeenOnB n cs) := by
  unfold Plan.ascSeenB.ascSeenOnB; grows
  all_goals first | exact Grows.keysL _ _ | exact Grows.listB _ | exact Grows.seenB _ _ | exact Grows.sortedB _ _

theorem Grows.ascSeenB (n : Nat) (cs : Cols) : Grows I (Plan.ascSeenB n cs) := by
  unfold Plan.ascSeenB; grows
  all_goals first | exact Grows.funV fun n X Ts => (Grows.ascSeenOnB _ _).bind fun _ => Grows.pure _

theorem Grows.guard (c : Nat) (msg : String) (as : Array Nat) : Grows I (Plan.guard c msg as) := by
  unfold Plan.guard discard
  exact Grows.bind (Grows.ite (Grows.pure _) ((Grows.bind (Grows.emit rfl _) fun _ => Grows.pure _).bind
    fun _ => Grows.pure _)) fun _ => Grows.pure _

theorem Grows.nubBoundB (n : Nat) : Grows I (Plan.nubBoundB n) := by
  unfold Plan.nubBoundB
  exact (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => Grows.guard _ _ _

theorem Grows.nubB (n : Nat) (cs : Cols) : Grows I (Plan.nubB n cs) := by
  unfold Plan.nubB Plan.nubFunB
  refine (Grows.nubBoundB n).bind fun _ => ?_
  grows
  all_goals first | exact Grows.funV fun n X Ts => (Grows.ascSeenB _ _).bind fun _ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ => Grows.pure _

theorem Grows.canonT (T : TabB) : Grows I (Plan.canonT T) := by
  unfold Plan.canonT
  exact (Grows.nubB _ _).bind fun _ => Grows.pure _

open Classical in
/-- The registers of the table `U` a function body answers, when `U` is of the shape `P` that the caller reads it by
    (`funT_builds`): a body proved by `Builds` of its parts ends in this, so its answer's shape comes out of the proof. -/
noncomputable def answerRegs (P : TabB → Prop) (U : TabB) : Bld (Array Nat) :=
  if P U then return (← tabsRegs [U]).toArray else throw "a function's answer: not of its shape"

/-- The last step of a table function's body: `U` of the shape `P`, its registers `R` holding `out`. -/
theorem Builds.answerRegs {fg : Array Fun × Array Fun} {P : TabB → Prop} {U : TabB} {R : List Nat}
    {rs out : Array Val} (hP : P U) (hR : tabsRegs [U] = Pure.pure R)
    (hm : ∀ who, R.toArray.mapM (reg rs who) = .ok out) : Builds abi I fg fg (Plan.answerRegs P U) rs out := by
  unfold Plan.answerRegs; rw [if_pos hP, hR, pure_bind]; exact Builds.pure hm

/-- `funB_builds` for a table function `funT Ts b`: the parameters are the registers `A` of `Ts` read in `rs` (`pv`),
    and the body `b` reads the tables `Us` whose registers are the parameters. The body is given as `Builds` proves
    it, from its parts: built after `#[]`, it answers a table `U` of the shape `P` whose registers hold `o`
    (`answerRegs`); `kk` continues with `U` over the registers `R'` the answer's `funB` leaves. `hty` reads the body's
    instructions, which closure conversion types. -/
theorem funT_builds {P : TabB → Prop} {fg fg1 : Array Fun × Array Fun} {Ts : List TabB} {b : List TabB → Bld TabB}
    {kk : TabB → Bld (Array Nat)} {rs pv o out : Array Val} {A : List Nat} {Us : List TabB} {ctys : List Ty}
    (hA : tabsRegs Ts = Pure.pure A) (ha : ∀ who, A.toArray.mapM (reg rs who) = .ok pv)
    (hUs : tabsAt Ts (List.range' rs.size A.length) = Pure.pure (Us, []))
    (hB : BuildsAt abi fg fg1 (b Us >>= answerRegs P) (rs ++ pv) o #[]) (hfo : Ordered fg.1)
    (hb : ∀ Ts', Grows I (b Ts'))
    (hty : ∀ U body xs R rtys, (b Us).run (#[], rs.size + A.length, fg.1, fg.2, fun _ => Pure.pure none) =
        .ok (U, body, (rs ++ pv ++ xs).size, fg1.1, fg1.2, fun _ => Pure.pure none) →
      P U → tabsRegs [U] = Pure.pure R → tysTab U = Pure.pure rtys → ∀ is, cloTys fg1.1 fg1.2 is body rs.size
        R.toArray rtys ((readsB rs.size body.toList ++ R.toArray.toList).filter (· < rs.size)).eraseDups = .ok ctys)
    (hk : ∀ U, P U → ∀ (fg2 : Array Fun × Array Fun) (R' : Array Nat) (V : TabB) (ys : Array Val),
      (∃ a, fg2.1 = fg1.1 ++ a) → fg2.2 = fg1.2 → Ordered fg2.1 → (∀ who, R'.mapM (reg (rs ++ ys) who) = .ok o) →
      tabsAt [U] R'.toList = Pure.pure ([V], []) → ∃ fg', Builds abi I fg2 fg' (kk V) (rs ++ ys) out) :
    ∃ fg', Builds abi I fg fg' (funT Ts b >>= kk) rs out := by
  obtain ⟨A', Y, h1, h2, h3, -⟩ := tabs_spec Ts
  obtain rfl : A = A' := pure_inj (hA.symm.trans h1)
  have hpv : (rs ++ pv).size = rs.size + A.length := by
    have := mapM_ok_size (ha ""); simp at this; simp [this]
  -- the body's run, its answer `U` and its instructions, read off `hB`
  obtain ⟨body, xs, r, hrB, hbody, hres⟩ := hB
  rw [hpv, Array.empty_append, StateT.run_bind] at hrB
  rcases hU : (b Us).run (#[], rs.size + A.length, fg.1, fg.2, fun _ => Pure.pure none) with e | ⟨U, s⟩
  · rw [hU] at hrB; cases hrB
  rw [hU, ok_bind] at hrB
  obtain ⟨R, rtys, g1, g2, -, g4⟩ := tab_spec U
  have hP : P U := Classical.byContradiction fun hP => by simp only [answerRegs, if_neg hP] at hrB; cases hrB
  simp only [answerRegs, if_pos hP, g1, pure_bind, StateT.run_pure] at hrB
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrB)
  unfold funT
  rw [h2, h1]
  simp only [pure_bind, bind_assoc]
  refine funB_builds (fg := fg) (fg1 := fg1) (x := U) (r := R.toArray) (ctys := ctys) (rtys := rtys) (pv := pv)
    (xs := xs) (o := o) (body := body) h3 ha ?_ hbody hres hfo ?_ (hty U body xs R rtys hU hP g1 g2) ?_
  · rw [← h3]
    simp only [hUs, pure_bind, StateT.run_bind, hU, ok_bind, g1, g2, StateT.run_pure]
    rfl
  · rw [← h3]
    simp only [hUs, pure_bind]
    exact (hb Us).bind fun U' => by
      obtain ⟨A2, Y2, e1, e2, -⟩ := tab_spec U'
      rw [e1, e2]; exact Grows.pure _
  · intro fg2 r' ys he hf ho hr
    have hsz : r'.size = R.length := by
      have h1 := mapM_ok_size (hr ""); have h2 := mapM_ok_size (hres ""); simp at h2; omega
    obtain ⟨V, f1, -⟩ := g4 r'.toList [] (by simpa using hsz)
    rw [List.append_nil] at f1
    have := hk U hP fg2 r' V ys he hf ho hr f1
    simp only [f1, pure_bind]
    exact this

/-- `funT_builds` for `funV n X Ts b`: the first table is the `n` values `X` (a table of no value columns), and `b`
    reads it as `n` and `X`, then the tables `Us`. -/
theorem funV_builds {P : TabB → Prop} {fg fg1 : Array Fun × Array Fun} {n : Nat} {X : Cols} {Ts : List TabB}
    {b : Nat → Cols → List TabB → Bld TabB} {kk : TabB → Bld (Array Nat)} {rs pv o out : Array Val} {A : List Nat}
    {T : TabB} {Us : List TabB} {ctys : List Ty}
    (hA : tabsRegs (⟨n, X, []⟩ :: Ts) = Pure.pure A) (ha : ∀ who, A.toArray.mapM (reg rs who) = .ok pv)
    (hUs : tabsAt (⟨n, X, []⟩ :: Ts) (List.range' rs.size A.length) = Pure.pure (T :: Us, []))
    (hB : BuildsAt abi fg fg1 (b T.n T.key Us >>= answerRegs P) (rs ++ pv) o #[]) (hfo : Ordered fg.1)
    (hb : ∀ n X Ts, Grows I (b n X Ts))
    (hty : ∀ U body xs R rtys, (b T.n T.key Us).run (#[], rs.size + A.length, fg.1, fg.2, fun _ => Pure.pure none) =
        .ok (U, body, (rs ++ pv ++ xs).size, fg1.1, fg1.2, fun _ => Pure.pure none) →
      P U → tabsRegs [U] = Pure.pure R → tysTab U = Pure.pure rtys → ∀ is, cloTys fg1.1 fg1.2 is body rs.size
        R.toArray rtys ((readsB rs.size body.toList ++ R.toArray.toList).filter (· < rs.size)).eraseDups = .ok ctys)
    (hk : ∀ U, P U → ∀ (fg2 : Array Fun × Array Fun) (R' : Array Nat) (V : TabB) (ys : Array Val),
      (∃ a, fg2.1 = fg1.1 ++ a) → fg2.2 = fg1.2 → Ordered fg2.1 → (∀ who, R'.mapM (reg (rs ++ ys) who) = .ok o) →
      tabsAt [U] R'.toList = Pure.pure ([V], []) → ∃ fg', Builds abi I fg2 fg' (kk V) (rs ++ ys) out) :
    ∃ fg', Builds abi I fg fg' (funV n X Ts b >>= kk) rs out :=
  funT_builds (b := fun | T :: Ts => b T.n T.key Ts | [] => throw "a function on values: no table") hA ha hUs hB hfo
    (fun | _ :: _ => hb _ _ _ | [] => Grows.throw _) hty hk

/-! ### Closure types are read off the body (`Typed`): `hty` of `funT_builds` from its parts -/

theorem readsB_append (m : Nat) : ∀ l₁ l₂ : List Instr, readsB m (l₁ ++ l₂) = readsB m l₁ ++ readsB m l₂
  | [], _ => rfl
  | i :: l, l₂ => by simp only [List.cons_append, readsB, readsB_append m l l₂, List.append_assoc]

theorem useTyB_append (fs : Array Fun) (a : Nat) : ∀ l₁ l₂ : List Instr,
    useTyB fs a (l₁ ++ l₂) = (useTyB fs a l₁ <|> useTyB fs a l₂)
  | [], _ => rfl
  | i :: l, l₂ => by
    simp only [List.cons_append, useTyB, useTyB_append fs a l l₂]
    cases useTy fs a i <;> rfl

/-- A run of `b` from at least `m` registers appends a block `js` and functions `fa`, and answers `x` with `Q x`;
    every register below `m` that `js` reads, a reader in `js` types under any functions extending the run's: what
    `cloTys` needs of a body closing over the registers below `m` (`Typed.cloTys`). -/
def Typed {α : Type} (m : Nat) (Q : α → Prop) (b : Bld α) : Prop :=
  ∀ is n fs gs pre x s', m ≤ n → b.run (is, n, fs, gs, pre) = .ok (x, s') → ∃ js fa, s'.1 = is ++ js ∧
    s'.2.2.1 = fs ++ fa ∧ n ≤ s'.2.1 ∧ Q x ∧
      ∀ y, ∀ a ∈ readsB m js.toList, a < m → ∃ t, useTyB (s'.2.2.1 ++ y) a js.toList = some t

theorem Typed.pure {α : Type} {m : Nat} {Q : α → Prop} {x : α} (hx : Q x) : Typed m Q (Pure.pure x : Bld α) :=
    fun is n fs gs pre y s' _ h => by
  simp [StateT.run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨#[], #[], by simp, by simp, Nat.le_refl _, hx, fun _ a ha => by simp [readsB] at ha⟩

theorem Typed.throw {α : Type} {m : Nat} {Q : α → Prop} (e : BErr) : Typed m Q (throwThe BErr e : Bld α) :=
    fun is n fs gs pre x s' _ h => by
  simp [throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h

theorem Typed.mono {α : Type} {m : Nat} {Q Q' : α → Prop} {b : Bld α} (hb : Typed m Q b) (hq : ∀ x, Q x → Q' x) :
    Typed m Q' b := fun is n fs gs pre x s' hm h => by
  obtain ⟨js, fa, e, f, l, q, t⟩ := hb is n fs gs pre x s' hm h
  exact ⟨js, fa, e, f, l, hq x q, t⟩

theorem Typed.bind {α β : Type} {m : Nat} {Q : α → Prop} {R : β → Prop} {b : Bld α} {f : α → Bld β}
    (hb : Typed m Q b) (hf : ∀ a, Q a → Typed m R (f a)) : Typed m R (b >>= f) :=
    fun is n fs gs pre x s' hm h => by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, ⟨is1, n1, fs1, gs1, pre1⟩⟩, h₁, h₂⟩ := bind_ok h
  obtain ⟨js1, fa1, e1, f1, l1, q1, t1⟩ := hb _ _ _ _ _ _ _ hm h₁
  simp only at e1 f1 l1
  subst e1 f1
  obtain ⟨js2, fa2, e2, f2, l2, q2, t2⟩ := hf a q1 _ _ _ _ _ _ _ (by omega) h₂
  refine ⟨js1 ++ js2, fa1 ++ fa2, by rw [e2, Array.append_assoc], by rw [f2, Array.append_assoc],
    by omega, q2, fun y a ha hlt => ?_⟩
  rw [Array.toList_append, readsB_append] at ha
  rw [Array.toList_append, useTyB_append]
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨t, ht⟩ := t1 (fa2 ++ y) a ha hlt
    simp only at ht
    rw [f2, Array.append_assoc, Array.append_assoc]
    rw [Array.append_assoc] at ht
    exact ⟨t, by rw [ht]; rfl⟩
  · obtain ⟨t, ht⟩ := t2 y a ha hlt
    cases h1 : useTyB (s'.2.2.1 ++ y) a js1.toList with
    | some u => exact ⟨u, rfl⟩
    | none => exact ⟨t, by rw [ht]; rfl⟩

theorem Typed.mapM {α β : Type} {m : Nat} {Q : β → Prop} {f : α → Bld β} :
    ∀ {l : List α}, (∀ a ∈ l, Typed m Q (f a)) → Typed m (fun bs => ∀ b ∈ bs, Q b) (l.mapM f)
  | [], _ => Typed.pure fun _ h => nomatch h
  | a :: l, hf => by
    rw [List.mapM_cons]
    exact (hf a (List.mem_cons_self ..)).bind fun b hb =>
      (Typed.mapM fun a ha => hf a (List.mem_cons_of_mem _ ha)).bind fun bs hbs =>
        Typed.pure fun c hc => (List.mem_cons.1 hc).elim (fun e => e ▸ hb) (hbs c)

/-- Emitting `i`, whose every read below `m` its own reader types (under any functions). -/
theorem Typed.emit {m : Nat} {i : Instr} (hi : ∀ fs, ∀ a ∈ reads m i, a < m → ∃ t, useTy fs a i = some t)
    (nres : Nat) : Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.emit i nres) := fun is n fs gs pre x s' hm h => by
  rw [emit_run] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  refine ⟨#[i], #[], rfl, by simp, by simp, fun a ha => ?_, fun y a ha hlt => ?_⟩
  · simp at ha; omega
  · simp only [readsB, List.append_nil] at ha
    obtain ⟨t, ht⟩ := hi (fs ++ y) a ha hlt
    exact ⟨t, by show (useTy _ a i <|> none) = some t; rw [ht]; rfl⟩

theorem idxOf?_of_mem {a : Nat} : ∀ {l : List Nat}, a ∈ l → ∃ j, l.idxOf? a = some j ∧ j < l.length
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb; exact ⟨0, by simp [List.idxOf?, List.findIdx?_cons], by simp⟩
    · obtain ⟨j, hj, hl⟩ := idxOf?_of_mem ((List.mem_cons.1 h).resolve_left (Ne.symm hb))
      refine ⟨j + 1, ?_, by simp; omega⟩
      simp only [List.idxOf?, List.findIdx?_cons] at hj ⊢
      simp [hb, hj]

/-- Renaming the registers by `g` keeps a first index no larger. -/
theorem idxOf?_map (g : Nat → Nat) {a : Nat} : ∀ {l : List Nat} {j}, l.idxOf? a = some j →
    ∃ j', j' ≤ j ∧ (l.map g).idxOf? (g a) = some j'
  | [], j, h => by simp [List.idxOf?] at h
  | b :: l, j, h => by
    by_cases hg : g b = g a
    · exact ⟨0, Nat.zero_le _, by simp [List.idxOf?, List.findIdx?_cons, hg]⟩
    · have hb : b ≠ a := fun e => hg (e ▸ rfl)
      simp only [List.idxOf?, List.findIdx?_cons, beq_iff_eq, hb, if_false] at h
      obtain ⟨j0, hj0, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨j', hle, hj'⟩ := idxOf?_map g (l := l) (by simpa [List.idxOf?] using hj0)
      refine ⟨j' + 1, by omega, ?_⟩
      simp only [List.idxOf?, List.findIdx?_cons, List.map_cons, beq_iff_eq, hg, if_false] at hj' ⊢
      simp [hj']

/-- An instruction holding no block, renamed by `g`, types `g a` where it typed `a`. -/
theorem useTy_rename (fs : Array Fun) (g : Nat → Nat) (a : Nat) {t : Ty} : ∀ i : Instr,
    (match i with | .ite .. | .loop .. => false | _ => true) = true → useTy fs a i = some t →
      ∃ t', useTy fs (g a) (i.rename g) = some t'
  | .call s as, _, h | .readOpt s as _, _, h => by
    simp only [useTy, Instr.rename] at h ⊢
    obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨j', hle, hj'⟩ := idxOf?_map g (by simpa using hj)
    obtain ⟨K, hK, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 h
    have : j' < K.args.size := Nat.lt_of_le_of_lt hle (Array.getElem?_eq_some_iff.1 hp).1
    exact ⟨(K.args[j']'this).1, by simp [hj', hK, this]⟩
  | .apply f as, _, h => by
    simp only [useTy, Instr.rename] at h ⊢
    obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨j', hle, hj'⟩ := idxOf?_map g (by simpa using hj)
    obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.1 h
    have : j' < F.params.size := Nat.lt_of_le_of_lt hle (Array.getElem?_eq_some_iff.1 h).1
    exact ⟨F.params[j'], by simp [hj', hF, this]⟩
  | .proj x .., _, h | .isTag x _, _, h | .sproj x .., _, h | .part x _, _, h => by
    simp only [useTy, Instr.rename] at h ⊢
    split at h
    · rename_i e; simp only [beq_iff_eq] at e; subst e; exact ⟨_, if_pos (beq_self_eq_true _)⟩
    · cases h
  | .lit _, _, h | .global _, _, h | .fail .., _, h | .ctor .., _, h => by simp [useTy] at h

theorem useTyB_rename (fs : Array Fun) (g : Nat → Nat) (a : Nat) {t : Ty} : ∀ l : List Instr,
    (∀ i ∈ l, (match i with | .ite .. | .loop .. => false | _ => true) = true) → useTyB fs a l = some t →
      ∃ t', useTyB fs (g a) (l.map (·.rename g)) = some t'
  | [], _, h => by simp [useTyB] at h
  | i :: l, hl, h => by
    simp only [useTyB, List.map_cons] at h ⊢
    cases hi : useTy fs a i with
    | some u =>
      obtain ⟨t', ht'⟩ := useTy_rename fs g a i (hl i (by simp)) hi
      exact ⟨t', by rw [ht']; rfl⟩
    | none =>
      rw [hi] at h
      obtain ⟨t', ht'⟩ := useTyB_rename fs g a l (fun j hj => hl j (by simp [hj])) h
      cases useTy fs (g a) (i.rename g) with
      | some v => exact ⟨v, rfl⟩
      | none => exact ⟨t', ht'⟩

theorem reads_rename (m : Nat) (g : Nat → Nat) : ∀ i : Instr,
    (match i with | .ite .. | .loop .. => false | _ => true) = true → reads m (i.rename g) = (reads m i).map g
  | .call .., _ | .readOpt .., _ | .fail .., _ | .apply .., _ | .ctor .., _ => by simp [reads, Instr.rename]
  | .proj .., _ | .isTag .., _ | .sproj .., _ | .part .., _ | .lit _, _ | .global _, _ => by
    simp [reads, Instr.rename]

theorem readsB_rename_mem (m : Nat) (g : Nat → Nat) : ∀ l : List Instr,
    (∀ i ∈ l, (match i with | .ite .. | .loop .. => false | _ => true) = true) →
      ∀ a ∈ readsB m (l.map (·.rename g)), ∃ c ∈ readsB m l, g c = a
  | [], _, a, ha => by simp [readsB] at ha
  | i :: l, hl, a, ha => by
    simp only [List.map_cons, readsB, List.mem_append] at ha
    rcases ha with ha | ha
    · rw [reads_rename m _ i (hl i (by simp))] at ha
      obtain ⟨c, hc, e⟩ := List.mem_map.1 ha
      exact ⟨c, by simp [readsB, hc], e⟩
    · obtain ⟨c, hc, e⟩ := readsB_rename_mem m g l (fun j hj => hl j (by simp [hj])) a ha
      exact ⟨c, by simp [readsB, hc], e⟩

theorem cloTys_length {fs gs : Array Fun} {is body : Array Instr} {n : Nat} {r : Array Nat} {rtys : List Ty}
    {cs : List Nat} {ts : List Ty} (h : Plan.cloTys fs gs is body n r rtys cs = .ok ts) : ts.length = cs.length := by
  unfold Plan.cloTys at h; exact mapM_ok_length _ h

theorem spliceReg_ge {m n k : Nat} {args : List Nat} (hargs : ∀ a ∈ args, m ≤ a) (hn : m ≤ n) {a : Nat}
    (ha : m ≤ a) : m ≤ spliceReg n k args a := by
  unfold spliceReg
  split
  · exact ha
  · split
    · rw [List.getD_eq_getElem?_getD]
      cases h : args[a - n]? with
      | none => exact ha
      | some b => exact hargs b (List.mem_of_getElem? h)
    · omega

/-- `funB`: spliced, the body's reads below `m` stay (its parameters are `args`, none below `m`); applied, the `apply`
    reads `args` and the closure, each typed by the function's parameter. The body may answer registers of `S` below `m`
    (captured, as a count a closure hands back): the answers are above `m` or of `S`, as `spliceReg` keeps one below
    `m`. -/
theorem Typed.funBOf {α : Type} {m : Nat} {S : List Nat} {Q : Array Nat × List Ty × α → Prop} {tys : List Ty}
    {args : List Nat} {b : List Nat → Bld (Array Nat × List Ty × α)} (hargs : ∀ a ∈ args, m ≤ a)
    (hb : ∀ ps, (∀ p ∈ ps, m ≤ p) → ps.length = tys.length →
      Typed m (fun x : Array Nat × List Ty × α => (∀ a ∈ x.1, m ≤ a ∨ a ∈ S) ∧ Q x) (b ps)) :
    Typed m (fun x : Array Nat × α => (∀ a ∈ x.1, m ≤ a ∨ a ∈ S) ∧ ∃ r rtys, Q (r, rtys, x.2) ∧ r.size = x.1.size)
      (Plan.funB tys args b) := by
  intro is n fs gs pre x s' hm h
  by_cases hk : args.length = tys.length
  · cases hr : (b (List.range' n tys.length)).run (#[], n + tys.length, fs, gs, fun _ => Pure.pure none) with
    | error _ => simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr,
        err_bind_eq, Functor.map, Except.map] at h
    | ok p =>
      obtain ⟨⟨r, rtys, x0⟩, body, n1, fs1, gs1, pre1⟩ := p
      obtain ⟨js, fa, e1, f1, l1, ⟨q1, q2⟩, t1⟩ :=
        hb _ (fun p hp => by simp [List.mem_range'] at hp; omega) (by simp) _ _ _ _ _ _ _ (by omega) hr
      simp only [Array.empty_append] at e1 f1 l1
      subst e1 f1
      by_cases hC : spliceable body = true
      · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
          ok_bind, Functor.map, Except.map] at h
        obtain ⟨rfl, rfl⟩ := h
        have hnb : ∀ i ∈ body.toList, (match i with | .ite .. | .loop .. => false | _ => true) = true := by
          simp only [spliceable, Bool.and_eq_true, Array.all_eq_true] at hC
          intro i hi
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
          exact hC.1 j (by simpa using hj)
        refine ⟨body.map (·.rename (spliceReg n tys.length args)), fa, rfl, rfl, by simp only; omega,
          ⟨fun a ha => ?_, r, rtys, q2, by simp⟩, fun y a ha hlt => ?_⟩
        · obtain ⟨c, hc, rfl⟩ := Array.mem_map.1 ha
          by_cases hc' : m ≤ c
          · exact .inl (spliceReg_ge hargs hm hc')
          · refine .inr ?_
            rw [show spliceReg n tys.length args c = c from if_pos (by omega)]
            exact (q1 c hc).resolve_left hc'
        · simp only [Array.toList_map] at ha ⊢
          obtain ⟨c, hc, rfl⟩ := readsB_rename_mem m _ body.toList hnb a ha
          have hcn : c < m := by
            refine Nat.lt_of_not_le fun hcm => ?_
            exact absurd hlt (Nat.not_lt.2 (spliceReg_ge hargs hm hcm))
          obtain ⟨t, ht⟩ := t1 y c hc hcn
          obtain ⟨t', ht'⟩ := useTyB_rename _ (spliceReg n tys.length args) c body.toList hnb ht
          exact ⟨t', ht'⟩
      · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
          ok_bind, -List.filter_append] at h
        obtain ⟨ctys, hty, h⟩ := bind_ok h
        simp only [Functor.map, Except.map] at h
        split at h
        · cases h
        · rename_i v hv
          obtain ⟨r', s1⟩ := v
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          have hcl : ctys.length = (((readsB n body.toList ++ r.toList).filter (· < n)).eraseDups).length := by
            revert hty
            cases hc : Plan.cloTys (fs ++ fa) gs1 is body n r rtys
                ((readsB n body.toList ++ r.toList).filter (· < n)).eraseDups with
            | error e => intro h; cases h
            | ok ts => intro h; cases h; exact cloTys_length hc
          rcases addFun_spec (fs ++ fa) _ with ⟨e2, hlt, hget⟩ | ⟨e2, e1⟩
          · rw [e2] at hv
            rw [apply_run hlt, emit_ok] at hv
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
            refine ⟨#[.apply _ _], fa, rfl, rfl, Nat.le_add_right _ _, ⟨fun a ha => ?_, r, rtys, q2, by simp⟩,
              fun y a ha hlt' => ?_⟩
            · exact .inl (by simp at ha; omega)
            · simp only [readsB, reads, List.append_nil] at ha
              obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem ha
              have hjt : j < (tys ++ ctys).toArray.size := by
                simp only [List.length_append] at hjl; simp only [List.size_toArray, List.length_append]; omega
              refine ⟨((tys ++ ctys).toArray)[j], ?_⟩
              show (useTy _ a (.apply _ _) <|> none) = _
              simp only [useTy, hj, Option.bind_some, Array.getElem?_append_left hlt,
                Array.getElem?_eq_getElem hlt, hget, Option.bind_some]
              try rw [Array.getElem?_eq_getElem hjt]
              try rfl
          · rw [e2] at hv
            rw [apply_run (by rw [e1]; simp), emit_ok] at hv
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
            refine ⟨#[.apply _ _], fa.push _, rfl, Array.push_append, Nat.le_add_right _ _,
              ⟨fun a ha => ?_, r, rtys, q2, by simp⟩, fun y a ha hlt' => ?_⟩
            · exact .inl (by simp at ha; omega)
            · simp only [readsB, reads, List.append_nil] at ha
              obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem ha
              have hjt : j < (tys ++ ctys).toArray.size := by
                simp only [List.length_append] at hjl; simp only [List.size_toArray, List.length_append]; omega
              refine ⟨((tys ++ ctys).toArray)[j], ?_⟩
              show (useTy _ a (.apply _ _) <|> none) = _
              simp only [useTy, hj, Option.bind_some, e1]
              rw [Array.getElem?_append_left (by simp), Array.getElem?_push_size, Option.bind_some]
              try rw [Array.getElem?_eq_getElem hjt]
              try rfl
  · simp [Plan.funB, StateT.run_bind, StateT.run_get, hk, throwThe, MonadExceptOf.throw, MonadExcept.throw,
      err_bind_eq, Functor.map, Except.map] at h

theorem Typed.funB {α : Type} {m : Nat} {Q : Array Nat × List Ty × α → Prop} {tys : List Ty} {args : List Nat}
    {b : List Nat → Bld (Array Nat × List Ty × α)} (hargs : ∀ a ∈ args, m ≤ a)
    (hb : ∀ ps, (∀ p ∈ ps, m ≤ p) → ps.length = tys.length →
      Typed m (fun x : Array Nat × List Ty × α => (∀ a ∈ x.1, m ≤ a) ∧ Q x) (b ps)) :
    Typed m (fun x : Array Nat × α => (∀ a ∈ x.1, m ≤ a) ∧ ∃ r rtys, Q (r, rtys, x.2) ∧ r.size = x.1.size)
      (Plan.funB tys args b) :=
  (Typed.funBOf (S := []) hargs fun ps hp hl => (hb ps hp hl).mono fun _ hx => ⟨fun a ha => .inl (hx.1 a ha), hx.2⟩).mono
    fun _ hx => ⟨fun a ha => (hx.1 a ha).resolve_right (by simp), hx.2⟩

/-- `funT_builds`' `hty` of a `Typed` body: every register below `rs.size` it closes over is read by an instruction
    that types it, or is a slot of its answer (`tysTab`), so `cloTys` never reaches the enclosing block. -/
theorem Typed.cloTys {fg fg1 : Array Fun × Array Fun} {b : Bld TabB} {Q : TabB → Prop} {k : Nat} {rs : Array Val}
    (hT : Typed rs.size Q b) : ∃ ctys, ∀ U body n' R rtys,
      b.run (#[], rs.size + k, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, body, n', fg1.1, fg1.2, fun _ => Pure.pure none) →
      tabsRegs [U] = Pure.pure R → tysTab U = Pure.pure rtys → ∀ is, Plan.cloTys fg1.1 fg1.2 is body rs.size
        R.toArray rtys ((readsB rs.size body.toList ++ R.toArray.toList).filter (· < rs.size)).eraseDups = .ok ctys := by
  by_cases hr : ∃ U body n' R rtys,
      b.run (#[], rs.size + k, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, body, n', fg1.1, fg1.2, fun _ => Pure.pure none) ∧
      tabsRegs [U] = Pure.pure R ∧ tysTab U = Pure.pure rtys
  · obtain ⟨U, body, n', R, rtys, h, hR, hy⟩ := hr
    obtain ⟨js, fa, e, -, -, -, t⟩ := hT _ _ _ _ _ _ _ (by omega) h
    simp only [Array.empty_append] at e
    subst e
    obtain ⟨A, Y, g1, g2, g3, -⟩ := tab_spec U
    obtain rfl := pure_inj (hR.symm.trans g1)
    obtain rfl := pure_inj (hy.symm.trans g2)
    obtain ⟨ts, hts⟩ := cloTys_ok fg1.1 fg1.2 body rs.size R.toArray rtys
        ((readsB rs.size body.toList ++ R.toArray.toList).filter (· < rs.size)).eraseDups fun a ha => by
      simp only [mem_eraseDups, List.mem_filter, List.mem_append, decide_eq_true_eq] at ha
      obtain ⟨ha | ha, hlt⟩ := ha
      · obtain ⟨t, ht⟩ := t #[] a ha hlt
        have ht' : useTyB fg1.1 a body.toList = some t := by rw [← Array.append_empty (xs := fg1.1)]; exact ht
        exact ⟨t, by rw [ht']; rfl⟩
      · obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem ha
        have : j < rtys.length := by first | omega | (simp at hjl; omega)
        cases useTyB fg1.1 a body.toList with
        | some u => exact ⟨u, rfl⟩
        | none => exact ⟨rtys[j], by simp [hj, this]⟩
    refine ⟨ts, fun U' body' n'' R' rtys' h' hR' hy' is => ?_⟩
    rw [h] at h'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, -, -, -, -⟩ := h'
    obtain rfl := pure_inj (hR.symm.trans hR')
    obtain rfl := pure_inj (hy.symm.trans hy')
    exact hts is
  · exact ⟨[], fun U body n' R rtys h hR hy => absurd ⟨U, body, n', R, rtys, h, hR, hy⟩ hr⟩

/-! ### `Typed` of the recipes: every register one reads is an argument it was given, none below `m` -/

/-- Every register of `l` is at least `m`: the registers a recipe is handed are all above the enclosing scope. -/
abbrev AllGe (m : Nat) (l : List Nat) : Prop := ∀ a ∈ l, m ≤ a

mutual
/-- The registers a column holds, in `regsOf`'s order, as a pure function. -/
def Col.regs : Col → List Nat
  | .atom _ _ e => [e]
  | .arr _ m lo hi f => [m, lo, hi] ++ Cols.regs f
  | .sum _ tag x y => [tag] ++ Cols.regs x ++ Cols.regs y
/-- `Col.regs` of each column of `cs`. -/
def Cols.regs : Cols → List Nat
  | [] => []
  | c :: cs => Col.regs c ++ Cols.regs cs
end

mutual
theorem regsOf_eq : ∀ cs : Cols, regsOf cs = Pure.pure (Cols.regs cs)
  | [] => rfl
  | c :: cs => by rw [regsOf, regsC_eq c, regsOf_eq cs]; rfl
theorem regsC_eq : ∀ c : Col, regsC c = Pure.pure (Col.regs c)
  | .atom .. => rfl
  | .arr p m lo hi f => by rw [regsC, regsOf_eq f]; rfl
  | .sum p tag x y => by rw [regsC, regsOf_eq x, regsOf_eq y]; rfl
end

/-- The registers of a table: its count, then its columns'. -/
def TabB.regs (T : TabB) : List Nat := T.n :: Cols.regs (T.key ++ T.val)

theorem Cols.regs_append : ∀ cs ds : Cols, Cols.regs (cs ++ ds) = Cols.regs cs ++ Cols.regs ds
  | [], _ => rfl
  | c :: cs, ds => by simp [Cols.regs, Cols.regs_append cs ds]

/-- A property of every register of `cs` is one of every register of each column (`AllGe` one such property). -/
theorem Cols.regs_all {P : Nat → Prop} : ∀ cs : Cols, (∀ a ∈ Cols.regs cs, P a) ↔ ∀ c ∈ cs, ∀ a ∈ Col.regs c, P a
  | [] => by simp [Cols.regs]
  | c :: cs => by
    have ih := Cols.regs_all (P := P) cs
    simp only [Cols.regs, List.forall_mem_append, List.forall_mem_cons] at ih ⊢
    rw [ih]

theorem tabsRegs_eq (Ts : List TabB) : tabsRegs Ts = Pure.pure (Ts.flatMap TabB.regs) := by
  unfold tabsRegs
  simp only [regsOf_eq, pure_bind, TabB.regs, List.mapM_pure, List.flatMap_def]
  rfl

theorem Typed.emitGe {m : Nat} {i : Instr} (hi : ∀ a ∈ reads m i, m ≤ a) (nres : Nat) :
    Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.emit i nres) :=
  Typed.emit (fun _ a ha hlt => absurd (hi a ha) (by omega)) nres

/-- `Typed.emit` of one register: a read below `m` its own reader types. -/
theorem Typed.emit1Of {m : Nat} {i : Instr} (hi : ∀ fs, ∀ a ∈ reads m i, a < m → ∃ t, useTy fs a i = some t) :
    Typed m (fun r => m ≤ r) (Plan.emit1 i) := fun is n fs gs pre x s' hm h => by
  have : (Plan.emit1 i).run (is, n, fs, gs, pre) = .ok (n, (is.push i, n + 1, fs, gs, pre)) := rfl
  rw [this] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  refine ⟨#[i], #[], rfl, by simp, by simp, hm, fun y a ha hlt => ?_⟩
  simp only [List.toArray, readsB, List.append_nil] at ha
  obtain ⟨t, ht⟩ := hi (fs ++ y) a ha hlt
  exact ⟨t, by show (useTy _ a i <|> none) = some t; rw [ht]; rfl⟩

theorem Typed.emit1 {m : Nat} {i : Instr} (hi : ∀ a ∈ reads m i, m ≤ a) : Typed m (fun r => m ≤ r) (Plan.emit1 i) :=
  Typed.emit1Of fun _ a ha hlt => absurd (hi a ha) (by omega)

theorem Typed.lit {m : Nat} (v : Val) : Typed m (fun r => m ≤ r) (Plan.lit v) :=
  Typed.emit1 fun a ha => by simp [reads] at ha

/-- `Plan.call1` whose every argument below `m` the kernel's declaration types: a captured register is read typed. -/
theorem Typed.call1Of {m : Nat} {k : Kernel} {args : Array Nat}
    (h : ∀ fs, ∀ a ∈ args, a < m → ∃ t, useTy fs a (.call k.sym args) = some t) :
    Typed m (fun r => m ≤ r) (Plan.call1 k args) := by
  unfold Plan.call1
  dsimp only
  split
  · exact (Typed.pure (Q := fun _ : PUnit => True) trivial).bind fun _ _ =>
      Typed.emit1Of fun fs a ha => h fs a (by simp [reads] at ha; exact Array.mem_def.2 ha.1)
  · exact (Typed.throw (Q := fun _ : PUnit => True) _).bind fun _ _ =>
      Typed.emit1Of fun fs a ha => h fs a (by simp [reads] at ha; exact Array.mem_def.2 ha.1)

theorem Typed.call1 {m : Nat} {k : Kernel} {args : Array Nat} (h : ∀ a ∈ args, m ≤ a) :
    Typed m (fun r => m ≤ r) (Plan.call1 k args) :=
  Typed.call1Of fun _ a ha hlt => absurd (h a ha) (by omega)

theorem Typed.callK {m : Nat} {k : Kernel} {args : Array Nat} (h : ∀ a ∈ args, m ≤ a) :
    Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.callK k args) := Typed.emitGe (by simpa [reads] using h) _

theorem Typed.nth {m : Nat} {rs : Array Nat} (h : ∀ a ∈ rs, m ≤ a) (i : Nat) (who : String) :
    Typed m (fun r => m ≤ r) (Plan.nth rs i who) := by
  unfold Plan.nth
  split
  · rename_i r hr; exact Typed.pure (h r (Array.mem_of_getElem? hr))
  · exact Typed.throw _

theorem Typed.ctorB {m : Nat} {objs scal : Array Nat} (ho : ∀ a ∈ objs, m ≤ a) (hs : ∀ a ∈ scal, m ≤ a) (tag : Nat) :
    Typed m (fun r => m ≤ r) (Plan.ctorB tag objs scal) :=
  Typed.emit1 fun a ha => by
    simp only [reads, List.mem_append, Array.mem_toList_iff] at ha
    exact ha.elim (ho a) (hs a)

theorem Typed.projB {m : Nat} {x : Nat} (hx : m ≤ x) (tag i : Nat) (t : Ty) :
    Typed m (fun r => m ≤ r) (Plan.projB x tag i t) :=
  Typed.emit1 fun a ha => by simp [reads] at ha; omega

theorem Typed.isTagB {m : Nat} {x : Nat} (hx : m ≤ x) (tag : Nat) : Typed m (fun r => m ≤ r) (Plan.isTagB x tag) :=
  Typed.emit1 fun a ha => by simp [reads] at ha; omega

theorem Typed.partB {m : Nat} {x : Nat} (hx : m ≤ x) (i : Nat) : Typed m (fun r => m ≤ r) (Plan.partB x i) :=
  Typed.emit1 fun a ha => by simp [reads] at ha; omega

theorem Typed.foldlM {α β : Type} {m : Nat} {P : β → Prop} {f : β → α → Bld β} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, P b → Typed m P (f b a)) → ∀ init, P init → Typed m P (l.foldlM f init)
  | [], _, _, hi => by rw [List.foldlM_nil]; exact Typed.pure hi
  | a :: l, hf, init, hi => by
    rw [List.foldlM_cons]
    exact (hf a (List.mem_cons_self ..) init hi).bind fun b hb =>
      Typed.foldlM l (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b hb

theorem Typed.foldrM {α β : Type} {m : Nat} {P : β → Prop} {f : α → β → Bld β} (l : List α)
    (hf : ∀ a ∈ l, ∀ b, P b → Typed m P (f a b)) (init : β) (hi : P init) : Typed m P (l.foldrM f init) :=
  Typed.foldlM l.reverse (fun a ha b hb => hf a (List.mem_reverse.1 ha) b hb) init hi

theorem Typed.listB {m : Nat} {rs : List Nat} (h : AllGe m rs) : Typed m (fun r => m ≤ r) (Plan.listB rs) := by
  unfold Plan.listB
  refine (Typed.ctorB (by simp) (by simp) 0).bind fun l hl => Typed.foldrM rs (fun x hx l hl => ?_) l hl
  exact Typed.ctorB (by simp; exact ⟨h x hx, hl⟩) (by simp) 1

/-- A builder made of binds, `ite`s, `mapM`s and the primitives: the goals left are the register bounds and the
    answer's shape. -/
local macro "typed" : tactic => `(tactic| repeat' first
  | exact Typed.lit _ | refine Typed.call1 ?_ | refine Typed.callK ?_ | refine Typed.nth ?_ _ _
  | refine Typed.ctorB ?_ ?_ _ | refine Typed.projB ?_ _ _ _ | refine Typed.isTagB ?_ _ | refine Typed.partB ?_ _
  | refine Typed.listB ?_ | refine Typed.pure ?_ | refine Typed.throw _
  | (with_reducible apply Typed.bind (hf := fun _ _ => ?_)) | refine Typed.ite ?_ ?_ ?_
  | (with_reducible apply Typed.mapM (fun _ _ => ?_)) | dsimp only | split)

/-- The register bounds `typed` leaves. -/
local macro "ge" : tactic => `(tactic| all_goals first | omega | assumption | (simp <;> omega) | (simp [reads] <;> omega) | (simp_all <;> omega))

theorem block_typed {m : Nat} {b : Bld (Array Nat)} (hb : Typed m (fun r => ∀ a ∈ r, m ≤ a) b)
    {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre} {x : List Instr × Array Nat}
    {s' : Array Instr × Nat × Array Fun × Array Fun × Pre} (hm : m ≤ n) (h : (block b).run (is, n, fs, gs, pre) = .ok (x, s')) :
    s'.1 = is ∧ s'.2.1 = n ∧ (∃ fa, s'.2.2.1 = fs ++ fa) ∧ (∀ a ∈ x.2, m ≤ a) ∧
      ∀ y, ∀ a ∈ readsB m x.1, a < m → ∃ t, useTyB (s'.2.2.1 ++ y) a x.1 = some t := by
  cases hr : b.run (#[], n, fs, gs, pre) with
  | error e => rw [block_err hr] at h; cases h
  | ok p =>
    obtain ⟨r, is', n', fs', gs', pre'⟩ := p
    obtain ⟨js, fa, e, f, -, q, t⟩ := hb #[] n fs gs pre r (is', n', fs', gs', pre') hm hr
    simp only [Array.empty_append] at e f
    subst e f
    rw [block_ok hr] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, rfl, ⟨fa, rfl⟩, q, t⟩

theorem Typed.ite {m : Nat} {c : Nat} {t e : Bld (Array Nat)} (hc : m ≤ c) (ht : Typed m (fun r => ∀ a ∈ r, m ≤ a) t)
    (he : Typed m (fun r => ∀ a ∈ r, m ≤ a) e) : Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.ite c t e) :=
    fun is n fs gs pre x s' hm h => by
  cases h1 : (Plan.block t).run (is, n, fs, gs, pre) with
  | error _ => simp only [Plan.ite, StateT.run_bind, h1, err_bind_eq] at h; cases h
  | ok p1 =>
    obtain ⟨⟨ti, rt⟩, is₁, n₁, fs₁, gs₁, pre₁⟩ := p1
    obtain ⟨e1, e2, ⟨a1, ea1⟩, q1, t1⟩ := block_typed ht hm h1
    simp only at e1 e2 ea1 q1 t1; subst e1 e2
    cases h2 : (Plan.block e).run (is₁, n₁, fs₁, gs₁, pre₁) with
    | error _ => simp only [Plan.ite, StateT.run_bind, h1, h2, ok_bind, err_bind_eq] at h; cases h
    | ok p2 =>
      obtain ⟨⟨ei, re⟩, is₂, n₂, fs₂, gs₂, pre₂⟩ := p2
      obtain ⟨e1, e2, ⟨a2, ea2⟩, q2, t2⟩ := block_typed he hm h2
      simp only at e1 e2 ea2 q2 t2; subst e1 e2
      by_cases hs : rt.size = re.size
      · simp [Plan.ite, StateT.run_bind, h1, h2, ok_bind, hs, emit_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨#[.ite c ti rt ei re], a1 ++ a2, rfl, ?_, by simp, fun a ha => ?_, fun y a ha hlt => ?_⟩
        · rw [ea2, ea1, Array.append_assoc]
        · simp at ha; omega
        · simp only [readsB, reads, List.append_nil, Array.mem_toList_iff, List.mem_cons, List.mem_filter,
            List.mem_append, decide_eq_true_eq] at ha
          rcases ha with rfl | ⟨(((ha | ha) | ha) | ha), -⟩
          · omega
          · obtain ⟨u, hu⟩ := t1 (a2 ++ y) a ha hlt
            refine ⟨u, ?_⟩
            show (useTy _ a (.ite c ti rt ei re) <|> none) = some u
            have hca : (c == a) = false := by simp; omega
            simp only [useTy, hca, Bool.false_eq_true, if_false]
            rw [ea2, Array.append_assoc]
            simp [hu]
          · exact absurd (q1 a ha) (by omega)
          · obtain ⟨u, hu⟩ := t2 y a ha hlt
            show ∃ t, (useTy _ a (.ite c ti rt ei re) <|> none) = some t
            have hca : (c == a) = false := by simp; omega
            simp only [useTy, hca, Bool.false_eq_true, if_false]
            cases hti : useTyB (fs₂ ++ y) a ti with
            | some v => exact ⟨v, by simp [hti]⟩
            | none => exact ⟨u, by simp [hti, hu]⟩
          · exact absurd (q2 a ha) (by omega)
      · simp [Plan.ite, StateT.run_bind, h1, h2, ok_bind, hs, throwThe, MonadExceptOf.throw, MonadExcept.throw,
          Functor.map, Except.map, err_bind_eq] at h

theorem Typed.srcB {m : Nat} {n x : Nat} (hn : m ≤ n) (hx : m ≤ x) : Typed m (fun r => m ≤ r) (Plan.srcB n x) :=
  Typed.ctorB (by simp; omega) (by simp) 0

theorem Typed.posB {m : Nat} : Typed m (fun r => m ≤ r) Plan.posB := Typed.lit _

/-- `kscatter` declares all six arguments, so a `constB` is typed at every `m`, its registers captured or not: a
    function body reads a captured count by it (`groupFoldB`'s `wordsB m 1`). -/
theorem Typed.constB {m n fill : Nat} : Typed m (fun r => m ≤ r) (Plan.constB n fill) := by
  unfold Plan.constB
  refine (Typed.lit _).bind fun e _ => (Typed.lit _).bind fun a _ => (Typed.lit _).bind fun b _ =>
    Typed.call1Of fun fs a' ha' _ => ?_
  obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem (l := [a, b, e, e, n, fill]) (by simpa using ha')
  simp only [List.length_cons, List.length_nil] at hjl
  simp only [useTy, hj, Option.bind_some]
  rcases j with _ | _ | _ | _ | _ | _ | j <;> first | exact absurd hjl (by omega) | exact ⟨_, by with_unfolding_all rfl⟩

theorem Typed.wordsB {m n : Nat} {w : UInt64} : Typed m (fun r => m ≤ r) (Plan.wordsB n w) := by
  unfold Plan.wordsB; exact (Typed.lit _).bind fun _ _ => Typed.constB

theorem Typed.scanB {m : Nat} {op : Kernel.Op} {t : QAtomicType} {n : Nat} {seg : Option Nat} {es : List Nat}
    (hn : m ≤ n) (hs : ∀ s, seg = some s → m ≤ s) (he : AllGe m es) :
    Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.scanB op t n seg es) := by
  unfold Plan.scanB
  cases seg with
  | none => typed; ge
  | some s => have hs' := hs s rfl; typed; ge

theorem Typed.lastB {m : Nat} {n fold : Nat} (hn : m ≤ n) (hf : m ≤ fold) (d : USize) :
    Typed m (fun r => m ≤ r) (Plan.lastB n fold d) := by
  unfold Plan.lastB
  refine (Typed.lit _).bind fun a ha => (Typed.call1 (by simp; omega)).bind fun c hc =>
    (Typed.ite hc ?_ ?_).bind fun r hr => Typed.nth hr 0 "if"
  · exact (Typed.lit _).bind fun x hx => Typed.pure (by simp; omega)
  · exact (Typed.projB hf 1 0 .u64).bind fun p hp => (Typed.call1 (by simp; omega)).bind fun q hq =>
      (Typed.lit _).bind fun d' hd => (Typed.call1 (by simp; omega)).bind fun r hr => Typed.pure (by simp; omega)

abbrev PairsGe (m : Nat) (l : List (Nat × Nat)) : Prop := ∀ p ∈ l, m ≤ p.1 ∧ m ≤ p.2

theorem Typed.sortedB {m : Nat} : ∀ (ks : List (Nat × Nat)) (l : Nat), m ≤ l → PairsGe m ks →
    Typed m (AllGe m) (Plan.sortedB l ks)
  | [], l, _, _ => by unfold Plan.sortedB; exact Typed.pure fun _ h => nomatch h
  | (k, e) :: ks, l, hl, hk => by
    unfold Plan.sortedB
    have hk1 : m ≤ k := (hk _ (List.mem_cons_self ..)).1
    refine (Typed.projB hl 1 0 .obj).bind fun a ha => (Typed.ctorB (by simp; omega) (by simp) 0).bind fun p hp =>
      (Typed.projB hl 1 1 .obj).bind fun b hb =>
        (Typed.sortedB ks b hb fun q hq => hk q (List.mem_cons_of_mem _ hq)).bind fun r hr => Typed.pure ?_
    intro c hc
    simp at hc
    rcases hc with rfl | hc
    · exact hp
    · exact hr c hc

theorem Typed.seenB {m : Nat} {n : Nat} {es : List Nat} (hn : m ≤ n) (he : AllGe m es) :
    Typed m (fun r : Nat × Nat × Nat => m ≤ r.1 ∧ m ≤ r.2.1 ∧ m ≤ r.2.2) (Plan.seenB n es) := by
  unfold Plan.seenB
  exact (Typed.listB he).bind fun l hl => (Typed.callK (by simp; omega)).bind fun kg hkg =>
    (Typed.nth hkg 1 "kseen").bind fun g hg => Typed.wordsB.bind fun z hz =>
      (Typed.scanB hn (fun s hs => by cases hs; exact hz) (by intro a ha; simp at ha; omega)).bind fun sc hsc =>
        (Typed.nth hsc 1 "kscan").bind fun f hf => (Typed.lastB hn hf 1).bind fun k hk =>
          (Typed.nth hkg 2 "kseen").bind fun f2 hf2 => Typed.pure ⟨hk, hg, hf2⟩

/-- `kgather` declares all four arguments, so a `gatherB` is typed at every `m`, its registers captured or not. -/
theorem Typed.gatherB {m : Nat} {k ix n x : Nat} : Typed m (fun r => m ≤ r) (Plan.gatherB k ix n x) := by
  unfold Plan.gatherB
  refine Typed.call1Of fun fs a ha _ => ?_
  obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem (l := [k, ix, n, x]) (by simpa using ha)
  simp only [List.length_cons, List.length_nil] at hjl
  simp only [useTy, List.toList_toArray, hj, Option.bind_some]
  rcases j with _ | _ | _ | _ | j <;> first | exact absurd hjl (by omega) | exact ⟨_, by with_unfolding_all rfl⟩

mutual
theorem Typed.keysB {m n : Nat} (hn : m ≤ n) : ∀ c : Col, AllGe m (Col.regs c) → Typed m (PairsGe m) (Plan.keysB n c)
  | .sum _ tag x y, h => by
    unfold Plan.keysB
    have ht : m ≤ tag := h _ (by simp [Col.regs])
    have hx : AllGe m (Cols.regs x) := fun a ha => h a (by simp [Col.regs, ha])
    have hy : AllGe m (Cols.regs y) := fun a ha => h a (by simp [Col.regs, ha])
    refine (Typed.lit _).bind fun l hl => (Typed.ctorB (by simp) (by simp; omega) 0).bind fun c hc =>
      (Typed.keysL hn x hx).bind fun kx hkx => (Typed.keysL hn y hy).bind fun ky hky => Typed.pure ?_
    intro p hp
    simp at hp
    rcases hp with rfl | hp | hp
    · exact ⟨hc, ht⟩
    · exact hkx _ hp
    · exact hky _ hp
  | .atom _ t e, h => by
    unfold Plan.keysB
    have he : m ≤ e := h e (by simp [Col.regs])
    refine (Typed.lit _).bind fun l hl => (Typed.ctorB (by simp) (by simp; omega) 0).bind fun c hc => Typed.pure ?_
    intro p hp
    simp at hp
    rcases hp with rfl
    exact ⟨hc, he⟩
  | .arr _ n' lo hi f, h => by
    unfold Plan.keysB
    have h1 : m ≤ n' := h _ (by simp [Col.regs])
    have h2 : m ≤ lo := h _ (by simp [Col.regs])
    have h3 : m ≤ hi := h _ (by simp [Col.regs])
    have hf : AllGe m (Cols.regs f) := fun a ha => h a (by simp [Col.regs, ha])
    refine (Typed.keysL h1 f hf).bind fun ks hks => (Typed.mapM (f := fun p : Nat × Nat => match p with
      | (k, e) => Plan.ctorB 0 #[k, e] #[]) fun p hp => ?_).bind fun els hels =>
        (Typed.listB hels).bind fun l hl => (Typed.ctorB (by simp; omega) (by simp; omega) 1).bind fun c hc =>
          Typed.posB.bind fun q hq => Typed.pure ?_
    · rcases p with ⟨k, e⟩
      have := hks _ hp
      exact Typed.ctorB (by simp; omega) (by simp) 0
    · intro p hp
      simp at hp
      rcases hp with rfl
      exact ⟨hc, hq⟩
theorem Typed.keysL {m n : Nat} (hn : m ≤ n) : ∀ cs : Cols, AllGe m (Cols.regs cs) → Typed m (PairsGe m) (Plan.keysL n cs)
  | [], _ => by unfold Plan.keysL; exact Typed.pure (by simp)
  | c :: cs, h => by
    unfold Plan.keysL
    refine (Typed.keysB hn c fun a ha => h a (by simp [Cols.regs, ha])).bind fun k hk =>
      (Typed.keysL hn cs fun a ha => h a (by simp [Cols.regs, ha])).bind fun ks hks => Typed.pure ?_
    intro p hp
    simp at hp
    rcases hp with hp | hp
    · exact hk _ hp
    · exact hks _ hp
end

theorem Typed.dite {α : Type} {m : Nat} {Q : α → Prop} {c : Prop} [Decidable c] {t : c → Bld α} {e : ¬c → Bld α}
    (ht : ∀ h, Typed m Q (t h)) (he : ∀ h, Typed m Q (e h)) : Typed m Q (dite c t e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem tabsAt_regs {Ts : List TabB} {ps : List Nat} (hl : ps.length = (Ts.flatMap TabB.regs).length) :
    ∃ Us, tabsAt Ts ps = Pure.pure (Us, []) ∧ Us.flatMap TabB.regs = ps := by
  obtain ⟨A, Y, h1, h2, h3, h4⟩ := tabs_spec Ts
  obtain rfl : A = Ts.flatMap TabB.regs := pure_inj (h1.symm.trans (tabsRegs_eq Ts))
  obtain ⟨Us, e1, e2, e3⟩ := h4 ps [] hl
  rw [List.append_nil] at e1
  exact ⟨Us, e1, (pure_inj (e2.symm.trans (tabsRegs_eq Us))).symm⟩

/-- `funT`: its body reads the tables `Us` whose registers are its parameters (new, above `m`) and answers a table of
    registers above `m`; the answer's registers are the call's results. -/
theorem Typed.funTOf {m : Nat} {S : List Nat} {Ts : List TabB} {b : List TabB → Bld TabB}
    (hT : AllGe m (Ts.flatMap TabB.regs))
    (hb : ∀ Us, AllGe m (Us.flatMap TabB.regs) → Typed m (fun U => ∀ a ∈ U.regs, m ≤ a ∨ a ∈ S) (b Us)) :
    Typed m (fun V => ∀ a ∈ V.regs, m ≤ a ∨ a ∈ S) (funT Ts b) := by
  obtain ⟨A, Y, h1, h2, h3, -⟩ := tabs_spec Ts
  obtain rfl : A = Ts.flatMap TabB.regs := pure_inj (h1.symm.trans (tabsRegs_eq Ts))
  unfold Plan.funT
  rw [h2, h1]
  simp only [pure_bind]
  refine (Typed.funBOf (S := S) (Q := fun x => x.2.2.regs = x.1.toList) hT fun ps hps hlen => ?_).bind fun x hx => ?_
  · obtain ⟨Us, hat, hUs⟩ := tabsAt_regs (Ts := Ts) (ps := ps) (hlen.trans h3.symm)
    rw [hat]
    simp only [pure_bind]
    refine (hb Us (by rw [hUs]; exact hps)).bind fun U hU => ?_
    obtain ⟨A1, Y1, g1, g2, -⟩ := tab_spec U
    obtain rfl : A1 = U.regs := by simpa using pure_inj (g1.symm.trans (tabsRegs_eq [U]))
    rw [g1, g2]
    simp only [pure_bind]
    exact Typed.pure ⟨fun a ha => hU a (by simpa using ha), by simp⟩
  · rcases x with ⟨rs, U⟩
    obtain ⟨hrs, r, rtys, hr, hsz⟩ := hx
    simp only at hrs hr hsz
    obtain ⟨Us, hat, hUs⟩ := tabsAt_regs (Ts := [U]) (ps := rs.toList) (by simp [hr, hsz])
    dsimp only
    rw [hat]
    simp only [pure_bind]
    rcases Us with _ | ⟨V, _ | ⟨W, Vs⟩⟩
    · exact Typed.throw _
    · refine Typed.pure fun a ha => hrs a ?_
      have : V.regs = rs.toList := by simpa using hUs
      rw [this] at ha; simpa using ha
    · exact Typed.throw _

theorem Typed.funT {m : Nat} {Ts : List TabB} {b : List TabB → Bld TabB} (hT : AllGe m (Ts.flatMap TabB.regs))
    (hb : ∀ Us, AllGe m (Us.flatMap TabB.regs) → Typed m (fun U => AllGe m U.regs) (b Us)) :
    Typed m (fun V => AllGe m V.regs) (funT Ts b) :=
  (Typed.funTOf (S := []) hT fun Us hU => (hb Us hU).mono fun _ hx a ha => .inl (hx a ha)).mono
    fun _ hx a ha => (hx a ha).resolve_right (by simp)

theorem Typed.funV {m n : Nat} {X : Cols} {Ts : List TabB} {b : Nat → Cols → List TabB → Bld TabB}
    (hn : m ≤ n) (hX : AllGe m (Cols.regs X)) (hT : AllGe m (Ts.flatMap TabB.regs))
    (hb : ∀ n X Ts, m ≤ n → AllGe m (Cols.regs X) → AllGe m (Ts.flatMap TabB.regs) →
      Typed m (fun U => AllGe m U.regs) (b n X Ts)) :
    Typed m (fun V => AllGe m V.regs) (funV n X Ts b) := by
  unfold Plan.funV
  refine Typed.funT (fun a ha => ?_) fun Us hUs => ?_
  · have : (⟨n, X, []⟩ :: Ts : List TabB).flatMap TabB.regs = n :: (Cols.regs X ++ Ts.flatMap TabB.regs) := by
      simp [TabB.regs]
    rw [this] at ha
    simp only [List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact hn
    · exact hX a ha
    · exact hT a ha
  · match Us, hUs with
    | T :: Us, h =>
      refine hb T.n T.key Us (h _ (by simp [TabB.regs])) (fun a ha => h a (by simp [TabB.regs, Cols.regs_append, ha]))
        (fun a ha => h a (by simp only [List.flatMap_cons]; exact List.mem_append_right _ ha))
    | [], _ => exact Typed.throw _

theorem Typed.funCOf {m : Nat} {S : List Nat} {xs : List (Nat × Col)} {b : List (Nat × Col) → Bld (Nat × Col)}
    (hx : ∀ p ∈ xs, m ≤ p.1 ∧ AllGe m (Col.regs p.2))
    (hb : ∀ ys, (∀ p ∈ ys, m ≤ p.1 ∧ AllGe m (Col.regs p.2)) →
      Typed m (fun p => (m ≤ p.1 ∨ p.1 ∈ S) ∧ ∀ a ∈ Col.regs p.2, m ≤ a ∨ a ∈ S) (b ys)) :
    Typed m (fun c => ∀ a ∈ Col.regs c, m ≤ a ∨ a ∈ S) (Plan.funC xs b) := by
  unfold Plan.funC
  dsimp only
  refine (Typed.funTOf (S := S) (fun a ha => ?_) fun Us hUs => ?_).bind fun T hT => ?_
  · obtain ⟨T, hT, haT⟩ := List.mem_flatMap.1 ha
    obtain ⟨⟨n, c⟩, hp, rfl⟩ := List.mem_map.1 hT
    have := hx _ hp
    simp [TabB.regs, Cols.regs] at haT
    rcases haT with rfl | haT
    · exact this.1
    · exact this.2 a haT
  · refine (Typed.mapM fun T hTm => ?_).bind fun ps hps => (hb ps hps).bind fun p hp => Typed.pure ?_
    · have hT' : AllGe m T.regs := fun a ha => hUs a (List.mem_flatMap.2 ⟨T, hTm, ha⟩)
      try dsimp only
      split
      · rename_i c hk
        exact Typed.pure ⟨hT' _ (by simp [TabB.regs]), fun a ha => hT' a (by simp [TabB.regs, hk, Cols.regs, ha])⟩
      · exact Typed.throw _
    · rcases p with ⟨k, c⟩
      intro a ha
      simp [TabB.regs, Cols.regs] at ha
      rcases ha with rfl | ha
      · exact hp.1
      · exact hp.2 a ha
  · refine (Typed.bind (Q := fun p : Nat × Col => (m ≤ p.1 ∨ p.1 ∈ S) ∧ ∀ a ∈ Col.regs p.2, m ≤ a ∨ a ∈ S) ?_
      fun p hp => Typed.pure hp.2)
    dsimp only
    split
    · rename_i c hk
      exact Typed.pure ⟨hT _ (by simp [TabB.regs]), fun a ha => hT a (by simp [TabB.regs, hk, Cols.regs, ha])⟩
    · exact Typed.throw _

/-- `gatherCols` whose count register `k` is above `m` or captured (of `S`): every register it answers is too. -/
theorem Typed.gatherColsOf {m : Nat} {S : List Nat} {k ix : Nat} (hk : m ≤ k ∨ k ∈ S) :
    ∀ (n : Nat) (cs : Cols), m ≤ n → AllGe m (Cols.regs cs) →
      Typed m (fun r => ∀ a ∈ Cols.regs r, m ≤ a ∨ a ∈ S) (Plan.gatherCols k ix n cs) := by
  intro n cs
  induction hs : Col.sizes cs using Nat.strongRecOn generalizing n cs with
  | _ s ih =>
    intro hn hcs
    unfold Plan.gatherCols
    refine (Typed.mapM fun ⟨c, hc⟩ _ => ?_).mono fun bs h => (Cols.regs_all bs).2 h
    have hcc : AllGe m (Col.regs c) := ((Cols.regs_all cs).1 hcs) c hc
    refine Typed.funCOf (S := S) (fun p hp => ?_) fun ys hys => ?_
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hn, hcc⟩
    · match ys, hys with
      | [(n', .atom p t e)], hys =>
        have h1 := hys _ (List.mem_singleton_self _)
        exact Typed.gatherB.bind fun r hr => Typed.pure ⟨hk, fun a ha => .inl (by simp [Col.regs] at ha; omega)⟩
      | [(n', .arr p c' lo hi f)], hys =>
        have h1 := hys _ (List.mem_singleton_self _)
        have hc' : m ≤ c' := h1.2 c' (by simp [Col.regs])
        exact Typed.gatherB.bind fun r1 hr1 => Typed.gatherB.bind fun r2 hr2 =>
          Typed.pure ⟨hk, fun a ha => by
            simp [Col.regs] at ha
            rcases ha with rfl | rfl | rfl | ha
            · exact .inl hc'
            · exact .inl hr1
            · exact .inl hr2
            · exact .inl (h1.2 a (by simp [Col.regs, ha]))⟩
      | [(n', .sum p tag x y)], hys =>
        have h1 := hys _ (List.mem_singleton_self _)
        have hx : AllGe m (Cols.regs x) := fun a ha => h1.2 a (by simp [Col.regs, ha])
        have hy : AllGe m (Cols.regs y) := fun a ha => h1.2 a (by simp [Col.regs, ha])
        refine Typed.dite (fun h => ?_) fun _ => Typed.throw _
        have hcm := Col.size_le_of_mem hc
        simp only [Col.size] at h
        exact Typed.gatherB.bind fun r hr =>
          (ih _ (by omega) n' x rfl h1.1 hx).bind fun x' hx' => (ih _ (by omega) n' y rfl h1.1 hy).bind fun y' hy' =>
            Typed.pure ⟨hk, fun a ha => by
              simp only [Col.regs, List.mem_append, List.mem_singleton] at ha
              rcases ha with (rfl | ha) | ha
              · exact .inl hr
              · exact hx' a ha
              · exact hy' a ha⟩
      | [], _ => exact Typed.throw _
      | (_, .atom ..) :: _ :: _, _ => exact Typed.throw _
      | (_, .arr ..) :: _ :: _, _ => exact Typed.throw _
      | (_, .sum ..) :: _ :: _, _ => exact Typed.throw _

theorem Typed.gatherCols {m : Nat} {k ix : Nat} (hk : m ≤ k) (n : Nat) (cs : Cols) (hn : m ≤ n)
    (hcs : AllGe m (Cols.regs cs)) : Typed m (fun r => AllGe m (Cols.regs r)) (Plan.gatherCols k ix n cs) :=
  (Typed.gatherColsOf (S := []) (ix := ix) (.inl hk) n cs hn hcs).mono fun _ h a ha => (h a ha).resolve_right (by simp)

theorem Typed.ascSeenOnB {m n : Nat} (cs : Cols) (hn : m ≤ n) (hcs : AllGe m (Cols.regs cs)) :
    Typed m (fun r : Nat × Nat × Nat × Nat => m ≤ r.1 ∧ m ≤ r.2.1 ∧ m ≤ r.2.2.1 ∧ m ≤ r.2.2.2)
      (Plan.ascSeenB.ascSeenOnB n cs) := by
  unfold Plan.ascSeenB.ascSeenOnB
  refine (Typed.keysL hn cs hcs).bind fun ks hks => ?_
  refine (Typed.mapM (f := fun p : Nat × Nat => match p with | (k, e) => Plan.ctorB 0 #[k, e] #[]) fun p hp => ?_).bind
    fun els hels => (Typed.listB hels).bind fun l hl => (Typed.callK (by simp; omega)).bind fun sp hsp =>
      (Typed.nth hsp 0 "kasc").bind fun s0 hs0 => (Typed.sortedB _ s0 hs0 hks).bind fun sorted hsorted =>
        (Typed.seenB hn hsorted).bind fun r hr => (Typed.nth hsp 1 "kasc").bind fun s1 hs1 => Typed.pure ?_
  · rcases p with ⟨k, e⟩
    have := hks _ hp
    exact Typed.ctorB (by simp; omega) (by simp) 0
  · exact ⟨hr.1, hr.2.1, hr.2.2, hs1⟩

/-- The body `ascSeenB` hands `funV`: its answer's three columns hold the registers `ascSeenOnB` answers. -/
theorem Typed.ascSeenBody {m n : Nat} (cs : Cols) (hn : m ≤ n) (hcs : AllGe m (Cols.regs cs)) :
    Typed m (fun U => AllGe m U.regs) (do
      let (k, g, f, p) ← Plan.ascSeenB.ascSeenOnB n cs
      Pure.pure ⟨k, [.atom "" .i64 g, .atom "" .i64 f, .atom "" .i64 p], []⟩ : Bld TabB) := by
  refine (Typed.ascSeenOnB cs hn hcs).bind fun r hr => Typed.pure ?_
  obtain ⟨k, g, f, p⟩ := r
  obtain ⟨hk, hg, hf, hp⟩ := hr
  simp only at hk hg hf hp
  intro a ha
  simp [TabB.regs, Cols.regs, Col.regs] at ha
  omega

theorem Typed.ascSeenB {m n : Nat} (cs : Cols) (hn : m ≤ n) (hcs : AllGe m (Cols.regs cs)) :
    Typed m (fun r : Nat × Nat × Nat × Nat => m ≤ r.1 ∧ m ≤ r.2.1 ∧ m ≤ r.2.2.1 ∧ m ≤ r.2.2.2) (Plan.ascSeenB n cs) := by
  unfold Plan.ascSeenB
  refine (Typed.funV hn hcs (fun a ha => by simp at ha) fun n X Ts hn hX hT => Typed.ascSeenBody X hn hX).bind
    fun T hT => ?_
  · split
    · rename_i hk
      refine Typed.pure ⟨?_, ?_, ?_, ?_⟩ <;> apply hT <;> simp [TabB.regs, Cols.regs, Col.regs, hk]
    · exact Typed.throw _

/-- The body `nubB` hands `funV`: each run's first row `f` of the permutation `p`, every column gathered there. -/
theorem Typed.nubBody {m n : Nat} (cs : Cols) (hn : m ≤ n) (hcs : AllGe m (Cols.regs cs)) :
    Typed m (fun U => AllGe m U.regs) (do
      let (k, _, f, p) ← Plan.ascSeenB n cs
      Pure.pure ⟨k, ← Plan.gatherCols k (← Plan.gatherB k f n p) n cs, []⟩ : Bld TabB) := by
  refine (Typed.ascSeenB cs hn hcs).bind fun r hr => ?_
  obtain ⟨k, g, f, p⟩ := r
  obtain ⟨hk, hg, hf, hp⟩ := hr
  refine Typed.gatherB.bind fun q _ => (Typed.gatherCols (ix := q) hk n cs hn hcs).bind fun cs' hcs' =>
    Typed.pure ?_
  intro a ha
  simp [TabB.regs, Cols.regs_append] at ha
  rcases ha with rfl | ha
  · exact hk
  · exact hcs' a ha

theorem Typed.guard {m : Nat} {c : Nat} {msg : String} {as : Array Nat} (hc : m ≤ c) (has : ∀ a ∈ as, m ≤ a) :
    Typed m (fun _ : Unit => True) (Plan.guard c msg as) := by
  unfold Plan.guard discard
  exact (Typed.ite hc (Typed.pure fun _ h => by simp at h)
    ((Typed.emitGe (i := .fail msg as) (by simpa [reads] using has) 0).bind fun _ _ => Typed.pure fun _ h => by simp at h)).bind
    fun _ _ => Typed.pure trivial

theorem Typed.nubBoundB {m n : Nat} (hn : m ≤ n) : Typed m (fun _ => True) (Plan.nubBoundB n) := by
  unfold Plan.nubBoundB
  exact (Typed.lit _).bind fun _ _ => (Typed.call1 (by simp; omega)).bind fun _ _ =>
    Typed.guard (by assumption) (by intro a ha; simp at ha; omega)

theorem Typed.nubB {m n : Nat} (cs : Cols) (hn : m ≤ n) (hcs : AllGe m (Cols.regs cs)) :
    Typed m (fun r : Nat × Cols => m ≤ r.1 ∧ AllGe m (Cols.regs r.2)) (Plan.nubB n cs) := by
  unfold Plan.nubB Plan.nubFunB
  refine (Typed.nubBoundB hn).bind fun _ _ => ?_
  refine (Typed.funV hn hcs (fun a ha => by simp at ha) fun n X Ts hn hX hT => Typed.nubBody X hn hX).bind
    fun T hT => Typed.pure ?_
  · refine ⟨hT _ (by simp [TabB.regs]), fun a ha => hT a (by simp [TabB.regs, Cols.regs_append, ha])⟩

theorem Typed.canonT {m : Nat} (T : TabB) (hT : AllGe m T.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.canonT T) := by
  unfold Plan.canonT
  refine (Typed.nubB (T.key ++ T.val) (hT _ (by simp [TabB.regs])) fun a ha => hT a (by simp [TabB.regs, ha])).bind
    fun r hr => ?_
  obtain ⟨k, cs⟩ := r
  refine Typed.pure fun a ha => ?_
  simp [TabB.regs, ← Cols.regs_append] at ha
  rcases ha with rfl | ha
  · exact hr.1
  · exact hr.2 a ha

/-- `b` reads nothing of the block it is built after: whatever block it starts from, it appends the same instructions
    `js` and answers the same, so a register number it answers is fixed before the block is known. -/
def Free {α : Type} (b : Bld α) : Prop :=
  ∀ is n fg r is' n' fg', b.run (is, n, fg) = .ok (r, is', n', fg') →
    ∃ js, is' = is ++ js ∧ ∀ is2, b.run (is2, n, fg) = .ok (r, is2 ++ js, n', fg')

theorem Free.pure {α : Type} (a : α) : Free (Pure.pure a : Bld α) := by
  intro is n fg r is' n' fg' h
  cases h; exact ⟨#[], by simp, fun _ => by simp; rfl⟩

theorem Free.throw {α : Type} (e : String) : Free (throw e : Bld α) := by
  intro is n fg r is' n' fg' h; cases h

theorem Free.bind {α β : Type} {b : Bld α} {k : α → Bld β} (hb : Free b) (hk : ∀ a, Free (k a)) :
    Free (b >>= k) := by
  intro is n fg r is' n' fg' h
  simp only [StateT.run_bind] at h
  cases h1 : b.run (is, n, fg) with
  | error e => rw [h1] at h; cases h
  | ok p =>
    obtain ⟨a, is1, n1, fg1⟩ := p
    rw [h1] at h
    obtain ⟨js, rfl, hb'⟩ := hb _ _ _ _ _ _ _ h1
    obtain ⟨js2, rfl, hk'⟩ := hk a _ _ _ _ _ _ _ h
    refine ⟨js ++ js2, by simp [Array.append_assoc], fun is2 => ?_⟩
    simp only [StateT.run_bind, hb' is2]
    exact (hk' _).trans (by simp [Array.append_assoc])

theorem Free.emit (i : Instr) (k : Nat) : Free (Plan.emit i k) := by
  intro is n fg r is' n' fg' h
  simp only [Plan.emit, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run] at h
  cases h; exact ⟨#[i], by simp, fun _ => by simp [Plan.emit, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]; rfl⟩

theorem Free.emit1 (i : Instr) : Free (Plan.emit1 i) := by
  intro is n fg r is' n' fg' h
  simp only [Plan.emit1, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run] at h
  cases h; exact ⟨#[i], by simp, fun _ => by simp [Plan.emit1, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]; rfl⟩

theorem Free.lit (v : Val) : Free (Plan.lit v) := Free.emit1 _
theorem Free.call1 (k : Kernel) (as : Array Nat) : Free (Plan.call1 k as) := by
  unfold Plan.call1; dsimp only
  split
  · exact Free.bind (Free.pure _) fun _ => Free.emit1 _
  · exact Free.bind (Free.throw _) fun _ => Free.emit1 _

/-- `Builds.bind` where `b` reads nothing of its block (`Free`): its registers are fixed, so `k`'s functions and globals
    may depend on them. -/
theorem Builds.bindF {fg fg1 : Array Fun × Array Fun} {b : Bld (Array Nat)} {k : Array Nat → Bld (Array Nat)}
    {rs o out : Array Val} (hF : Free b) (hb : Builds abiOf I fg fg1 b rs o)
    (hk : ∀ r xs, (∀ who, r.mapM (reg (rs ++ xs) who) = .ok o) → ∃ fg', Builds abiOf I fg1 fg' (k r) (rs ++ xs) out) :
    ∃ fg', Builds abiOf I fg fg' (b >>= k) rs out := by
  obtain ⟨⟨a1, ha1⟩, hb1, hb⟩ := hb
  obtain ⟨js0, xs0, r0, hr0, hs0, hm0⟩ := hb #[]
  obtain ⟨w, hw, hF0⟩ := hF _ _ _ _ _ _ _ hr0
  simp only [Array.empty_append] at hw; subst hw
  obtain ⟨fg', ⟨a2, ha2⟩, hb2, hk'⟩ := hk r0 xs0 hm0
  refine ⟨fg', ⟨a1 ++ a2, by rw [ha2, ha1, Array.append_assoc]⟩, hb1.trans hb2, fun is => ?_⟩
  obtain ⟨js2, xs2, r2, hr2, hs2, hm2⟩ := hk' (is ++ js0)
  refine ⟨js0 ++ js2, xs0 ++ xs2, r2, ?_, fun fs gs hE ws => ?_, fun who => by simpa [Array.append_assoc] using hm2 who⟩
  · rw [StateT.run_bind, hF0 is]
    show (k r0).run (is ++ js0, (rs ++ xs0).size, fg1.1, fg1.2, fun _ => Pure.pure none) = _
    rw [hr2]; simp [Array.append_assoc]
  · rw [Array.toList_append, runB_append, hs0 fs gs (Env.mono ⟨a2, ha2⟩ hb2 hE) ws, ok_bind]
    simpa [Array.append_assoc] using hs2 fs gs hE ws

theorem Builds.bind1F {fg fg1 : Array Fun × Array Fun} {b : Bld Nat} {k : Nat → Bld (Array Nat)}
    {rs out : Array Val} {o : Val} (hF : Free b) (hb : Builds abiOf I fg fg1 (do let r ← b; Pure.pure #[r]) rs #[o])
    (hk : ∀ r R, R[r]? = some o → Extends rs R → ∃ fg', Builds abiOf I fg1 fg' (k r) R out) :
    ∃ fg', Builds abiOf I fg fg' (b >>= k) rs out := by
  have e : b >>= k = (do let r ← b; Pure.pure #[r]) >>= fun a => k (a[0]?.getD 0) := by simp
  rw [e]
  refine Builds.bindF (hF.bind fun _ => Free.pure _) hb fun a xs h => ?_
  obtain ⟨r, hr, hR⟩ := holds_at (holds_of_reg (h "")) (i := 0) (v := o) rfl
  rw [show a[0]?.getD 0 = r by simp at hr; simp [hr]]
  exact hk r _ hR fun h => get_app h


end Rel.Lang.Plan
