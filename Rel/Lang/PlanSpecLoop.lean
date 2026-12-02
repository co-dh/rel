module

public import Rel.Lang.PlanSpec

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # The control builders: `loop`, `tryCatchThe BErr`, a global's slot

`Builds.loop` runs a round's `Builds` through the rounds `runI` performs, by an invariant on the state;
`Builds.tryCatch_ok`/`tryCatch_err` are the two outcomes of `tryCatchThe BErr` (an error drops the state, so the
handler builds from the start state); `Builds.global` is the step `shareB` builds a closed table as global `k` by. -/

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

open Tab Rel.Kernel

variable {abi : String → Option Kernel}

/-- `tryCatchThe BErr x h`, then `kk`, where `x` then `kk` builds: `x` succeeds, so the handler is never run. -/
theorem Builds.tryCatch_ok {fg fg' : Array Fun × Array Fun} {α : Type} {x : Bld α} {h : BErr → Bld α}
    {kk : α → Bld (Array Nat)} {rs out : Array Val} (hx : Builds abi I fg fg' (x >>= kk) rs out) :
    Builds abi I fg fg' (tryCatchThe BErr x h >>= kk) rs out := by
  refine Builds.congr (fun is => ?_) hx
  obtain ⟨-, -, hb⟩ := hx
  obtain ⟨_, _, _, hr, -⟩ := hb is
  simp only [StateT.run_bind] at hr ⊢
  obtain ⟨p, hp, -⟩ := bind_ok hr
  have e : (tryCatchThe BErr x h).run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) =
      tryCatchThe BErr (x.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none)) fun e =>
        (h e).run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) := rfl
  rw [e, hp]; rfl

/-- `tryCatchThe BErr x h`, then `kk`, where `x` fails with `e` from the states `Builds` runs it from: the handler
    `h e` runs from the start state, and it then `kk` builds. -/
theorem Builds.tryCatch_err {fg fg' : Array Fun × Array Fun} {α : Type} {x : Bld α} {h : BErr → Bld α}
    {kk : α → Bld (Array Nat)} {rs out : Array Val} {e : BErr}
    (hx : ∀ is, x.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) = .error e)
    (hh : Builds abi I fg fg' (h e >>= kk) rs out) : Builds abi I fg fg' (tryCatchThe BErr x h >>= kk) rs out := by
  refine Builds.congr (fun is => ?_) hh
  have e' : (tryCatchThe BErr x h).run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) =
      tryCatchThe BErr (x.run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none)) fun e =>
        (h e).run (is, rs.size, fg.1, fg.2, fun _ => Pure.pure none) := rfl
  rw [StateT.run_bind, StateT.run_bind, e', hx]; rfl

/-- `out.push d` reads as `s'.push v`: `out` reads as `s'`, `d` as `v`. -/
theorem mapM_push_ok {out : Array Nat} {d : Nat} {X s' : Array Val} {v : Val} {who : String}
    (h : (out.push d).mapM (reg X who) = .ok (s'.push v)) : out.mapM (reg X who) = .ok s' ∧ reg X who d = .ok v := by
  rw [Array.push_eq_append, Array.mapM_append] at h
  obtain ⟨bs, hbs, h⟩ := bind_ok h
  cases hd : reg X who d with
  | error e =>
    have e1 : (#[d] : Array Nat).mapM (reg X who) = .error e := by
      simp [Array.mapM_eq_mapM_toList, hd, Functor.map, Except.map] <;> rfl
    rw [e1, err_bind_eq] at h; cases h
  | ok c =>
    have e1 : (#[d] : Array Nat).mapM (reg X who) = .ok #[c] := by simp [Array.mapM_eq_mapM_toList, hd]; rfl
    rw [e1, ok_bind] at h
    have h' := Except.ok.inj (show Except.ok (bs ++ #[c]) = _ from h)
    rw [← Array.push_eq_append] at h'
    obtain ⟨h1, h2⟩ := Array.push_eq_push.1 h'.symm
    exact ⟨h2 ▸ hbs, h1 ▸ rfl⟩

/-- **`loop k(init)` of the round `b`**: `I j s` says the state `s` is reached with `j` rounds left of the cap the
    size in register `k` gives, and none is reached with none left. A round from such an `s` (its body built after the
    loop's registers `rs` and `s`) answers the next state `s'` and the bit `bt`: `J s'` where `bt`, else `I j s'`. The
    loop answers a last state `o`, `J o`. -/
theorem Builds.loop {fg fg1 : Array Fun × Array Fun} {k : Nat} {init : Array Nat} {msg : String}
    {b : Array Nat → Bld (Array Nat × Nat)} {c : USize} {rs s₀ : Array Val} {Iv : Nat → Array Val → Prop}
    {J : Array Val → Prop} (hk : rs[k]? = some (.size c)) (hi : init.mapM (reg rs "loop") = .ok s₀)
    (h₀ : Iv c.toNat s₀) (hn : ∀ s, ¬ Iv 0 s)
    (hb : ∀ j (s : Array Val), s.size = init.size → Iv (j + 1) s → ∃ (s' : Array Val) (bt : Bool), s'.size = init.size ∧ (if bt then J s' else Iv j s') ∧
      Builds abi I fg fg1 ((fun p => p.1.push p.2) <$> b (List.range' rs.size init.size).toArray) (rs ++ s)
        (s'.push (.bit bt))) :
    ∃ o, J o ∧ Builds abi I fg fg1 (Plan.loop k init msg b) rs o := by
  have hs₀ : s₀.size = init.size := mapM_ok_size hi
  obtain ⟨j₀, hj₀⟩ : ∃ j, c.toNat = j + 1 := by
    rcases hc : c.toNat with _ | j
    · exact absurd (hc ▸ h₀) (hn s₀)
    · exact ⟨j, rfl⟩
  obtain ⟨s1, bt1, hs1, -, ⟨a1, ha1⟩, hb1, hB⟩ := hb j₀ s₀ hs₀ (by rw [← hj₀]; exact h₀)
  obtain ⟨js, xs1, r, hr, -, hm1⟩ := hB #[]
  -- the round's build, the same from every state: `b` answering `(out, d)`, `r = out.push d`
  obtain ⟨out, d, m, hbr, rfl⟩ : ∃ (out : Array Nat) (d m : Nat), (b (List.range' rs.size init.size).toArray).run
      (#[], rs.size + init.size, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok ((out, d), js, m, fg1.1, fg1.2, fun _ => Pure.pure none) ∧ r = out.push d := by
    rw [StateT.run_map, Array.size_append, hs₀] at hr
    cases hbr : (b (List.range' rs.size init.size).toArray).run
        (#[], rs.size + init.size, fg.1, fg.2, fun _ => Pure.pure none) with
    | error e => rw [hbr] at hr; cases hr
    | ok p =>
      rw [hbr] at hr
      obtain ⟨⟨o, d⟩, is', m, fs2, gs2, pre2⟩ := p
      simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq, Array.empty_append] at hr
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := hr
      exact ⟨o, d, m, rfl, rfl⟩
  have key : ∀ j s, s.size = init.size → Iv j s → ∃ o, J o ∧ o.size = init.size ∧ ∀ fs gs, Env abi fs gs fg1 →
      ∀ ws, rounds (fun s ws => runB abi fs gs js.toList (rs ++ s) ws) out d msg j s ws = .ok (o, ws) := by
    intro j
    induction j with
    | zero => intro s _ h; exact absurd h (hn s)
    | succ j ih =>
      intro s hs hI
      obtain ⟨s', bt, hs', hJ, -, -, hB⟩ := hb j s hs hI
      obtain ⟨js2, xs2, r2, hr2, hrun, hm⟩ := hB #[]
      rw [StateT.run_map, Array.size_append, hs, hbr] at hr2
      simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq, Array.empty_append] at hr2
      obtain ⟨rfl, rfl, -⟩ := hr2
      obtain ⟨ho, hd⟩ := mapM_push_ok (hm "loop")
      cases bt with
      | true => exact ⟨s', hJ, hs', fun fs gs hE ws => by
          simp only [rounds] at hrun ⊢
          rw [hrun fs gs hE ws, ok_bind]; dsimp only; rw [ho, ok_bind, hd, ok_bind]; rfl⟩
      | false =>
        obtain ⟨o, hJo, hso, hro⟩ := ih s' hs' hJ
        exact ⟨o, hJo, hso, fun fs gs hE ws => by
          simp only [rounds] at hrun ⊢
          rw [hrun fs gs hE ws, ok_bind]; dsimp only; rw [ho, ok_bind, hd, ok_bind]; exact hro fs gs hE ws⟩
  obtain ⟨o, hJ, ho, hro⟩ := key c.toNat s₀ hs₀ h₀
  have hsz : out.size = init.size := hs1 ▸ (mapM_ok_size (mapM_push_ok (hm1 "")).1).symm
  refine ⟨o, hJ, ⟨a1, ha1⟩, hb1, fun is => ⟨#[.loop k init js.toList out d msg], o,
    (List.range' rs.size init.size).toArray, ?_, fun fs gs hE ws => ?_, fun who => ho ▸ mapM_reg_range rs o who⟩⟩
  · rw [show (List.range' rs.size init.size).toArray = Array.range' rs.size init.size by simp] at hbr
    simp [Plan.loop, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hbr, hsz,
      ok_bind, emit_run, Functor.map, Except.map, ho]
  · rw [show (#[Instr.loop k init js.toList out d msg] : Array Instr).toList = [.loop k init js.toList out d msg]
      from rfl, runB.eq_2]
    simp [runI, reg_of hk, hi, hro fs gs hE ws, runB.eq_1, ok_bind, Functor.map, Except.map]

/-- Two arrays of globals agree where both hold a value. -/
def GAgree (gs1 gs2 : Array (Array Val)) : Prop := ∀ (g : Nat) v1 v2, gs1[g]? = some v1 → gs2[g]? = some v2 → v1 = v2

/-- A meaning that answers alike, where it answers, under globals that agree. -/
def SemAgree (g : Sem) : Prop :=
  ∀ gs1 gs2, GAgree gs1 gs2 → ∀ a ws r1 r2, g gs1 a ws = .ok r1 → g gs2 a ws = .ok r2 → r1 = r2

theorem rounds_agree {s1 s2 : Array Val → Writes → Except String (Array Val × Writes)}
    (hs : ∀ s ws r1 r2, s1 s ws = .ok r1 → s2 s ws = .ok r2 → r1 = r2) (out : Array Nat) (done : Nat) (msg : String) :
    ∀ k s ws r1 r2, rounds s1 out done msg k s ws = .ok r1 → rounds s2 out done msg k s ws = .ok r2 → r1 = r2
  | 0, _, _, _, _, h1, _ => by simp [rounds] at h1
  | k + 1, s, ws, r1, r2, h1, h2 => by
    simp only [rounds] at h1 h2
    obtain ⟨p1, e1, h1⟩ := bind_ok h1
    obtain ⟨p2, e2, h2⟩ := bind_ok h2
    obtain rfl := hs _ _ _ _ e1 e2
    obtain ⟨xs, ws'⟩ := p1
    obtain ⟨t, et, h1⟩ := bind_ok h1
    obtain ⟨t', et', h2⟩ := bind_ok h2
    rw [et] at et'; cases et'
    obtain ⟨b, eb, h1⟩ := bind_ok h1
    obtain ⟨b', eb', h2⟩ := bind_ok h2
    rw [eb] at eb'; cases eb'
    split at h1
    · simp only at h2; exact Except.ok.inj (h1.symm.trans h2)
    · simp only at h2; exact rounds_agree hs out done msg k _ _ _ _ h1 h2
    · cases h1

mutual
/-- Two successful runs of one block, under functions that agree where both hold one and globals that agree, answer
    alike: a run reads a function or a global only where it holds one. -/
theorem runB_agree {fs1 fs2 : Array Sem} {gs1 gs2 : Array (Array Val)}
    (hf : ∀ (f : Nat) g1 g2, fs1[f]? = some g1 → fs2[f]? = some g2 → g1 = g2 ∧ SemAgree g1) (hg : GAgree gs1 gs2) :
    ∀ (l : List Instr) rs ws r1 r2, runB abi fs1 gs1 l rs ws = .ok r1 → runB abi fs2 gs2 l rs ws = .ok r2 → r1 = r2
  | [], rs, ws, r1, r2, h1, h2 => by
    simp only [runB] at h1 h2; exact (Except.ok.inj h1).symm.trans (Except.ok.inj h2)
  | i :: is, rs, ws, r1, r2, h1, h2 => by
    simp only [runB] at h1 h2
    obtain ⟨p1, e1, h1⟩ := bind_ok h1
    obtain ⟨p2, e2, h2⟩ := bind_ok h2
    obtain rfl := runI_agree hf hg i rs ws p1 p2 e1 e2
    exact runB_agree hf hg is _ _ _ _ h1 h2

theorem runI_agree {fs1 fs2 : Array Sem} {gs1 gs2 : Array (Array Val)}
    (hf : ∀ (f : Nat) g1 g2, fs1[f]? = some g1 → fs2[f]? = some g2 → g1 = g2 ∧ SemAgree g1) (hg : GAgree gs1 gs2) :
    ∀ (i : Instr) rs ws r1 r2, runI abi fs1 gs1 i rs ws = .ok r1 → runI abi fs2 gs2 i rs ws = .ok r2 → r1 = r2
  | .apply f as, rs, ws, r1, r2, h1, h2 => by
    simp only [runI] at h1 h2
    split at h1 <;> rename_i g1 e1 <;> try cases h1
    split at h2 <;> rename_i g2 e2 <;> try cases h2
    obtain ⟨rfl, hs⟩ := hf f g1 g2 e1 e2
    obtain ⟨vs, ev, h1⟩ := bind_ok h1
    obtain ⟨vs', ev', h2⟩ := bind_ok h2
    rw [ev] at ev'; cases ev'
    obtain ⟨o1, eo1, h1⟩ := bind_ok h1
    obtain ⟨o2, eo2, h2⟩ := bind_ok h2
    obtain rfl := hs gs1 gs2 hg _ _ _ _ eo1 eo2
    exact Except.ok.inj (h1.symm.trans h2)
  | .global g, rs, ws, r1, r2, h1, h2 => by
    simp only [runI] at h1 h2
    split at h1 <;> rename_i v1 e1 <;> try cases h1
    split at h2 <;> rename_i v2 e2 <;> try cases h2
    obtain rfl := hg g v1 v2 e1 e2
    rfl
  | .ite c t rt e re, rs, ws, r1, r2, h1, h2 => by
    simp only [runI] at h1 h2
    obtain ⟨b, eb, h1⟩ := bind_ok h1
    obtain ⟨b', eb', h2⟩ := bind_ok h2
    rw [eb] at eb'; cases eb'
    split at h1
    · obtain ⟨p1, e1, h1⟩ := bind_ok h1
      obtain ⟨p2, e2, h2⟩ := bind_ok h2
      obtain rfl := runB_agree hf hg t rs ws p1 p2 e1 e2
      exact Except.ok.inj (h1.symm.trans h2)
    · obtain ⟨p1, e1, h1⟩ := bind_ok h1
      obtain ⟨p2, e2, h2⟩ := bind_ok h2
      obtain rfl := runB_agree hf hg e rs ws p1 p2 e1 e2
      exact Except.ok.inj (h1.symm.trans h2)
    · cases h1
  | .loop k init body out done msg, rs, ws, r1, r2, h1, h2 => by
    simp only [runI] at h1 h2
    obtain ⟨b, eb, h1⟩ := bind_ok h1
    obtain ⟨b', eb', h2⟩ := bind_ok h2
    rw [eb] at eb'; cases eb'
    split at h1
    · obtain ⟨s0, es, h1⟩ := bind_ok h1
      obtain ⟨s0', es', h2⟩ := bind_ok h2
      rw [es] at es'; cases es'
      obtain ⟨p1, e1, h1⟩ := bind_ok h1
      obtain ⟨p2, e2, h2⟩ := bind_ok h2
      obtain rfl := rounds_agree (fun s ws r1 r2 h1 h2 => runB_agree hf hg body (rs ++ s) ws r1 r2 h1 h2)
        out done msg _ _ _ _ _ e1 e2
      exact Except.ok.inj (h1.symm.trans h2)
    · cases h1
  | .lit _, _, _, _, _, h1, h2 | .call .., _, _, _, _, h1, h2 | .readOpt .., _, _, _, _, h1, h2
  | .fail .., _, _, _, _, h1, h2 | .ctor .., _, _, _, _, h1, h2 | .proj .., _, _, _, _, h1, h2
  | .isTag .., _, _, _, _, h1, h2 | .sproj .., _, _, _, _, h1, h2 | .part .., _, _, _, _, h1, h2 => by
    simp only [runI] at h1 h2; exact Except.ok.inj (h1.symm.trans h2)
end

/-- A meaning `FEnv` pins (a function's, over the ones before it) answers alike under globals that agree. -/
theorem FEnv.semAgree {fs : Array Sem} {F : Array Fun} (h : FEnv abi fs F) :
    ∀ i, i < F.size → ∀ g, fs[i]? = some g → SemAgree g := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi g hg
    rw [h i hi] at hg; cases hg
    intro gs1 gs2 hga a ws r1 r2 h1 h2
    simp only [Fun.sem] at h1 h2
    obtain ⟨p1, e1, h1⟩ := bind_ok h1
    obtain ⟨p2, e2, h2⟩ := bind_ok h2
    obtain rfl := runB_agree (fun f g1 g2 (e1 : (fs.extract 0 i)[f]? = _) e2 => by
      rw [e1] at e2; cases e2
      rw [Array.getElem?_extract] at e1
      split at e1
      · rename_i hf; simp at hf; rw [Nat.zero_add] at e1; exact ⟨rfl, ih f (by omega) (by omega) g1 e1⟩
      · cases e1) hga _ _ _ _ _ e1 e2
    exact Except.ok.inj (h1.symm.trans h2)

/-- Setting slot `k` of `G` (past its end, the slots between filled with `d`): every other slot of `G` is kept, and
    slot `k` is unbuilt, so `GExt` holds. -/
theorem GExt.fill {fg : Array Fun × Array Fun} {k : Nat} (F : Fun)
    (hk : ∀ F', fg.2[k]? = some F' → F'.res = #[] ∧ F'.failure? = none)
    (hI : I fg → I (fg.1, (fg.2 ++ Array.replicate (k + 1 - fg.2.size) default).modify k fun _ => F)) :
    GExt I fg (fg.1, (fg.2 ++ Array.replicate (k + 1 - fg.2.size) default).modify k fun _ => F) := by
  refine ⟨by simp, fun i hi => ?_, hI⟩
  by_cases h : k = i
  · subst h; exact Or.inl (hk _ (Array.getElem?_eq_getElem hi))
  · exact Or.inr (by rw [Array.getElem?_modify, if_neg h, Array.getElem?_append_left hi]; simp [hi])

/-- **A global holding a closed build's body reads as the build's answer** `v`, under every meaning of a state `fg2`
    past the build's end `fg1` (`Builds.global`'s use, and every later use of a built slot). -/
theorem Builds.global_get {fg0 fg1 fg2 : Array Fun × Array Fun} {k n : Nat} {x : Bld (List Nat)} {v : Array Val}
    {l : List Nat} {js : Array Instr} {fs : Array Sem} {gs : Array (Array Val)}
    (hx : Builds abi I fg0 fg1 (List.toArray <$> x) #[] v) (hv : v ≠ #[])
    (hxr : x.run (#[], 0, fg0.1, fg0.2, fun _ => Pure.pure none) =
      .ok (l, js, n, fg1.1, fg1.2, fun _ => Pure.pure none))
    (ha : ∃ a, fg2.1 = fg1.1 ++ a) (hG : GExt I fg1 fg2)
    (hGk : fg2.2[k]? = some ⟨#[], js.toList, l.toArray⟩) (hE : Env abi fs gs fg2) : gs[k]? = some v := by
  obtain ⟨F1, G1⟩ := fg1; obtain ⟨F', G'⟩ := fg2
  obtain ⟨-, -, hx⟩ := hx
  obtain ⟨js', xs, r, hr, hrun, hm⟩ := hx #[]
  rw [StateT.run_map] at hr
  simp only [Array.size_empty, hxr, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq, Array.empty_append] at hr
  obtain ⟨rfl, rfl, -, -⟩ := hr
  obtain ⟨a, ha⟩ := ha
  simp only at ha hGk; subst ha
  have hne : (⟨#[], js.toList, l.toArray⟩ : Fun).res ≠ #[] := fun h =>
    hv (Array.eq_empty_of_size_eq_zero ((mapM_ok_size (hm "")).trans (by simpa using congrArg Array.size h)))
  have hk' : k < G'.size := (Array.getElem?_eq_some_iff.1 hGk).1
  have hGk' : G'[k] = ⟨#[], js.toList, l.toArray⟩ :=
    Option.some.inj ((Array.getElem?_eq_getElem hk').symm.trans hGk)
  obtain ⟨v', hv', fs', hf', hsem⟩ := hE.2 k hk' (by rw [hGk']; exact hne)
  have hE' : Env abi (fs'.extract 0 F1.size) gs (F1, G1) :=
    hE.restrict hG (FEnv.extract hf') G1.size (fun i hi hm => absurd hi (by omega)) rfl
  have hm' := hm "result"
  rw [Array.empty_append] at hm'
  have := hsem #[]
  simp only [hGk', Fun.sem] at this
  obtain ⟨p, hp, this⟩ := bind_ok this
  obtain rfl := runB_agree (abi := abi) (fun f g1 g2 (e1 : (fs'.extract 0 F1.size)[f]? = _) e2 => by
    rw [Array.getElem?_extract] at e1
    split at e1
    · rename_i hf; simp at hf; rw [Nat.zero_add] at e1; rw [e1] at e2; cases e2
      exact ⟨rfl, FEnv.semAgree (FEnv.mono hf') f (by omega) g1 e1⟩
    · cases e1) (fun g v1 v2 e1 e2 => by
      rw [Array.getElem?_extract] at e2; split at e2
      · rw [Nat.zero_add, e1] at e2; exact Option.some.inj e2
      · cases e2) js.toList #[] #[] _ _ (hrun _ _ hE' #[]) hp
  simp only [Array.empty_append, hm', ok_bind] at this
  rw [hv', (Prod.mk.inj (Except.ok.inj (show Except.ok (v, (#[] : Writes)) = _ from this))).1]

/-- **A global's slot** (`shareB`'s step): `x`, built closed (after no register, in a block of its own) answering
    a nonempty `v`, becomes global `k`'s body, then `use`. `use` may read global `k` as `v` under every meaning of plan
    functions and globals extending the ones the step leaves, as `defFun`'s continuation applies its function. Slot `k`
    may lie below built globals (`shareB` fills it after a higher one); it is itself unbuilt (empty `res`), so the step
    overwrites no built slot, which `GExt` in `Builds` needs, and `x`'s answer under all the globals is the body's under
    those below `k` (`runB_agree`). -/
theorem Builds.global {fg fg1 fg' : Array Fun × Array Fun} {k : Nat} {x : Bld (List Nat)} {use : Bld (Array Nat)}
    {v rs out : Array Val} (hx : Builds abi I fg fg1 (List.toArray <$> x) #[] v) (hv : v ≠ #[])
    (hk : ∀ F, fg1.2[k]? = some F → F.res = #[] ∧ F.failure? = none)
    (hI : ∀ rs body n, x.run (#[], 0, fg.1, fg.2, fun _ => Pure.pure none) =
        .ok (rs, body, n, fg1.1, fg1.2, fun _ => Pure.pure none) → I fg1 →
      I (fg1.1, (fg1.2 ++ Array.replicate (k + 1 - fg1.2.size) default).modify k fun _ =>
        (⟨#[], body.toList, rs.toArray⟩ : Fun)))
    (hu : ∀ (l : List Nat) (js : Array Instr) n, x.run (#[], 0, fg.1, fg.2, fun _ => Pure.pure none) =
        .ok (l, js, n, fg1.1, fg1.2, fun _ => Pure.pure none) → l.length = v.size →
      (∀ fs gs fg2, (∃ a, fg2.1 = fg1.1 ++ a) →
        GExt I (fg1.1, (fg1.2 ++ Array.replicate (k + 1 - fg1.2.size) default).modify k
          (fun _ => (⟨#[], js.toList, l.toArray⟩ : Fun))) fg2 → Env abi fs gs fg2 → gs[k]? = some v) →
      Builds abi I (fg1.1, (fg1.2 ++ Array.replicate (k + 1 - fg1.2.size) default).modify k fun _ =>
        (⟨#[], js.toList, l.toArray⟩ : Fun)) fg' use rs out) :
    Builds abi I fg fg' (do
      let (is, n, fs, gs, pre) ← get
      let (rs, body, _, fs, gs, _) ← x.run (#[], 0, fs, gs, fun _ => Pure.pure none)
      set (is, n, fs, (gs ++ Array.replicate (k + 1 - gs.size) default).modify k fun _ =>
        (⟨#[], body.toList, rs.toArray⟩ : Fun), pre)
      use) rs out := by
  obtain ⟨F0, G0⟩ := fg; obtain ⟨F1, G1⟩ := fg1
  simp only at hk hu
  obtain ⟨⟨a1, ha1⟩, hb1, hx⟩ := hx
  obtain ⟨js, xs, r, hr, hrun, hm⟩ := hx #[]
  obtain ⟨l, hxr, rfl⟩ : ∃ l, x.run (#[], 0, F0, G0, fun _ => Pure.pure none) =
      .ok (l, js, xs.size, F1, G1, fun _ => Pure.pure none) ∧ l.toArray = r := by
    rw [StateT.run_map] at hr
    cases hxr : x.run (#[], 0, F0, G0, fun _ => Pure.pure none) with
    | error e => simp [hxr, Functor.map, Except.map] at hr
    | ok p =>
      simp only [hxr, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq, Array.empty_append,
        List.size_toArray, List.length_nil] at hr
      obtain ⟨l, is', m, F, G, p'⟩ := p
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
      exact ⟨l, rfl, rfl⟩
  have hfill := GExt.fill (I := I) (fg := (F1, G1)) (k := k) (⟨#[], js.toList, l.toArray⟩ : Fun) hk (hI _ _ _ hxr)
  have hne : (⟨#[], js.toList, l.toArray⟩ : Fun).res ≠ #[] := fun h =>
    hv (Array.eq_empty_of_size_eq_zero ((mapM_ok_size (hm "")).trans (by simpa using congrArg Array.size h)))
  have hF : ∀ fs gs (fg2 : Array Fun × Array Fun), (∃ a, fg2.1 = F1 ++ a) →
      GExt I (F1, (G1 ++ Array.replicate (k + 1 - G1.size) default).modify k
        (fun _ => (⟨#[], js.toList, l.toArray⟩ : Fun))) fg2 → Env abi fs gs fg2 → gs[k]? = some v := by
    intro fs gs fg2 ha hG hE
    have hkG : k < ((G1 ++ Array.replicate (k + 1 - G1.size) default).modify k
        (fun _ => (⟨#[], js.toList, l.toArray⟩ : Fun))).size := by simp; omega
    refine Builds.global_get ⟨⟨a1, ha1⟩, hb1, hx⟩ hv hxr ha (hfill.trans hG) ?_ hE
    rcases hG.2.1 k hkG with e | e
    · rw [Array.getElem_modify_self] at e; exact absurd e.1 hne
    · rw [Array.getElem_modify_self] at e; exact e
  obtain ⟨⟨a2, ha2⟩, hb2, hu'⟩ := hu l js _ hxr (by simpa using (mapM_ok_size (hm "")).symm) hF
  simp only at ha1 ha2
  refine ⟨⟨a1 ++ a2, by rw [ha2, ha1, Array.append_assoc]⟩, hb1.trans (hfill.trans hb2), fun is => ?_⟩
  obtain ⟨js2, xs2, r2, hr2, hs2, hm2⟩ := hu' is
  refine ⟨js2, xs2, r2, ?_, hs2, hm2⟩
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, liftM, monadLift_self, hxr,
    ok_bind, pure_bind, bind_assoc]
  exact hr2

end Rel.Lang.Plan
