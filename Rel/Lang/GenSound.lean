module





public import Rel.Lang.GenKEst
public import Rel.Lang.GenKFix
public import Rel.Lang.GenKHylo



public import Rel.RepCast

public import Rel.RepAlphaConv


public import Rel.RepCataLink
public import Rel.RepTreeMapSound
public import Rel.RepPull
public import Rel.Lang.FilterSound
public import Rel.Lang.JoinSound

public import Rel.RepSplit

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tm.gen`: `Expand.node` as a Lean function from a term to its `GenK` code, one `GenK` op per constructor with
    `Expand.node`'s argument order, and `Tm.code` as `Expand.code` (a closed part memoised, `GenK.memo`). Then
    `Tm.gen_sound`: on every term, under `Sound`, the code represents `Tm.den` in every context (an error table
    represents anything: where `Tm.hasCode` is false the run fails), each case one `GenK.*_sound` (`GenKSpec`, `GenKBits`). A bit matrix the code passes on is `Rel.Wf`
    (`Tm.gen_wf`) (`Tab.ofBits` reads back what `compSelM`, `compTabMat`, `ldivTabMat` build); the order law of each
    `Λ` is a theorem (`Vals.lamLaw`: `kasc`'s order is `Obj.lt`). -/

-- declares into `Rel.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Lang

open Rel Rel.Rep Rel.Kernel Rel.Verify Gen
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- What `Tm.gen_sound` asks of `t`: the body of each fixed point positive in its variable (`Tm.pol`, which
    `Tm.den_mono` reads). A call asks nothing: its entry's body is asked once, in the table (`Code.Reads`). `Λ`'s order
    law asks nothing, since it is a theorem (`Vals.lamLaw`). -/
def Tm.GenHyp : {A B : Obj} → Tm A B → Prop
  | _, _, .lam R | _, _, .top R | _, _, .conv R => R.GenHyp
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .fold R S | _, _, .foldr R S | _, _, .arg R S => R.GenHyp ∧ S.GenHyp
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.GenHyp ∧ S.GenHyp ∧ U.GenHyp ∧ V.GenHyp
  | _, _, .nu k S b => b.pol true k = true ∧ S.GenHyp ∧ b.GenHyp
  -- the children's term asks no more than the body (`Tm.genHyp_kids`)
  | _, _, .mu k _ _ b | _, _, .hylo k _ b => b.pol true k = true ∧ b.GenHyp
  -- every other constructor spelled out: a catch-all's equation lemmas time `simp` out
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi ..
  | _, _, .var .. | _, _, .prim _ | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .call .. => True

/-- The codes `xs` represent the meanings `ss`, one for one at the same objects, in every context. -/
def CodesRep : Codes → List Sem → Prop
  | [], [] => True
  | ⟨X, Y, x⟩ :: xs, ⟨X', Y', T⟩ :: ss =>
    (if h : X' = X ∧ Y' = Y then ∀ K, K.WF → x.Reps K (h.1 ▸ h.2 ▸ T) else False) ∧ CodesRep xs ss
  | _, _ => False

/-- Each key's code is `Wf` given `Wf` codes of its arguments. -/
def CallCode.Wf (cl : CallCode) : Prop :=
  ∀ c os A B (xs : Codes) (ds : List Bool), (∀ x ∈ xs, x.2.2.Wf) → (cl c os A B xs ds).Wf

/-- Each key's code represents what `δ` gives the key, given `Wf` codes that represent its arguments. -/
def CallCode.Reps (cl : CallCode) (δ : Callee) : Prop :=
  ∀ c os A B (xs : Codes) (ss : List Sem) (ds : List Bool), (∀ x ∈ xs, x.2.2.Wf) → CodesRep xs ss → ∀ K, K.WF →
    (cl c os A B xs ds).Reps K (δ c os ss A B)

/-- Every bit matrix `η` holds is `Rel.Wf`: each variable's code at every objects, and each entry's. -/
def Code.Wf (η : Code) : Prop := (∀ k A B, (η k A B).Wf) ∧ η.cl.Wf

/-- `η`'s table read at `δ`: each entry's code (`Defs.code`), filter (`Defs.filt_spec`) and coreflexive reading
    (`Defs.corefl_den`) mean what `δ` gives its key, `δ` reads each entry as its body (`Callee.Tab`), and each body
    meets `Tm.GenHyp`. `Code.bind` and `Code.args` keep all of it. -/
def Code.Reads (η : Code) (δ : Callee) : Prop :=
  η.cl.Reps δ ∧ (∀ c os A B g, η.fm c os A B = some g → FiltFn.Spec g (δ c os [] A B)) ∧
    (∀ c os B, η.cf c os B B = true → ∀ a b, δ c os [] B B a b → a = b) ∧ Callee.Tab δ η.D ∧ ∀ e ∈ η.D, e.t.GenHyp

/-- The code environment `η` represents the meaning environment `ρ`, at every variable and object and at every key of
    its table, in every context, and every bit matrix it holds is `Rel.Wf`. -/
def Sound (η : Code) (ρ : Val) : Prop := ((∀ k A B K, K.WF → (η k A B).Reps K (ρ k A B)) ∧ η.Reads ρ.δ) ∧ η.Wf

/-- The empty table's code is `Wf` (`Tab.zero_wf`): what `Code.bind` and `Code.args` read at other objects. -/
theorem GenK.zero_wf {A B : Obj} : (GenK.zero A B).Wf := GenK.tab_wf fun _ h => Tab.zero_wf h

/-- A fixed point's round `GenK.const` of a `WF` table is `Wf`. -/
theorem GenK.const_wf {A B : Obj} {X : Tab A B} (h : X.WF) : (GenK.const A B (.ok X)).Wf := h

/-- A literal is `Wf` where its cell check passed (`Tm.gen` runs `ValsB.cellsOkK`). -/
theorem GenK.val_wf {A B : Obj} {R : Tab A B × Except String Unit} (h : R.2 = .ok () → R.1.WF) :
    (GenK.val A B R).Wf := by
  unfold GenK.val GenK.const; split
  · exact GenK.tab_wf fun _ ht => Tab.canon_wf ht (h ‹_›)
  · trivial

theorem GenK.uni_wf {A : Obj} {m : USize} {U : Vals A m × Except String Unit} (h : U.2 = .ok () → Vals.WF U.1) :
    (GenK.uni A m U).Wf := by
  unfold GenK.uni GenK.const; split
  · exact GenK.tab_wf fun _ ht => Tab.idU_wf ht (h ‹_›)
  · trivial

theorem GenK.conv_wf {A B : Obj} {R : Rel A B} (wR : R.Wf) : (GenK.conv A B R).Wf := by
  unfold GenK.conv; exact GenK.lift1_wf (fun _ h => h.conv) (fun _ _ w h => Tab.conv_wf h w) wR
theorem GenK.dom_wf {A B : Obj} {R : Rel A B} (wR : R.Wf) : (GenK.dom A B R).Wf := by
  unfold GenK.dom; refine GenK.lift1_wf ?_ (fun _ _ w h => Tab.dom_wf h w) wR
  exact fun _ h => ⟨h.side, trivial, trivial⟩
theorem GenK.ran_wf {A B : Obj} {R : Rel A B} (wR : R.Wf) : (GenK.ran A B R).Wf := by
  unfold GenK.ran; refine GenK.lift1_wf ?_ (fun _ _ w h => Tab.ran_wf h w) wR
  exact fun _ h => ⟨trivial, h.side, trivial⟩
theorem GenK.join_wf {A B : Obj} {R S : Rel A B} (wR : R.Wf) (wS : S.Wf) : (GenK.join A B R S).Wf :=
  GenK.lift2_wf (fun _ h => h) (fun _ h => h) (fun _ _ _ wr ws h => Tab.union_wf h wr ws) wR wS

/-- `R/S` reads `ldivSel ldivOf` of the converses (`Tab.ldivOf_wf`, `Tab.ldivSel_wf`), turned back. -/
theorem GenK.rdiv_wf {A B C : Obj} {R : Rel A C} {S : Rel B C} {UA : Rel A A} {UB : Rel B B} (wR : R.Wf) (wS : S.Wf)
    (wA : UA.Wf) (wB : UB.Wf) : (GenK.rdiv A B C R S UA UB).Wf :=
  GenK.lift2_wf (fun _ _ => Known.wf_empty) (fun _ _ => Known.wf_empty) (fun r s t wr ws h => by
    obtain ⟨sv, hsv, h⟩ := GenK.bind_ok h
    obtain ⟨sc, hs, h⟩ := GenK.bind_ok h
    obtain ⟨rv, hrv, h⟩ := GenK.bind_ok h
    obtain ⟨rc, hr, h⟩ := GenK.bind_ok h
    obtain ⟨ub, hub, h⟩ := GenK.bind_ok h
    obtain ⟨ua, hua, h⟩ := GenK.bind_ok h
    obtain ⟨q, hq, h⟩ := GenK.bind_ok h
    have w1 := Tab.canon_wf hs (Tab.conv_wf hsv ws)
    have w2 := Tab.canon_wf hr (Tab.conv_wf hrv wr)
    have wu := wB.runE Known.wf_empty hub
    have wa := wA.runE Known.wf_empty hua
    exact Tab.conv_wf h (Tab.ldivSel_wf (fun h => Tab.ldivOf_wf h w1 w2 wu wa) hq w1 w2 wu wa)) wR wS

/-- A fixed point whose round `φ` is `Wf` on every `WF` table runs only `WF` rounds (`Tab.nu_wf`, `Tab.mu_wf`). -/
theorem GenK.nu_wf {A B : Obj} {S : Rel A B} {φ : Tab A B → Rel A B} (wS : S.Wf) (wφ : ∀ X, X.WF → (φ X).Wf) :
    (GenK.nu A B S φ).Wf :=
  GenK.tab_wf fun _ h => let ⟨_, hs, h⟩ := GenK.bind_ok h
    Tab.nu_wf (fun X _ ht wX => (wφ X wX).runE Known.wf_empty ht) h (wS.runE Known.wf_empty hs)
theorem GenK.mu_wf {A B : Obj} {what : String} {cap : Nat} {lin : Bool} {φ : Tab A B → Rel A B}
    (wφ : ∀ X, X.WF → (φ X).Wf) : (GenK.mu A B what cap lin φ).Wf :=
  GenK.tab_wf fun _ h => by
    cases lin
    · exact Tab.mu_wf (fun X _ ht wX => (wφ X wX).runE Known.wf_empty ht) h
    · exact Tab.muLin_wf (fun X _ ht wX => (wφ X wX).runE Known.wf_empty ht) h

/-- `hylo`'s nodes are `μN : D ∪ ran(N ≫ ch)` and its answer `D ≫ μX : N ≫ φ(X)`: `Tab.mu_wf` of `WF` rounds
    (`compT_wf`, `Tab.union_wf`, `Tab.ran_wf`), then `Tab.comp_wf`. -/
theorem GenK.hylo_wf {A B : Obj} {what : String} {ch : Rel A A} {φ : Tab A B → Rel A B} (wch : ch.Wf)
    (wφ : ∀ X, X.WF → (φ X).Wf) : (GenK.hylo A B what ch φ).Wf := by
  have after : ∀ {C : Obj} {T : Rel A C} (N : Tab A A), N.WF → T.Wf → ∀ {t}, (GenK.compT (.ok N) T).runE {} = .ok t →
      t.WF := fun N wN wT _ ht => (GenK.compT_wf (fun _ e => by cases e; exact wN) wT).runE Known.wf_empty ht
  refine GenK.ofVals_wf fun _ X t wX h => ?_
  obtain ⟨D, hD, h⟩ := GenK.bind_ok h
  have wD := Tab.idU_wf hD wX
  obtain ⟨N, hN, h⟩ := GenK.bind_ok h
  have wN : N.WF := Tab.mu_wf (fun M _ ht wM => by
    obtain ⟨r, hr, ht⟩ := GenK.bind_ok ht
    obtain ⟨q, hq, ht⟩ := GenK.bind_ok ht
    exact Tab.union_wf ht wD (Tab.ran_wf hq (after M wM wch hr))) hN
  -- `C`, the cycle check `cyc`, and the `if` that throws on a cycle: none reaches the answer
  obtain ⟨_, -, h⟩ := GenK.bind_ok h
  obtain ⟨_, -, h⟩ := GenK.bind_ok h
  split at h; · cases h
  obtain ⟨Y, hY, h⟩ := GenK.bind_ok h
  exact Tab.comp_wf h wD (Tab.mu_wf (fun M _ ht wM => after N wN (wφ M wM) ht) hY)

/-- `η` with `k` bound to a `Wf` code is `Wf`. -/
theorem Code.Wf.bind {η : Code} (hη : η.Wf) (k : Nat) {A B : Obj} {r : Rel A B} (hw : r.Wf) : (η.bind k r).Wf := by
  refine ⟨fun j A' B' => ?_, hη.2⟩
  by_cases hj : j = k
  · simp only [Code.bind, hj, if_true]
    by_cases ho : A = A' ∧ B = B'
    · obtain ⟨rfl, rfl⟩ := ho; rw [dif_pos ⟨rfl, rfl⟩]; exact hw
    · rw [dif_neg ho]; exact GenK.zero_wf
  · simp only [Code.bind, hj, if_false]; exact hη.1 j A' B'

/-- `η` with `k` bound to a `Wf` code `r` that represents `X` represents `ρ` with `k` bound to `X`: a fixed point's
    round (`GenK.const` of its table) or a call's argument (`Sound.args`). -/
theorem Sound.bind {η : Code} {ρ : Val} (hs : Sound η ρ) (k : Nat) {A B : Obj} {r : Rel A B} {X : _root_.Rel (Obj.El A) (Obj.El B)}
    (hr : ∀ K, K.WF → r.Reps K X) (hw : r.Wf) : Sound (η.bind k r) (ρ.bind k X) := by
  refine ⟨⟨fun j A' B' K hK => ?_, hs.1.2⟩, hs.2.bind k hw⟩
  by_cases hj : j = k
  · simp only [Code.bind, Val.bind, hj, if_true]
    by_cases ho : A = A' ∧ B = B'
    · obtain ⟨rfl, rfl⟩ := ho
      rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]; exact hr K hK
    · rw [dif_neg ho, dif_neg ho]; exact GenK.zero_sound K hK
  · simp only [Code.bind, Val.bind, hj, if_false]; exact hs.1.1 j A' B' K hK

/-- **A program's run-time names bound in statement order** (IO design A.3, the environment `n.io` computes in):
    each `(k, A, B, r, X)` of `bs` bound in turn, `r` a `Wf` code that represents `X` (an input's table,
    `GenK.val_sound`; a run-time definition's code, `Tm.gen_sound` of its body at the names before it), leaves the
    environment sound; then `Tm.gen_sound` of an output's term gives that its table represents its meaning. -/
theorem Sound.inputs {η : Code} {ρ : Val} (hs : Sound η ρ) :
    ∀ bs : List (Nat × (A : Obj) × (B : Obj) × (Rel A B × _root_.Rel (Obj.El A) (Obj.El B))),
      (∀ b ∈ bs, (∀ K, K.WF → b.2.2.2.1.Reps K b.2.2.2.2) ∧ b.2.2.2.1.Wf) →
      Sound (bs.foldl (fun η b => η.bind b.1 b.2.2.2.1) η) (bs.foldl (fun ρ b => ρ.bind b.1 b.2.2.2.2) ρ)
  | [], _ => hs
  | b :: bs, h => Sound.inputs (hs.bind b.1 (h b (.head _)).1 (h b (.head _)).2) bs fun c hc => h c (.tail _ hc)

/-- `Code.args` over a `Wf` `η` is `Wf` when every argument is. -/
theorem Code.args_wf {η : Code} (hη : η.Wf) :
    ∀ (ks : List Nat) (xs : Codes) (ds : List Bool), (∀ x ∈ xs, x.2.2.Wf) → (Code.args η ks xs ds).Wf
  | k :: ks, ⟨X, Y, x⟩ :: xs, ds, hw => by
    have ih := Code.args_wf hη ks xs ds.tail fun y hy => hw y (List.mem_cons_of_mem _ hy)
    refine ⟨fun j A' B' => ?_, ih.2⟩
    simp only [Code.args, Code.bind]
    split
    · split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact hw _ List.mem_cons_self
      · exact GenK.zero_wf
    · exact ih.1 j A' B'
  | [], _, _, _ | _ :: _, [], _, _ => ⟨fun _ _ _ => GenK.zero_wf, hη.2⟩

/-- The arguments of a call, bound at `ks` (`Code.args`, `Val.args`): a code `r` that represents `X` and is `Wf`, with
    its objects, per argument. -/
abbrev ArgPair := (A : Obj) × (B : Obj) × (Rel A B × _root_.Rel (Obj.El A) (Obj.El B))

/-- `Code.args` over a sound table (no variable bound) is `Sound` for `Val.args` of the same arguments, as meanings:
    what `n.io` runs a run-time definition's body under (`Expand.ioGo`: `Code.args` of the input tables). -/
theorem Code.args_sound {η : Code} {δ : Callee} (hs : Sound η (Val.empty δ)) :
    ∀ (ks : List Nat) (bs : List ArgPair) (ds : List Bool),
      (∀ b ∈ bs, (∀ K, K.WF → b.2.2.1.Reps K b.2.2.2) ∧ b.2.2.1.Wf) →
      Sound (Code.args η ks (bs.map fun b => ⟨b.1, b.2.1, b.2.2.1⟩) ds)
        ⟨(Val.args ks (bs.map fun b => ⟨b.1, b.2.1, b.2.2.2⟩)).v, δ⟩
  | k :: ks, b :: bs, ds, hb =>
    (Code.args_sound hs ks bs ds.tail fun c hc => hb c (List.mem_cons_of_mem _ hc)).bind k (hb b List.mem_cons_self).1
      (hb b List.mem_cons_self).2
  | [], _, _, _ | _ :: _, [], _, _ =>
    ⟨⟨fun _ _ _ K hK => GenK.zero_sound K hK, hs.1.2⟩, ⟨fun _ _ _ => GenK.zero_wf, hs.2.2⟩⟩

/-- The rows whose case of `Tm.gen_sound` is proved (`rowsProved_ok`); `rowGens_proved` checks every row of
    `rowGens` is one. -/
def rowsProved : List String :=
  ["τ", "setify", "snoc", "cons", "cat", "uncat", "prefix", "suffix", "uncons", "unsnoc", "inits",
   "zip", "length", "sum", "loop", "filter", "concat", "merge", "thinL", "L", "positions", "asc", "iasc", "distinct", "lastBy", "sumBy", "groups",
   "tails", "takewhile", "sums", "flat", "$", "ymd", "foldI", "star", "dom", "pull", "ran", "nil", "est", "front", "elems",
   "toList", "toNonEmpty", "bagify", "α", "α°"] ++
  floatOps.map (·.1) ++ arithOps.map (·.1) ++ ["succ", "mix", "at", "splitAt", "rsplitAt"] ++ cmpOps.map (·.1) ++ cmpOps.map (ordSym ·.2)

/-- A wrapper read through (`Tm.Peel`) asks no more than the term round it, each body of `D` meeting `Tm.GenHyp`. -/
theorem Tm.Peel.genHyp {D : Defs} (hD : ∀ e ∈ D, e.t.GenHyp) {A B : Obj} {t u : Tm A B} (h : Tm.Peel D t u)
    (ht : t.GenHyp) : u.GenHyp := by
  induction h with
  | refl => exact ht
  | call _ _ _ hf _ _ ih => exact ih (hD _ (Defs.find?_mem hf))

/-- `F(f, 𝟙)` at the shape rows (`Tm.CMap`) asks no more than `m`: its const parts are `m`'s, the rest asks nothing. -/
theorem Tm.CMap.genHyp {S : Obj} {D : Defs} (hD : ∀ e ∈ D, e.t.GenHyp) {b b' : Bool} {F : Lang.PF Obj b}
    {F' : Lang.PF Obj b'} {m : Tm (F.app fun _ => S) (F'.app fun _ => S)}
    {n : Tm (F.app fun _ => .one) (F'.app fun _ => .one)} (c : Tm.CMap S D F F' m n) (hm : m.GenHyp) :
    n.GenHyp := by
  induction c with
  | one | X => exact trivial
  | const => exact hm
  | prod h h₁ h₂ _ _ ih₁ ih₂ =>
    have hp := h.genHyp hD hm
    exact ⟨⟨trivial, ih₁ (h₁.genHyp hD hp.1).2⟩, ⟨trivial, ih₂ (h₂.genHyp hD hp.2).2⟩⟩
  | sum h h₁ k₁ h₂ k₂ _ _ ih₁ ih₂ =>
    have hp := h.genHyp hD hm
    exact ⟨⟨trivial, ih₁ (k₁.genHyp hD (h₁.genHyp hD hp.1).2).1, trivial⟩,
      ⟨trivial, ih₂ (k₂.genHyp hD (h₂.genHyp hD hp.2).2).1, trivial⟩⟩

/-- `Tm.GenHyp` decided (`Tm.monoOK_iff`): what `emit` checks of every term and body (`n.proof.all`) and
    `GenSoundTest` evaluates beside `Tm.hasCode`. -/
def Tm.monoOK : {A B : Obj} → Tm A B → Bool
  | _, _, .lam R | _, _, .top R | _, _, .conv R => R.monoOK
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .fold R S | _, _, .foldr R S | _, _, .arg R S => R.monoOK && S.monoOK
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.monoOK && S.monoOK && U.monoOK && V.monoOK
  | _, _, .nu k S b => b.pol true k && S.monoOK && b.monoOK
  | _, _, .mu k _ _ b | _, _, .hylo k _ b => b.pol true k && b.monoOK
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi ..
  | _, _, .var .. | _, _, .prim _ | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .call .. => true

theorem Tm.monoOK_iff {A B : Obj} (t : Tm A B) : t.monoOK = true ↔ t.GenHyp := by
  induction t <;> simp [Tm.monoOK, Tm.GenHyp, and_assoc, *]

theorem Tm.genHyp_memAt (C E : Obj) : (Tm.memAt C E).GenHyp := by
  unfold Tm.memAt; split <;> (try split) <;> (try subst_vars) <;> simp [Tm.GenHyp]

theorem Tm.genHyp_idAt (C E : Obj) : (Tm.idAt C E).GenHyp := by
  unfold Tm.idAt; split <;> (try subst_vars) <;> simp [Tm.GenHyp]

/-- `inl°`, `inr°`, `α°`'s code (`Tm.convInj`) is `Wf` and is their meaning, on the sum values in demand. -/
theorem Tm.convInj_wf {A B : Obj} {R : Tm A B} {c : Rel B A} (h : R.convInj = some c) : c.Wf := by
  cases R <;> (try subst_vars) <;> simp [Tm.convInj] at h <;> subst h
  · exact GenK.ofVals_wf fun _ _ _ hX h => Tab.inlConv_wf h hX
  · exact GenK.ofVals_wf fun _ _ _ hX h => Tab.inrConv_wf h hX
  · exact GenK.ofVals_wf fun _ _ _ hX h => Tab.alphaConv_wf h hX

theorem Tm.convInj_sound {A B : Obj} {R : Tm A B} {c : Rel B A} (ρ : Val) (h : R.convInj = some c) :
    ∀ K, K.WF → c.Reps K (R.den ρ)° := by
  cases R <;> (try subst_vars) <;> simp [Tm.convInj] at h <;> subst h
  · exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.inlConv_holds h hX
  · exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.inrConv_holds h hX
  · exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.alphaConv_holds h hX

/-- The children's term of `t` (`Tm.kids`) asks no more than `t`: `kids` builds it of `t`'s parts, `𝟙`, `𝟘`, `∪`,
    `juncD` and `∋`, none of which asks anything. -/
theorem Tm.genHyp_kids (k : Nat) (A : Obj)
    {C D : Obj} (t : Tm C D) (h : t.GenHyp) : ((t.kids k A).getD .zero).GenHyp := by
  induction t
  case arg f x _ _ =>
    cases f <;> unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;>
      simp_all (config := {decide := true}) [Tm.GenHyp, Tm.genHyp_memAt, Tm.genHyp_idAt]
  all_goals unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;> (try subst_vars) <;>
    simp_all [Tm.GenHyp]

namespace GenK

theorem memo_sound {A B : Obj} {R : Rel A B} {X : _root_.Rel A.El B.El} (hR : ∀ K, K.WF → R.Reps K X) :
    ∀ K, K.WF → (GenK.memo A B R).Reps K X := fun K hK => by
  cases R with
  | lazy f =>
    -- the forced value runs nothing new (`force_runE`), so in any `K` it computes what `R` computes closed
    have hF : ((Rel.lazy f).force {}).Reps K X := (reps_iff _ _ _).2 fun t h x y _ _ _ => by
      rw [force_runE] at h; exact (reps_iff _ _ _).1 (hR {} Known.wf_empty) t h x y rfl rfl trivial
    simp only [GenK.memo]; generalize (Rel.lazy f).force {} = v at hF ⊢
    rcases v with ⟨_ | _⟩ | _ | _ <;> first | exact hF | exact hR K hK
  | _ => exact hR K hK

theorem memo_wf {A B : Obj} {R : Rel A B} (h : R.Wf) : (GenK.memo A B R).Wf := by
  cases R with
  | lazy f =>
    have hF := h.force Known.wf_empty; simp only [GenK.memo]; generalize (Rel.lazy f).force {} = v at hF ⊢
    rcases v with ⟨_ | _⟩ | _ | _ <;> first | exact hF | exact h
  | _ => exact h

end GenK

theorem Tm.code_of {η : Code} {A B : Obj} {t : Tm A B} {X : _root_.Rel A.El B.El} (h : ∀ K, K.WF → (t.gen η).Reps K X) :
    ∀ K, K.WF → (t.code η).Reps K X := by
  unfold Tm.code
  -- the condition held abstract: `split` would split the `matches` inside it
  suffices ∀ (c : Prop) [Decidable c], ∀ K, K.WF → (if c then GenK.memo A B (t.gen η) else t.gen η).Reps K X from
    fun K hK => GenK.mapErr_reps (this _ K hK)
  intro c _; split
  all_goals first | exact GenK.memo_sound h | exact h

/-! ### The rows: `Prim.den` unfolded once, then one `Tab` law per row -/

/-- Codes `xs` that represent `ss` are at their objects, which `Prim.objs` reads. -/
theorem CodesRep.objs : ∀ {xs : Codes} {ss : List Sem}, CodesRep xs ss →
    ss.map (fun s => (s.1, s.2.1)) = xs.map fun x => (x.1, x.2.1)
  | [], [], _ => rfl
  | ⟨X, Y, x⟩ :: xs, ⟨X', Y', T⟩ :: ss, h => by
    simp only [CodesRep] at h; split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; simp only [List.map_cons, CodesRep.objs h.2]
    · exact h.1.elim
  | [], _ :: _, h | _ :: _, [], h => by simp [CodesRep] at h

/-- `Wf` codes `xs` that represent `ss`, bound at `ks`, represent `ss` bound at `ks`: what a call's body is built
    and read under (`Sound.bind` per argument). -/
theorem Sound.args {η : Code} {ρ : Val} (hs : Sound η ρ) : ∀ (ks : List Nat) (xs : Codes) (ss : List Sem),
    ∀ (ds : List Bool), (∀ x ∈ xs, x.2.2.Wf) → CodesRep xs ss →
      Sound (Code.args η ks xs ds) ⟨(Val.args ks ss).v, ρ.δ⟩
  | k :: ks, ⟨X, Y, x⟩ :: xs, ⟨X', Y', T⟩ :: ss, ds, hw, hr => by
    simp only [CodesRep] at hr
    split at hr
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      exact (Sound.args hs ks xs ss ds.tail (fun y hy => hw y (List.mem_cons_of_mem _ hy)) hr.2).bind k hr.1
        (hw _ List.mem_cons_self)
    · exact hr.1.elim
  | [], _, _, _, _, _ | _ :: _, [], [], _, _, _ =>
    ⟨⟨fun _ _ _ => GenK.zero_sound, hs.1.2⟩, fun _ _ _ => GenK.zero_wf, hs.2.2⟩
  | _ :: _, [], _ :: _, _, _, hr | _ :: _, _ :: _, [], _, _, hr => by simp [CodesRep] at hr

/-- Row `s`'s cases of `Tm.gen_wf` and `Tm.gen_sound`: at every objects, given as many relation codes `xs` as it
    takes, each `Wf`, its code is `Wf`, and represents its meaning of any `ss` that `xs` represent. -/
def RowOK (s : String) : Prop := ∀ (r : Prim) (A B : Obj) (xs : Codes), r.sym = s → xs.length = rowArity s →
  (∀ x ∈ xs, x.2.2.Wf) → (primGen r A B xs).Wf ∧ ∀ ss, CodesRep xs ss →
    ∀ K, K.WF → (primGen r A B xs).Reps K (Prim.den r A B ss)

/-- `Prim.den` and `primGen` unfolded through the `rowDens` and `rowGens` lookups: a row is `RowOK` when its
    generated code at each `σ` and `xs` is `Wf`, and at the row's objects `c.ty σ` represents its meaning `D σ ss`
    of the `ss` that `xs` represent. -/
theorem rowOK_args {s : String} {c : RowCode} {D : RowDen c}
    {f : List Obj → Codes → Option ((A : Obj) × (B : Obj) × Rel A B)}
    (hD : rowDens.find? (·.1.sym == s) = some ⟨c, D⟩) (hf : rowGens.lookup s = some f)
    (h : ∀ (r : Prim) σ (xs : Codes) (A B : Obj) (v : Rel A B), r.sym = s → xs.length = rowArity s →
      (∀ x ∈ xs, x.2.2.Wf) → f σ xs = some ⟨A, B, v⟩ → v.Wf ∧ ∀ ss, CodesRep xs ss →
        ∃ hc : (c.ty σ).1 = A ∧ (c.ty σ).2 = B, ∀ K, K.WF → v.Reps K (hc.1 ▸ hc.2 ▸ D σ ss)) : RowOK s := by
  intro r A B xs hs hn hw
  have err (e : String) (X : List Sem → _root_.Rel (Obj.El A) (Obj.El B)) : (Rel.tab (A := A) (B := B) (.error e)).Wf ∧ ∀ ss,
      CodesRep xs ss → ∀ K, K.WF → (Rel.tab (A := A) (B := B) (.error e)).Reps K (X ss) :=
    ⟨trivial, fun _ _ _ _ => (GenK.reps_iff _ _ _).2 fun t h => by simp [Rel.Rel.runE] at h⟩
  unfold primGen; rw [hs, if_neg fun h => h hn, hf]
  cases hσ : r.objs A B (xs.map fun x => (x.1, x.2.1)) with
  | none => exact err _ _
  | some σ =>
    dsimp only; split
    · next A' B' v hv =>
      split
      · next he =>
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hw, hR⟩ := h r σ xs A' B' v hs hn hw hv
        refine ⟨hw, fun ss hss K => ?_⟩
        obtain ⟨hc, hR⟩ := hR ss hss
        unfold Prim.den; rw [hs, hD, hss.objs, hσ]; dsimp only
        rw [dif_pos hc]; exact hR K
      · exact err _ _
    · exact err _ _

/-- `rowOK_args` for a row given no relation (`rowArity s = 0`): only `xs = ss = []`. -/
theorem rowOK_of {s : String} {c : RowCode} {D : RowDen c} {f : List Obj → Codes → Option ((A : Obj) × (B : Obj) × Rel A B)}
    (hD : rowDens.find? (·.1.sym == s) = some ⟨c, D⟩) (hf : rowGens.lookup s = some f)
    (h : ∀ (r : Prim) σ (A B : Obj) (v : Rel A B), r.sym = s → f σ [] = some ⟨A, B, v⟩ → v.Wf ∧
      ∃ hc : (c.ty σ).1 = A ∧ (c.ty σ).2 = B, ∀ K, K.WF → v.Reps K (hc.1 ▸ hc.2 ▸ D σ []))
    (h0 : rowArity s = 0 := by decide) : RowOK s :=
  rowOK_args hD hf fun r σ xs A B v hs hn hw hv => by
    cases xs with
    | cons => simp [h0] at hn
    | nil =>
      obtain ⟨hw, hR⟩ := h r σ A B v hs hv
      refine ⟨hw, fun ss hss => ?_⟩
      cases ss with
      | nil => exact hR
      | cons => simp [CodesRep] at hss

theorem rowOK_tau : RowOK "τ" := rowOK_of (c := RowCode.tau) rfl rfl fun _ σ _ _ _ hs hv => by
  cases hv
  cases σ <;> refine ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.tau_wf h hX, ?_⟩ <;>
    exact ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.tau_den h hX⟩

theorem rowOK_setify : RowOK "setify" := rowOK_of (c := RowCode.setify) rfl rfl fun _ σ _ _ _ hs hv => by
  cases hv
  cases σ <;> refine ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.setify_wf h hX, ?_⟩ <;>
    exact ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.setify_den h hX⟩

/-- **`Λ(cat°)` at `xs`**: the one list strictly ascending in `Obj.lt` of the splits `(p₁, p₂)` of `xs` is the splits by
increasing split point, since a shorter first part is a proper prefix of a longer one. -/
theorem lamDen_splits {B : Obj} {T : _root_.Rel (Obj.El (.arr B)) (Obj.El (.prod (.arr B) (.arr B)))} (xs : List B.El)
    (hT : ∀ p, T xs p ↔ xs = p.1 ++ p.2) (zs : List (Obj.prod (.arr B) (.arr B)).El) :
    lamDen T xs zs ↔ zs = (List.range (xs.length + 1)).map fun k => (xs.take k, xs.drop k) :=
  lamDen_eq ((pairwise_map_range_iff _ _ _).2 fun _ _ hij hj =>
    (Obj.lt_prod _ _ _ _ _ _).2 (Or.inl (arr_lt_take B xs hij (by omega)))) (fun p => by
    rw [hT, List.mem_map]
    constructor
    · rintro ⟨k, -, rfl⟩; exact (List.take_append_drop k xs).symm
    · intro h; subst h; exact ⟨p.1.length, by simp; omega, by simp⟩) zs

/-- The second split column of `lamOf` of any canonicalisation `r` of a table `C` holding the splits of `X`: stated
    apart from `Tab.tails`: `r` is whichever canonicalisation the caller made. -/
theorem Tab.tails_lamOf_den {B : Obj} {n : USize} {X : Vals (.arr B) n}
    {U C r : Tab (.arr B) (.prod (.arr B) (.arr B))} (hU : Tab.uncat X = .ok U) (wX : Vals.WF X)
    (hC : C.canon = .ok r) (wC : C.WF) (wr : r.WF) (hCU : ∀ xs p, C.Holds xs p ↔ U.Holds xs p)
    {N : USize} {key : ValsB false (.arr B) N} {m : USize} {lo hi : ColB false .i64 N}
    {f : ValsB false (.prod (.arr B) (.arr B)) m} (hL : Tab.lamOf X r = .ok ⟨N, key, ⟨m, lo, hi, f⟩⟩)
    (xs : List B.El) (yss : List (List B.El)) :
    Tab.Holds (k := .arr B) (v := .arr (.arr B)) ⟨N, key, ⟨m, lo, hi, f.2⟩⟩ xs yss ↔
      (∃ i, X.row i = xs) ∧ yss = (List.range (xs.length + 1)).map fun k => xs.drop k := by
  have wL := Tab.lamOf_wf hL wX wr
  -- the cells of `⟨m, lo, hi, f.2⟩` are those of `⟨m, lo, hi, f⟩` mapped by `Prod.snd`
  have hrow : ∀ i, ValsB.row (o := false) (A := .arr (.arr B)) ⟨m, lo, hi, f.2⟩ i =
      (ValsB.row (o := false) (A := .arr (.prod (.arr B) (.arr B))) ⟨m, lo, hi, f⟩ i).map Prod.snd := fun i => by
    have hc := wL.2.2.2.1 i trivial
    rw [ValsB.row_arr i (Arr.flat lo i) (Arr.flat hi i) hc, ValsB.row_arr i (Arr.flat lo i) (Arr.flat hi i) hc,
      List.map_map]
    congr 1; funext k; simp only [Function.comp_apply, apply_dite Prod.snd]; rfl
  have hs : ∀ (hx : ∃ i, X.row i = xs) zs, lamDen C.Holds xs zs ↔
      zs = (List.range (xs.length + 1)).map fun k => (xs.take k, xs.drop k) :=
    fun hx => lamDen_splits xs fun p => (hCU xs p).trans ((Tab.uncat_holds hU wX xs p).trans (and_iff_right hx))
  constructor
  · rintro ⟨i, hk, hv⟩
    obtain ⟨hx, hd⟩ := (Tab.lamOf_den hC hL wX wr wC xs _).1 ⟨i, hk, rfl⟩
    refine ⟨hx, ?_⟩
    rw [← hv, hrow, (hs hx _).1 hd, List.map_map]; rfl
  · rintro ⟨hx, rfl⟩
    obtain ⟨i, hk, hv⟩ := (Tab.lamOf_den hC hL wX wr wC xs _).2 ⟨hx, (hs hx _).2 rfl⟩
    exact ⟨i, hk, by rw [hrow]; simp only at hv; rw [hv, List.map_map]; rfl⟩

/-- **`tails` on the cells `X`** (`Tab.tails`) = `Λ(cat°) ≫ F(π₂)`: each array of `X` to its suffixes by decreasing
length. -/
theorem Tab.tails_den {B : Obj} {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.arr (.arr B))}
    (h : Tab.tails X = .ok T) (wX : Vals.WF X) (xs : List B.El)
    (yss : List (List B.El)) :
    T.Holds xs yss ↔ (∃ i, X.row i = xs) ∧ yss = (List.range (xs.length + 1)).map fun k => xs.drop k := by
  unfold Tab.tails at h
  obtain ⟨U, hU, h⟩ := GenK.bind_ok h
  obtain ⟨L, hL, h⟩ := GenK.bind_ok h
  rcases L with ⟨N, key, m, lo, hi, f⟩
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨C, hC, wC⟩ := Tab.uncat_canonical hU wX
  exact Tab.tails_lamOf_den hU wX hC wC (Tab.uncat_wf hU wX) (fun xs p => (Tab.canon_holds hC wC xs p).symm) hL xs yss

theorem rowOK_tails : RowOK "tails" := rowOK_of (c := RowCode.tails) rfl rfl fun _ σ _ _ _ hs hv => by
  cases hv
  cases σ <;> refine ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.tails_wf h hX, ?_⟩ <;>
    exact ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.tails_den h hX⟩

/-- A row run after the keys (`GenK.after`) represents `P` when `f D`, on the keys' coreflexive `D`, holds `D ≫ P`. -/
theorem GenK.after_row_sound {A B : Obj} {f : {K : Obj} → Tab K A → Except String (Tab K B)}
    {P : _root_.Rel A.El B.El}
    (hf : ∀ {K : Obj} (D : Tab K A) t, D.WF → f D = .ok t → ∀ k b, t.Holds k b ↔ ∃ a, D.Holds k a ∧ P a b) :
    ∀ K, K.WF → (GenK.after A B f).Reps K P :=
  GenK.ofVals_row_sound fun _ X t hX h a b => by
    cases hD : Tab.idU X with
    | error e => rw [hD] at h; exact nomatch h
    | ok D =>
    rw [hD] at h
    rw [hf D t (Tab.idU_wf hD hX) h]
    constructor
    · rintro ⟨a', ha', hp⟩; obtain ⟨rfl, hx⟩ := (Tab.idU_holds hD hX a a').1 ha'; exact ⟨hx, hp⟩
    · rintro ⟨hx, hp⟩; exact ⟨a, (Tab.idU_holds hD hX a a).2 ⟨rfl, hx⟩, hp⟩

/-- A row run after the keys (`GenK.after`) is `Wf` when `f` keeps `Tab.WF` (`Tab.idU_wf`). -/
theorem GenK.after_wf {A B : Obj} {f : {K : Obj} → Tab K A → Except String (Tab K B)}
    (hf : ∀ {K : Obj} (D : Tab K A) t, f D = .ok t → D.WF → t.WF) : (GenK.after A B f).Wf :=
  GenK.ofVals_wf fun _ _ t hX h => by obtain ⟨D, hD, h⟩ := GenK.bind_ok h; exact hf D t h (Tab.idU_wf hD hX)

/-- The pair test `Q` run on a `WF` table's pairs (`testAfter`, `testVals`) answers `WF` tables. -/
theorem GenK.testQ_wf {B : Obj} {Q : Rel (.prod B B) (.prod B B)} (wQ : Q.Wf) :
    ∀ (D : Tab (.prod B B) (.prod B B)) t, Q.runE ⟨some ⟨D.n, D.val⟩, none, none⟩ = .ok t → D.WF → t.WF :=
  fun D _ hD wD => wQ.runE (K := ⟨some ⟨D.n, D.val⟩, none, none⟩) ⟨wD.2, trivial, trivial⟩ hD

theorem GenK.testVals_wf {B A C : Obj} {Q : Rel (.prod B B) (.prod B B)}
    {f : {n : USize} → (Tab (.prod B B) (.prod B B) → Except String (Tab (.prod B B) (.prod B B))) → Vals A n →
      Except String (Tab A C)}
    (hf : ∀ {n : USize} (q : Tab (.prod B B) (.prod B B) → Except String (Tab (.prod B B) (.prod B B))),
      (∀ D t, q D = .ok t → D.WF → t.WF) → ∀ (X : Vals A n) t, f q X = .ok t → Vals.WF X → t.WF) (wQ : Q.Wf) :
    (GenK.testVals B A C Q f).Wf :=
  GenK.ofVals_wf fun _ X t hX h => hf _ (GenK.testQ_wf wQ) X t h hX

/-- `elems`' relation run on the elements in demand (`ran` of `∋`, `WF`) answers a `WF` table. -/
theorem GenK.elems_wf {A B C : Obj} {R : Rel A B}
    {f : {n : USize} → Tab A B → Vals (.arr A) n → Except String (Tab (.arr A) C)}
    (hf : ∀ {n : USize} (P : Tab A B) (X : Vals (.arr A) n) t, f P X = .ok t → P.WF → Vals.WF X → t.WF)
    (wR : R.Wf) : (GenK.elems A B C R f).Wf :=
  GenK.ofVals_wf fun _ X t hX h => by
    obtain ⟨M, hM, h⟩ := GenK.bind_ok h
    obtain ⟨k, hk, h⟩ := GenK.bind_ok h
    obtain ⟨P, hP, h⟩ := GenK.bind_ok h
    exact hf P X t h (wR.runE (K := ⟨some ⟨k.n, k.key⟩, none, none⟩) ⟨(Tab.ran_wf hk (Tab.mem_wf hM hX)).1, trivial, trivial⟩ hP) hX

theorem GenK.onKeys_wf {I A B C : Obj} {R : Rel I C}
    {f : {n : USize} → Vals (.prod I A) n → Tab I C → Except String (Tab (.prod I A) B)}
    (hf : ∀ {n : USize} (X : Vals (.prod I A) n) (P : Tab I C) t, f X P = .ok t → Vals.WF X → P.WF → t.WF)
    (wR : R.Wf) : (GenK.onKeys I A B C R f).Wf :=
  GenK.ofVals_wf fun _ X t hX h => by
    obtain ⟨P, hP, h⟩ := GenK.bind_ok h
    exact hf X P t h hX (wR.runE (K := ⟨some ⟨_, X.1⟩, none, none⟩) ⟨hX.1, trivial, trivial⟩ hP)

/-- `Λ(R)` on `WF` keys, `R` run knowing them (`Tab.lam_wf`); `E(R)` is `Λ(∋ ≫ R)`. -/
theorem GenK.lam_wf {A B : Obj} {R : Rel A B} (wR : R.Wf) : (GenK.lam A B R).Wf := by
  unfold GenK.lam
  exact GenK.ofVals_wf fun _ X _ hX h => let ⟨_, hr, h⟩ := GenK.bind_ok h
    Tab.lam_wf h hX (wR.runE (K := ⟨some ⟨_, X⟩, none, none⟩) ⟨hX, trivial, trivial⟩ hr)

/-- A comparison answers a table of atoms, `WF` with no cell to check. -/
theorem GenK.cmp_wf {op : String} {t : QAtomicType} {o : Except String Kernel.Op} {U : Rel (.atom t) (.atom t)} :
    (GenK.cmp op o U).Wf :=
  fun _ _ => GenK.tab_wf fun _ _ => ⟨trivial, trivial⟩

/-- `cmpKey` answers a `keep` of the pairs of `WF` sides (`Tab.keyCmp_wf`). -/
theorem GenK.cmpKey_wf {op : String} {s : Bool} {A : Obj} {U : Rel A A} (wU : U.Wf) : (GenK.cmpKey op s U).Wf :=
  fun K hK => GenK.tab_wf fun T h => by
    obtain ⟨k, hk, h⟩ := GenK.bind_ok h
    obtain ⟨l, hl, h⟩ := GenK.bind_ok h
    have wk := GenK.cmpSide_wf wU hK.1 hk; have wl := GenK.cmpSide_wf wU hK.2.1 hl
    cases hP : K.pairs with
    | none =>
      simp only [hP] at h; obtain ⟨X, hX, h⟩ := GenK.bind_ok h
      exact Tab.keyCmp_wf h (Tab.cross_wf hX wk wl)
    | some p =>
      simp only [hP] at h; obtain ⟨q, hq, h⟩ := GenK.bind_ok h
      have wp : p.WF := by have := hK.2.2; rw [hP] at this; exact this
      exact Tab.keyCmp_wf h (GenK.cut_wf (K := ⟨some k, some l, none⟩) ⟨wk, wl, trivial⟩ wp hq)

/-- The folds' rounds (`Tab.foldRounds_wf`), each step `P` paired with an element, then `S` (`compT_wf`). -/
theorem GenK.fold_wf {E V : Obj} {e : Rel V V} {S : Rel (.prod V E) V} (we : e.Wf) (wS : S.Wf) :
    (GenK.fold E V e S).Wf := by
  unfold GenK.fold
  refine GenK.ofVals_wf fun _ X _ hX h => ?_
  obtain ⟨I, hI, h⟩ := GenK.bind_ok h
  obtain ⟨v, hv, h⟩ := GenK.bind_ok h
  obtain ⟨T, hT, h⟩ := GenK.bind_ok h
  obtain ⟨z, hz, h⟩ := GenK.bind_ok h
  exact Tab.foldRounds_wf (fun _ _ => Tab.peelL_wf)
    (fun _ _ _ hs wP wel => (GenK.compT_wf (fun _ hp => Tab.pair_wf hp wP wel) wS).runE Known.wf_empty hs) h
    (Tab.idU_wf hI hX) (Tab.cross_wf hT hX (we.runE Known.wf_empty hv).2) (Tab.zero_wf hz)
theorem GenK.foldr_wf {E V : Obj} {e : Rel V V} {S : Rel (.prod E V) V} (we : e.Wf) (wS : S.Wf) :
    (GenK.foldr E V e S).Wf := by
  unfold GenK.foldr
  refine GenK.ofVals_wf fun _ X _ hX h => ?_
  obtain ⟨I, hI, h⟩ := GenK.bind_ok h
  obtain ⟨v, hv, h⟩ := GenK.bind_ok h
  obtain ⟨T, hT, h⟩ := GenK.bind_ok h
  obtain ⟨z, hz, h⟩ := GenK.bind_ok h
  exact Tab.foldRounds_wf (fun _ _ => Tab.peelR_wf)
    (fun _ _ _ hs wP wel => (GenK.compT_wf (fun _ hp => Tab.pair_wf hp wel wP) wS).runE Known.wf_empty hs) h
    (Tab.idU_wf hI hX) (Tab.cross_wf hT hX (we.runE Known.wf_empty hv).2) (Tab.zero_wf hz)
theorem GenK.foldI_wf {I E V : Obj} {e : Rel I (.prod V V)} {S : Rel (.prod (.prod I V) E) (.prod I V)}
    (we : e.Wf) (wS : S.Wf) : (GenK.foldI I E V e S).Wf := by
  unfold GenK.foldI
  refine GenK.ofVals_wf fun _ X _ hX h => ?_
  obtain ⟨i, hi, h⟩ := GenK.bind_ok h
  have wi := Tab.outl_wf hi hX
  obtain ⟨es, hes, h⟩ := GenK.bind_ok h
  have wes := (GenK.compT_wf (r' := .ok i) (fun _ e => by cases e; exact wi) we).runE Known.wf_empty hes
  obtain ⟨b, hb, h⟩ := GenK.bind_ok h
  obtain ⟨c, hc, h⟩ := GenK.bind_ok h
  obtain ⟨p0, hp0, h⟩ := GenK.bind_ok h
  obtain ⟨p, hp, h⟩ := GenK.bind_ok h
  obtain ⟨z, hz, h⟩ := GenK.bind_ok h
  obtain ⟨out, hout, h⟩ := GenK.bind_ok h
  obtain ⟨g, hg, h⟩ := GenK.bind_ok h
  have wout := Tab.foldRounds_wf (fun _ _ => Tab.peelL_wf) (fun P el _ hs wP wel => by
      obtain ⟨s, hs', hs⟩ := GenK.bind_ok hs
      have ws := (GenK.compT_wf (fun _ hq => Tab.pair_wf hq wP wel) wS).runE Known.wf_empty hs'
      obtain ⟨o1, h1, hs⟩ := GenK.bind_ok hs
      obtain ⟨o2, h2, hs⟩ := GenK.bind_ok hs
      obtain ⟨o3, h3, hs⟩ := GenK.bind_ok hs
      exact Tab.inter_wf hs ws (Tab.pair_wf h3 wi (Tab.comp_wf h2 ws (Tab.outr_wf h1 ws.2))))
    hout (Tab.outr_wf hb hX) (Tab.pair_wf hp wi (Tab.comp_wf hp0 wes (Tab.outr_wf hc wes.2))) (Tab.zero_wf hz)
  exact Tab.comp_wf h wout (Tab.outr_wf hg wout.2)

theorem rowOK_snoc : RowOK "snoc" := rowOK_of (c := RowCode.snoc) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.after_wf fun _ _ h w => Tab.snoc_wf h w, ⟨⟨rfl, rfl⟩, GenK.after_row_sound fun _ _ wD h => Tab.snoc_holds h wD⟩⟩

theorem rowOK_cons : RowOK "cons" := rowOK_of (c := RowCode.cons) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.after_wf fun _ _ h w => Tab.cons_wf h w, ⟨⟨rfl, rfl⟩, GenK.after_row_sound fun _ _ wD h => Tab.cons_holds h wD⟩⟩

theorem rowOK_cat : RowOK "cat" := rowOK_of (c := RowCode.cat) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.after_wf fun _ _ h w => Tab.cat_wf h w, ⟨⟨rfl, rfl⟩, GenK.after_row_sound fun _ _ wD h => Tab.cat_holds h wD⟩⟩

theorem rowOK_uncat : RowOK "uncat" := rowOK_of (c := RowCode.uncat) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.uncat_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.uncat_holds h hX⟩⟩

/-- **`cat° ≫ graph f`** on the cells `X` (`Tab.prefix`, `Tab.suffix`): `uncat`'s splits composed with a table `g` of
them that holds `graph f`. -/
theorem Tab.uncat_comp_holds {B : Obj} {n : USize} {X : Vals (.arr B) n}
    {g : {m : USize} → Vals (.prod (.arr B) (.arr B)) m → Except String (Tab (.prod (.arr B) (.arr B)) (.arr B))}
    {f : (Obj.prod (.arr B) (.arr B)).El → List B.El}
    (hg : ∀ m (P : Vals (.prod (.arr B) (.arr B)) m) t, g P = .ok t → Vals.WF P → ∀ p ys,
      t.Holds p ys ↔ (∃ i, P.row i = p) ∧ Core.Rel.graph f p ys)
    (hgw : ∀ m (P : Vals (.prod (.arr B) (.arr B)) m) t, g P = .ok t → Vals.WF P → t.WF)
    {T : Tab (.arr B) (.arr B)} (h : (do let u ← Tab.uncat X; u.comp (← g u.val)) = .ok T) (wX : Vals.WF X)
    (xs ys : List B.El) :
    T.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ ∃ p : (Obj.prod (.arr B) (.arr B)).El, xs = p.1 ++ p.2 ∧ ys = f p := by
  obtain ⟨U, hU, h⟩ := GenK.bind_ok h
  obtain ⟨G, hG, h⟩ := GenK.bind_ok h
  have wU := Tab.uncat_wf hU wX
  rw [Tab.comp_holds h wU (hgw _ _ _ hG wU.2)]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact ⟨((Tab.uncat_holds hU wX xs p).1 hp).1, p, ((Tab.uncat_holds hU wX xs p).1 hp).2, ((hg _ _ _ hG wU.2 p ys).1 hq).2⟩
  · rintro ⟨hx, p, he, rfl⟩
    have hp := (Tab.uncat_holds hU wX xs p).2 ⟨hx, he⟩
    obtain ⟨i, -, hv⟩ := hp
    exact ⟨p, (Tab.uncat_holds hU wX xs p).2 ⟨hx, he⟩, (hg _ _ _ hG wU.2 p _).2 ⟨⟨i, hv⟩, rfl⟩⟩

/-- **`prefix`** (`Tab.prefix`) = `cat° ≫ π₁`: each array of `X` to its initial segments. -/
theorem Tab.prefix_holds {B : Obj} {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.arr B)}
    (h : Tab.prefix X = .ok T) (wX : Vals.WF X) (xs ys : List B.El) :
    T.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ ys <+: xs := by
  rw [Tab.uncat_comp_holds (g := fun P => Tab.outl P) (f := Prod.fst) (fun _ _ _ h hP => Tab.outl_holds h hP)
    (fun _ _ _ h w => Tab.outl_wf h w) h wX]
  exact and_congr_right fun _ => ⟨fun ⟨p, he, hy⟩ => ⟨p.2, by rw [hy, he]⟩, fun ⟨t, ht⟩ => ⟨(ys, t), ht.symm, rfl⟩⟩

/-- **`suffix`** (`Tab.suffix`) = `cat° ≫ π₂`: each array of `X` to its final segments. -/
theorem Tab.suffix_holds {B : Obj} {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.arr B)}
    (h : Tab.suffix X = .ok T) (wX : Vals.WF X) (xs ys : List B.El) :
    T.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ ys <:+ xs := by
  rw [Tab.uncat_comp_holds (g := fun P => Tab.outr P) (f := Prod.snd) (fun _ _ _ h hP => Tab.outr_holds h hP)
    (fun _ _ _ h w => Tab.outr_wf h w) h wX]
  exact and_congr_right fun _ => ⟨fun ⟨p, he, hy⟩ => ⟨p.1, by rw [hy, he]⟩, fun ⟨t, ht⟩ => ⟨(t, ys), ht.symm, rfl⟩⟩

theorem rowOK_prefix : RowOK "prefix" := rowOK_of (c := RowCode.prefix) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.prefix_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h a b => (Tab.prefix_holds h hX a b).trans (and_congr_right fun _ => (splitDen_iff true a b).symm)⟩⟩

theorem rowOK_suffix : RowOK "suffix" := rowOK_of (c := RowCode.suffix) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.suffix_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h a b => (Tab.suffix_holds h hX a b).trans (and_congr_right fun _ => (splitDen_iff false a b).symm)⟩⟩

theorem rowOK_uncons : RowOK "uncons" := rowOK_of (c := RowCode.uncons) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.uncons_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.uncons_holds h hX⟩⟩

theorem rowOK_unsnoc : RowOK "unsnoc" := rowOK_of (c := RowCode.unsnoc) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.unsnoc_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.unsnoc_holds h hX⟩⟩

/-- `lamOf` of any canonicalisation `r` of a table `C` holding the prefixes of `X`: stated apart from `Tab.inits` since
    `r` is whichever canonicalisation the caller made. -/
theorem Tab.inits_lamOf_den {B : Obj} {n : USize} {X : Vals (.arr B) n} {P C r : Tab (.arr B) (.arr B)}
    (hP : Tab.prefix X = .ok P) (wX : Vals.WF X) (hC : C.canon = .ok r) (wC : C.WF) (wr : r.WF)
    (hCP : ∀ xs ys, C.Holds xs ys ↔ P.Holds xs ys) {T : Tab (.arr B) (.arr (.arr B))} (h : Tab.lamOf X r = .ok T)
    (xs : List B.El) (yss : List (List B.El)) :
    T.Holds xs yss ↔ (∃ i, X.row i = xs) ∧ yss = (List.range (xs.length + 1)).map fun k => xs.take k := by
  rw [Tab.lamOf_den hC h (wD := wX) (wr := wr) (wR := wC)]
  exact and_congr_right fun hx => lamDen_inits xs (fun ys =>
    (hCP xs ys).trans ((Tab.prefix_holds hP wX xs ys).trans (and_iff_right hx))) yss

/-- **`inits` on the cells `X`** (`Tab.inits`) = `Λ(prefix)`: each array of `X` to its prefixes by increasing length. -/
theorem Tab.inits_den {B : Obj} {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.arr (.arr B))}
    (h : Tab.inits X = .ok T) (wX : Vals.WF X) (xs : List B.El) (yss : List (List B.El)) :
    T.Holds xs yss ↔ (∃ i, X.row i = xs) ∧ yss = (List.range (xs.length + 1)).map fun k => xs.take k := by
  unfold Tab.inits at h
  obtain ⟨P, hP, h⟩ := GenK.bind_ok h
  have hP' := hP; unfold Tab.prefix at hP'
  obtain ⟨u, hu, hP'⟩ := GenK.bind_ok hP'; obtain ⟨o, ho, hP'⟩ := GenK.bind_ok hP'
  have wu := Tab.uncat_wf hu wX
  obtain ⟨U, hU, wU, -⟩ := Tab.comp_canon hP' wu (Tab.outl_wf ho wu.2)
  exact Tab.inits_lamOf_den hP wX hU wU (Tab.prefix_wf hP wX) (fun xs ys => (Tab.canon_holds hU wU xs ys).symm) h xs yss

theorem rowOK_inits : RowOK "inits" := rowOK_of (c := RowCode.inits) rfl rfl fun _ σ _ _ _ hs hv => by
  cases hv
  cases σ <;> refine ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.inits_wf h hX, ?_⟩ <;>
    exact ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.inits_den h hX⟩

theorem rowOK_zip : RowOK "zip" := rowOK_of (c := RowCode.zip) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  rcases σ with _ | ⟨_, _ | _⟩ <;>
    exact ⟨GenK.after_wf fun _ _ h w => Tab.zip_wf h w, ⟨⟨rfl, rfl⟩, GenK.after_row_sound fun _ _ wD h => Tab.zip_holds h wD⟩⟩

theorem rowOK_concat : RowOK "concat" := rowOK_of (c := RowCode.concat) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.flatten_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.flatten_holds h hX⟩⟩

theorem rowOK_length : RowOK "length" := rowOK_of (c := RowCode.length) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.length_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h a b =>
    (Tab.length_holds h hX a b).trans (and_congr_right fun _ => (lengthDen_iff a b).symm)⟩⟩

/-- `$` at the objects `σ` names: the graph `castDen`, no ordering hypothesis. -/
theorem rowOK_cast : RowOK "$" := rowOK_of (c := RowCode.cast) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
    exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.cast_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.cast_den h⟩⟩

/-- `ymd` at the objects `σ` names: the graph `ymdDen`, no ordering hypothesis. -/
theorem rowOK_ymd : RowOK "ymd" := rowOK_of (c := RowCode.ymd) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
    exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.ymd_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.ymd_den h⟩⟩

/-- A `floatOps` row at the object `σ` names: the graph `floatDen` of its `Op`, one case per row. -/
theorem rowOK_float {s : String} (hs : s ∈ floatOps.map (·.1)) : RowOK s := by
  simp only [floatOps, List.map, List.mem_cons, List.not_mem_nil, or_false] at hs
  repeat' (rcases hs with rfl | hs)
  all_goals first | (subst hs) | skip
  -- a row whose `Op` reads one operand runs from `F`, one reading two from `F×F` (`rowDens`)
  all_goals first
    | exact rowOK_of (c := ⟨_, fun σ => (σ₁ σ, σ₂ σ)⟩) rfl rfl fun _ σ _ _ _ _ hv => by
        cases hv
        rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
          exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.floatOp_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.floatOp_den rfl h⟩⟩
    | exact rowOK_of (c := ⟨_, fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₂ σ)⟩) rfl rfl fun _ σ _ _ _ _ hv => by
        cases hv
        rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
          exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.floatOp_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.floatOp_den rfl h⟩⟩

/-- An `arithOps` row at the atom `σ` names: `stepOn` of its verb (`Tab.arithOp_den`), one case per row. -/
theorem rowOK_arith {s : String} (hs : s ∈ arithOps.map (·.1)) : RowOK s := by
  simp only [arithOps, List.map, List.mem_cons, List.not_mem_nil, or_false] at hs
  repeat' (rcases hs with rfl | hs)
  all_goals first | (subst hs) | skip
  all_goals
    exact rowOK_of (c := ⟨_, fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩) rfl rfl fun _ σ _ _ _ _ hv => by
      cases hv
      rcases σ with _ | ⟨_, _⟩ <;>
        exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.arithOp_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.arithOp_den rfl h⟩⟩

/-- `succ` at the atom `σ` names: `succOn` (`Tab.succOp_den`). -/
theorem rowOK_succ : RowOK "succ" := rowOK_of (c := ⟨"succ", fun σ => (σ₁ σ, σ₁ σ)⟩) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  rcases σ with _ | ⟨_, _⟩ <;>
    exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.succOp_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.succOp_den h⟩⟩

/-- `at` at the array and index objects `σ` names: `atOn` (`Tab.atRow_den`). -/
theorem rowOK_at : RowOK "at" :=
  rowOK_of (c := ⟨"at", fun σ => (.prod (.arr (σ₁ σ)) (σ₂ σ), σ₁ σ)⟩) rfl rfl fun _ σ _ _ _ _ hv => by
    cases hv
    rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.atRow_wf h hX,
        ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.atRow_den h hX⟩⟩

/-- `splitAt` at the array and count objects `σ` names: `splitOn false` (`Tab.splitRow_den`). -/
theorem rowOK_splitAt : RowOK "splitAt" :=
  rowOK_of (c := ⟨"splitAt", fun σ => (.prod (.arr (σ₁ σ)) (σ₂ σ), .prod (.arr (σ₁ σ)) (.arr (σ₁ σ)))⟩) rfl rfl
    fun _ σ _ _ _ _ hv => by
    cases hv
    rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.splitRow_wf h hX,
        ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.splitRow_den h hX⟩⟩

/-- `rsplitAt` at the array and count objects `σ` names: `splitOn true` (`Tab.splitRow_den`). -/
theorem rowOK_rsplitAt : RowOK "rsplitAt" :=
  rowOK_of (c := ⟨"rsplitAt", fun σ => (.prod (.arr (σ₁ σ)) (σ₂ σ), .prod (.arr (σ₁ σ)) (.arr (σ₁ σ)))⟩) rfl rfl
    fun _ σ _ _ _ _ hv => by
    cases hv
    rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.splitRow_wf h hX,
        ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.splitRow_den h hX⟩⟩

/-- `mix` at the atom `σ` names: `mixOn` (`Tab.mixOp_den`). -/
theorem rowOK_mix : RowOK "mix" := rowOK_of (c := ⟨"mix", fun σ => (σ₁ σ, σ₁ σ)⟩) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  rcases σ with _ | ⟨_, _⟩ <;>
    exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.mixOp_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.mixOp_den h⟩⟩

/-- A `cmpOps` row at the atom `σ` names: the coreflexive `ordDen` of its order (`Tab.cmpOp_den`), one case per row. -/
theorem rowOK_cmp {s : String} (hs : s ∈ cmpOps.map (·.1)) : RowOK s := by
  simp only [cmpOps, List.map, List.mem_cons, List.not_mem_nil, or_false] at hs
  repeat' (rcases hs with rfl | hs)
  all_goals first | (subst hs) | skip
  all_goals
    exact rowOK_of (c := ⟨_, fun σ => (.prod (σ₁ σ) (σ₁ σ), .prod (σ₁ σ) (σ₁ σ))⟩) rfl rfl fun _ σ _ _ _ _ hv => by
      cases hv
      rcases σ with _ | ⟨_, _⟩ <;>
        exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.cmpOp_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ _ h => Tab.cmpOp_den rfl h⟩⟩

/-- Off an atom `ordRelDen` is `Obj.lt` (`s`) or `Obj.lt` or `=` on `TU`'s domain, as `GenK.cmpKey_sound` reads it. -/
theorem ordRelDen_key (s : Bool) {A : Obj} (hA : ∀ t, A ≠ .atom t) (TU : _root_.Rel A.El A.El) :
    ordRelDen s A TU = fun a b => (∃ v, TU a v) ∧ (∃ v, TU b v) ∧ (A.lt a b ∨ (s = false ∧ a = b)) := by
  funext a b; apply propext
  cases A
  case atom t => exact absurd rfl (hA t)
  all_goals
    dsimp only [ordRelDen]
    constructor
    · rintro ⟨x, hx, y, h, hy⟩
      obtain ⟨e1, ha⟩ := (inU_iff _ _ _).1 hx
      obtain ⟨e2, hb⟩ := (inU_iff _ _ _).1 hy
      subst e1 e2; exact ⟨ha, hb, h⟩
    · rintro ⟨ha, hb, h⟩; exact ⟨a, (inU_iff _ _ _).2 ⟨rfl, ha⟩, b, h, (inU_iff _ _ _).2 ⟨rfl, hb⟩⟩

theorem ordRelDen_eq (s : Bool) (t : QAtomicType) (TU : _root_.Rel (Obj.atom t).El (Obj.atom t).El) :
    ordRelDen s (.atom t) TU = fun a b => (∃ v, TU a v) ∧ (∃ v, TU b v) ∧ Tab.ordAt s t a b := by
  funext a b; apply propext; cases s
  · exact leqDen_iff t TU a b
  · exact ltDen_iff t TU a b

/-- `cmpRelRow` given `U` at the atom `σ` names: `ltDen`, `leqDen` of it (`GenK.cmp_sound`); at any other object
    `Obj.lt` on `U`'s domain (`GenK.cmpKey_sound`, `ordRelDen_key`). -/
theorem rowOK_cmpRel (b : Bool) : RowOK (ordSym b) := by
  cases b <;>
  exact rowOK_args (c := ⟨_, fun σ => (σ₁ σ, σ₁ σ)⟩) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
    rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil,
      show rowArity (ordSym true) = 1 by decide, show rowArity (ordSym false) = 1 by decide] at hn <;> try omega
    rcases σ with _ | ⟨a, σ⟩ <;> dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv <;>
      simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
        Option.some.injEq] at hv
    all_goals
      obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
      cases hv
      refine ⟨?_, fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
      · first | exact GenK.cmp_wf | (cases ‹Obj› <;> first | exact GenK.cmp_wf |
          exact GenK.cmpKey_wf (hw _ (List.mem_singleton_self _)))
      rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
      split at hss
      case isFalse => exact hss.elim
      rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
      simp only [Sem.one]
      split
      · first
          | exact fun K wK => Eq.mp (congrArg (Rel.Rel.Reps K _) (ordRelDen_eq _ _ T).symm)
              (GenK.cmp_sound hss (hw _ (List.mem_singleton_self _)) K wK)
          | (cases Y' <;> first
              | exact fun K wK => Eq.mp (congrArg (Rel.Rel.Reps K _) (ordRelDen_eq _ _ T).symm)
                  (GenK.cmp_sound hss (hw _ (List.mem_singleton_self _)) K wK)
              | exact fun K wK => Eq.mp (congrArg (Rel.Rel.Reps K _) (ordRelDen_key _ (fun _ h => by cases h) T).symm)
                  (GenK.cmpKey_sound hss (hw _ (List.mem_singleton_self _)) K wK))
      · rename_i h; exact absurd ⟨rfl, rfl⟩ h

theorem rowOK_sum : RowOK "sum" := rowOK_of (c := RowCode.sum) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.sum_wf h hX, ⟨⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.sum_holds h hX⟩⟩

theorem rowOK_loop : RowOK "loop" := rowOK_args (c := RowCode.loop) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "loop" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.after_wf (fun _ _ h wP => Tab.loop_wf (fun D _ hD wD =>
      (GenK.compT_wf (r' := .ok D) (fun _ hr => by cases hr; exact wD) (hw _ (List.mem_singleton_self _))).runE Known.wf_empty hD) h wP),
      fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.loop_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_filter : RowOK "filter" := rowOK_args (c := RowCode.filter) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "filter" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.elems_wf (fun _ _ _ h wP hX => Tab.filter_wf h wP hX) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.filter_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_takewhile : RowOK "takewhile" :=
  rowOK_args (c := RowCode.takewhile) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "takewhile" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.elems_wf (fun _ _ _ h wP hX => Tab.takewhile_wf h wP hX) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.takewhile_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_positions : RowOK "positions" :=
  rowOK_args (c := RowCode.positions) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "positions" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.elems_wf (fun _ _ _ h wP hX => (Tab.positions_spec h wP hX).2) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.positions_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_asc : RowOK "asc" :=
  rowOK_args (c := RowCode.asc) rfl rfl fun _ σ xs _ _ _ hs hn hw hv => by
  have h1 : rowArity "asc" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.lift1_wf (fun _ _ => Known.wf_empty) (fun _ _ wP h => Tab.asc_wf h wP) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.ofRel_sound hss (hw _ (List.mem_singleton_self _)) fun _ _ h wr hr => by subst hr; exact Tab.asc_holds h wr
theorem rowOK_distinct : RowOK "distinct" :=
  rowOK_args (c := RowCode.distinct) rfl rfl fun _ σ xs _ _ _ hs hn hw hv => by
  have h1 : rowArity "distinct" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.lift1_wf (fun _ _ => Known.wf_empty) (fun _ _ wP h => Tab.distinct_wf h wP) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.ofRel_sound hss (hw _ (List.mem_singleton_self _)) fun _ _ h wr hr => by subst hr; exact Tab.distinct_holds h wr
theorem rowOK_iasc : RowOK "iasc" :=
  rowOK_args (c := RowCode.iasc) rfl rfl fun _ σ xs _ _ _ hs hn hw hv => by
  have h1 : rowArity "iasc" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.lift1_wf (fun _ _ => Known.wf_empty) (fun _ _ wP h => Tab.iasc_wf h wP) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.ofRel_sound hss (hw _ (List.mem_singleton_self _)) fun _ _ h wr hr => by subst hr; exact Tab.iasc_holds h wr
theorem rowOK_groups : RowOK "groups" :=
  rowOK_args (c := RowCode.groups) rfl rfl fun _ σ xs _ _ _ hs hn hw hv => by
  have h1 : rowArity "groups" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.lift1_wf (fun _ _ => Known.wf_empty) (fun _ _ wP h => (Tab.groups_holds h wP).1) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.ofRel_sound hss (hw _ (List.mem_singleton_self _)) fun _ _ h wr hr => by subst hr; exact (Tab.groups_holds h wr).2
theorem rowOK_lastBy : RowOK "lastBy" :=
  rowOK_args (c := RowCode.lastBy) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have hr : rowArity "lastBy" = 2 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨⟨X₂, Y₂, x₂⟩, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil, hr] at hn <;> try omega
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨d, σ⟩⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_some_iff,
      Option.dite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, _, ⟨⟨h4, h5⟩, h6⟩, hv⟩ := hv; subst h3 h6; revert hv; subst h1 h2 h4 h5; intro hv
    cases hv
    have w1 := hw _ List.mem_cons_self
    have w2 := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨GenK.lift2_wf (fun _ _ => Known.wf_empty) (fun _ _ => Known.wf_empty)
      (fun _ _ _ wr ws h => (Tab.lastBy_holds h wr ws).1) w1 w2, fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨⟨X₂', Y₂', U⟩, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [CodesRep, and_true, and_false] at hss
    obtain ⟨hs1, hs2⟩ := hss
    split at hs1
    case isFalse => exact hs1.elim
    rename_i he; revert hs1; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs1
    split at hs2
    case isFalse => exact hs2.elim
    rename_i he; revert hs2; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs2
    simp only [Sem.two]
    erw [dif_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨rfl, rfl, rfl, rfl⟩)]
    exact GenK.ofRel2_sound hs1 hs2 w1 w2 fun _ _ _ h wr ws hr hs => by
      subst hr hs; exact (Tab.lastBy_holds h wr ws).2
theorem rowOK_sumBy : RowOK "sumBy" :=
  rowOK_args (c := RowCode.sumBy) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have hr : rowArity "sumBy" = 2 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨⟨X₂, Y₂, x₂⟩, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil, hr] at hn <;> try omega
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨d, σ⟩⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_some_iff,
      Option.dite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, _, ⟨⟨h4, h5⟩, h6⟩, hv⟩ := hv; subst h3 h6; revert hv; subst h1 h2 h4 h5; intro hv
    cases hv
    have w1 := hw _ List.mem_cons_self
    have w2 := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨GenK.lift2_wf (fun _ _ => Known.wf_empty) (fun _ _ => Known.wf_empty)
      (fun _ _ _ wr ws h => (Tab.sumBy_holds h wr ws).1) w1 w2, fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨⟨X₂', Y₂', U⟩, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [CodesRep, and_true, and_false] at hss
    obtain ⟨hs1, hs2⟩ := hss
    split at hs1
    case isFalse => exact hs1.elim
    rename_i he; revert hs1; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs1
    split at hs2
    case isFalse => exact hs2.elim
    rename_i he; revert hs2; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs2
    simp only [Sem.two]
    erw [dif_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨rfl, rfl, rfl, rfl⟩)]
    exact GenK.ofRel2_sound hs1 hs2 w1 w2 fun _ _ _ h wr ws hr hs => by
      subst hr hs; exact (Tab.sumBy_holds h wr ws).2
theorem rowOK_sums : RowOK "sums" :=
  rowOK_args (c := RowCode.sums) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "sums" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, σ⟩⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.lift1_wf (fun _ _ => Known.wf_empty) (fun _ _ wP h => Tab.sums_wf h wP) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.ofRel_sound hss (hw _ (List.mem_singleton_self _)) fun _ _ h wr hr => by subst hr; exact Tab.sums_den h wr
theorem rowOK_F : RowOK "L" := rowOK_args (c := RowCode.map) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "L" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.elems_wf (fun _ _ _ h wP hX => Tab.map_wf h wP hX) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact fun K hK => (GenK.reps_iff _ _ _).2 fun t ht x y h1 h2 h3 =>
        ((GenK.reps_iff _ _ _).1 (GenK.map_sound hss (hw _ (List.mem_singleton_self _)) K hK) t ht x y h1 h2 h3).trans
          (mapDen_iff _ x y).symm
open Classical in
/-- `merge(Q)`, `Expand.primE`'s fit of the row (`testAfter`, `Tab.merge`): each `(x, y)` in demand to
`List.merge x y` under `Q`'s meaning `TQ` as the test, `Q` run on the pairs of heads it is asked about (`est`'s rule). -/
theorem GenK.merge_sound {B : Obj} {Q : Rel (.prod B B) (.prod B B)} {TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))}
    (hQ : ∀ K, K.WF → Q.Reps K TQ) (wQ : Q.Wf) :
    ∀ K, K.WF → (GenK.testAfter B (.prod (.arr B) (.arr B)) (.arr B) Q fun q P => Tab.merge q P).Reps K
      (fun p zs => zs = List.merge p.1 p.2 fun a b => decide (TQ (a, b) (a, b))) :=
  GenK.after_row_sound fun _ _ wP h k zs => Tab.merge_holds (fun D _ wD hT p hp =>
    (GenK.reps_iff ⟨some ⟨D.n, D.val⟩, none, none⟩ _ _).1 (hQ _ ⟨wD.2, trivial, trivial⟩) _ hT p _
      ((GenK.side_some rfl p).2 hp) rfl trivial) (GenK.testQ_wf wQ) h wP k zs

theorem rowOK_merge : RowOK "merge" := rowOK_args (c := RowCode.merge) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "merge" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.after_wf (fun _ _ h wP => Tab.merge_wf (GenK.testQ_wf (hw _ (List.mem_singleton_self _))) h wP),
      fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.merge_sound hss (hw _ (List.mem_singleton_self _))
open Classical in
/-- `thinL(Q)`, `Expand.primE`'s fit of the row (`testVals`, `Tab.thinL`): each array in demand to `thinLDen` under
`Q`'s meaning `TQ` as the test, `Q` run on the pairs it is asked about (`est`'s rule). -/
theorem GenK.thinL_sound {B : Obj} {Q : Rel (.prod B B) (.prod B B)} {TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))}
    (hQ : ∀ K, K.WF → Q.Reps K TQ) (wQ : Q.Wf) :
    ∀ K, K.WF → (GenK.testVals B (.arr B) (.arr B) Q fun q X => Tab.thinL q X).Reps K
      (thinLDen fun a b => decide (TQ (a, b) (a, b))) :=
  GenK.ofVals_row_sound fun _ _ _ hX h xs w => Tab.thinL_holds (fun D _ wD hT p hp =>
    (GenK.reps_iff ⟨some ⟨D.n, D.val⟩, none, none⟩ _ _).1 (hQ _ ⟨wD.2, trivial, trivial⟩) _ hT p _
      ((GenK.side_some rfl p).2 hp) rfl trivial) (GenK.testQ_wf wQ) h hX xs w

theorem rowOK_thinL : RowOK "thinL" := rowOK_args (c := RowCode.thinL) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "thinL" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.testVals_wf (fun _ hq _ _ h hX => Tab.thinL_wf hq h hX) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.thinL_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_est : RowOK "est" := rowOK_args (c := RowCode.est) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "est" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.testVals_wf (fun _ hq _ _ h hX => Tab.est_wf hq h hX) (hw _ (List.mem_singleton_self _)),
      fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.est_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_front : RowOK "front" := rowOK_args (c := RowCode.front) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "front" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.testVals_wf (fun _ hq _ _ h hX => Tab.front_wf hq h hX) (hw _ (List.mem_singleton_self _)),
      fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.front_sound hss (hw _ (List.mem_singleton_self _))
/-- `Rᴵ`, `Expand.primE`'s fit of the row (`onKeys`, `Tab.flat`): the `(a', b)` of `R` at the key of each pair in
demand, kept where `a'` is its source, `R` run on the keys in demand. -/
theorem GenK.flat_sound {I A B : Obj} {R : Rel I (.prod A B)} {X : _root_.Rel I.El (Obj.prod A B).El}
    (hR : ∀ K, K.WF → R.Reps K X) (wR : R.Wf) :
    ∀ K, K.WF → (GenK.onKeys I A B (.prod A B) R fun X r => Tab.flat X r).Reps K (flatDen X) :=
  GenK.ofVals_sound fun _ _ Xs _ hK wX h p b hp _ _ => by
    obtain ⟨r, hr, ht⟩ := GenK.bind_ok h
    have er := (GenK.reps_iff _ _ _).1 (hR ⟨some ⟨_, Xs.1⟩, none, none⟩ ⟨wX.1, trivial, trivial⟩) r hr
    obtain ⟨i, rfl⟩ := (GenK.side_some hK p).1 hp
    have wr := wR.runE (by exact ⟨wX.1, trivial, trivial⟩) hr
    exact (Tab.flat_holds ht wX wr _ b).trans (((and_iff_right ⟨i, rfl⟩).trans
      (er _ _ ((GenK.side_some rfl _).2 ⟨i, rfl⟩) rfl trivial)).trans (flatDen_iff X (ValsB.row Xs i) b).symm)

theorem rowOK_flat : RowOK "flat" := rowOK_args (c := RowCode.flat) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "flat" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, σ⟩⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.onKeys_wf (fun _ _ _ h hX wR => Tab.flat_wf h hX wR) (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.flat_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_foldI : RowOK "foldI" := rowOK_args (c := RowCode.foldI) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have hr : rowArity "foldI" = 2 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨⟨X₂, Y₂, x₂⟩, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil, hr] at hn <;> try omega
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, σ⟩⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_some_iff,
      Option.dite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, _, ⟨⟨h4, h5⟩, h6⟩, hv⟩ := hv; subst h3 h6; revert hv; subst h1 h2 h4 h5; intro hv
    cases hv
    refine ⟨GenK.foldI_wf (hw _ List.mem_cons_self) (hw _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨⟨X₂', Y₂', U⟩, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [CodesRep, and_true, and_false] at hss
    obtain ⟨hs1, hs2⟩ := hss
    split at hs1
    case isFalse => exact hs1.elim
    rename_i he; revert hs1; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs1
    split at hs2
    case isFalse => exact hs2.elim
    rename_i he; revert hs2; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs2
    simp only [Sem.two]
    erw [dif_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨rfl, rfl, rfl, rfl⟩)]
    exact GenK.foldI_sound hs1 (hw _ List.mem_cons_self) hs2 (hw _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- `star(R)`, `Expand.primE`'s fit of the row (`stepAfter`, `Tab.star`): each key in demand to `μX : 𝟙 ∪ R X`,
    `R` run on the frontier each round meets (`compT_sound`, `Tab.star_holds`). -/
theorem GenK.star_sound {B : Obj} {F : Rel B B} {TF : _root_.Rel (Obj.El B) (Obj.El B)} (hF : ∀ K, K.WF → F.Reps K TF)
    (wF : F.Wf) :
    ∀ K, K.WF → (GenK.stepAfter B B B B F fun F P => Tab.star F P).Reps K (Core.Rel.mu fun X => 𝟙 _ ⊔ TF ≫ X) := by
  have hF' : ∀ (D : Tab B B) T, (GenK.compT (.ok D) F).runE {} = .ok T → D.WF →
      ∀ a c, T.Holds a c ↔ ∃ b, D.Holds a b ∧ TF b c := fun D T hT wD a c =>
    (GenK.reps_iff _ _ _).1 (GenK.compT_sound (r' := .ok D) (K := {}) (X := rep D)
      (fun _ hr a b _ _ _ => by cases hr; exact Iff.rfl) hF wF Known.wf_empty (fun _ hr => by cases hr; exact wD))
      T hT a c rfl rfl trivial
  have hFw : ∀ (D : Tab B B) T, (GenK.compT (.ok D) F).runE {} = .ok T → D.WF → T.WF :=
    fun D T hT wD => (GenK.compT_wf (r' := .ok D) (fun _ hr => by cases hr; exact wD) wF).runE Known.wf_empty hT
  unfold GenK.stepAfter
  exact GenK.after_row_sound fun _ _ wD h k c => Tab.star_holds hF' hFw wD h k c

theorem rowOK_star : RowOK "star" := rowOK_args (c := RowCode.star) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "star" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, σ⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.after_wf (fun _ _ h wP => Tab.star_wf (fun D _ hD wD =>
      (GenK.compT_wf (r' := .ok D) (fun _ hr => by cases hr; exact wD) (hw _ (List.mem_singleton_self _))).runE Known.wf_empty hD) h wP),
      fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.star_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_dom : RowOK "dom" := rowOK_args (c := RowCode.dom) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "dom" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.dom_wf (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.dom_sound hss (hw _ (List.mem_singleton_self _))
/-- `GenK.pull` keeps `Rel.Wf`: `Tab.pullAt_wf` of `f` run on a side and `Q` run on `f`'s values or closed. -/
theorem GenK.pull_wf {A B : Obj} {f : Rel A B} {Q : Rel B B} (wf : f.Wf) (wQ : Q.Wf) : (GenK.pull A B f Q).Wf := by
  unfold GenK.pull; split
  · exact fun K hK => GenK.tab_wf fun t h => by
      obtain ⟨c, hc, h⟩ := GenK.bind_ok h
      obtain ⟨d, hd, h⟩ := GenK.bind_ok h
      obtain ⟨s, hs, ht⟩ := GenK.bind_ok h
      have wc := wf.runE (K := ⟨K.dom <|> K.ran, none, none⟩) ⟨hK.side, trivial, trivial⟩ hc
      exact Tab.pullAt_wf ht wc (wQ.runE (K := ⟨some ⟨d.n, d.key⟩, none, none⟩) ⟨(Tab.ran_wf hd wc).1, trivial, trivial⟩ hs)
  · exact fun K hK => GenK.tab_wf fun t h => by
      obtain ⟨s, hs, h⟩ := GenK.bind_ok h
      obtain ⟨c, hc, ht⟩ := GenK.bind_ok h
      have ws := wQ.runE Known.wf_empty hs
      exact Tab.pullAt_wf ht (wf.runE (K := ⟨K.dom <|> K.ran, some ⟨s.n, s.key⟩, none⟩) ⟨hK.side, ws.1, trivial⟩ hc) ws
  · refine GenK.lift2_wf ?_ (fun _ _ => Known.wf_empty) (fun _ _ _ hr hs h => Tab.pullAt_wf h hr hs) wf wQ
    exact fun _ h => ⟨h.side, trivial, trivial⟩

/-- **`GenK.pull` represents `dom(f Q)`**: `f` on a side `K` knows, `Q` on `f`'s values (`Tab.ran_holds`), so on
    every `z` with `f a z` (`Tab.pullAt_holds`). -/
theorem GenK.pull_sound {A B : Obj} {f : Rel A B} {Q : Rel B B} {X : _root_.Rel A.El B.El} {Y : _root_.Rel B.El B.El}
    (hf : ∀ K, K.WF → f.Reps K X) (hQ : ∀ K, K.WF → Q.Reps K Y) (wf : f.Wf) (wQ : Q.Wf) :
    ∀ K, K.WF → (GenK.pull A B f Q).Reps K (𝟙 _ ⊓ (X ≫ Y) ≫ (X ≫ Y)°) := by
  have key : ∀ a b, (𝟙 _ ⊓ (X ≫ Y) ≫ (X ≫ Y)° : _root_.Rel A.El A.El) a b ↔ a = b ∧ ∃ y, ∃ z, X a z ∧ Y z y :=
    fun a b => ⟨fun ⟨e, y, h, _⟩ => ⟨e, y, h⟩, fun ⟨e, y, h⟩ => by subst e; exact ⟨rfl, y, h, h⟩⟩
  unfold GenK.pull; split
  · intro K hW; rw [GenK.reps_iff]; intro t h
    obtain ⟨c, hc, h⟩ := GenK.bind_ok h
    obtain ⟨d, hd, h⟩ := GenK.bind_ok h
    obtain ⟨s, hs, ht⟩ := GenK.bind_ok h
    have hK1 : (⟨K.dom <|> K.ran, none, none⟩ : Known A B).WF := ⟨hW.side, trivial, trivial⟩
    have wc := wf.runE hK1 hc
    have hK2 : (⟨some ⟨d.n, d.key⟩, none, none⟩ : Known B B).WF := ⟨(Tab.ran_wf hd wc).1, trivial, trivial⟩
    have ws := wQ.runE hK2 hs
    have ec := (GenK.reps_iff _ _ _).1 (hf _ hK1) c hc
    have es := (GenK.reps_iff _ _ _).1 (hQ _ hK2) s hs
    intro a b ha hb _
    refine (Tab.pullAt_holds ht wc ws a b).trans (Iff.trans ?_ (key a b).symm)
    refine and_congr_right fun e => ?_; subst e
    have ha' := GenK.side_or ha hb
    have hz : ∀ z, c.Holds a z → (⟨some ⟨d.n, d.key⟩, none, none⟩ : Known B B).den.1 z z := fun z hz =>
      (GenK.side_some rfl z).2 ((keyRowRep d z).2 ⟨z, (Tab.ran_holds hd wc.2 z z).2 ⟨rfl, a, hz⟩⟩)
    constructor
    · rintro ⟨y, z, h1, h2⟩
      exact ⟨y, z, (ec a z ha' rfl trivial).1 h1, (es z y (hz z h1) rfl trivial).1 h2⟩
    · rintro ⟨y, z, h1, h2⟩
      have h1' := (ec a z ha' rfl trivial).2 h1
      exact ⟨y, z, h1', (es z y (hz z h1') rfl trivial).2 h2⟩
  · intro K hW; rw [GenK.reps_iff]; intro t h
    obtain ⟨s, hs, h⟩ := GenK.bind_ok h
    obtain ⟨c, hc, ht⟩ := GenK.bind_ok h
    have ws := wQ.runE Known.wf_empty hs
    have hK1 : (⟨K.dom <|> K.ran, some ⟨s.n, s.key⟩, none⟩ : Known A B).WF := ⟨hW.side, ws.1, trivial⟩
    have wc := wf.runE hK1 hc
    have ec := (GenK.reps_iff _ _ _).1 (hf _ hK1) c hc
    have es := (GenK.reps_iff _ _ _).1 (hQ _ Known.wf_empty) s hs
    intro a b ha hb _
    refine (Tab.pullAt_holds ht wc ws a b).trans (Iff.trans ?_ (key a b).symm)
    refine and_congr_right fun e => ?_; subst e
    have ha' := GenK.side_or ha hb
    have hz : ∀ z y, s.Holds z y → (⟨K.dom <|> K.ran, some ⟨s.n, s.key⟩, none⟩ : Known A B).den.2 z z :=
      fun z y h => (GenK.side_some rfl z).2 ((keyRowRep s z).2 ⟨y, h⟩)
    constructor
    · rintro ⟨y, z, h1, h2⟩
      exact ⟨y, z, (ec a z ha' (hz z y h2) trivial).1 h1, (es z y rfl rfl trivial).1 h2⟩
    · rintro ⟨y, z, h1, h2⟩
      have h2' := (es z y rfl rfl trivial).2 h2
      exact ⟨y, z, (ec a z ha' (hz z y h2') trivial).2 h1, h2'⟩
  · refine GenK.lift2_sound ?_ (fun _ _ => Known.wf_empty) hf hQ wf wQ ?_
    · exact fun _ h => ⟨h.side, trivial, trivial⟩
    intro K r s t ht wr ws hr hs a b ha hb _
    refine (Tab.pullAt_holds ht wr ws a b).trans (Iff.trans ?_ (key a b).symm)
    refine and_congr_right fun e => ?_; subst e
    have ha' := GenK.side_or ha hb
    exact exists_congr fun y => exists_congr fun z => and_congr (hr a z ha' rfl trivial) (hs z y rfl rfl trivial)

theorem rowOK_pull : RowOK "pull" := rowOK_args (c := RowCode.pull) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have hr : rowArity "pull" = 2 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨⟨X₂, Y₂, x₂⟩, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil, hr] at hn <;> try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_some_iff,
      Option.dite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, _, ⟨⟨h4, h5⟩, h6⟩, hv⟩ := hv; subst h3 h6; revert hv; subst h1 h2 h4 h5; intro hv
    cases hv
    refine ⟨GenK.pull_wf (hw _ List.mem_cons_self) (hw _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨⟨X₂', Y₂', U⟩, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [CodesRep, and_true, and_false] at hss
    obtain ⟨hs1, hs2⟩ := hss
    split at hs1
    case isFalse => exact hs1.elim
    rename_i he; revert hs1; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs1
    split at hs2
    case isFalse => exact hs2.elim
    rename_i he; revert hs2; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hs2
    simp only [Sem.two]
    erw [dif_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨rfl, rfl, rfl, rfl⟩)]
    exact GenK.pull_sound hs1 hs2 (hw _ List.mem_cons_self) (hw _ (List.mem_cons_of_mem _ List.mem_cons_self))
theorem rowOK_ran : RowOK "ran" := rowOK_args (c := RowCode.ran) rfl rfl fun _ σ xs _ _ _ _ hn hw hv => by
  have h1 : rowArity "ran" = 1 := by decide
  rcases xs with _ | ⟨⟨X, Y, x⟩, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil, h1] at hn <;>
    try omega
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem?_nil, Option.getD_none] at hv
  all_goals
    simp only [Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
      Option.some.injEq] at hv
    obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv
    cases hv
    refine ⟨GenK.ran_wf (hw _ (List.mem_singleton_self _)), fun ss hss => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rcases ss with _ | ⟨⟨X', Y', T⟩, _ | ⟨_, _⟩⟩ <;> simp only [CodesRep, and_true, and_false] at hss
    split at hss
    case isFalse => exact hss.elim
    rename_i he; revert hss; obtain ⟨h1, h2⟩ := he; subst h1; subst h2; intro hss
    simp only [Sem.one]
    erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
    · exact GenK.ran_sound hss (hw _ (List.mem_singleton_self _))
theorem rowOK_nil : RowOK "nil" := rowOK_of (c := RowCode.nil) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.nil_wf h hX,
    ⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.nil_holds h hX⟩

theorem rowOK_elems : RowOK "elems" := rowOK_of (c := RowCode.elems) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.elems_wf h hX,
    ⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.elems_holds h hX⟩

theorem rowOK_toList : RowOK "toList" := rowOK_of (c := RowCode.toList) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.nonEmptyToList_wf h hX,
    ⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.nonEmptyToList_holds h hX⟩

theorem rowOK_bagify : RowOK "bagify" := rowOK_of (c := RowCode.bagify) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.bagify_wf h hX,
    ⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.bagify_holds h hX⟩

theorem rowOK_toNonEmpty : RowOK "toNonEmpty" := rowOK_of (c := RowCode.toNonEmpty) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨GenK.ofVals_wf fun _ _ _ hX h => Tab.toNonEmpty_wf h hX,
    ⟨rfl, rfl⟩, GenK.ofVals_row_sound fun _ _ _ hX h => Tab.toNonEmpty_holds h hX⟩

-- Both directions use the same column operators as the legacy constructor.
local macro "alpha_wf" : tactic => `(tactic|
  repeat first
    | apply GenK.comp_wf
    | apply GenK.join_wf
    | apply GenK.pair_wf
    | apply GenK.diff_wf
    | apply GenK.dom_wf
    | exact GenK.after_wf fun _ _ h w => Tab.cons_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.tau_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.uncons_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.nonEmptyToList_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.toNonEmpty_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.outl_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.outr_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.inlConv_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.inrConv_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.inl_wf h w
    | exact GenK.ofVals_wf fun _ _ _ w h => Tab.inr_wf h w)

local macro "alpha_sound" : tactic => `(tactic|
  repeat first
    | apply GenK.comp_sound
    | apply GenK.join_sound
    | apply GenK.pair_sound
    | apply GenK.diff_sound
    | apply GenK.dom_sound
    | exact GenK.after_row_sound fun _ _ w h => Tab.cons_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.tau_den h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.uncons_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.nonEmptyToList_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.toNonEmpty_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.outl_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.outr_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.inlConv_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.inrConv_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.inl_holds h w
    | exact GenK.ofVals_row_sound fun _ _ _ w h => Tab.inr_holds h w
    | solve | alpha_wf)

private theorem alphaNonEmpty_code {A : Obj} :
    (GenK.alphaNonEmpty (A := A)).Wf ∧ ∀ K, K.WF →
      (GenK.alphaNonEmpty (A := A)).Reps K (graph alphaNonEmptyEl) := by
  constructor
  · unfold GenK.alphaNonEmpty
    alpha_wf
  let left : _root_.Rel A.El (Obj.sum A (.prod A A.L⁺)).El := Core.Rel.inl
  let right : _root_.Rel (Obj.prod A A.L⁺).El (Obj.sum A (.prod A A.L⁺)).El := Core.Rel.inr
  let singleton : _root_.Rel A.El (Obj.arr A).El := graph fun a => [a]
  let prepend : _root_.Rel (Obj.prod A (.arr A)).El (Obj.arr A).El := graph fun p => p.1 :: p.2
  let tail : _root_.Rel (Obj.prod A A.L⁺).El (Obj.arr A).El := graph Prod.snd ≫ toListDen
  let spec := (left° ≫ singleton ⊔ right° ≫ (rpair (graph Prod.fst) tail ≫ prepend)) ≫ toListDen°
  have e : spec = graph alphaNonEmptyEl := by
    apply Core.Rel.ext
    intro x ys
    rcases x with a | ⟨a, xs⟩
    · simp [spec, left, right, singleton, flip, Function.flip_def, Core.Rel.inl,
        Core.Rel.inr, Core.Rel.graph, alphaNonEmptyEl, Subtype.ext_iff, eq_comm]
    · simp [spec, left, right, tail, prepend, flip, Function.flip_def, Core.Rel.inl,
        Core.Rel.inr, Core.Rel.rpair, Core.Rel.graph, alphaNonEmptyEl, Subtype.ext_iff, eq_comm, xs.property]
  rw [← e]
  unfold GenK.alphaNonEmpty
  dsimp only [spec, left, right, singleton, prepend, tail]
  alpha_sound

private theorem alphaNonEmptyConv_code {A : Obj} :
    (GenK.alphaNonEmptyConv (A := A)).Wf ∧ ∀ K, K.WF →
      (GenK.alphaNonEmptyConv (A := A)).Reps K (graph alphaNonEmptyEl)° := by
  constructor
  · unfold GenK.alphaNonEmptyConv
    alpha_wf
  let left : _root_.Rel A.El (Obj.sum A (.prod A A.L⁺)).El := Core.Rel.inl
  let right : _root_.Rel (Obj.prod A A.L⁺).El (Obj.sum A (.prod A A.L⁺)).El := Core.Rel.inr
  let splitList : _root_.Rel (Obj.prod A (.arr A)).El (Obj.arr A).El := graph fun p => p.1 :: p.2
  let head : _root_.Rel (Obj.prod A (.arr A)).El A.El := graph Prod.fst
  let tail : _root_.Rel (Obj.prod A (.arr A)).El A.L⁺.El := graph Prod.snd ≫ toListDen°
  let singleton := sdiff head ((𝟙 _ ⊓ tail ≫ tail°) ≫ head)
  let spec := (toListDen ≫ splitList°) ≫ (singleton ≫ left ⊔ rpair head tail ≫ right)
  have e : spec = (graph alphaNonEmptyEl)° := by
    have ht (p : (Obj.prod A (.arr A)).El) (xs : A.L⁺.El) : tail p xs ↔ p.2 = xs.val := by
      simp [tail, Core.Rel.graph, flip, Function.flip_def, eq_comm]
    have hs (p : (Obj.prod A (.arr A)).El) (a : A.El) : singleton p a ↔ a = p.1 ∧ p.2 = [] := by
      constructor
      · rintro ⟨rfl, h⟩
        refine ⟨rfl, Classical.byContradiction fun hn => h ?_⟩
        have hv := (ht p ⟨p.2, hn⟩).2 rfl
        exact ⟨p, ⟨rfl, _, hv, hv⟩, rfl⟩
      · rintro ⟨rfl, hn⟩
        exact ⟨rfl, fun ⟨_, ⟨rfl, xs, h, _⟩, _⟩ => xs.property (((ht p xs).1 h).symm.trans hn)⟩
    apply Core.Rel.ext
    intro ys x
    rcases x with a | ⟨a, xs⟩
    · simp [spec, left, right, splitList, flip, Function.flip_def, Core.Rel.inl,
        Core.Rel.inr, Core.Rel.graph, alphaNonEmptyEl, Subtype.ext_iff, hs, eq_comm]
    · simp [spec, left, right, splitList, head, flip, Function.flip_def, Core.Rel.inl,
        Core.Rel.inr, Core.Rel.rpair, Core.Rel.graph, alphaNonEmptyEl, Subtype.ext_iff, ht, eq_comm]
  rw [← e]
  unfold GenK.alphaNonEmptyConv
  dsimp only [spec, left, right, splitList, head, tail, singleton]
  alpha_sound

theorem rowOK_alphaNonEmpty : RowOK "α" := rowOK_of (c := RowCode.alphaNonEmpty) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨alphaNonEmpty_code.1, ⟨rfl, rfl⟩, alphaNonEmpty_code.2⟩

theorem rowOK_alphaNonEmptyConv : RowOK "α°" := rowOK_of (c := RowCode.alphaNonEmptyConv) rfl rfl fun _ σ _ _ _ _ hv => by
  cases hv
  cases σ <;> exact ⟨alphaNonEmptyConv_code.1, ⟨rfl, rfl⟩, alphaNonEmptyConv_code.2⟩

/-- Every row of `rowsProved` is `RowOK`: the obligations enumerated from the list `rowGens_proved` checks. -/
theorem rowsProved_ok (r : Prim) (h : r.sym ∈ rowsProved) : RowOK r.sym := by
  by_cases h4 : r.sym = "τ"; · rw [h4]; exact rowOK_tau
  by_cases h5 : r.sym = "setify"; · rw [h5]; exact rowOK_setify
  by_cases h6 : r.sym = "snoc"; · rw [h6]; exact rowOK_snoc
  by_cases h7 : r.sym = "cons"; · rw [h7]; exact rowOK_cons
  by_cases h8 : r.sym = "cat"; · rw [h8]; exact rowOK_cat
  by_cases h9 : r.sym = "uncat"; · rw [h9]; exact rowOK_uncat
  by_cases h10 : r.sym = "zip"; · rw [h10]; exact rowOK_zip
  by_cases h11 : r.sym = "length"; · rw [h11]; exact rowOK_length
  by_cases h12 : r.sym = "loop"; · rw [h12]; exact rowOK_loop
  by_cases h13 : r.sym = "filter"; · rw [h13]; exact rowOK_filter
  by_cases h14 : r.sym = "concat"; · rw [h14]; exact rowOK_concat
  by_cases h15 : r.sym = "merge"; · rw [h15]; exact rowOK_merge
  by_cases h16 : r.sym = "thinL"; · rw [h16]; exact rowOK_thinL
  by_cases h17 : r.sym = "tails"; · rw [h17]; exact rowOK_tails
  by_cases h18 : r.sym = "sum"; · rw [h18]; exact rowOK_sum
  by_cases h19 : r.sym = "L"; · rw [h19]; exact rowOK_F
  by_cases h20 : r.sym = "positions"; · rw [h20]; exact rowOK_positions
  by_cases h21 : r.sym = "asc"; · rw [h21]; exact rowOK_asc
  by_cases h21i : r.sym = "iasc"; · rw [h21i]; exact rowOK_iasc
  by_cases h47 : r.sym = "distinct"; · rw [h47]; exact rowOK_distinct
  by_cases h48 : r.sym = "lastBy"; · rw [h48]; exact rowOK_lastBy
  by_cases h49 : r.sym = "sumBy"; · rw [h49]; exact rowOK_sumBy
  by_cases h50 : r.sym = "groups"; · rw [h50]; exact rowOK_groups
  by_cases h24 : r.sym = "prefix"; · rw [h24]; exact rowOK_prefix
  by_cases h25 : r.sym = "suffix"; · rw [h25]; exact rowOK_suffix
  by_cases h26 : r.sym = "uncons"; · rw [h26]; exact rowOK_uncons
  by_cases h27 : r.sym = "unsnoc"; · rw [h27]; exact rowOK_unsnoc
  by_cases h28 : r.sym = "inits"; · rw [h28]; exact rowOK_inits
  by_cases h29 : r.sym = "takewhile"; · rw [h29]; exact rowOK_takewhile
  by_cases h30 : r.sym = "sums"; · rw [h30]; exact rowOK_sums
  by_cases h31 : r.sym = "flat"; · rw [h31]; exact rowOK_flat
  by_cases h32 : r.sym = "$"; · rw [h32]; exact rowOK_cast
  by_cases h41 : r.sym = "ymd"; · rw [h41]; exact rowOK_ymd
  by_cases h33 : r.sym = "foldI"; · rw [h33]; exact rowOK_foldI
  by_cases h34 : r.sym = "star"; · rw [h34]; exact rowOK_star
  by_cases h35 : r.sym = "dom"; · rw [h35]; exact rowOK_dom
  by_cases h46 : r.sym = "pull"; · rw [h46]; exact rowOK_pull
  by_cases h36 : r.sym = "ran"; · rw [h36]; exact rowOK_ran
  by_cases h37 : r.sym = "nil"; · rw [h37]; exact rowOK_nil
  by_cases h38 : r.sym = "est"; · rw [h38]; exact rowOK_est
  by_cases h39 : r.sym = "front"; · rw [h39]; exact rowOK_front
  by_cases h44 : r.sym = "elems"; · rw [h44]; exact rowOK_elems
  by_cases hList : r.sym = "toList"; · rw [hList]; exact rowOK_toList
  by_cases hNonEmpty : r.sym = "toNonEmpty"; · rw [hNonEmpty]; exact rowOK_toNonEmpty
  by_cases hBag : r.sym = "bagify"; · rw [hBag]; exact rowOK_bagify
  by_cases hAlpha : r.sym = "α"; · rw [hAlpha]; exact rowOK_alphaNonEmpty
  by_cases hAlphaConv : r.sym = "α°"; · rw [hAlphaConv]; exact rowOK_alphaNonEmptyConv
  by_cases hu : r.sym ∈ floatOps.map (·.1); · exact rowOK_float hu
  by_cases ha : r.sym ∈ arithOps.map (·.1); · exact rowOK_arith ha
  by_cases h40 : r.sym = "succ"; · rw [h40]; exact rowOK_succ
  by_cases h42 : r.sym = "mix"; · rw [h42]; exact rowOK_mix
  by_cases h43 : r.sym = "at"; · rw [h43]; exact rowOK_at
  by_cases h43a : r.sym = "splitAt"; · rw [h43a]; exact rowOK_splitAt
  by_cases h43b : r.sym = "rsplitAt"; · rw [h43b]; exact rowOK_rsplitAt
  by_cases hc : r.sym ∈ cmpOps.map (·.1); · exact rowOK_cmp hc
  by_cases hc2 : r.sym ∈ cmpOps.map (ordSym ·.2); · simp only [cmpOps, List.map, List.mem_cons, List.not_mem_nil, or_false] at hc2; rcases hc2 with h | h <;> rw [h] <;> exact rowOK_cmpRel _
  simp [rowsProved, hu, ha, hc, hc2, h40, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h21i, h47, h48, h49, h50, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h46, h36, h37, h38, h39, h41, h42, h43, h43a, h43b, h44,
    hList, hNonEmpty, hBag, hAlpha, hAlphaConv] at h

/-- Every row `rowGens` has a code for is in `rowsProved`. -/
theorem rowGens_proved {s : String} {f : List Obj → Codes → Option ((A : Obj) × (B : Obj) × Rel A B)}
    (h : rowGens.lookup s = some f) : s ∈ rowsProved := by
  suffices ∀ l : List (String × (List Obj → Codes → Option ((A : Obj) × (B : Obj) × Rel A B))),
      (∀ p ∈ l, p.1 ∈ rowsProved) → l.lookup s = some f → s ∈ rowsProved from
    this _ (by decide) h
  intro l; induction l with
  | nil => intro _ h; nomatch h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    intro hl h
    simp only [List.lookup] at h
    split at h
    · next he => rw [beq_iff_eq.1 he]; exact hl _ List.mem_cons_self
    · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h

/-- Every row's code given `Wf` codes is `Wf` and represents its meaning: `RowOK` where it is given as many
    relations as it takes and `rowGens` has it (`rowGens_proved`), an error table elsewhere. -/
theorem primGen_ok (r : Prim) (A B : Obj) (xs : Codes) (hw : ∀ x ∈ xs, x.2.2.Wf) : (primGen r A B xs).Wf ∧
    ∀ ss, CodesRep xs ss → ∀ K, K.WF → (primGen r A B xs).Reps K (Prim.den r A B ss) := by
  have err (e : String) : (Rel.tab (A := A) (B := B) (.error e)).Wf ∧ ∀ ss, CodesRep xs ss →
      ∀ K, K.WF → (Rel.tab (A := A) (B := B) (.error e)).Reps K (Prim.den r A B ss) :=
    ⟨trivial, fun _ _ _ _ => (GenK.reps_iff _ _ _).2 fun t h => by simp [Rel.Rel.runE] at h⟩
  by_cases hn : xs.length = rowArity r.sym
  · cases hg : rowGens.lookup r.sym with
    | some f => exact rowsProved_ok r (rowGens_proved hg) r A B xs rfl hn hw
    | none => unfold primGen; rw [if_neg fun h => h hn, hg]; exact err _
  · unfold primGen; rw [if_pos hn]; exact err _

theorem Tm.code_wf {η : Code} {A B : Obj} {t : Tm A B} (h : (t.gen η).Wf) : (t.code η).Wf := by
  unfold Tm.code
  -- the condition held abstract: `split` would split the `matches` inside it
  suffices ∀ (c : Prop) [Decidable c], (if c then GenK.memo A B (t.gen η) else t.gen η).Wf from (this _).mapErr _
  intro c _; split
  all_goals first | exact GenK.memo_wf h | exact h

/-- **`Tm.treeMapGen` represents the hylo's meaning** where `other` does and `code` is sound on the smaller terms: a
    `Tm.treeMapOf?` hit runs `GenK.treeMap` of its shape-row map `g`, whose `GenHyp` is the body's (`Tm.CMap.genHyp`),
    and the hylo means `T(g.den ρ)` (`Tm.TreeMapBody.mu_den`). -/
theorem Tm.treeMapGen_reps {D : Defs} {hw : Defs.wf D = true} {k : Nat} {A B : Obj} {b : Tm A B}
    {code : {C E : Obj} → (s : Tm C E) → s.sizeW (Defs.size D) < b.sizeW (Defs.size D) → Rel C E} {other : Rel A B}
    {ρ : Val} (hb : b.GenHyp) (hl : Callee.Tab ρ.δ D) (hD : ∀ e ∈ D, e.t.GenHyp)
    (hc : ∀ {C E : Obj} (s : Tm C E) hs, s.GenHyp → (∀ K, K.WF → (code s hs).Reps K (s.den ρ)) ∧ (code s hs).Wf)
    (ho : ∀ K, K.WF → other.Reps K (Core.Rel.mu fun X => b.den (ρ.bind k X))) :
    ∀ K, K.WF → (Tm.treeMapGen D hw k b code other).Reps K (Core.Rel.mu fun X => b.den (ρ.bind k X)) := by
  unfold Tm.treeMapGen
  split
  · next F F' hA hB m g c t _ =>
    subst hA hB
    simp only [cast_eq] at t
    obtain ⟨hb', -, -, -, hh, -, -⟩ := _root_.id t
    have hm := (hh.genHyp hD (hb'.genHyp hD hb).2).1
    have hg : g.GenHyp := c.genHyp hD hm
    exact GenK.treeMap_sound (hc g _ hg).1 (hc g _ hg).2 (t.mu_den c ρ hl) ho
  · exact ho

/-- The `arithOps` row named `s` means `stepOn` of its verb (`rowDens`). -/
theorem rowDens_arith {s : String} {k : UInt8} (hk : arithOps.lookup s = some k) :
    rowDens.find? (·.1.sym == s) =
      some ⟨⟨s, fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩, fun σ _ => stepOn k (σ₁ σ)⟩ := by
  simp only [arithOps, List.lookup] at hk
  repeat' (split at hk)
  all_goals cases hk
  all_goals (rename_i h; first | (subst h; rfl) | (obtain rfl := eq_of_beq h; rfl))

/-- A row map (`Prim.map?`) after the keys of `D` keeps `WF` and holds `D ≫ Prim.den` row by row
    (`Tab.arithMap_rows`, `succMap_rows`, `mixMap_rows`). -/
theorem Prim.map?_spec {r : Prim} {A B : Obj} {g : {K : Obj} → Tab K A → Except String (Tab K B)}
    (h : r.map? A B = some @g) {K : Obj} (D : Tab K A) {T : Tab K B} (hD : D.WF) (hg : g D = .ok T) :
    T.WF ∧ ∀ k b, T.Holds k b ↔ ∃ a, D.Holds k a ∧ Prim.den r A B [] a b := by
  have keyed : ∀ {n : USize} {Y : Vals K n} {X : Vals A n} {P : A.El → B.El → Prop},
      (∀ k b, T.Holds k b ↔ ∃ i, Y.row i = k ∧ P (X.row i) b) →
      ∀ k b, T.Holds k b ↔ ∃ a, (⟨n, Y, X⟩ : Tab K A).Holds k a ∧ P a b := fun hP k b => (hP k b).trans
    ⟨fun ⟨i, e, hp⟩ => ⟨_, ⟨i, e, rfl⟩, hp⟩, fun ⟨_, ⟨i, e, rfl⟩, hp⟩ => ⟨i, e, hp⟩⟩
  obtain ⟨n, Y, X⟩ := D
  unfold Prim.map? at h
  by_cases hσ : r.objs A B [] = some [B]
  case neg => rw [if_pos hσ] at h; cases h
  rw [if_neg (not_not.2 hσ)] at h
  by_cases ha : (arithOps.lookup r.sym).isSome ∧ A = .prod B B
  · rw [if_pos ha] at h; cases h; obtain ⟨hk, rfl⟩ := ha
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
    rw [Prim.den_of_find (A := .prod B B) (B := B) (ss := []) (rowDens_arith hk) hσ ⟨rfl, rfl⟩]
    exact ⟨Tab.arithMap_wf hg hD.1, keyed (Tab.arithMap_rows hk hg)⟩
  rw [if_neg ha] at h
  by_cases hs : A = B ∧ r.sym = "succ"
  · rw [if_pos hs] at h; cases h; obtain ⟨rfl, hs⟩ := hs
    have hf : rowDens.find? (·.1.sym == r.sym) =
        some ⟨⟨"succ", fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ _ => succOn (σ₁ σ)⟩ := by rw [hs]; rfl
    rw [Prim.den_of_find (A := A) (B := A) (ss := []) hf hσ ⟨rfl, rfl⟩]
    exact ⟨Tab.succMap_wf hg hD.1, keyed (Tab.succMap_rows hg)⟩
  rw [if_neg hs] at h
  by_cases hm : A = B ∧ r.sym = "mix"
  · rw [if_pos hm] at h; cases h; obtain ⟨rfl, hm⟩ := hm
    have hf : rowDens.find? (·.1.sym == r.sym) =
        some ⟨⟨"mix", fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ _ => mixOn (σ₁ σ)⟩ := by rw [hm]; rfl
    rw [Prim.den_of_find (A := A) (B := A) (ss := []) hf hσ ⟨rfl, rfl⟩]
    exact ⟨Tab.mixMap_wf hg hD.1, keyed (Tab.mixMap_rows hg)⟩
  rw [if_neg hm] at h; cases h

/-- A selection (`Tm.sel?`) after the keys of `D` keeps `WF` and holds `D ≫ ⟦t⟧` row by row (`Tm.sel?_spec`). -/
theorem Tm.sel?_keyed {A B : Obj} (t : Tm A B) {f : (n : USize) → Vals A n → Vals B n} (hf : t.sel? = some f)
    {K : Obj} (D : Tab K A) (hD : D.WF) :
    (Tab.mk D.n D.key (f D.n D.val)).WF ∧ ∀ (ρ : Val) k b,
      (Tab.mk D.n D.key (f D.n D.val)).Holds k b ↔ ∃ a, D.Holds k a ∧ t.den ρ a b := by
  have s := Tm.sel?_spec t hf D.val
  refine ⟨⟨hD.1, s.1 hD.2⟩, fun ρ k b => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨_, ⟨i, rfl, rfl⟩, (s.2 ρ i _).2 rfl⟩
  · rintro ⟨_, ⟨i, rfl, rfl⟩, hb⟩; exact ⟨i, rfl, (s.2 ρ i b).1 hb⟩

/-- **A map (`Tm.map?`) after the keys of `D`** keeps `WF` and holds `D ≫ ⟦t⟧`: a selection by `Tm.sel?_keyed`, a
    row map by `Prim.map?_spec`, a composition by composing. -/
theorem Tm.map?_spec {A B : Obj} (t : Tm A B) {g : {K : Obj} → Tab K A → Except String (Tab K B)}
    (h : t.map? = some @g) {K : Obj} (D : Tab K A) {T : Tab K B} (hD : D.WF) (hg : g D = .ok T) :
    T.WF ∧ ∀ (ρ : Val) k b, T.Holds k b ↔ ∃ a, D.Holds k a ∧ t.den ρ a b := by
  induction t generalizing K with
  | comp R S ihR ihS =>
    simp only [Tm.map?] at h
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f₂, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    obtain ⟨M, hM, hT⟩ := Except.bind_eq_ok'.1 hg
    obtain ⟨wM, sM⟩ := ihR h₁ D hD hM
    obtain ⟨wT, sT⟩ := ihS h₂ M wM hT
    refine ⟨wT, fun ρ k c => (sT ρ k c).trans ⟨?_, ?_⟩⟩
    · rintro ⟨b, hb, hc⟩; obtain ⟨a, ha, hab⟩ := (sM ρ k b).1 hb; exact ⟨a, ha, b, hab, hc⟩
    · rintro ⟨a, ha, b, hab, hc⟩; exact ⟨b, (sM ρ k b).2 ⟨a, ha, hab⟩, hc⟩
  | prim r =>
    simp only [Tm.map?] at h
    obtain ⟨w, s⟩ := Prim.map?_spec h D hD hg
    exact ⟨w, fun _ => s⟩
  | @pair A B C R S ihR ihS =>
    simp only [Tm.map?] at h
    split at h
    · obtain rfl := Option.some.inj h
      obtain rfl := Except.ok.inj hg
      exact Tm.sel?_keyed _ ‹_› D hD
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f₂, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    obtain ⟨T, hT, hg⟩ := Except.bind_eq_ok'.1 hg
    obtain ⟨U, hU, hg⟩ := Except.bind_eq_ok'.1 hg
    obtain rfl := Except.ok.inj hg
    obtain ⟨wT, sT⟩ := ihR h₁ (⟨D.n, (D.key, D.val), D.val⟩ : Tab (.prod K A) A) ⟨⟨hD.1, hD.2⟩, hD.2⟩ hT
    obtain ⟨wU, sU⟩ := ihS h₂ (⟨T.n, (T.key, T.val), T.key.2⟩ : Tab (.prod (.prod K A) B) A) ⟨⟨wT.1, wT.2⟩, wT.1.2⟩ hU
    refine ⟨⟨wU.1.1.1, wU.1.2, wU.2⟩, fun ρ k ⟨b, c⟩ => ?_⟩
    -- each step's input carries the value it read in its key
    have cD : ∀ k a a', (⟨D.n, (D.key, D.val), D.val⟩ : Tab (.prod K A) A).Holds (k, a) a' ↔ D.Holds k a ∧ a' = a := by
      intro k a a'; simp only [Tab.Holds, ValsB.row, Prod.mk.injEq]
      exact ⟨fun ⟨i, ⟨h1, h2⟩, h3⟩ => ⟨⟨i, h1, h2⟩, h3.symm.trans h2⟩, fun ⟨⟨i, h1, h2⟩, e⟩ => ⟨i, ⟨h1, h2⟩, h2.trans e.symm⟩⟩
    have cT : ∀ k a b a', (⟨T.n, (T.key, T.val), T.key.2⟩ : Tab (.prod (.prod K A) B) A).Holds ((k, a), b) a' ↔ T.Holds (k, a) b ∧ a' = a := by
      intro k a b a'; simp only [Tab.Holds, ValsB.row, Prod.mk.injEq]
      exact ⟨fun ⟨i, ⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨i, ⟨h1, h2⟩, h3⟩, h4.symm.trans h2⟩,
        fun ⟨⟨i, ⟨h1, h2⟩, h3⟩, e⟩ => ⟨i, ⟨⟨h1, h2⟩, h3⟩, h2.trans e.symm⟩⟩
    have cA : (⟨U.n, U.key.1.1, (U.key.2, U.val)⟩ : Tab K (.prod B C)).Holds k (b, c) ↔ ∃ a, U.Holds ((k, a), b) c := by
      simp only [Tab.Holds, ValsB.row, Prod.mk.injEq]
      exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨_, i, ⟨⟨h1, rfl⟩, h2⟩, h3⟩, fun ⟨_, i, ⟨⟨h1, _⟩, h2⟩, h3⟩ => ⟨i, h1, h2, h3⟩⟩
    rw [cA]
    show (∃ a, U.Holds ((k, a), b) c) ↔ ∃ a, D.Holds k a ∧ (R.den ρ a b ∧ S.den ρ a c)
    constructor
    · rintro ⟨a, hu⟩
      obtain ⟨a', hc, hS⟩ := (sU ρ _ _).1 hu
      obtain ⟨ht, rfl⟩ := (cT k a b a').1 hc
      obtain ⟨a'', hd, hR⟩ := (sT ρ _ _).1 ht
      obtain ⟨hk, rfl⟩ := (cD k _ a'').1 hd
      exact ⟨_, hk, hR, hS⟩
    · rintro ⟨a, hk, hR, hS⟩
      exact ⟨a, (sU ρ _ _).2 ⟨a, (cT k a b a).2 ⟨(sT ρ _ _).2 ⟨a, (cD k a a).2 ⟨hk, rfl⟩, hR⟩, rfl⟩, hS⟩⟩
  | _ =>
    simp only [Tm.map?] at h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain rfl := Except.ok.inj hg
    exact Tm.sel?_keyed _ hf D hD

/-- `GenK.select` keeps every table `WF`. -/
theorem GenK.select_wf {A B C : Obj} {R : Rel A B} {t : Tm B C} {g : {K : Obj} → Tab K B → Except String (Tab K C)}
    (h : t.map? = some @g) (wR : R.Wf) : (GenK.select R g).Wf :=
  GenK.lift1_wf (fun _ hK => hK.dom) (fun r _ wr hu => (Tm.map?_spec t h r wr hu).1) wR

/-- **`R ≫ t`, `t` a map, is `R`'s table mapped row by row** (`GenK.select`, `Tm.map?_spec`). -/
theorem GenK.select_sound {A B C : Obj} {R : Rel A B} {X : _root_.Rel A.El B.El} {t : Tm B C}
    {g : {K : Obj} → Tab K B → Except String (Tab K C)} (h : t.map? = some @g) (ρ : Val)
    (hR : ∀ K, K.WF → R.Reps K X) (wR : R.Wf) : ∀ K, K.WF → (GenK.select R g).Reps K (X ≫ t.den ρ) :=
  GenK.lift1_sound (fun _ hK => hK.dom) hR wR fun _ r _ hu wr hr a c ha _ _ =>
    ((Tm.map?_spec t h r wr hu).2 ρ a c).trans (exists_congr fun b => and_congr_left' (hr a b ha rfl trivial))
/-- `Tm.compGen` keeps every table `WF`. -/
theorem Tm.compGen_wf {m : Calls fun _ _ => Nat} {A B C : Obj} (S : Tm B C) {r : Rel A B}
    {code : {X Y : Obj} → (s : Tm X Y) → s.sizeW m ≤ S.sizeW m → Rel X Y} (wr : r.Wf)
    (wc : ∀ {X Y : Obj} (s : Tm X Y) h, (code s h).Wf) : (Tm.compGen S r code).Wf := by
  unfold Tm.compGen; split
  · exact GenK.select_wf ‹_› wr
  · split
    · split
      · exact GenK.comp_wf (GenK.select_wf ‹_› wr) (wc _ _)
      · exact GenK.comp_wf wr (wc _ _)
    · exact GenK.comp_wf wr (wc _ _)

/-- **`Tm.compGen` represents `R ≫ S`**: a selection by `GenK.select_sound`, `s ≫ T` by associativity, any other
    `S` by `GenK.comp_sound`; `P` (`Tm.GenHyp`) is what the code of a part needs, and passes from `s ≫ T` to `T`. -/
theorem Tm.compGen_sound {m : Calls fun _ _ => Nat} {A B C : Obj} (ρ : Val) (P : {D : Obj} → Tm D C → Prop) (S : Tm B C)
    {r : Rel A B} {X : _root_.Rel A.El B.El} {code : {X Y : Obj} → (s : Tm X Y) → s.sizeW m ≤ S.sizeW m → Rel X Y}
    (hr : ∀ K, K.WF → r.Reps K X) (wr : r.Wf)
    (hc : ∀ {D : Obj} (s : Tm D C) h, P s → (∀ K, K.WF → (code s h).Reps K (s.den ρ)) ∧ (code s h).Wf)
    (hP : P S) (hPT : ∀ {D E : Obj} (S₁ : Tm D E) (T : Tm E C), P (.comp S₁ T) → P T) :
    ∀ K, K.WF → (Tm.compGen S r code).Reps K (X ≫ S.den ρ) := by
  unfold Tm.compGen; split
  · exact GenK.select_sound ‹_› ρ hr wr
  · split
    · split
      · simp only [Tm.den]; rw [← Relation.comp_assoc]
        exact GenK.comp_sound (GenK.select_sound ‹_› ρ hr wr) (hc _ _ (hPT _ _ hP)).1 (GenK.select_wf ‹_› wr)
          (hc _ _ (hPT _ _ hP)).2
      · exact GenK.comp_sound hr (hc _ _ hP).1 wr (hc _ _ hP).2
    · exact GenK.comp_sound hr (hc _ _ hP).1 wr (hc _ _ hP).2

/-- **`Tm.joinGen` yields `Wf` codes**: `GenK.joinBy` answers a `joinRuns` table of `WF` ones (`Tab.joinRuns_wf`), else
    `other yc`. -/
theorem Tm.joinGen_wf {Dd : Defs} {m : Calls fun _ _ => Nat} {A B C D : Obj} {f : Tm A B} {yc : Rel C D}
    {code : {X Y : Obj} → (s : Tm X Y) → s.sizeW m ≤ f.sizeW m → Rel X Y} {other : Rel C D → Rel A B} (hyw : yc.Wf)
    (wc : ∀ {X Y : Obj} (s : Tm X Y) h, (code s h).Wf) (ho : (other yc).Wf) : (Tm.joinGen Dd f yc code other).Wf := by
  unfold Tm.joinGen
  split
  · split
    swap; · exact ho
    split
    · rename_i h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      dsimp only
      split
      · intro K _
        dsimp only
        split
        · rename_i x y hx hy
          split
          · rename_i T hT
            exact Tab.joinRuns_wf hT ((wc _ _).runE Known.wf_empty hx) (hyw.runE Known.wf_empty hy)
          · exact ho
        · exact ho
      · exact ho
    · exact ho
  · exact ho

/-- **`Tm.joinGen` represents `f y`**: where it fuses, `X = ⟦x⟧`, `Y = ⟦y⟧` are their codes' tables (`GenK.reps_iff` in
    the empty context), `a`, `b` read row by row (`Tm.sel?_spec`), and the joined rows are the body's meaning
    (`Tab.joinRuns_spec`, `Tm.JoinBody.den`); elsewhere it is `other yc`. -/
theorem Tm.joinGen_reps {Dd : Defs} {m : Calls fun _ _ => Nat} {A B C D : Obj} {f : Tm A B} {y : Tm C D}
    {yc : Rel C D} {code : {X Y : Obj} → (s : Tm X Y) → s.sizeW m ≤ f.sizeW m → Rel X Y} {other : Rel C D → Rel A B}
    (ρ : Val) (hl : Callee.Tab ρ.δ Dd) (hf : f.GenHyp) (hy : ∀ K, K.WF → yc.Reps K (y.den ρ)) (hyw : yc.Wf)
    (hc : ∀ {X Y : Obj} (s : Tm X Y) (h : s.sizeW m ≤ f.sizeW m), s.GenHyp →
      (code s h).Wf ∧ ∀ K, K.WF → (code s h).Reps K (s.den ρ))
    (ho : ∀ K, K.WF → (other yc).Reps K (f.argDen ρ [⟨C, D, y.den ρ⟩])) :
    ∀ K, K.WF → (Tm.joinGen Dd f yc code other).Reps K (f.argDen ρ [⟨C, D, y.den ρ⟩]) := by
  unfold Tm.joinGen
  split
  · split
    swap; · exact ho
    rename_i hfd
    split
    · rename_i h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      dsimp only
      split
      · rename_i hb fa fb _ hfa hfb
        intro K hK
        rw [GenK.reps_iff]
        intro T' hT'
        simp only [GenK.joinBy, Rel.Rel.runE] at hT'
        split at hT'
        · rename_i X Y hX hY
          split at hT'
          · rename_i T hT
            simp only [Rel.Rel.runE, Except.ok.injEq] at hT'; subst hT'
            have hx := hc _ (by simp only [Tm.sizeW]; omega) hf.2
            have hXd : rep X = _ := (GenK.agrees_empty ((GenK.reps_iff _ _ _).1 (hx.2 {} Known.wf_empty) X hX)).symm
            have hYd : rep Y = y.den ρ := (GenK.agrees_empty ((GenK.reps_iff _ _ _).1 (hy {} Known.wf_empty) Y hY)).symm
            have wX := hx.1.runE Known.wf_empty hX
            have wY := hyw.runE Known.wf_empty hY
            have sa := Tm.sel?_spec _ hfa X.val
            have sb := Tm.sel?_spec _ hfb Y.val
            have e := Tab.joinRuns_spec _ _ (sa.2 ρ) (sb.2 ρ) wX wY (sa.1 wX.2) (sb.1 wY.2) hT
            intro p q _ _ _
            simp only [Tm.argDen]
            rw [hl _ (Defs.find?_mem hfd), hb.down.den _ _ _ _ _ hl, ← hXd, ← hYd, ← e]
          · exact (GenK.reps_iff _ _ _).1 (ho K hK) T' hT'
        · exact (GenK.reps_iff _ _ _).1 (ho K hK) T' hT'
      · exact ho
    · exact ho
  · exact ho

/-- **`Tm.ascGen` yields `Wf` codes**: the row's code of `Wf` codes (`primGen_ok`), else `other xc`. -/
theorem Tm.ascGen_wf {Dd : Defs} {cf : Calls fun _ _ => Bool} {A B C D : Obj} {f : Tm A B} {x : Tm C D} {xc : Rel C D}
    {other : Rel C D → Rel A B} (hxw : xc.Wf) (ho : (other xc).Wf) : (Tm.ascGen Dd cf f x xc other).Wf := by
  unfold Tm.ascGen
  split
  · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only
    split
    · split
      · exact (primGen_ok ascRow _ _ _ fun y hy => by rw [List.mem_singleton.1 hy]; exact hxw).1
      · exact ho
    · exact ho
  · exact ho

/-- **`Tm.ascGen` represents `f x`**: where it fuses, `f x` on the coreflexive `⟦x⟧` (`Tm.Corefl.den`) means the row
    `asc` of it (`Tm.AscFn.argDen`, `Prim.den_ascRow`), which the row's code represents (`primGen_ok`); elsewhere it is
    `other xc`. -/
theorem Tm.ascGen_reps {Dd : Defs} {cf : Calls fun _ _ => Bool} {A B C D : Obj} {f : Tm A B} {x : Tm C D} {xc : Rel C D}
    {other : Rel C D → Rel A B} (ρ : Val) (hl : Callee.Tab ρ.δ Dd)
    (hcf : ∀ c os B, cf c os B B = true → ∀ a b, ρ.δ c os [] B B a b → a = b)
    (hx : ∀ K, K.WF → xc.Reps K (x.den ρ)) (hxw : xc.Wf)
    (ho : ∀ K, K.WF → (other xc).Reps K (f.argDen ρ [⟨C, D, x.den ρ⟩])) :
    ∀ K, K.WF → (Tm.ascGen Dd cf f x xc other).Reps K (f.argDen ρ [⟨C, D, x.den ρ⟩]) := by
  unfold Tm.ascGen
  split
  · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only
    split
    · rename_i hf hc _ _
      split
      · rw [hf.down.argDen ρ hl (hc.down.den ρ hcf), ← Prim.den_ascRow]
        exact (primGen_ok ascRow _ _ _ fun y hy => by rw [List.mem_singleton.1 hy]; exact hxw).2 _
          ⟨by rw [dif_pos ⟨rfl, rfl⟩]; exact hx, trivial⟩
      · exact ho
    · exact ho
  · exact ho
/-- **Every bit matrix `Tm.gen` passes on is `Rel.Wf`**: only `comp` builds one (`GenK.comp_wf`), a variable reads
    `η`'s, and every other op returns tables. -/
theorem Tm.gen_wf_spine {A B : Obj} (t : Tm A B) :
    (∀ η : Code, η.Wf → (t.gen η).Wf) ∧
    ∀ (η : Code) (xs : Codes) (ds : List Bool), η.Wf → (∀ x ∈ xs, x.2.2.Wf) → (t.argGen η xs ds).Wf := by
  -- strong induction on `Tm.sizeW` at the table's sizes `z`, what `Tm.gen` recurses on: a matcher reads a body
  -- through a call (`Tm.Peel`), and a `hylo`'s children's term (`Tm.kids`) is no subterm, only no larger than its body
  suffices H : ∀ n (z : Calls fun _ _ => Nat) {A B : Obj} (t : Tm A B), t.sizeW z ≤ n →
      (∀ η : Code, Defs.size η.D = z → η.Wf → (t.gen η).Wf) ∧
      ∀ (η : Code) (xs : Codes) (ds : List Bool), Defs.size η.D = z → η.Wf → (∀ x ∈ xs, x.2.2.Wf) →
        (t.argGen η xs ds).Wf from
    ⟨fun η hη => (H _ _ t (Nat.le_refl _)).1 η rfl hη, fun η xs ds hη hx => (H _ _ t (Nat.le_refl _)).2 η xs ds rfl hη hx⟩
  intro n
  induction n
  case zero => intro z A B t h; cases t <;> simp [Tm.sizeW] at h
  rename_i n H
  intro z
  have c : ∀ {C D : Obj} (s : Tm C D), s.sizeW z ≤ n → ∀ η : Code, Defs.size η.D = z → η.Wf → (s.code η).Wf :=
    fun s hs η he hη => code_wf ((H z s hs).1 η he hη)
  intro A B t hn
  cases t <;> simp only [Tm.sizeW] at hn
  case prim r =>
    refine ⟨fun η _ _ => ?_, fun η xs ds _ _ hx => ?_⟩ <;> simp only [Tm.gen, Tm.argGen]
    · exact (primGen_ok r _ _ [] fun _ h => nomatch h).1
    · exact (primGen_ok r _ _ xs hx).1
  case arg C D f x =>
    have hw (η : Code) (he : Defs.size η.D = z) (hη : η.Wf) (xs : Codes) (ds : List Bool) (hx : ∀ y ∈ xs, y.2.2.Wf) :
        (Tm.argGen η x (⟨C, D, f.code η⟩ :: xs) ds).Wf :=
      (H z x (by omega)).2 η _ _ he hη fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [c f (by omega) η he hη, hx y hy]
    refine ⟨fun η he hη => ?_, fun η xs ds he hη hx => ?_⟩ <;> simp only [Tm.gen, Tm.argGen]
    · exact Tm.filterGen_wf (c f (by omega) η he hη)
        (Tm.joinGen_wf (c f (by omega) η he hη) (fun s hs => c s (by rw [he] at hs; omega) η he hη)
          (Tm.ascGen_wf (c f (by omega) η he hη) (hw η he hη [] _ fun _ h => nomatch h)))
    · exact hw η he hη xs _ hx
  -- a call reads its entry's code in the table (`Defs.code`), `Wf` by `Code.Wf`
  case call =>
    refine ⟨fun η _ hη => ?_, fun η xs ds _ hη hx => ?_⟩ <;> simp only [Tm.gen, Tm.argGen]
    · exact hη.2 _ _ _ _ [] [] fun _ h => nomatch h
    · exact hη.2 _ _ _ _ xs ds hx
  -- a spine headed by neither a row nor a call is an error table
  all_goals refine ⟨fun η he hη => ?_, fun η xs ds _ _ _ => by unfold Tm.argGen; exact trivial⟩
  case alpha F h => subst h; simp only [Tm.gen]; exact GenK.ofVals_wf fun _ _ _ hX h => Tab.alpha_wf h hX
  all_goals simp only [Tm.gen]
  case var k => exact hη.1 k _ _
  case hylo k w b =>
    have := Tm.sizeW_kids z k A b
    have node : ∀ {a : Rel A B}, (a = if (b.kids k A).isNone then .tab (.error s!"Tm.gen: {w} gives the hylo no children (Tm.kids)") else
        GenK.hylo A B w (((b.kids k A).getD .zero).code η) fun X => b.code (η.bind k (GenK.const A B (.ok X)))) → a.Wf := by
      intro a ha; subst ha; split
      · trivial
      · exact GenK.hylo_wf (c _ (by omega) η he hη) fun X wX => c b (by omega) _ (by exact he) (hη.bind k (GenK.const_wf wX))
    refine Tm.treeMapGen_wf (fun s hsb => c s (by rw [he] at hsb; omega) η he hη) ?_
    split
    · next F e h hz _ =>
      split
      · next hp => subst e; exact GenK.cata_wf (c h (by have := hz.1; rw [he] at this; omega) η he hη) (node rfl) hp
      · exact node rfl
    · exact node rfl
  -- each op's `GenK.*_wf` on its operands' codes `w`, a fixed point's body under its variable bound to a `WF` table
  all_goals have w := fun {C D : Obj} (s : Tm C D) (h : s.sizeW z ≤ n) => c s h η he hη
  case val =>
    refine GenK.val_wf fun h => ?_
    simp only [Bind.bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨_, h₁, h₂⟩ := h
    exact ⟨Vals.cellsOk_wf (ValsB.cellsOkK_ok h₁), Vals.cellsOk_wf (ValsB.cellsOkK_ok h₂)⟩
  case uni => exact GenK.uni_wf fun h => Vals.cellsOk_wf (ValsB.cellsOkK_ok h)
  case zero => exact GenK.zero_wf
  case id => exact GenK.id_wf
  case top => exact GenK.top_wf (w _ (by omega))
  case outl => exact GenK.ofVals_wf fun _ _ _ hX h => Tab.outl_wf h hX
  case pi R k hA hB => exact GenK.select_wf (t := .pi R k hA hB) rfl GenK.id_wf
  case outr => exact GenK.ofVals_wf fun _ _ _ hX h => Tab.outr_wf h hX
  case mem => exact GenK.ofVals_wf fun _ _ _ hX h => Tab.mem_wf h hX
  case inl => exact GenK.ofVals_wf fun _ _ _ hX h => Tab.inl_wf h hX
  case inr => exact GenK.ofVals_wf fun _ _ _ hX h => Tab.inr_wf h hX
  case comp R S => exact Tm.compGen_wf S (w _ (by omega)) fun s hs => w s (by rw [he] at hs; omega)
  case conv R =>
    split
    · next hc => exact Tm.convInj_wf hc
    · exact GenK.conv_wf (w _ (by omega))
  case meet => exact GenK.meet_wf (w _ (by omega)) (w _ (by omega))
  case join => exact GenK.join_wf (w _ (by omega)) (w _ (by omega))
  case diff => exact GenK.diff_wf (w _ (by omega)) (w _ (by omega))
  case ldiv => exact GenK.ldiv_wf (w _ (by omega)) (w _ (by omega)) (w _ (by omega)) (w _ (by omega))
  case rdiv => exact GenK.rdiv_wf (w _ (by omega)) (w _ (by omega)) (w _ (by omega)) (w _ (by omega))
  case pair => exact GenK.pair_wf (w _ (by omega)) (w _ (by omega))
  case lam => exact GenK.lam_wf (w _ (by omega))
  case fold => exact GenK.fold_wf (w _ (by omega)) (w _ (by omega))
  case foldr => exact GenK.foldr_wf (w _ (by omega)) (w _ (by omega))
  case nu => exact GenK.nu_wf (w _ (by omega)) fun X wX => c _ (by omega) _ (by exact he) (hη.bind _ (GenK.const_wf wX))
  case mu => exact GenK.mu_wf fun X wX => c _ (by omega) _ (by exact he) (hη.bind _ (GenK.const_wf wX))

/-- **Every bit matrix `Tm.gen` passes on is `Rel.Wf`** (`Tm.gen_wf_spine`, its first half). -/
theorem Tm.gen_wf {A B : Obj} (t : Tm A B) :
    ∀ η : Code, η.Wf → (t.gen η).Wf := (Tm.gen_wf_spine t).1

/-- `Tm.gen_sound` with its spine half: a spine given codes `xs` that are `Wf` and represent `ss` generates code
    that represents its meaning of `ss` (`Tm.argGen`, `Tm.argDen`). -/
theorem Tm.gen_sound_spine {A B : Obj} (t : Tm A B) :
    (∀ (η : Code) (ρ : Val), t.GenHyp → Sound η ρ → ∀ K, K.WF → (t.gen η).Reps K (t.den ρ)) ∧
    ∀ (η : Code) (ρ : Val) (xs : Codes) (ss : List Sem) (ds : List Bool),
      t.GenHyp → Sound η ρ → (∀ x ∈ xs, x.2.2.Wf) → CodesRep xs ss →
        ∀ K, K.WF → (t.argGen η xs ds).Reps K (t.argDen ρ ss) := by
  -- strong induction on `Tm.sizeW` at the table's sizes `z`, as `Tm.gen_wf_spine`
  suffices H : ∀ n (z : Calls fun _ _ => Nat) {A B : Obj} (t : Tm A B), t.sizeW z ≤ n →
      (∀ (η : Code) (ρ : Val), Defs.size η.D = z → t.GenHyp → Sound η ρ → ∀ K, K.WF → (t.gen η).Reps K (t.den ρ)) ∧
      ∀ (η : Code) (ρ : Val) (xs : Codes) (ss : List Sem) (ds : List Bool), Defs.size η.D = z →
        t.GenHyp → Sound η ρ → (∀ x ∈ xs, x.2.2.Wf) → CodesRep xs ss →
          ∀ K, K.WF → (t.argGen η xs ds).Reps K (t.argDen ρ ss) from
    ⟨fun η ρ => (H _ _ t (Nat.le_refl _)).1 η ρ rfl, fun η ρ xs ss ds => (H _ _ t (Nat.le_refl _)).2 η ρ xs ss ds rfl⟩
  -- a fixed point's round binds its variable to its table (`Sound.bind`)
  have hconst {A B : Obj} (Y : Tab A B) : ∀ K, K.WF → (GenK.const A B (.ok Y)).Reps K (rep Y) :=
    fun _ _ => (GenK.reps_iff _ _ _).2 fun t ht x y _ _ _ => by cases ht; exact Iff.rfl
  -- an error table runs to no table, so it represents every meaning
  have herr {A B : Obj} (e : String) (X : _root_.Rel (Obj.El A) (Obj.El B)) : ∀ K, K.WF → (Rel.tab (A := A) (B := B) (.error e)).Reps K X :=
    fun _ _ => (GenK.reps_iff _ _ _).2 fun t h => by simp [Rel.Rel.runE] at h
  intro n
  induction n
  case zero => intro z A B t h; cases t <;> simp [Tm.sizeW] at h
  rename_i n H
  intro z A B t
  induction t <;> intro hn <;> simp only [Tm.sizeW] at hn
  case prim r =>
    refine ⟨fun η ρ _ _ _ => ?_, fun η ρ xs ss ds _ _ _ hx hr => ?_⟩ <;>
      simp only [Tm.gen, Tm.den, Tm.argGen, Tm.argDen]
    · exact (primGen_ok r _ _ [] fun _ h => nomatch h).2 [] trivial
    · exact (primGen_ok r _ _ xs hx).2 ss hr
  case arg C D f x ihf ihx =>
    have step (η ρ) (he : Defs.size (Code.D η) = z) (xs : Codes) (ss : List Sem) (ds : List Bool)
        (hl : f.GenHyp ∧ x.GenHyp) (hs : Sound η ρ) (hx : ∀ y ∈ xs, y.2.2.Wf) (hr : CodesRep xs ss) :
        ∀ K, K.WF → (f.argGen η (⟨C, D, x.code η⟩ :: xs) ds).Reps K (f.argDen ρ (⟨C, D, x.den ρ⟩ :: ss)) :=
      (ihf (by omega)).2 η ρ _ _ _ he hl.1 hs (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact code_wf (gen_wf x η hs.2)
          · exact hx y hy)
        ⟨by rw [dif_pos ⟨rfl, rfl⟩]; exact code_of ((ihx (by omega)).1 η ρ he hl.2 hs), hr⟩
    refine ⟨fun η ρ he hl hs => ?_, fun η ρ xs ss ds he hl hs hx hr => ?_⟩ <;>
      simp only [Tm.GenHyp] at hl <;> simp only [Tm.gen, Tm.den, Tm.argGen, Tm.argDen]
    · have hxr := code_of ((ihx (by omega)).1 η ρ he hl.2 hs)
      exact Tm.filterGen_reps ρ hs.1.2.2.2.2.1 hs.1.2.2.1 hxr (code_wf (gen_wf x η hs.2))
        (Tm.joinGen_reps ρ hs.1.2.2.2.2.1 hl.1 hxr (code_wf (gen_wf x η hs.2))
          (fun s hsz hs' => ⟨code_wf (gen_wf s η hs.2),
            code_of ((H z s (by rw [he] at hsz; omega)).1 η ρ he hs' hs)⟩)
          (Tm.ascGen_reps ρ hs.1.2.2.2.2.1 hs.1.2.2.2.1 hxr (code_wf (gen_wf x η hs.2))
            (step η ρ he [] [] _ hl hs (fun _ h => nomatch h) trivial)))
    · exact step η ρ he xs ss _ hl hs hx hr
  -- a call reads its entry's code in the table, which represents what `ρ.δ` gives its key (`Code.Reads`)
  case call =>
    refine ⟨fun η ρ _ _ hs => ?_, fun η ρ xs ss ds _ _ hs hx hr => ?_⟩ <;>
      simp only [Tm.gen, Tm.den, Tm.argGen, Tm.argDen]
    · exact hs.1.2.1 _ _ _ _ [] [] [] (fun _ h => nomatch h) trivial
    · exact hs.1.2.1 _ _ _ _ xs ss ds hx hr
  -- a spine headed by neither a row nor a call is an error table
  all_goals refine ⟨fun η ρ he hl hs => ?_, fun η ρ xs ss ds _ _ _ _ _ => by unfold Tm.argGen; exact herr _ _⟩
  case alpha F h => subst h; simp only [Tm.gen, Tm.den]; exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.alpha_holds h hX
  all_goals simp only [Tm.GenHyp] at hl <;> simp only [Tm.gen, Tm.den]
  case val R =>
    refine GenK.val_sound _ fun h => ?_
    simp only [Bind.bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨_, h₁, h₂⟩ := h
    exact ⟨Vals.cellsOk_wf (ValsB.cellsOkK_ok h₁), Vals.cellsOk_wf (ValsB.cellsOkK_ok h₂)⟩
  case uni U => exact GenK.uni_sound _ fun h => Vals.cellsOk_wf (ValsB.cellsOkK_ok h)
  case zero => exact GenK.zero_sound
  case id => exact GenK.id_sound
  case top V ih => exact GenK.top_sound (code_of ((ih (by omega)).1 η ρ he hl hs)) (code_wf (gen_wf V η hs.2))
  case outl => exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.outl_holds h hX
  case pi R k hA hB => simpa only [Relation.eq_comp, Tm.den] using GenK.select_sound (t := .pi R k hA hB) rfl ρ GenK.id_sound GenK.id_wf
  case outr => exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.outr_holds h hX
  case comp R S ihR ihS =>
    exact Tm.compGen_sound ρ (fun s => s.GenHyp) S (code_of ((ihR (by omega)).1 η ρ he hl.1 hs))
      (code_wf (gen_wf R η hs.2)) (fun s hsz hP => ⟨code_of ((H z s (by rw [he] at hsz; omega)).1 η ρ he hP hs), code_wf (gen_wf s η hs.2)⟩)
      hl.2 fun _ _ h => h.2
  case conv R ih =>
    split
    · next hc => exact Tm.convInj_sound ρ hc
    · exact GenK.conv_sound (code_of ((ih (by omega)).1 η ρ he hl hs)) (code_wf (gen_wf R η hs.2))
  case meet R S ihR ihS =>
    exact GenK.meet_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_of ((ihS (by omega)).1 η ρ he hl.2 hs))
      (code_wf (gen_wf R η hs.2)) (code_wf (gen_wf S η hs.2))
  case join R S ihR ihS =>
    exact GenK.join_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_of ((ihS (by omega)).1 η ρ he hl.2 hs))
      (code_wf (gen_wf R η hs.2)) (code_wf (gen_wf S η hs.2))
  case diff R S ihR ihS =>
    exact GenK.diff_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_of ((ihS (by omega)).1 η ρ he hl.2 hs))
      (code_wf (gen_wf R η hs.2)) (code_wf (gen_wf S η hs.2))
  case rdiv R S U V ihR ihS ihU ihV =>
    exact GenK.rdiv_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_of ((ihS (by omega)).1 η ρ he hl.2.1 hs))
      (code_of ((ihU (by omega)).1 η ρ he hl.2.2.1 hs)) (code_of ((ihV (by omega)).1 η ρ he hl.2.2.2 hs))
      (code_wf (gen_wf R η hs.2)) (code_wf (gen_wf S η hs.2)) (code_wf (gen_wf U η hs.2)) (code_wf (gen_wf V η hs.2))
  case ldiv R S U V ihR ihS ihU ihV =>
    exact GenK.ldiv_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_of ((ihS (by omega)).1 η ρ he hl.2.1 hs))
      (code_of ((ihU (by omega)).1 η ρ he hl.2.2.1 hs)) (code_of ((ihV (by omega)).1 η ρ he hl.2.2.2 hs))
      (code_wf (gen_wf R η hs.2)) (code_wf (gen_wf S η hs.2)) (code_wf (gen_wf U η hs.2)) (code_wf (gen_wf V η hs.2))
  case pair R S ihR ihS =>
    exact GenK.pair_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_of ((ihS (by omega)).1 η ρ he hl.2 hs))
      (code_wf (gen_wf R η hs.2)) (code_wf (gen_wf S η hs.2))
  case fold R S ihR ihS =>
    exact GenK.fold_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_wf (gen_wf R η hs.2)) (code_of ((ihS (by omega)).1 η ρ he hl.2 hs))
      (code_wf (gen_wf S η hs.2))
  case foldr R S ihR ihS =>
    exact GenK.foldr_sound (code_of ((ihR (by omega)).1 η ρ he hl.1 hs)) (code_wf (gen_wf R η hs.2)) (code_of ((ihS (by omega)).1 η ρ he hl.2 hs))
      (code_wf (gen_wf S η hs.2))
  case lam R ih => exact GenK.lam_sound (code_of ((ih (by omega)).1 η ρ he hl hs)) (code_wf (gen_wf R η hs.2))
  case mem => exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.mem_holds h hX
  case inl => exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.inl_holds h hX
  case inr => exact GenK.ofVals_row_sound fun _ _ _ hX h => Tab.inr_holds h hX
  case var k => exact hs.1.1 k _ _
  case nu k S b ihS ihb =>
    exact GenK.nu_sound (code_of ((ihS (by omega)).1 η ρ he hl.2.1 hs)) (code_wf (gen_wf S η hs.2))
      (fun X wX => code_of ((ihb (by omega)).1 _ _ (by exact he) hl.2.2 (hs.bind k (hconst X) wX)))
      (fun X wX => code_wf (gen_wf b _ (hs.bind k (hconst X) wX).2)) fun _ _ h => Tm.den_mono hl.1 h
  case mu k w m b ih =>
    exact GenK.mu_sound (fun X wX => code_of ((ih (by omega)).1 _ _ (by exact he) hl.2 (hs.bind k (hconst X) wX)))
      (fun X wX => code_wf (gen_wf b _ (hs.bind k (hconst X) wX).2)) (fun _ _ h => Tm.den_mono hl.1 h)
      fun hlin X Y => Tm.den_linIn hlin _ X Y
  -- children `Tm.kids` reads in no shape: `Tm.gen`'s error table
  case hylo A' B' k w b ih =>
    have hc := Tm.genHyp_kids k A' b hl.2
    have hsz := Tm.sizeW_kids z k A' b
    -- the node-wise run: the error table where `Tm.kids` reads no shape, else `GenK.hylo`
    have node : ∀ {a : Rel A' B'}, (a = if (b.kids k A').isNone then .tab (.error s!"Tm.gen: {w} gives the hylo no children (Tm.kids)") else
        GenK.hylo A' B' w (((b.kids k A').getD .zero).code η) fun X => b.code (η.bind k (GenK.const A' B' (.ok X)))) →
        ∀ K, K.WF → a.Reps K (Core.Rel.mu fun X => den (ρ.bind k X) b) := by
      intro a ha; subst ha
      revert hc hsz
      cases hk : b.kids k A' with
      | none => intro _ _; simp only [Option.isNone_none, ↓reduceIte]; exact herr _ _
      | some c =>
        intro hc hsz
        simp only [Option.isNone_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte] at hc hsz ⊢
        exact GenK.hylo_sound ((H z c (by omega)).1 η ρ he hc hs |> code_of) (code_wf (gen_wf c η hs.2))
          (fun Y wY => code_of ((ih (by omega)).1 _ _ (by exact he) hl.2 (hs.bind k (hconst Y) wY)))
          (fun Y wY => code_wf (gen_wf b _ (hs.bind k (hconst Y) wY).2))
          (fun _ _ h => Tm.den_mono hl.1 h) (fun X Y a h => Tm.den_local k ρ X Y b c hk a h)
    -- the type functor `T(f)` (`Tm.treeMapOf?`): `GenK.treeMap`, its meaning the fold `T(Q)` (`Tm.treeMapGen_reps`)
    refine Tm.treeMapGen_reps hl.2 hs.1.2.2.2.2.1 hs.1.2.2.2.2.2
      (fun s hsb hg => ⟨code_of ((H z s (by rw [he] at hsb; omega)).1 η ρ he hg hs), code_wf (gen_wf s η hs.2)⟩) ?_
    -- a catamorphism on a 64-bit platform: `GenK.cata`, its meaning the slice fold (`cata_den_slice`), `node` its fallback
    cases hco : Tm.cataOf? η.D η.wf k A' B' b with
    | none => simp only [Tm.gen, hco]; exact node rfl
    | some p =>
      obtain ⟨F, e, h, hq⟩ := p
      simp only [Tm.gen, hco]
      by_cases hp : System.Platform.numBits = 64
      · rw [if_pos hp]
        subst e
        have hh : h.GenHyp := by
          obtain ⟨hb, -, -, -⟩ := (hq.2.2 : Tm.CataPeel η.D k F h b); exact (hb.genHyp hs.1.2.2.2.2.2 hl.2).2
        have hsz' : h.sizeW z ≤ n := by have := hq.1; rw [he] at this; omega
        exact GenK.cata_sound (H := h.den ρ) (fun K hK => code_of ((H z h hsz').1 η ρ he hh hs) K hK)
          (code_wf (gen_wf h η hs.2)) hp (node rfl) fun {n m lo up d S X} hX wX i hi hok y => by
            subst hX
            change _ ↔ Core.Rel.mu (fun X => den (ρ.bind k X) b) (Obj.treeOf F (sliceRows (o := false) lo up ⟨i, hi⟩ (Lang.PF.row S))) y
            rw [sliceRows_rowSlice]
            exact (cata_den_slice hco ρ hs.1.2.2.2.2.1 hok y).symm
      · rw [if_neg hp]; exact node rfl

/-- **`Tm.gen` is sound**: the code of every term represents its meaning in every context, given each fixed point's body
    positive (`Tm.GenHyp`), and an environment `η` that represents `ρ` and reads its table at `ρ.δ`;
    where the code is an error table (`Tm.hasCode` false) the run fails, which represents every meaning. -/
theorem Tm.gen_sound {A B : Obj} (t : Tm A B) :
    ∀ (η : Code) (ρ : Val), t.GenHyp → Sound η ρ → ∀ K, K.WF → (t.gen η).Reps K (t.den ρ) :=
  (Tm.gen_sound_spine t).1

/-- **A table that is `WF` is a `Wf` code that represents it** (`GenK.val_sound`'s case, without the literal's
    canonicalisation): `Rel.tab (.ok t)` is what `Expand.tabRel` binds an input's or a run-time definition's table to
    (`Expand.ioGo`), so this is `hb` of `Code.ofDefs_reps` for it. -/
theorem _root_.Rel.Rel.tab_input {A B : Obj} {t : Tab A B} (h : t.WF) :
    (∀ K, K.WF → (Rel.Rel.tab (.ok t) : Rel A B).Reps K (rep t)) ∧ (Rel.Rel.tab (.ok t) : Rel A B).Wf :=
  ⟨fun _ _ _ _ _ _ _ => Iff.rfl, h⟩

/-- **What a closed run computes** (`Table.ofRun`): a `Wf` code that represents `X` in every context runs in the empty
    context to a `WF` table that is `X`. `Table.ofRun x r` is `IO.ofExcept (r.runE {} …)` (its body is not visible
    here, so no theorem names the IO action): the table it returns is the `t` of `h`. -/
theorem _root_.Rel.Rel.runE_empty {A B : Obj} {r : Rel A B} {X : _root_.Rel A.El B.El} (hr : ∀ K, K.WF → r.Reps K X)
    (hw : r.Wf) {t : Tab A B} (h : r.runE {} = .ok t) : t.WF ∧ rep t = X :=
  ⟨hw.runE Known.wf_empty h, (GenK.agrees_empty ((GenK.reps_iff _ _ _).1 (hr {} Known.wf_empty) t h)).symm⟩

/-- A table bound to a variable of a run-time definition: its objects and the table (`Expand.ioGo`'s `σ`). -/
abbrev TabArg := (A : Obj) × (B : Obj) × Tab A B

/-! ### The program's table: each entry's code built once (`Defs.code`), sound at the table's meaning -/

/-- **Each entry's code represents its entry** (`Defs.code`): under a base `η` with no variable bound, whose filters and
    coreflexive readings mean what `δ` gives, whose table `δ` reads entry by entry (`Callee.Tab`) and whose bodies meet
    `Tm.GenHyp`, the code built for every part `ds` of `η.D` represents `δ` at each key and is `Wf`: a key `ds` lacks is
    the error table, an entry's code `Tm.gen_sound` of its body under the entries after it. -/
theorem Defs.code_sound (η : Code) (δ : Callee) (hv : ∀ k A B, η k A B = GenK.zero A B)
    (hr : (∀ c os A B g, η.fm c os A B = some g → FiltFn.Spec g (δ c os [] A B)) ∧
      (∀ c os B, η.cf c os B B = true → ∀ a b, δ c os [] B B a b → a = b) ∧ Callee.Tab δ η.D ∧
      ∀ e ∈ η.D, e.t.GenHyp) :
    ∀ ds : Defs, (∀ e ∈ ds, e ∈ η.D) → (Defs.code η ds).Reps δ ∧ (Defs.code η ds).Wf
  | [], _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ => by
      simp only [Defs.code_nil, CallCode.none]; exact (GenK.reps_iff _ _ _).2 fun t h => by simp [Rel.Rel.runE] at h,
    fun _ _ _ _ _ _ _ => trivial⟩
  | e :: ds, hs => by
    obtain ⟨hm, hmw⟩ := Defs.code_sound η δ hv hr ds fun e he => hs e (List.mem_cons_of_mem _ he)
    have he := hs e List.mem_cons_self
    -- the base with the entries after `e` as its calls: what `e`'s body is built under
    have hw : Code.Wf { η with cl := Defs.code η ds } :=
      ⟨fun k A B => by show (η k A B).Wf; rw [hv]; exact GenK.zero_wf, hmw⟩
    have hsd : Sound { η with cl := Defs.code η ds } (Val.empty δ) :=
      ⟨⟨fun k A B K hK => by show (η k A B).Reps K ⊥; rw [hv]; exact GenK.zero_sound K hK, hm, hr⟩, hw⟩
    rcases e with ⟨c', os', ks, A', B', t⟩
    have hg : t.GenHyp := hr.2.2.2 _ he
    refine ⟨fun c os A B xs ss bs hx hxr K hK => ?_, fun c os A B xs bs hx => ?_⟩ <;> simp only [Defs.code_cons] <;> split
    · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [hr.2.2.1 _ he ss]
      cases ks with
      | nil => exact Tm.code_of (Tm.gen_sound t _ (Val.empty δ) hg hsd) K hK
      | cons k ks => exact Tm.code_of (Tm.gen_sound t _ _ hg (Sound.args hsd (k :: ks) xs ss bs hx hxr)) K hK
    · exact hm c os A B xs ss bs hx hxr K hK
    · rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      cases ks with
      | nil => exact Tm.code_wf (Tm.gen_wf t _ hw)
      | cons k ks => exact Tm.code_wf (Tm.gen_wf t _ (Code.args_wf hw (k :: ks) xs bs hx))
    · exact hmw c os A B xs bs hx

/-- **The program's table is sound** (`Code.ofDefs`): it represents the empty context at the table's meaning
    (`Defs.den`, which reads each entry as its body: `Defs.den_get`), given every body meets `Tm.GenHyp`. -/
theorem Code.ofDefs_sound (D : Defs) (hw : Defs.wf D = true) (hg : ∀ e ∈ D, e.t.GenHyp) :
    Sound (Code.ofDefs D hw) (Val.empty (Defs.den D)) :=
  have hl := Defs.den_get hw
  have hc := Defs.code_sound (Code.base D hw) (Defs.den D) (fun _ _ _ => rfl)
    ⟨Defs.filt_spec hw hl, Defs.corefl_den hl, hl, hg⟩ D fun _ h => h
  ⟨⟨fun _ _ _ K hK => GenK.zero_sound K hK, hc.1, Defs.filt_spec hw hl, Defs.corefl_den hl, hl, hg⟩,
    fun _ _ _ => GenK.zero_wf, hc.2⟩

/-- **The compiled code represents the denotation** (what `n.proof.sound` states): under the program's table
    (`Code.ofDefs`), every term's code represents its meaning at the table's meaning (`Defs.den`), on every well-formed
    store: in the empty context; under any arguments bound at any variables `ks` (`Code.args`; `Expand.ioGo`), each a
    `Wf` code that represents its meaning; and under tables bound so (`Rel.Rel.tab_input`). For a table `Table.ofRun`
    returned, `t.WF` is `Rel.Rel.runE_empty`; for one read from a file it is the format of the file, which no Lean
    statement about the reader holds (they check schema, counts and symbols, not `Vals.WF`). -/
theorem Code.ofDefs_reps (D : Defs) (hw : Defs.wf D = true) (ts : List Res)
    (h : (∀ d ∈ ts, d.2.2.GenHyp) ∧ ∀ e ∈ D, e.t.GenHyp) :
    (∀ d ∈ ts, ∀ K, K.WF → (d.2.2.gen (Code.ofDefs D hw)).Reps K (d.2.2.den (Val.empty (Defs.den D)))) ∧
    (∀ d ∈ ts, ∀ (ks : List Nat) (bs : List ArgPair) (dm : List Bool),
      (∀ b ∈ bs, (∀ K, K.WF → b.2.2.1.Reps K b.2.2.2) ∧ b.2.2.1.Wf) → ∀ K, K.WF →
      (d.2.2.gen (Code.args (Code.ofDefs D hw) ks (bs.map fun b => ⟨b.1, b.2.1, b.2.2.1⟩) dm)).Reps K
        (d.2.2.den ⟨(Val.args ks (bs.map fun b => ⟨b.1, b.2.1, b.2.2.2⟩)).v, Defs.den D⟩)) ∧
    ∀ d ∈ ts, ∀ (ks : List Nat) (bs : List TabArg) (dm : List Bool), (∀ b ∈ bs, b.2.2.WF) → ∀ K, K.WF →
      (d.2.2.gen (Code.args (Code.ofDefs D hw) ks
        (bs.map fun b => ⟨b.1, b.2.1, (Rel.Rel.tab (.ok b.2.2) : Rel b.1 b.2.1)⟩) dm)).Reps K
        (d.2.2.den ⟨(Val.args ks (bs.map fun b => ⟨b.1, b.2.1, rep b.2.2⟩)).v, Defs.den D⟩) :=
  have hs := Code.ofDefs_sound D hw h.2
  have ha (d : Res) (hd : d ∈ ts) (ks : List Nat) (bs : List ArgPair) (dm : List Bool)
      (hb : ∀ b ∈ bs, (∀ K, K.WF → b.2.2.1.Reps K b.2.2.2) ∧ b.2.2.1.Wf) :=
    Tm.gen_sound d.2.2 _ _ (h.1 d hd) (Code.args_sound hs ks bs dm hb)
  ⟨fun d hd => Tm.gen_sound d.2.2 _ _ (h.1 d hd) hs, ha, fun d hd ks bs dm hb K hK => by
    have := ha d hd ks (bs.map fun b => ⟨b.1, b.2.1, Rel.Rel.tab (.ok b.2.2), rep b.2.2⟩) dm
      (fun c hc => by obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hc; exact Rel.Rel.tab_input (hb b hb')) K hK
    simpa only [List.map_map, Function.comp_def] using this⟩

end Rel.Lang
