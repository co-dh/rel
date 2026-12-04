module

public import Rel.Lang.PlanSoundHylo

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep

/-- The row-arm premises for assembling the soundness proof of a term. -/
def RowsSound : Prop := ∀ r, RowSound r

/-- The whole-term induction with the literal, universe and hylo arms supplied. -/
theorem nodeSound (hRows : RowsSound) (hTag : TagOff) (h64 : System.Platform.numBits = 64)
    {A B : Obj} (t : Tm A B) : NodeSound t := by
  have h63 : (2 ^ 63 : USize).toNat = 2 ^ 63 := by
    have hp (n : Nat) : (2 : USize) ^ n = USize.ofNat (2 ^ n) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [USize.pow_succ, ih, Nat.pow_succ, USize.ofNat_mul]; rfl
    rw [hp, USize.toNat_ofNat_of_lt']
    rw [USize.size, h64]
    decide
  have hbits : Tab.bitsMax < 2 ^ 32 := by decide
  exact nodeSound_of_arms (fun R => nodeSound_val R h63) (fun U => nodeSound_uni U h63)
    hTag.catOff h63 hTag h64 hbits hRows (fun k w b ih => nodeSound_hylo k w b ih hTag h63 h64 hbits) t

private theorem sems_spec (abi : String → Option Kernel) (F : Array Fun) :
    (sems abi F).size = F.size ∧ FEnv abi (sems abi F) F := by
  have go (n : Nat) (G : Array Fun) (hG : G.size = n) :
      (sems abi G).size = n ∧ FEnv abi (sems abi G) G := by
    induction n generalizing G with
    | zero =>
      have : G = #[] := Array.size_eq_zero_iff.mp hG
      subst G
      exact ⟨rfl, by simp [FEnv]⟩
    | succ n ih =>
      obtain ⟨F, f, rfl⟩ := Array.exists_push_of_size_eq_add_one hG
      have hn : F.size = n := by simpa using hG
      obtain ⟨hs, hEnv⟩ := ih F hn
      have he : sems abi (F.push f) = (sems abi F).push (f.sem abi (sems abi F)) := by
        simp [sems]
      refine ⟨by rw [he, Array.size_push, hs], fun i hi => ?_⟩
      rw [he]
      by_cases h : i < F.size
      · rw [Array.getElem?_push_lt (by omega), Array.getElem_push_lt h, Array.extract_push_of_le (by omega)]
        simpa only [Array.getElem?_eq_getElem (show i < (sems abi F).size by omega)] using hEnv i h
      · have e : i = F.size := by simp at hi; omega
        subst i
        have hsize : F.size = (sems abi F).size := hn.trans hs.symm
        have hget := Array.getElem?_push_size (xs := sems abi F) (x := f.sem abi (sems abi F))
        rw [← hsize] at hget
        rw [hget, Array.getElem_push_eq, Array.extract_push_of_le (by omega), Array.extract_eq_self_of_le (by omega)]
  exact go F.size F rfl

/-- The interpreter uses exactly the function meanings required by `Builds`. -/
theorem sems_fEnv (abi : String → Option Kernel) (F : Array Fun) : FEnv abi (sems abi F) F :=
  (sems_spec abi F).2

private theorem emptyOrdered : Ordered (#[] : Array Fun) := by simp [Ordered]

/-- At the empty context, a successful table recipe gives a well-formed table of the full denotation.
    The plan block answers the raw table registers before `ofTm` flattens them for the output edge. -/
theorem tabB_sound_top {A B : Obj} {t : Tm A B} {Γ : Slots} {ρ : Rel.Lang.Val}
    {T : Known A B → Except String (Tab A B)} {X : Tab A B}
    (hBld : BldSound Γ #[] (PlanOk [] (fun _ _ _ _ => True) · t) (fun D => tabB [] D t) (t.den ρ) T)
    (hOk : PlanOk [] (fun _ _ _ _ => True) .none t) (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) (hX : T {} = .ok X) :
    X.WF ∧ (∀ x y, X.Holds x y ↔ t.den ρ x y) ∧
    ∃ W is n fs gs, (tabB [] {} t).run (#[], 0, #[], #[], fun _ => pure none) =
        .ok (W, is, n, fs, gs, fun _ => pure none) ∧ ColsOf A W.key ∧ ColsOf B W.val ∧
      ∀ runtimeGlobals ws, Env abiOf (sems abiOf fs) runtimeGlobals (fs, gs) →
        ∃ rs, runB abiOf (sems abiOf fs) runtimeGlobals is.toList #[] ws = .ok (rs, ws) ∧ TabHolds W X rs := by
  classical
  let shaped (W : TabB) := ColsOf A W.key ∧ ColsOf B W.val
  obtain ⟨hw, hrep, hb⟩ := bldSound_top hBld hOk hA hB hX
  obtain ⟨fg', h⟩ := hb (rs := #[]) (fg := (#[], #[])) (kk := answerRegs shaped)
    (out := (tabVals X).toArray) (fun h => h) emptyOrdered (.nil _)
    (fun fg2 W ys _ _ _ hk hv hW => ⟨fg2, Builds.answerRegs (P := shaped) ⟨hk, hv⟩
      (by simp [tabsRegs_eq]) (fun _ => reads_of hW)⟩)
  obtain ⟨is, rs, result, hrun, hsem, hread⟩ := h.2.2 #[]
  rw [StateT.run_bind] at hrun
  obtain ⟨⟨W, st⟩, hW, hresult⟩ := bind_ok hrun
  have hs : shaped W := by
    by_cases hs : shaped W
    · exact hs
    · rw [answerRegs, if_neg hs] at hresult
      cases hresult
  simp only [answerRegs, if_pos hs, tabsRegs_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    pure_bind, StateT.run_pure, Array.empty_append] at hresult
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hresult)
  refine ⟨hw, fun x y => Iff.of_eq (congrFun (congrFun hrep x) y),
    W, is, rs.size, fg'.1, fg'.2, hW, hs.1, hs.2, fun runtimeGlobals ws hEnv => ⟨rs, ?_, ?_⟩⟩
  · simpa only [Array.empty_append] using hsem _ runtimeGlobals hEnv ws
  · simpa only [TabHolds, List.toList_toArray, Array.empty_append] using holds_of_reg (hread "")

private abbrev BuildState := Array Instr × Nat × Array Fun × Array Fun × Pre

/-- A builder appends main instructions and leaves its function and global tables alone. -/
private def AppendsCode {α : Type} (b : Bld α) : Prop :=
  ∀ {is n fg x is' n' fg'}, b.run (is, n, fg) = .ok (x, is', n', fg') →
    fg' = fg ∧ ∃ tail, is' = is ++ tail

private theorem AppendsCode.pure {α : Type} (a : α) : AppendsCode (Pure.pure a : Bld α) := by
  intro is n fg x is' n' fg' h
  cases h
  exact ⟨rfl, #[], by simp⟩

private theorem AppendsCode.throw {α : Type} (e : String) : AppendsCode (throw e : Bld α) := by
  intro is n fg x is' n' fg' h
  cases h

private theorem AppendsCode.bind {α β : Type} {b : Bld α} {k : α → Bld β}
    (hb : AppendsCode b) (hk : ∀ a, AppendsCode (k a)) : AppendsCode (b >>= k) := by
  intro is n fg x is' n' fg' h
  rw [StateT.run_bind] at h
  obtain ⟨⟨y, mi, mn, mf⟩, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, xs, rfl⟩ := hb h1
  obtain ⟨rfl, ys, rfl⟩ := hk y h2
  exact ⟨rfl, xs ++ ys, Array.append_assoc⟩

private theorem AppendsCode.emit (i : Instr) (k : Nat) : AppendsCode (emit i k) := by
  intro is n fg x is' n' fg' h
  cases h
  exact ⟨rfl, #[i], Array.push_eq_append⟩

private theorem AppendsCode.emit1 (i : Instr) : AppendsCode (emit1 i) := by
  intro is n fg x is' n' fg' h
  cases h
  exact ⟨rfl, #[i], Array.push_eq_append⟩

private theorem AppendsCode.block {b : Bld (Array Nat)} (hb : AppendsCode b) : AppendsCode (block b) := by
  intro is n fg x is' n' fg' h
  obtain ⟨fs, gs, pre⟩ := fg
  cases hB : b.run (#[], n, fs, gs, pre) with
  | error e => rw [block_err hB] at h; cases h
  | ok p =>
    obtain ⟨r, js, m, F, G, Q⟩ := p
    rw [block_ok hB] at h
    cases h
    exact ⟨(hb hB).1, #[], by simp⟩

private theorem AppendsCode.ite {c : Nat} {t e : Bld (Array Nat)}
    (ht : AppendsCode t) (he : AppendsCode e) : AppendsCode (Plan.ite c t e) := by
  unfold Plan.ite
  refine AppendsCode.bind (AppendsCode.block ht) fun _ => AppendsCode.bind (AppendsCode.block he) fun ⟨_, _⟩ => ?_
  dsimp only
  split
  · exact AppendsCode.bind (AppendsCode.pure _) fun _ => AppendsCode.emit _ _
  · exact AppendsCode.bind (AppendsCode.throw _) fun _ => AppendsCode.emit _ _

private theorem AppendsCode.foldlM {α β : Type} {f : β → α → Bld β}
    (hf : ∀ b a, AppendsCode (f b a)) (l : List α) (a : β) : AppendsCode (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact AppendsCode.pure _
  | cons x l ih => exact AppendsCode.bind (hf a x) ih

private theorem AppendsCode.call1 (k : Kernel) (as : Array Nat) : AppendsCode (call1 k as) := by
  unfold Plan.call1
  split
  · exact AppendsCode.bind (AppendsCode.pure _) fun _ => AppendsCode.emit1 _
  · exact AppendsCode.bind (AppendsCode.throw _) fun _ => AppendsCode.emit1 _

private theorem AppendsCode.listB (l : List Nat) : AppendsCode (listB l) := by
  unfold Plan.listB
  refine AppendsCode.bind (AppendsCode.emit1 _) fun z => ?_
  induction l generalizing z with
  | nil => exact AppendsCode.pure _
  | cons x l ih => rw [List.foldrM_cons]; exact AppendsCode.bind (ih z) fun _ => AppendsCode.emit1 _

private theorem AppendsCode.call (sym : String) (args : Array Nat) (k : Nat) :
    AppendsCode (Plan.call sym args k) := AppendsCode.emit _ _
private theorem AppendsCode.isTagB (r tag : Nat) : AppendsCode (Plan.isTagB r tag) := AppendsCode.emit1 _
private theorem AppendsCode.projB (r tag i : Nat) (ty : Ty) :
    AppendsCode (Plan.projB r tag i ty) := AppendsCode.emit1 _

private theorem AppendsCode.lit (v : Val) : AppendsCode (Plan.lit v) := AppendsCode.emit1 _
private theorem AppendsCode.ctorB (tag : Nat) (o s : Array Nat) : AppendsCode (Plan.ctorB tag o s) :=
  AppendsCode.emit1 _
private theorem AppendsCode.nth (rs : Array Nat) (i : Nat) (who : String) : AppendsCode (Plan.nth rs i who) := by
  unfold Plan.nth
  split
  · exact AppendsCode.pure _
  · exact AppendsCode.throw _

local macro "append_code" : tactic => `(tactic| repeat (first
    | with_reducible apply AppendsCode.pure
    | with_reducible apply AppendsCode.throw
    | with_reducible apply AppendsCode.ite
    | with_reducible apply AppendsCode.lit
    | with_reducible apply AppendsCode.ctorB
    | with_reducible apply AppendsCode.nth
    | with_reducible apply AppendsCode.call1
    | with_reducible apply AppendsCode.call
    | with_reducible apply AppendsCode.listB
    | with_reducible apply AppendsCode.emit1
    | with_reducible apply AppendsCode.emit
    | with_reducible refine AppendsCode.bind ?_ (fun _ => ?_)))

private theorem AppendsCode.colRegs (t : QAtomicType) (k : UInt8) (n : Nat) (bs : Array Nat) :
    AppendsCode (colRegs t k n bs) := by
  unfold Plan.colRegs
  refine AppendsCode.bind (AppendsCode.lit _) fun z => ?_
  rw [← Array.foldlM_toList]
  refine AppendsCode.bind (AppendsCode.foldlM (fun _ _ => AppendsCode.call1 _ _) bs.toList z) fun _ => ?_
  append_code

private theorem AppendsCode.encRegs (t : QAtomicType) (n e : Nat) : AppendsCode (encRegs t n e) := by
  unfold Plan.encRegs
  dsimp only
  split
  · rename_i kind _ _
    have hMap (a b : Nat) : AppendsCode (mapB .add n a b) := by
      unfold mapB srcB Plan.callK
      append_code
    have hWords : AppendsCode (wordsB n 0) := by
      unfold wordsB constB
      append_code
    have hElse : AppendsCode (do Pure.pure #[← mapB .add n e (← wordsB n 0)]) :=
      AppendsCode.bind hWords fun z => AppendsCode.bind (hMap e z) fun _ => AppendsCode.pure _
    apply AppendsCode.bind (AppendsCode.isTagB _ _)
    intro c
    refine AppendsCode.bind (AppendsCode.ite (c := c) (AppendsCode.pure #[e]) hElse) ?_
    intro rs
    refine AppendsCode.bind (AppendsCode.nth rs 0 "if") ?_
    intro v
    refine AppendsCode.bind (AppendsCode.projB _ _ _ _) ?_
    intro a
    refine AppendsCode.bind (AppendsCode.projB _ _ _ _) ?_
    intro b
    exact AppendsCode.bind (AppendsCode.colRegs t kind n #[a, b]) fun _ => AppendsCode.pure _
  · exact AppendsCode.throw _

mutual
private theorem AppendsCode.flatB (n : Nat) (cs : Cols) (pos : String → Bool) :
    AppendsCode (flatB n cs pos) := by
  cases cs with
  | nil => rw [Plan.flatB]; exact AppendsCode.pure _
  | cons c cs =>
    rw [Plan.flatB]
    exact AppendsCode.bind (AppendsCode.flatC n c pos) fun _ => AppendsCode.bind (AppendsCode.flatB n cs pos) fun _ => AppendsCode.pure _
private theorem AppendsCode.flatC (n : Nat) (c : Col) (pos : String → Bool) :
    AppendsCode (flatC n c pos) := by
  cases c with
  | atom p t e =>
    rw [Plan.flatC]
    split
    · exact AppendsCode.pure _
    · exact AppendsCode.bind (AppendsCode.encRegs t n e) fun _ => AppendsCode.pure _
  | arr _ m lo hi cs =>
    rw [Plan.flatC]
    exact AppendsCode.bind (AppendsCode.encRegs _ n lo) fun _ => AppendsCode.bind (AppendsCode.encRegs _ n hi) fun _ =>
      AppendsCode.bind (AppendsCode.flatB m cs pos) fun _ => AppendsCode.pure _
  | sum _ tag lhs rhs =>
    rw [Plan.flatC]
    exact AppendsCode.bind (AppendsCode.encRegs _ n tag) fun _ => AppendsCode.bind (AppendsCode.flatB n lhs pos) fun _ =>
      AppendsCode.bind (AppendsCode.flatB n rhs pos) fun _ => AppendsCode.pure _
end

private theorem sidesOf_count {W : TabB} {s : Sides} {st st' : BuildState}
    (h : (sidesOf W).run st = .ok (s, st')) : s.n = W.n := by
  unfold sidesOf at h
  rw [StateT.run_bind] at h
  obtain ⟨⟨k, st1⟩, _, h⟩ := bind_ok h
  rw [StateT.run_bind] at h
  obtain ⟨⟨v, st2⟩, _, h⟩ := bind_ok h
  cases h
  rfl

private theorem AppendsCode.sidesOf (W : TabB) : AppendsCode (sidesOf W) :=
  AppendsCode.bind (AppendsCode.flatB _ _ _) fun _ => AppendsCode.bind (AppendsCode.flatB _ _ _) fun _ => AppendsCode.pure _

private theorem colRegs_size {t : QAtomicType} {kind : UInt8} {n : Nat} {parts result : Array Nat}
    {st st' : BuildState} (h : (colRegs t kind n parts).run st = .ok (result, st')) :
    result.size = Side.enc := by
  unfold colRegs at h
  simp only [StateT.run_bind] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  cases h
  rfl

private theorem encRegs_size {t : QAtomicType} {n e : Nat} {result : Array Nat} {st st' : BuildState}
    (h : (encRegs t n e).run st = .ok (result, st')) : result.size = Side.payloadCount := by
  unfold encRegs at h
  dsimp only at h
  split at h
  · simp only [StateT.run_bind] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨_, _⟩, hc, h⟩ := bind_ok h
    cases h
    simp only [Array.size_push, Side.payloadCount, colRegs_size hc]
  · cases h

/-- The `arr one` column's flattened bounds retain the original payload count register. -/
theorem colsOf_arr_one_of_flatC {p : String} {n m lo hi : Nat} {pos : String → Bool} {s : Side} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    (h : (flatC n (.arr p m lo hi []) pos).run st = .ok (s, st')) :
    ∃ lo' hi', colsOf (.arr .one) s p = pure [.arr p m lo' hi' []] := by
  rw [flatC, flatB] at h
  simp only [pure_bind, StateT.run_bind] at h
  obtain ⟨⟨ls, t⟩, hl, h⟩ := bind_ok h
  obtain ⟨⟨hs, _⟩, hh, h⟩ := bind_ok h
  cases h
  have hls := encRegs_size hl
  have hhs := encRegs_size hh
  have hli : Side.enc < ls.size := by simp [Side.payloadCount] at hls; omega
  have hhi : Side.enc < hs.size := by simp [Side.payloadCount] at hhs; omega
  have hne : p ++ ".hi" ≠ p ++ ".lo" := by
    intro he
    have hb := congrArg String.toByteArray he
    simp only [String.toByteArray_append, ByteArray.append_right_inj] at hb
    have hd := congrArg (fun b : ByteArray => b.data[1]?) hb
    change some (104 : UInt8) = some 108 at hd
    cases hd
  have hp : (ls.push m)[Side.payloadCount]? = some m := by
    rw [← hls, Array.getElem?_push_size]
  have hneq : (p ++ ".hi" == p ++ ".lo") = false := by
    simpa using hne
  refine ⟨ls[Side.enc], hs[Side.enc], ?_⟩
  simp [colsOf, objCols, objLeaves, List.lookup_cons, hneq, hp, HOrElse.hOrElse, OrElse.orElse,
    Array.getElem?_push_lt hli, Array.getElem?_eq_getElem hhi]

/-- `sideArg` reads back a table of type `1 ⟶ arr 1` with the same table and payload count registers. -/
theorem sideArg_arr_one {n m lo hi : Nat} {s : Sides} {D : Dom} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    (h : (sidesOf ⟨n, [], [.arr "" m lo hi []]⟩).run st = .ok (s, st')) :
    ∃ lo' hi', sideArg s .one (.arr .one) D = pure ⟨n, [], [.arr "" m lo' hi' []]⟩ := by
  have hFlat : flatB n [.arr "" m lo hi []] = flatC n (.arr "" m lo hi []) := by
    simp only [flatB, pure_bind, List.append_nil, bind_pure]
  have hEmpty : flatB n [] = pure [] := by rw [flatB]
  simp only [sidesOf, hFlat, hEmpty, pure_bind, StateT.run_bind] at h
  obtain ⟨⟨flat, _⟩, hf, h⟩ := bind_ok h
  cases h
  obtain ⟨lo', hi', hr⟩ := colsOf_arr_one_of_flatC hf
  exact ⟨lo', hi', by simp only [sideArg, colsOf.eq_6, hr, pure_bind]⟩

/-- The raw table that produced the returned `Sides` still holds its values in the final registers. -/
def OfTmHolds {A B : Obj} (t : Tm A B) (s : Sides) (st : Array Instr × Nat × Array Fun × Array Fun × Pre)
    (X : Tab A B) (rs : Array Val) : Prop :=
  ∃ (W : TabB) (body : Array Instr) (n : Nat),
    (tabB [] {} t).run (#[], 0, #[], #[], fun _ => pure none) =
      .ok (W, body, n, st.2.2.1, st.2.2.2.1, fun _ => pure none) ∧
    (sidesOf W).run (body, n, st.2.2.1, st.2.2.2.1, fun _ => pure none) = .ok (s, st) ∧
    s.n = W.n ∧ ColsOf A W.key ∧ ColsOf B W.val ∧ TabHolds W X rs

/-- The result of `ofTm` on a closed definition comes from flattening the columns of its raw table block.
    If the table recipe succeeds, that block holds a well-formed table of the denotation. -/
theorem ofTm_sound {A B : Obj} {t : Tm A B} {Γ : Slots} {ρ : Rel.Lang.Val}
    {T : Known A B → Except String (Tab A B)} {X : Tab A B}
    (hBld : BldSound Γ #[] (PlanOk [] (fun _ _ _ _ => True) · t) (fun D => tabB [] D t) (t.den ρ) T)
    (hOk : PlanOk [] (fun _ _ _ _ => True) .none t) (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) (hX : T {} = .ok X)
    {s : Sides} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre}
    (hBuild : (ofTm [] t).run (#[], 0, #[], #[], fun _ => pure none) = .ok (s, is, n, fs, gs, pre)) :
    X.WF ∧ (∀ x y, X.Holds x y ↔ t.den ρ x y) ∧
    ∃ W body tail m, is = body ++ tail ∧
      (tabB [] {} t).run (#[], 0, #[], #[], fun _ => pure none) =
        .ok (W, body, m, fs, gs, fun _ => pure none) ∧
      (sidesOf W).run (body, m, fs, gs, fun _ => pure none) = .ok (s, is, n, fs, gs, pre) ∧
      s.n = W.n ∧ ColsOf A W.key ∧ ColsOf B W.val ∧
      ∀ runtimeGlobals ws, Env abiOf (sems abiOf fs) runtimeGlobals (fs, gs) →
        ∃ rs, runB abiOf (sems abiOf fs) runtimeGlobals body.toList #[] ws = .ok (rs, ws) ∧ TabHolds W X rs := by
  have he : ofTm [] t = tabB [] {} t >>= fun W => sidesOf W := by
    cases t <;> try rfl
    case var k =>
      rw [PlanOk] at hOk
      exact absurd hOk.1 (by simp)
  obtain ⟨hw, hrep, W, body, m, F, G, hRaw, hKey, hVal, hRun⟩ := tabB_sound_top hBld hOk hA hB hX
  rw [he, StateT.run_bind, hRaw] at hBuild
  obtain ⟨hF, tail, hIs⟩ := AppendsCode.sidesOf W hBuild
  obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj hF
  exact ⟨hw, hrep, W, body, tail, m, hIs, hRaw, hBuild, sidesOf_count hBuild, hKey, hVal, hRun⟩

private theorem runI_extends {abi : String → Option Kernel} {fs : Array Sem} {gs : Array (Array Val)}
    {i : Instr} {rs out : Array Val} {ws writes : Writes}
    (h : runI abi fs gs i rs ws = .ok (out, writes)) : Extends rs out := by
  cases i <;> simp only [runI] at h
  all_goals
    repeat (first
      | solve | change Except.error _ = _ at h; cases h
      | solve | cases h; first | exact fun e => e | exact fun e => get_app e | exact fun e => get_push e
      | obtain ⟨_, _, h⟩ := bind_ok h
      | split at h)

private theorem runB_extends {abi : String → Option Kernel} {fs : Array Sem} {gs : Array (Array Val)}
    {is : List Instr} {rs out : Array Val} {ws writes : Writes}
    (h : runB abi fs gs is rs ws = .ok (out, writes)) : Extends rs out := by
  induction is generalizing rs ws with
  | nil =>
    simp only [runB] at h
    cases h
    exact fun e => e
  | cons i is ih =>
    simp only [runB] at h
    obtain ⟨⟨mid, wm⟩, hi, h⟩ := bind_ok h
    exact fun e => ih h (runI_extends hi e)

/-- `Bld.plan` packages exactly the state left by a successful `ofTm` build. -/
theorem ofTm_plan_of_run {A B : Obj} {t : Tm A B} {s : Sides} {is : Array Instr} {n : Nat}
    {fs gs : Array Fun} {pre : Pre}
    (h : (ofTm [] t).run (#[], 0, #[], #[], fun _ => pure none) = .ok (s, is, n, fs, gs, pre)) :
    Bld.plan (do let _ ← ofTm [] t; pure ()) = .ok (Plan.mk fs gs is.toList []) := by
  have hb : (do let _ ← ofTm [] t; pure () : Bld Unit).run (#[], 0, #[], #[], fun _ => pure none) =
      .ok ((), is, n, fs, gs, pre) := by
    rw [StateT.run_bind, h]
    rfl
  unfold Bld.plan
  rw [hb]
  rfl

/-- Compute the globals in the same order as `Plan.run`, carrying the pending writes. -/
def runGlobals (abi : String → Option Kernel) (fs : Array Sem) (gs : Array Fun) :
    Except String (Array (Array Val) × Writes) :=
  gs.foldlM (fun (globals, ws) g => do
    let (v, ws) ← g.sem abi fs globals #[] ws
    pure (globals.push v, ws)) (#[], #[])


/-- The write log is an accumulator. A successful run appends the same writes from every initial log. -/
private structure CarriesWrites {α : Type} (f : Writes → Except String (α × Writes)) : Prop where
  replay : ∀ {ws v ws'}, f ws = .ok (v, ws') →
    ∃ extra, ws' = ws ++ extra ∧ ∀ start, f start = .ok (v, start ++ extra)

private theorem CarriesWrites.pure {α : Type} (v : α) :
    CarriesWrites (fun ws => Pure.pure (v, ws)) := by
  constructor
  intro ws out ws' h
  cases h
  exact ⟨#[], by simp, fun _ => by simp; rfl⟩

private theorem CarriesWrites.push {α : Type} (v : α) (entry : String × Array Val) :
    CarriesWrites (fun ws => Pure.pure (v, ws.push entry)) := by
  constructor
  intro ws out ws' h
  cases h
  exact ⟨#[entry], Array.push_eq_append, fun _ => by rw [← Array.push_eq_append]; rfl⟩

private theorem CarriesWrites.throw {α : Type} (msg : String) :
    CarriesWrites (α := α) (fun _ => throw msg) := by
  constructor
  intro ws v ws' h
  cases h

private theorem CarriesWrites.const {α β : Type} {a : Except String α}
    {k : α → Writes → Except String (β × Writes)} (hk : ∀ v, CarriesWrites (k v)) :
    CarriesWrites (fun ws => a >>= fun v => k v ws) := by
  constructor
  intro ws v ws' h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨extra, he, hRun⟩ := (hk x).replay h
  exact ⟨extra, he, fun p => by simp only [hx, ok_bind]; exact hRun p⟩

private theorem CarriesWrites.bind {α β : Type} {f : Writes → Except String (α × Writes)}
    {k : α × Writes → Except String (β × Writes)}
    (hf : CarriesWrites f) (hk : ∀ v, CarriesWrites (fun ws => k (v, ws))) :
    CarriesWrites (fun ws => f ws >>= k) := by
  constructor
  intro ws v ws' h
  obtain ⟨⟨x, mid⟩, h1, h2⟩ := bind_ok h
  obtain ⟨first, rfl, hf⟩ := hf.replay h1
  obtain ⟨last, rfl, hk⟩ := (hk x).replay h2
  refine ⟨first ++ last, Array.append_assoc, fun p => ?_⟩
  simp only [hf, ok_bind]
  simpa [Array.append_assoc] using hk (p ++ first)

local macro "carry_writes" : tactic => `(tactic| repeat (first
    | exact CarriesWrites.pure _
    | exact CarriesWrites.push _ _
    | exact CarriesWrites.throw _
    | with_reducible (apply CarriesWrites.const; intro _)
    | split))

private theorem rounds_carriesWrites {step : Array Val → Writes → Except String (Array Val × Writes)}
    (hs : ∀ s, CarriesWrites (step s)) (out : Array Nat) (done : Nat) (msg : String) (n : Nat) (s : Array Val) :
    CarriesWrites (rounds step out done msg n s) := by
  induction n generalizing s with
  | zero => exact CarriesWrites.throw msg
  | succ n ih =>
    simp only [rounds]
    apply CarriesWrites.bind (hs s)
    intro r
    dsimp only
    carry_writes
    all_goals first | exact ih _ | exact CarriesWrites.throw _

/-- Functions in the interpreter's environment carry the write log without reading it. -/
private def FunsCarryWrites (fs : Array Sem) : Prop :=
  ∀ (i : Nat) (g : Sem), fs[i]? = some g → ∀ gs args, CarriesWrites (g gs args)

mutual
private theorem runB_carriesWrites {abi : String → Option Kernel} {fs : Array Sem} (hf : FunsCarryWrites fs)
    (gs : Array (Array Val)) : ∀ (is : List Instr) (rs : Array Val), CarriesWrites (runB abi fs gs is rs)
  | [], rs => CarriesWrites.pure rs
  | i :: is, rs => by
    simp only [runB]
    exact CarriesWrites.bind (runI_carriesWrites hf gs i rs) (fun r => runB_carriesWrites hf gs is r)

private theorem runI_carriesWrites {abi : String → Option Kernel} {fs : Array Sem} (hf : FunsCarryWrites fs)
    (gs : Array (Array Val)) : ∀ (i : Instr) (rs : Array Val), CarriesWrites (runI abi fs gs i rs)
  | .apply f as, rs => by
    simp only [runI]
    cases hg : fs[f]? with
    | none => exact CarriesWrites.throw _
    | some g =>
      apply CarriesWrites.const (a := as.mapM (reg rs s!"apply f{f}"))
      intro args
      exact CarriesWrites.bind (hf f g hg gs args) fun a => CarriesWrites.pure (rs ++ a)
  | .ite c t rt e re, rs => by
    simp only [runI]
    apply CarriesWrites.const (a := reg rs "if" c)
    intro v
    cases v <;> try exact CarriesWrites.throw _
    rename_i bit
    cases bit
    · refine CarriesWrites.bind (runB_carriesWrites hf gs e rs) fun prior => ?_
      exact CarriesWrites.const (a := re.mapM (reg prior "else")) fun a => CarriesWrites.pure (rs ++ a)
    · refine CarriesWrites.bind (runB_carriesWrites hf gs t rs) fun prior => ?_
      exact CarriesWrites.const (a := rt.mapM (reg prior "then")) fun a => CarriesWrites.pure (rs ++ a)
  | .loop k init body out done msg, rs => by
    simp only [runI]
    apply CarriesWrites.const (a := reg rs "loop" k)
    intro v
    cases v <;> try exact CarriesWrites.throw _
    apply CarriesWrites.const (a := init.mapM (reg rs "loop"))
    intro s
    exact CarriesWrites.bind
      (rounds_carriesWrites (fun s => runB_carriesWrites hf gs body (rs ++ s)) out done msg _ s)
      fun a => CarriesWrites.pure (rs ++ a)
  | .lit _, rs | .call .., rs | .readOpt .., rs | .fail .., rs | .global _, rs
  | .ctor .., rs | .proj .., rs | .isTag .., rs | .sproj .., rs | .part .., rs => by
    simp only [runI]
    carry_writes
end

private theorem Fun.sem_carriesWrites {abi : String → Option Kernel} {fs : Array Sem}
    (hf : FunsCarryWrites fs) (f : Fun) (gs : Array (Array Val)) (args : Array Val) :
    CarriesWrites (f.sem abi fs gs args) := by
  unfold Fun.sem
  apply CarriesWrites.bind (runB_carriesWrites hf gs f.body args)
  intro v
  apply CarriesWrites.const
  intro result
  exact CarriesWrites.pure result

private theorem FEnv.carriesWrites {abi : String → Option Kernel} {fs : Array Sem} {F : Array Fun}
    (hF : FEnv abi fs F) (hSize : fs.size = F.size) : FunsCarryWrites fs := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro g hg
    have hi : i < F.size := by
      apply Classical.byContradiction
      intro hn
      rw [Array.getElem?_eq_none (by omega)] at hg
      cases hg
    rw [hF i hi] at hg
    cases hg
    exact Fun.sem_carriesWrites (fun j f hj => by
      rw [Array.getElem?_extract] at hj
      split at hj
      · rename_i hji
        simp only [Nat.zero_add] at hj hji
        exact ih j (by omega) f hj
      · cases hj) _

private theorem sems_carriesWrites (abi : String → Option Kernel) (F : Array Fun) :
    FunsCarryWrites (sems abi F) :=
  (sems_fEnv abi F).carriesWrites (sems_spec abi F).1

/-- A successful global fold with an empty write log gives an environment for the main block. -/
theorem runGlobals_env {abi : String → Option Kernel} {F G : Array Fun} {globals : Array (Array Val)}
    (h : runGlobals abi (sems abi F) G = .ok (globals, #[])) : Env abi (sems abi F) globals (F, G) := by
  have hfs := sems_fEnv abi F
  have carry := sems_carriesWrites abi F
  suffices aux : ∀ n (G : Array Fun) (globals : Array (Array Val)), G.size = n →
      runGlobals abi (sems abi F) G = .ok (globals, #[]) →
        globals.size = n ∧ Env abi (sems abi F) globals (F, G) from (aux _ _ _ rfl h).2
  intro n
  induction n with
  | zero =>
    intro G globals hG hg
    have : G = #[] := Array.size_eq_zero_iff.mp hG
    subst G
    cases hg
    exact ⟨rfl, hfs, by simp⟩
  | succ n ih =>
    intro G globals hG hg
    obtain ⟨G, g, rfl⟩ := Array.exists_push_of_size_eq_add_one hG
    have hGn : G.size = n := by simpa using hG
    unfold runGlobals at hg
    rw [Array.foldlM_push] at hg
    obtain ⟨⟨prior, ws⟩, hPrior, hg⟩ := bind_ok hg
    obtain ⟨⟨v, writes⟩, hOne, hg⟩ := bind_ok hg
    change Except.ok (prior.push v, writes) = .ok (globals, #[]) at hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hg)
    obtain ⟨extra, hEmpty, hRun⟩ := (Fun.sem_carriesWrites carry _ _ _).replay hOne
    obtain ⟨hWs, hExtra⟩ := Array.append_eq_empty_iff.mp hEmpty.symm
    subst ws extra
    obtain ⟨hSize, hEnv⟩ := ih G prior hGn hPrior
    refine ⟨by simp [hSize], hfs, fun i hi hres => ?_⟩
    change i < (G.push g).size at hi
    by_cases h : i < G.size
    · rw [Array.getElem_push_lt h] at hres
      obtain ⟨out, hout, fs', hfs', hsem⟩ := hEnv.2 i h hres
      exact ⟨out, by
        have hi' : i < prior.size := by omega
        simpa only [Array.getElem?_push_lt hi', Array.getElem?_eq_getElem hi'] using hout, fs', hfs', fun w => by
        simpa only [Array.getElem_push_lt h, Array.extract_push_of_le (by omega : i ≤ prior.size)] using hsem w⟩
    · have hi' : i = G.size := by simp at hi; omega
      subst i
      refine ⟨v, ?_, sems abi F, hfs, fun w => ?_⟩
      · rw [show G.size = prior.size by omega, Array.getElem?_push_size]
      · rw [Array.getElem_push_eq, Array.extract_push_of_le (by omega), Array.extract_eq_self_of_le (by omega)]
        simpa only [Array.append_empty] using hRun w

/-- When the recipe succeeds and the interpreter's globals satisfy its environment invariant, the successful
    run of the plan built by `ofTm` contains registers holding a well-formed table of the denotation. -/
theorem Plan.run_ofTm {A B : Obj} {t : Tm A B} {Γ : Slots} {ρ : Rel.Lang.Val}
    {T : Known A B → Except String (Tab A B)} {X : Tab A B}
    (hBld : BldSound Γ #[] (PlanOk [] (fun _ _ _ _ => True) · t) (fun D => tabB [] D t) (t.den ρ) T)
    (hOk : PlanOk [] (fun _ _ _ _ => True) .none t) (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) (hX : T {} = .ok X)
    {s : Sides} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre}
    (hBuild : (ofTm [] t).run (#[], 0, #[], #[], fun _ => pure none) = .ok (s, is, n, fs, gs, pre))
    (hGlobals : ∀ {globals writes}, runGlobals abiOf (sems abiOf fs) gs = .ok (globals, writes) →
      Env abiOf (sems abiOf fs) globals (fs, gs))
    {rs : Array Val} {ws : Writes}
    (hRun : (Plan.mk fs gs is.toList []).run abiOf = .ok (rs, ws)) :
    X.WF ∧ (∀ x y, X.Holds x y ↔ t.den ρ x y) ∧ OfTmHolds t s (is, n, fs, gs, pre) X rs := by
  obtain ⟨hw, hrep, W, body, tail, m, rfl, hRaw, hSides, hn, hk, hv, hb⟩ := ofTm_sound hBld hOk hA hB hX hBuild
  change (runGlobals abiOf (sems abiOf fs) gs >>= fun (globals, writes) =>
    runB abiOf (sems abiOf fs) globals (body ++ tail).toList #[] writes) = .ok (rs, ws) at hRun
  obtain ⟨⟨globals, writes⟩, hg, hm⟩ := bind_ok hRun
  obtain ⟨mid, hMid, hTable⟩ := hb globals writes (hGlobals hg)
  simp only [Array.toList_append] at hm
  rw [runB_append, hMid] at hm
  exact ⟨hw, hrep, W, body, m, hRaw, hSides, hn, hk, hv, mapM_extends (runB_extends hm) hTable⟩

/-- In a successful run with no writes, the globals automatically satisfy the environment invariant. -/
theorem Plan.run_ofTm_pure {A B : Obj} {t : Tm A B} {Γ : Slots} {ρ : Rel.Lang.Val}
    {T : Known A B → Except String (Tab A B)} {X : Tab A B}
    (hBld : BldSound Γ #[] (PlanOk [] (fun _ _ _ _ => True) · t) (fun D => tabB [] D t) (t.den ρ) T)
    (hOk : PlanOk [] (fun _ _ _ _ => True) .none t) (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) (hX : T {} = .ok X)
    {s : Sides} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre}
    (hBuild : (ofTm [] t).run (#[], 0, #[], #[], fun _ => pure none) = .ok (s, is, n, fs, gs, pre))
    {rs : Array Val} (hRun : (Plan.mk fs gs is.toList []).run abiOf = .ok (rs, #[])) :
    X.WF ∧ (∀ x y, X.Holds x y ↔ t.den ρ x y) ∧ OfTmHolds t s (is, n, fs, gs, pre) X rs := by
  refine Plan.run_ofTm hBld hOk hA hB hX hBuild (fun {globals writes} hg => ?_) hRun
  change (runGlobals abiOf (sems abiOf fs) gs >>= fun (globals, writes) =>
    runB abiOf (sems abiOf fs) globals is.toList #[] writes) = .ok (rs, #[]) at hRun
  rw [hg, ok_bind] at hRun
  obtain ⟨extra, hw, _⟩ := (runB_carriesWrites (sems_carriesWrites abiOf fs) globals is.toList #[]).replay hRun
  have he := (Array.append_eq_empty_iff.mp hw.symm).1
  exact runGlobals_env (he ▸ hg)

/-- Whole-term specialization at a closed context. A successful table recipe is represented in the
    registers left by the actual compiled plan when the interpreter succeeds with an empty write log. -/
theorem Plan.run_ofTm_sound (hRows : RowsSound) (hTag : TagOff) (h64 : System.Platform.numBits = 64)
    {A B : Obj} (t : Tm A B) (ρ : Rel.Lang.Val) {Γ : Slots} (hSlots : t.SlotsOk Γ)
    (hOk : PlanOk [] (fun _ _ _ _ => True) .none t) (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) :
    ∃ T : Known A B → Except String (Tab A B), ∀ X, T {} = .ok X →
      ∀ {s : Sides} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre} {rs : Array Val},
      (ofTm [] t).run (#[], 0, #[], #[], fun _ => pure none) = .ok (s, is, n, fs, gs, pre) →
      (Plan.mk fs gs is.toList []).run abiOf = .ok (rs, #[]) →
      X.WF ∧ (∀ x y, X.Holds x y ↔ t.den ρ x y) ∧ OfTmHolds t s (is, n, fs, gs, pre) X rs := by
  obtain ⟨T, hT⟩ := (nodeSound hRows hTag h64 t).2
  let θ : Tabs := fun _ _ _ _ => .error "unbound variable"
  have hGrow : VarsGrow Γ [] := by simp [VarsGrow]
  have hVars : VarsSound Γ [] (fun _ _ _ _ => True) ρ θ #[] := by simp [VarsSound]
  have hBld : BldSound Γ #[] (PlanOk [] (fun _ _ _ _ => True) · t) (fun D => tabB [] D t) (t.den ρ) (T (Vars.dem []) θ) :=
    @hT Γ hSlots [] (fun _ _ _ _ => True) ρ θ #[] hGrow hVars
  exact ⟨T (Vars.dem []) θ, fun X hx _ _ _ _ _ _ _ hb hr => Plan.run_ofTm_pure hBld hOk hA hB hx hb hr⟩

/-- Numbered definitions obtain slot agreement from the program's closed-share hypothesis. -/
theorem Plan.run_ofTm_numbered (hRows : RowsSound) (hTag : TagOff) (h64 : System.Platform.numBits = 64)
    {ds : List Res} (hDefs : ∀ d ∈ ds, d.2.2.GenHyp fun _ R => R.fv = [])
    {d : Res} (hd : d ∈ (Code.program ds).1) (hOk : PlanOk [] (fun _ _ _ _ => True) .none d.2.2)
    (hKey : ∃ c, ColsOf d.1 c) (hVal : ∃ c, ColsOf d.2.1 c) :
    ∃ T : Known d.1 d.2.1 → Except String (Tab d.1 d.2.1), ∀ X, T {} = .ok X →
      ∀ {s : Sides} {is : Array Instr} {n : Nat} {fs gs : Array Fun} {pre : Pre} {rs : Array Val},
      (ofTm [] d.2.2).run (#[], 0, #[], #[], fun _ => pure none) = .ok (s, is, n, fs, gs, pre) →
      (Plan.mk fs gs is.toList []).run abiOf = .ok (rs, #[]) →
      X.WF ∧ (∀ x y, X.Holds x y ↔ d.2.2.den Rel.Lang.Val.empty x y) ∧
        OfTmHolds d.2.2 s (is, n, fs, gs, pre) X rs :=
  Plan.run_ofTm_sound hRows hTag h64 d.2.2 Rel.Lang.Val.empty (Tm.slotsOk_number hDefs d hd) hOk hKey hVal

/-- A row missing from the code table is refused before any of its arguments are built. -/
theorem rowB_unknown_refused {r : Prim} (h : kernRows.lookup r.sym = none)
    (A B : Obj) (D : Dom) (xs : List (Dom → Bld TabB)) (st : Array Instr × Nat × Array Fun × Array Fun × Pre) :
    ∃ e, (rowB r A B D xs).run st = .error e := by
  unfold rowB
  simp only [h]
  exact ⟨_, rfl⟩

private theorem tabB_refused {A B : Obj} {t : Tm A B} {σ : Vars} {D : Dom}
    (h : ∀ st, ∃ e, (nodeB σ D t).run st = .error e) (st : BuildState) :
    ∃ e, (tabB σ D t).run st = .error e := by
  obtain ⟨is, n, fs, gs, pre⟩ := st
  obtain ⟨e, he⟩ := h (#[], n, fs, gs, fun _ => pure none)
  refine ⟨e, ?_⟩
  rw [tabB]
  simp only [funT, funB, List.mapM_nil, tabsRegs_eq, List.flatMap_nil, List.flatten_nil, pure_bind,
    StateT.run_bind, StateT.run_get, List.length_nil, List.range'_zero, Nat.add_zero, tabsAt]
  simp only [List.foldlM_nil, StateT.run_pure, pure_bind, he, err_bind_eq, beq_self_eq_true, if_true,
    liftM]
  rfl

/-- The fixed-point constructor is refused in the builder. -/
theorem ofTm_alpha_refused (σ : List (Nat × Sides)) {A : Obj} (F : PF Obj true)
    (h : A = F.app fun _ => .fix F) (st : Array Instr × Nat × Array Fun × Array Fun × Pre) :
    ∃ e, (ofTm σ (.alpha F h)).run st = .error e := by
  change ∃ e, (tabB _ {} (.alpha F h) >>= fun W => sidesOf W).run st = .error e
  obtain ⟨e, he⟩ := tabB_refused (t := .alpha F h) (σ := σ.map fun (k, s) => (k, false, sideArg s)) (D := {})
    (fun s => by rw [nodeB]; exact ⟨_, rfl⟩) st
  exact ⟨e, by rw [StateT.run_bind, he]; rfl⟩

/-- Building a primitive whose name has no kernel row fails at the `ofTm` entry point. -/
theorem ofTm_prim_unknown_refused {r : Prim} (h : kernRows.lookup r.sym = none) (σ : List (Nat × Sides))
    (A B : Obj) (st : Array Instr × Nat × Array Fun × Array Fun × Pre) :
    ∃ e, (ofTm σ (.prim r : Tm A B)).run st = .error e := by
  change ∃ e, (tabB _ {} (.prim r : Tm A B) >>= fun W => sidesOf W).run st = .error e
  obtain ⟨e, he⟩ := tabB_refused (t := (.prim r : Tm A B)) (σ := σ.map fun (k, s) => (k, false, sideArg s)) (D := {})
    (fun s => by rw [nodeB, argB]; exact rowB_unknown_refused h A B {} [] s) st
  exact ⟨e, by rw [StateT.run_bind, he]; rfl⟩

end Rel.Lang.Plan
