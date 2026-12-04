module

public import Rel.Lang.PlanSpecLam
public import Rel.Lang.GenKFold
public import Rel.RepWFOps
public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.NilB
public import Rel.Lang.RowB.SnocB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream theorems from pieces 29-nilB and 30-snocB
private theorem mem_regs_iff {a : Nat} {cs : Cols} :
    a ∈ Cols.regs cs ↔ ∃ c ∈ cs, a ∈ c.regs := by
  induction cs with
  | nil => simp [Cols.regs]
  | cons c cs ih => simp [Cols.regs, ih]

private theorem mem_regs_take {m k : Nat} {cs : Cols} (h : AllGe m (Cols.regs cs)) :
    AllGe m (Cols.regs (cs.take k)) := fun a ha => h a (by
  rw [mem_regs_iff] at ha ⊢
  obtain ⟨c, hc, ha'⟩ := ha
  exact ⟨c, List.mem_of_mem_take hc, ha'⟩)

private theorem mem_regs_drop {m k : Nat} {cs : Cols} (h : AllGe m (Cols.regs cs)) :
    AllGe m (Cols.regs (cs.drop k)) := fun a ha => h a (by
  rw [mem_regs_iff] at ha ⊢
  obtain ⟨c, hc, ha'⟩ := ha
  exact ⟨c, List.mem_of_mem_drop hc, ha'⟩)

private theorem tagOff_total : TagOff := by
  intro a b _
  obtain ⟨md, pk, hk⟩ := colConst_ok b a.toUInt64
  have hk' := hk; rw [Rel.colConst_eq] at hk'
  obtain ⟨hkw, hkn⟩ := colConst_plain hk
  have hsz_pos : (Enc.raw .i64 b (.pos : Enc)).size = b.toNat := by
    have : Enc.raw .i64 b (.pos : Enc) = (Array.range b.toNat).map UInt64.ofNat := rfl
    simp [this]
  obtain ⟨oc, hoc⟩ := colMap_ok (op := .add) (t := .i64) rfl hsz_pos
    (by rw [colConst_raw hk]; simp) rfl hkn (fun _ _ c => ⟨_, rfl⟩)
  have hoc' := hoc
  unfold colMap at hoc'
  obtain ⟨r, hr, hro⟩ := Except.bind_eq_ok'.1 hoc'
  obtain ⟨oc0, f0⟩ := r
  have hr_eq : oc = oc0 := by cases hro; rfl
  subst oc0
  obtain ⟨sr, hsr⟩ := kscan_post_ok (op := .first) (rev := false) (s := .i64) (t := .i64)
    (n := b) (seg := none) (c := (.pos : Enc)) (cs := [(.pos : Enc)])
    (post := [(.add, a.toUInt64)]) (fun _ h => by cases h)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact hsz_pos)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl)
    (by simp [kscanStream]) rfl (fun _ _ _ _ _ => ⟨_, rfl⟩)
    (fun _ p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl)
  have hsh : shiftCol b a.toUInt64 = .ok sr.1 := by
    unfold shiftCol colMap
    rw [show [(b, (.pos : Enc)), (b, (.pos : Enc))] = List.map (fun x => (b, x)) [(.pos : Enc), (.pos : Enc)] from rfl,
      hsr]
    rfl
  have heq : oc = sr.1 := colMap_const_eq hk hoc hsh
    (fun w v h => by simp only [Op.eval, Except.ok.injEq] at h ⊢; rw [UInt64.add_comm]; exact h)
    (hF := Or.inl rfl)
  exact ⟨.foR md pk, oc, f0, hk', hr, heq ▸ hsh⟩

theorem grows_nilB (B : Obj) (n : Nat) (X : Cols) : Grows I (nilB B n X) := by
  unfold nilB
  refine Grows.funV fun n X _ => (Grows.wordsB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.lit _).bind fun _ =>
    (Grows.noneB _ _ _).bind fun _ => Grows.canonT _

theorem typed_nilB {m : Nat} (B : Obj) {n : Nat} {X : Cols}
    (hn : m ≤ n) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun U => AllGe m U.regs) (nilB B n X) := by
  unfold nilB
  refine Typed.funV hn hX (fun a ha => by cases ha) fun n X _ hn hX _ => ?_
  refine Typed.wordsB.bind fun c hc => (Typed.mapB hn hc hc).bind fun z hz =>
    (Typed.lit _).bind fun z0 hz0 => (Typed.noneB hz0 B ".e").bind fun f hf =>
    Typed.canonT _ fun a ha => ?_
  simp only [TabB.regs_eq, Cols.regs, Col.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | ha | (rfl | rfl | rfl) | ha
  · exact hn
  · exact hX a ha
  · exact hz0
  · exact hz
  · exact hz
  · exact hf a ha

private theorem grows_cellCatB (B : Obj) (n : Nat) (x y : Nat × Nat × Nat × Cols) :
    Grows I (cellCatB B n x y) := by
  unfold cellCatB
  refine (Grows.catB _ _).bind fun ⟨N, off⟩ => (Grows.cellsBoundB _ _ _).bind fun _ =>
    (Grows.concatB (Col.sizes x.2.2.2 + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.expandB _ _).bind fun ⟨T, G, u⟩ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.u64B _).bind fun _ => (Grows.constB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
    (Grows.prefixB _ _ _).bind fun _ => (Grows.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ =>
    (Grows.repath _ _ _).bind fun _ => Grows.pure _

private theorem typed_cellCatB {lv : Nat} (B : Obj) {n : Nat} {x y : Nat × Nat × Nat × Cols}
    (hn : lv ≤ n)
    (hx : lv ≤ x.1 ∧ lv ≤ x.2.1 ∧ lv ≤ x.2.2.1 ∧ AllGe lv (Cols.regs x.2.2.2))
    (hy : lv ≤ y.1 ∧ lv ≤ y.2.1 ∧ lv ≤ y.2.2.1 ∧ AllGe lv (Cols.regs y.2.2.2)) :
    Typed lv (fun c => AllGe lv (Col.regs c)) (cellCatB B n x y) := by
  unfold cellCatB
  refine (Typed.catB hx.1 hy.1).bind fun ⟨N, off⟩ ⟨hN, hoff⟩ => ?_
  refine (Typed.cellsBoundB hn hN).bind fun _ _ => ?_
  refine (Typed.concatBOf (S := []) (Col.sizes x.2.2.2 + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)
    (Or.inl hN) hx.1 hy.1 hx.2.2.2 hy.2.2.2).bind fun F hF => ?_
  have hF' : AllGe lv (Cols.regs F) := fun a ha => by
    rcases hF a ha with h | h
    · exact h
    · cases h
  refine (Typed.mapB hn hx.2.2.1 hx.2.1).bind fun w1 hw1 => ?_
  refine (Typed.mapB hn hy.2.2.1 hy.2.1).bind fun w2 hw2 => ?_
  refine (Typed.mapB hn hw1 hw2).bind fun w hw => ?_
  refine (Typed.expandB hn hw).bind fun ⟨T, G, u⟩ ⟨hT, hG, hu⟩ => ?_
  dsimp only at hT hG hu
  refine Typed.gatherB.bind fun g1 hg1 => ?_
  refine (Typed.mapB hT hg1 hu).bind fun a ha => ?_
  refine Typed.u64B.bind fun u64 hu64 => ?_
  refine Typed.constB.bind fun c1 hc1 => ?_
  refine (Typed.mapB hn hy.2.1 hc1).bind fun m1 hm1 => ?_
  refine (Typed.mapB hn hm1 hw1).bind fun m2 hm2 => ?_
  refine Typed.gatherB.bind fun g2 hg2 => ?_
  refine (Typed.mapB hT hg2 hu).bind fun b hb => ?_
  refine Typed.gatherB.bind fun g3 hg3 => ?_
  refine (Typed.mapB hT hu hg3).bind fun c hc => ?_
  refine (Typed.mapB hT ha hb).bind fun ab hab => ?_
  refine (Typed.mapB hT hc hab).bind fun cm hcm => ?_
  refine (Typed.mapB hT hb hcm).bind fun idx hidx => ?_
  refine (Typed.gatherCols hT _ _ hN hF').bind fun pay hpay => ?_
  refine (Typed.prefixB hn hw).bind fun pr hpr => ?_
  refine (Typed.cellsLayB hn hw hpr.1).bind fun ⟨lo', hi'⟩ ⟨hlo', hhi'⟩ => ?_
  refine (Typed.repath _ _ _ hpay).bind fun r hr => ?_
  refine Typed.pure fun a ha => ?_
  dsimp only [Col.regs] at ha
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
  rcases ha with (rfl | rfl | rfl) | ha
  · exact hT
  · exact hlo'
  · exact hhi'
  · exact hr a ha

theorem grows_snocB (B : Obj) (P : TabB) : Grows I (snocB B P) := by
  unfold snocB
  refine Grows.funT fun Ps => ?_
  rcases Ps with _ | ⟨P, _ | ⟨_, _⟩⟩ <;> try exact Grows.throw _
  refine Grows.bind (by unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _) fun x =>
    (Grows.posB).bind fun _ =>
    (Grows.posB).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ =>
    (grows_cellCatB _ _ _ _).bind fun _ => Grows.canonT _

private theorem pushes_cellCatB (B : Obj) (n : Nat) (x y : Nat × Nat × Nat × Cols) :
    Pushes 1 (cellCatB B n x y) := by
  unfold cellCatB
  have z : ∀ k : Nat, 0 ≤ k := Nat.zero_le
  have zg : ∀ cs, AllGe 0 (Cols.regs cs) := fun _ _ _ => Nat.zero_le _
  refine (Pushes.catB _ _).bind fun ⟨N, off⟩ => Pushes.typed (Q := fun _ => True) ?_
  refine (Typed.cellsBoundB (z n) (z N)).bind fun _ _ => ?_
  refine (Typed.concatBOf (S := []) (Col.sizes x.2.2.2 + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)
    (Or.inl (z N)) (z _) (z _) (zg _) (zg _)).bind fun F _ => ?_
  refine (Typed.mapB (z _) (z _) (z _)).bind fun w1 _ =>
    (Typed.mapB (z _) (z _) (z _)).bind fun w2 _ =>
    (Typed.mapB (z _) (z _) (z _)).bind fun w _ =>
    (Typed.expandB (z _) (z _)).bind fun ⟨T, G, u⟩ _ =>
    Typed.gatherB.bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
    Typed.u64B.bind fun _ _ => Typed.constB.bind fun _ _ =>
    (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
    Typed.gatherB.bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
    Typed.gatherB.bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
    (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
    (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
    (Typed.gatherCols (z _) _ _ (z _) (zg _)).bind fun _ _ =>
    (Typed.prefixB (z _) (z _)).bind fun _ _ =>
    (Typed.cellsLayB (z _) (z _) (z _)).bind fun ⟨_, _⟩ _ =>
    (Typed.repath _ _ _ (zg _)).bind fun _ _ => Typed.pure trivial

theorem grows_consB (B : Obj) (P : TabB) : Grows I (consB B P) := by
  unfold consB
  have ha : ∀ cs, Grows I (arrCol "cons" cs) := fun cs => by
    unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _
  refine Grows.funT fun Ps => ?_
  rcases Ps with _ | ⟨P, _ | ⟨_, _⟩⟩ <;> try exact Grows.throw _
  exact (Grows.posB).bind fun _ => (Grows.posB).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ => (ha _).bind fun _ =>
    (grows_cellCatB _ _ _ _).bind fun _ => Grows.canonT _

theorem typed_consBAny {m : Nat} (B : Obj) (P : TabB) :
    Typed m (fun U => AllGe m U.regs) (consB B P) := by
  rw [consB]
  refine Typed.funTNS (fun Us hU => ?_) (fun Us n fg U s' hr => ?_)
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩ <;> try exact Typed.throw _
    have hP1 : AllGe m P1.regs := fun a ha => hU a (by simp [ha])
    have hn1 : m ≤ P1.n := hP1 _ (by simp [TabB.regs])
    have hv : AllGe m (Cols.regs P1.val) := fun a ha => hP1 a (by simp [TabB.regs, Cols.regs_append, ha])
    have hv1 := mem_regs_take (k := objWidth B) hv
    have hv2 := mem_regs_drop (k := objWidth B) hv
    refine Typed.posB.bind fun p1 hp1 => Typed.posB.bind fun p2 hp2 =>
      Typed.wordsB.bind fun w1 hw1 => (Typed.mapB hn1 hp2 hw1).bind fun hi1 hhi1 =>
      (Typed.repath _ _ _ hv1).bind fun f2 hf2 => (Typed.arrCol _ _ hv2).bind fun x hx =>
      (typed_cellCatB B hn1 ⟨hn1, hp1, hhi1, hf2⟩ hx).bind fun cc _ =>
      (Typed.canonTAny _).mono fun _ _ => trivial
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩
    · exact Pushes.ns (Pushes.throw _) hr
    · have z : ∀ k : Nat, 0 ≤ k := Nat.zero_le
      have zg : ∀ cs, AllGe 0 (Cols.regs cs) := fun _ _ _ => Nat.zero_le _
      have hp : Pushes 2 (do
          let tau := (P1.n, ← posB, ← mapB .add P1.n (← posB) (← wordsB P1.n 1),
            ← repath B ".e" (P1.val.take (objWidth B)))
          canonT ⟨P1.n, P1.key, [← cellCatB B P1.n tau (← arrCol "cons" (P1.val.drop (objWidth B)))]⟩) :=
        Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.posB) fun p1 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.posB) fun p2 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.wordsB) fun w1 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun hi1 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.repath _ _ _ (zg _))) fun f2 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol _ _ (zg _))) fun x =>
        (pushes_cellCatB B P1.n (P1.n, p1, hi1, f2) x).bind fun cc => Pushes.canonT _
      exact Pushes.ns hp hr
    · exact Pushes.ns (Pushes.throw _) hr

theorem typed_snocBAny {m : Nat} (B : Obj) (P : TabB) :
    Typed m (fun U => AllGe m U.regs) (snocB B P) := by
  rw [snocB]
  refine Typed.funTNS (fun Us hU => ?_) (fun Us n fg U s' hr => ?_)
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩ <;> try exact Typed.throw _
    have hP1 : AllGe m P1.regs := fun a ha => hU a (by simp [ha])
    have hn1 : m ≤ P1.n := hP1 _ (by simp [TabB.regs])
    have hv : AllGe m (Cols.regs P1.val) := fun a ha => hP1 a (by simp [TabB.regs, Cols.regs_append, ha])
    have hv1 := mem_regs_take (k := 1) hv
    have hv2 := mem_regs_drop (k := 1) hv
    refine (Typed.arrCol _ _ hv1).bind fun x hx =>
      Typed.posB.bind fun p1 hp1 => Typed.posB.bind fun p2 hp2 =>
      Typed.wordsB.bind fun w1 hw1 => (Typed.mapB hn1 hp2 hw1).bind fun hi1 hhi1 =>
      (Typed.repath _ _ _ hv2).bind fun f2 hf2 =>
      (typed_cellCatB B hn1 hx ⟨hn1, hp1, hhi1, hf2⟩).bind fun cc _ =>
      (Typed.canonTAny _).mono fun _ _ => trivial
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩
    · exact Pushes.ns (Pushes.throw _) hr
    · have z : ∀ k : Nat, 0 ≤ k := Nat.zero_le
      have zg : ∀ cs, AllGe 0 (Cols.regs cs) := fun _ _ _ => Nat.zero_le _
      have hp : Pushes 2 (do
          let x ← arrCol "snoc" (P1.val.take 1)
          let tau := (P1.n, ← posB, ← mapB .add P1.n (← posB) (← wordsB P1.n 1), ← repath B ".e" (P1.val.drop 1))
          canonT ⟨P1.n, P1.key, [← cellCatB B P1.n x tau]⟩) :=
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol _ _ (zg _))) fun x =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.posB) fun p1 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.posB) fun p2 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.wordsB) fun w1 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.mapB (z _) (z _) (z _))) fun hi1 =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.repath _ _ _ (zg _))) fun f2 =>
        (pushes_cellCatB B P1.n x (P1.n, p1, hi1, f2)).bind fun cc => Pushes.canonT _
      exact Pushes.ns hp hr
    · exact Pushes.ns (Pushes.throw _) hr

private theorem grows_foldElse_map (A B : Obj) (R1 : TabB) (R Q O : TabB) :
    Grows I (foldElse (peelB A true) (fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R1))) R Q O) := by
  unfold foldElse diffB
  refine (Grows.peelB A true R).bind fun ⟨el, R'⟩ => ?_
  refine Grows.bind (by
    refine Grows.bind (by rw [compB, compWithB_eq]; exact Grows.funT fun Us => Grows.compWithBody _ Us)
      fun c => (Grows.pairB _ _ _ Q c).bind fun p => grows_snocB B p) fun S => ?_
  refine (Grows.packT S _).bind fun S' => (Grows.coreflB _ _).bind fun D => ?_
  refine Grows.bind (by rw [compB, compWithB_eq]; exact Grows.funT fun Us => Grows.compWithBody _ Us)
    fun C => (Grows.selectB (fun m _ mx => Grows.mapB .not m mx mx _ _ _ _) Q C).bind fun X =>
    (Grows.unionB O X).bind fun U => (Grows.packT U _).bind fun _ =>
    (Grows.tabsRegs [R', S', _]).bind fun _ => Grows.pure _

theorem Typed.compBAny {m : Nat} (R S : TabB) :
    Typed m (fun _ => True) (compB R S) := by
  rw [compB, compWithB_eq]
  refine (Typed.funTNS (fun _ hU => (Typed.compWithBody hU).mono fun _ _ => trivial)
    fun Us n fg U s' h => ?_).mono fun _ _ => trivial
  rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩ <;> try exact Pushes.ns (Pushes.throw _) h
  have hp : Pushes 2 (Plan.compWithBody Tab.blockRows [R1, S1]) := by
    rw [Plan.compWithBody]
    exact Pushes.bind (k := 0) (l := 2)
      (Pushes.typed (Typed.groupsB (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)))
      fun x => Pushes.compFromWithB _ _ _ x
  exact Pushes.ns hp h

private theorem typed_foldElse_map {m : Nat} (A B : Obj) (R1 R Q O : TabB)
    (hr : AllGe m R.regs) (hq : AllGe m Q.regs) :
    Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a)
      (foldElse (peelB A true) (fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R1))) R Q O) := by
  have hcomp (D : TabB) (hD : AllGe m D.regs) : Typed m (fun U => AllGe m U.regs) (compB D Q) := by
    rw [compB, compWithB_eq]
    exact Typed.funT (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact
      fun a ha => (List.mem_append.1 ha).elim (hD a) (hq a)) fun _ hU => Typed.compWithBody hU
  unfold foldElse diffB
  refine (Typed.peelB A true hr).bind fun ⟨el, R'⟩ ⟨hEl, hR'⟩ => ?_
  refine ((Typed.compBAny el R1).bind fun c _ => (Typed.pairBAny (.arr A) (.arr B) B Q c).bind fun p _ =>
    typed_snocBAny B p).bind fun S hS => ?_
  refine (Typed.packT hS).bind fun S' hS' =>
    (Typed.coreflB el.key (hEl _ (by simp [TabB.regs]))
      fun a ha => hEl a (by simp [TabB.regs, Cols.regs_append, ha])).bind fun D hD =>
    (hcomp D hD).bind fun C _ =>
    (Typed.selectBAny (fun _ _ _ _ ha _ hc => Typed.mapB ha hc hc) Q C).bind fun X _ =>
    (Typed.unionBAny O X).bind fun U hU => (Typed.packT hU).bind fun U' hU' => ?_
  rw [tabsRegs_eq, pure_bind]
  refine Typed.pure fun a h => ?_
  simp only [List.mem_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at h
  rcases h with h | h | h
  · exact hR' a h
  · exact hS' a h
  · exact hU' a h

private theorem runs_repath (A : Obj) {pre : String} {cs : Cols} (hc : ColsOf A cs) :
    Runs I (ColsOf A) (repath A pre cs) := by
  obtain ⟨cs', hr, hc', -⟩ := repath_eq A hc
  rw [hr]; exact Runs.pure hc'

private theorem runs_piB (A B : Obj) (left : Bool) (n : Nat) {X : Cols} (hX : ColsOf (.prod A B) X) :
    Runs I (fun U => ColsOf (.prod A B) U.key ∧ ColsOf (if left then A else B) U.val)
      (piB A B left n X) := by
  unfold piB
  obtain ⟨c1, c2, hX_eq, hc1, hc2⟩ := hX
  have htake : X.take (objWidth A) = c1 := by
    rw [hX_eq, List.take_left' (ColsOf.length_eq hc1)]
  have hdrop : X.drop (objWidth A) = c2 := by
    rw [hX_eq, List.drop_left' (ColsOf.length_eq hc1)]
  have hX' : ColsOf (.prod A B) X := ⟨c1, c2, hX_eq, hc1, hc2⟩
  split
  · dsimp only
    rw [htake]
    refine (runs_repath A hc1).bind fun cs' hcs' => (Runs.canonT _).mono fun U ⟨hk, hv⟩ =>
      ⟨ColsOf.shape _ hX' hk, ColsOf.shape _ hcs' hv⟩
  · dsimp only
    rw [hdrop]
    refine (runs_repath B hc2).bind fun cs' hcs' => (Runs.canonT _).mono fun U ⟨hk, hv⟩ =>
      ⟨ColsOf.shape _ hX' hk, ColsOf.shape _ hcs' hv⟩

private theorem runs_compB {A B C : Obj} {R S : TabB}
    (hRk : ColsOf A R.key) (hRv : ColsOf B R.val) (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
      (compB R S) := by
  rw [compB, compWithB_eq]
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
    ?_ ?_).mono fun V ⟨U, ⟨h1, h2⟩, h3, h4⟩ => ⟨h3.trans h1, h4.trans h2⟩
  · intro Us hUs
    rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩
    · simp at hUs
    · simp at hUs
    · simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true] at hUs
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hUs
      simp only [compWithBody]
      have hRv1 := ColsOf.shape _ hRv h2
      have hSk1 := ColsOf.shape _ hSk h3
      refine (Runs.groupsB hRv1 hSk1).bind fun x _ =>
        (Runs.compFromWithB (ColsOf.shape _ hRk h1) hRv1 hSk1 (ColsOf.shape _ hSv h4)
          Tab.blockRows x).mono fun U ⟨hk, hv⟩ => ⟨hk.trans h1, hv.trans h4⟩
    · simp at hUs
  · intro m Us hU
    exact (Typed.compWithBody hU).mono fun _ _ => trivial

theorem runs_pairB (A B C : Obj) {R S : TabB}
    (hRk : ColsOf A R.key) (hRv : ColsOf B R.val) (hSk : ColsOf A S.key) (hSv : ColsOf C S.val) :
    Runs I (fun U => ColsOf A U.key ∧ ColsOf (.prod B C) U.val) (pairB A B C R S) := by
  unfold pairB
  refine (runs_repath A hRk).bind fun rk' hrk' =>
    (runs_repath B hRv).bind fun rv' hrv' => ?_
  have hprod : ColsOf (.prod A B) (rk' ++ rv') := ⟨rk', rv', rfl, hrk', hrv'⟩
  refine (runs_compB hprod hRk hSk hSv).bind fun T ⟨hTk_s, hTv_s⟩ => ?_
  have hTk : ColsOf (.prod A B) T.key := ColsOf.shape _ hprod hTk_s
  have hTv : ColsOf C T.val := ColsOf.shape _ hSv hTv_s
  obtain ⟨t1, t2, hT_eq, ht1, ht2⟩ := hTk
  have htake : T.key.take (objWidth A) = t1 := by rw [hT_eq, List.take_left' (ColsOf.length_eq ht1)]
  have hdrop : T.key.drop (objWidth A) = t2 := by rw [hT_eq, List.drop_left' (ColsOf.length_eq ht1)]
  dsimp only
  rw [htake, hdrop]
  exact (runs_repath A ht1).bind fun ak hak =>
    (runs_repath B ht2).bind fun bk hbk =>
    (runs_repath C hTv).bind fun ck hck =>
    Runs.pure ⟨hak, ⟨bk, ck, rfl, hbk, hck⟩⟩

private theorem runs_sumBoundB (what : String) (n m : Nat) : Runs I (fun _ => True) (sumBoundB what n m) := by
  unfold sumBoundB
  exact (Runs.lit _).bind fun c _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.andB ((Runs.call1 _ (by rfl)).bind fun _ _ => Runs.andB (
      (Runs.call1 _ (by rfl)).bind fun a1 _ => (Runs.lit _).bind fun _ _ =>
      (Runs.call1 _ (by rfl)).bind fun a2 _ => Runs.call1 _ (by rfl)))).bind fun ok _ =>
    Runs.guard ok _ _

/-- `unconsB` (`cons°`, `left`) or `unsnoc` runs on cells of `B`, answering the first element and the rest, or the
    front and the last element. -/
private theorem runs_unconsB (B : Obj) (left : Bool) (n : Nat) {X : Cols} (hX : ColsOf (.arr B) X) :
    Runs I (fun U => ColsOf (.arr B) U.key ∧ ColsOf (if left then .prod B (.arr B) else .prod (.arr B) B) U.val)
      (unconsB B left n X) := by
  unfold unconsB
  refine (Runs.funV (Q := fun U => ColsOf (.arr B) U.key ∧
      ColsOf (if left then .prod B (.arr B) else .prod (.arr B) B) U.val) ?_ ?_).mono
    fun V ⟨U, ⟨hk, hv⟩, hs1, hs2⟩ => ⟨ColsOf.shape _ hk hs1, ColsOf.shape _ hv hs2⟩
  · intro n' X' Ts' hX'_s _
    have hX' : ColsOf (.arr B) X' := ColsOf.shape _ hX hX'_s
    obtain ⟨p, m, lo, hi, f, hX'_eq, hf⟩ := hX'
    subst hX'_eq
    simp only [arrCol, pure_bind]
    refine Runs.bind (I := I) (runs_sumBoundB _ n' m) fun _ _ => ?_
    refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => ?_
    refine (Runs.whereB _ _).bind fun ⟨M, sel⟩ _ => ?_
    refine (Runs.gatherCols M sel n' [Col.arr p m lo hi f]).bind fun key hkey => ?_
    have hkey' : ColsOf (.arr B) key := ColsOf.shape _ ⟨p, m, lo, hi, f, rfl, hf⟩ hkey
    cases left
    · simp only [Bool.false_eq_true, if_false]
      refine (Runs.gatherB _ _ _ _).bind fun e _ => (Runs.wordsB _ _).bind fun _ _ => ?_
      refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun l _ => (Runs.gatherB _ _ _ _).bind fun lo' _ => ?_
      refine (runs_repath B hf).bind fun vf hvf => (Runs.gatherCols M l m f).bind fun gf hgf => ?_
      refine (runs_repath B (ColsOf.shape _ hf hgf)).bind fun v2 hv2 => ?_
      refine (Runs.canonT _).mono fun U ⟨hUk, hUv⟩ => ?_
      have hval : ColsOf (.prod (.arr B) B) ([Col.arr ".1" m lo' l vf] ++ v2) :=
        ⟨[Col.arr ".1" m lo' l vf], v2, rfl, ⟨".1", m, lo', l, vf, rfl, hvf⟩, hv2⟩
      exact ⟨ColsOf.shape _ hkey' hUk, ColsOf.shape _ hval hUv⟩
    · simp only [if_true]
      refine (Runs.gatherB _ _ _ _).bind fun sM _ => ?_
      refine (Runs.gatherCols M sM m f).bind fun gf hgf => ?_
      refine (runs_repath B (ColsOf.shape _ hf hgf)).bind fun v1 hv1 => ?_
      refine (Runs.wordsB _ _).bind fun _ _ => ?_
      refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun lo' _ => ?_
      refine (Runs.gatherB _ _ _ _).bind fun hi' _ => ?_
      refine (runs_repath B hf).bind fun vf hvf => ?_
      refine (Runs.canonT _).mono fun U ⟨hUk, hUv⟩ => ?_
      have hval : ColsOf (.prod B (.arr B)) (v1 ++ [Col.arr ".2" m lo' hi' vf]) :=
        ⟨v1, [Col.arr ".2" m lo' hi' vf], rfl, hv1, ⟨".2", m, lo', hi', vf, rfl, hvf⟩⟩
      exact ⟨ColsOf.shape _ hkey' hUk, ColsOf.shape _ hval hUv⟩
  · intro lv n' X' Ts' hn' hX' _
    refine (Typed.arrCol _ X' hX').bind fun ⟨mm, lo, hi, f⟩ ⟨h1, h2, h3, h4⟩ => ?_
    refine (Typed.sumBoundB hn' h1).bind fun _ _ => (Typed.mapB hn' h2 h3).bind fun c hc =>
      (Typed.whereB hn' hc).bind fun ⟨M, sel⟩ ⟨hM, _⟩ => (Typed.gatherCols hM n' X' hn' hX').bind fun _ _ => ?_
    split
    · exact Typed.gatherB.bind fun sM hsM => (Typed.gatherCols hM mm f h1 h4).bind fun _ _ =>
        (Typed.repathAny _ _ _).bind fun _ _ => Typed.wordsB.bind fun w hw =>
        (Typed.mapB hM hsM hw).bind fun _ _ => Typed.gatherB.bind fun _ _ =>
        (Typed.repathAny _ _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
    · exact Typed.gatherB.bind fun e he => Typed.wordsB.bind fun w hw => (Typed.mapB hM he hw).bind fun _ _ =>
        Typed.gatherB.bind fun _ _ => (Typed.repathAny _ _ _).bind fun _ _ => (Typed.gatherCols hM mm f h1 h4).bind
        fun _ _ => (Typed.repathAny _ _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial

private theorem runs_peelB (E : Obj) (left : Bool) {R : TabB} {K : Obj} (hRk : ColsOf K R.key)
    (hRv : ColsOf (.arr E) R.val) :
    Runs I (fun p : TabB × TabB => ColsOf K p.1.key ∧ ColsOf E p.1.val ∧ ColsOf K p.2.key ∧ ColsOf (.arr E) p.2.val)
      (peelB E left R) := by
  unfold peelB
  refine (runs_unconsB E left R.n hRv).bind fun U ⟨hUk, hUv⟩ =>
    (runs_compB hRk hRv hUk hUv).bind fun c ⟨hck_s, hcv_s⟩ => ?_
  have hck : ColsOf K c.key := ColsOf.shape _ hRk hck_s
  have hcv := ColsOf.shape _ hUv hcv_s
  unfold projT
  cases left
  · simp only [Bool.false_eq_true, if_false, bind_assoc] at hcv ⊢
    refine (runs_piB (.arr E) E false c.n hcv).bind fun P1 ⟨hP1k, hP1v⟩ =>
      (runs_compB hck hcv hP1k hP1v).bind fun el ⟨helk_s, helv_s⟩ =>
      (runs_piB (.arr E) E true c.n hcv).bind fun P2 ⟨hP2k, hP2v⟩ =>
      (runs_compB hck hcv hP2k hP2v).bind fun rest' ⟨hrk_s, hrv_s⟩ =>
      Runs.pure ⟨ColsOf.shape _ hck helk_s, ColsOf.shape _ hP1v helv_s, ColsOf.shape _ hck hrk_s,
        ColsOf.shape _ hP2v hrv_s⟩
  · simp only [if_true, bind_assoc] at hcv ⊢
    refine (runs_piB E (.arr E) true c.n hcv).bind fun P1 ⟨hP1k, hP1v⟩ =>
      (runs_compB hck hcv hP1k hP1v).bind fun el ⟨helk_s, helv_s⟩ =>
      (runs_piB E (.arr E) false c.n hcv).bind fun P2 ⟨hP2k, hP2v⟩ =>
      (runs_compB hck hcv hP2k hP2v).bind fun rest' ⟨hrk_s, hrv_s⟩ =>
      Runs.pure ⟨ColsOf.shape _ hck helk_s, ColsOf.shape _ hP1v helv_s, ColsOf.shape _ hck hrk_s,
        ColsOf.shape _ hP2v hrv_s⟩

private theorem runs_cellCatB (B : Obj) (n : Nat) {f1 f2 : Cols} (hf1 : ColsOf B f1) (hf2 : ColsOf B f2)
    (m1 lo1 hi1 m2 lo2 hi2 : Nat) :
    Runs I (fun c => ColsOf (.arr B) [c]) (cellCatB B n (m1, lo1, hi1, f1) (m2, lo2, hi2, f2)) := by
  unfold cellCatB
  refine (Runs.catB _ _).bind fun ⟨N, off⟩ _ =>
    (Runs.cellsBoundB _ _ _).bind fun _ _ =>
    (Runs.concatB B hf1 hf2 N m1 m2 off).bind fun F hF_s => ?_
  have hF : ColsOf B F := ColsOf.shape _ hf1 hF_s
  exact (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.expandB _ _).bind fun ⟨T, G, u⟩ _ =>
    (Runs.gatherB _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.u64B _).bind fun _ _ =>
    (Runs.constB _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.gatherB _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.gatherB _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.gatherCols _ _ _ _).bind fun pay hpay_s =>
    (Runs.prefixB _ _ _).bind fun _ _ =>
    (Runs.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ _ =>
    (runs_repath B (ColsOf.shape _ hF hpay_s)).bind fun pay' hpay' =>
    Runs.pure ⟨"", T, lo', hi', pay', rfl, hpay'⟩

private theorem runs_snocB {K : Obj} (B : Obj) {P : TabB} (hPk : ColsOf K P.key) (hPv : ColsOf (.prod (.arr B) B) P.val) :
    Runs I (fun U => ColsOf K U.key ∧ ColsOf (.arr B) U.val) (snocB B P) := by
  unfold snocB
  refine (Runs.funT (Q := fun U => ColsOf K U.key ∧ ColsOf (.arr B) U.val) ?_ ?_).mono
    fun V ⟨U, ⟨hk, hv⟩, h1, h2⟩ => ⟨ColsOf.shape _ hk h1, ColsOf.shape _ hv h2⟩
  · intro Us hUs
    rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩
    · simp at hUs
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hUs
      have hP1k : ColsOf K P1.key := ColsOf.shape _ hPk hUs.1
      have hP1v : ColsOf (.prod (.arr B) B) P1.val := ColsOf.shape _ hPv hUs.2
      obtain ⟨k1, k2, hk_eq, hk1, hk2⟩ := hP1v
      obtain ⟨p1, m1, lo1, hi1, f1, hk1_eq, hf1⟩ := hk1
      have htk : P1.val.take 1 = [Col.arr p1 m1 lo1 hi1 f1] := by
        rw [hk_eq, hk1_eq, List.take_left' (by simp)]
      have hdr : P1.val.drop 1 = k2 := by
        rw [hk_eq, hk1_eq, List.drop_left' (by simp)]
      dsimp only
      rw [htk, hdr]
      simp only [arrCol, pure_bind]
      refine Runs.bind (I := I) Runs.posB fun plo _ => ?_
      refine Runs.posB.bind fun ppos _ => ?_
      refine (Runs.wordsB _ _).bind fun w1 _ => ?_
      refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun phi _ => ?_
      refine (runs_repath B hk2).bind fun pf2 hpf2 => ?_
      refine (runs_cellCatB B P1.n hf1 hpf2 m1 lo1 hi1 P1.n plo phi).bind fun cc hcc => ?_
      exact (Runs.canonT _).mono fun U ⟨hUk, hUv⟩ => ⟨ColsOf.shape _ hP1k hUk, ColsOf.shape _ hcc hUv⟩
    · simp at hUs
  · intro lv Us hU
    rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩ <;> try exact Typed.throw _
    have hP1 : AllGe lv P1.regs := fun a ha => hU a (by simp [ha])
    have hn1 : lv ≤ P1.n := hP1 _ (by simp [TabB.regs])
    have hv : AllGe lv (Cols.regs P1.val) := fun a ha => hP1 a (by simp [TabB.regs, Cols.regs_append, ha])
    have hv1 := mem_regs_take (k := 1) hv
    have hv2 := mem_regs_drop (k := 1) hv
    exact (Typed.arrCol _ _ hv1).bind fun x hx =>
      Typed.posB.bind fun p1 hp1 => Typed.posB.bind fun p2 hp2 =>
      Typed.wordsB.bind fun w1 hw1 => (Typed.mapB hn1 hp2 hw1).bind fun hi1 hhi1 =>
      (Typed.repath _ _ _ hv2).bind fun f2 hf2 =>
      (typed_cellCatB B hn1 hx ⟨hn1, hp1, hhi1, hf2⟩).bind fun cc _ =>
      (Typed.canonTAny _).mono fun _ _ => trivial

/-- A `tryCatch` whose body runs is the body: the handler never runs. -/
theorem Runs.tryCatch {α : Type} {Q : α → Prop} {b : Bld α} (h : BErr → Bld α) (hb : Runs I Q b) :
    Runs I Q (tryCatchThe BErr b h) := fun s => by
  obtain ⟨x, s', e, g, hp, q⟩ := hb s
  refine ⟨x, s', ?_, g, hp, q⟩
  have e' : b s = .ok (x, s') := e
  simp only [tryCatchThe, MonadExceptOf.tryCatch, StateT.run]
  rw [e']
  rfl

/-- **`compSelB` runs** on two tables whose middle sides are sides of one `B`, answering `R`'s key and `S`'s value
    shape: both branches of its `iteT` (`compBitsB`, `compGroupsT`) run. -/
theorem Runs.compSelB {A B C : Obj} {R S : TabB} (hRk : ColsOf A R.key) (hR : ColsOf B R.val)
    (hS : ColsOf B S.key) (hSv : ColsOf C S.val) {bits : Nat} (hb : bits < 2 ^ 32) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val) (compSelB bits R S) := by
  rw [compSelB_eq]
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
    (fun Us hsh => ?_) fun m Us hU => ?_).mono fun V ⟨U, hU, h1, h2⟩ => ⟨h1.trans hU.1, h2.trans hU.2⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hsh
    have hR1 := ColsOf.shape B hR a2
    have hS1 := ColsOf.shape B hS a3
    dsimp only
    unfold compSelBody
    refine (Runs.groupsB hR1 hS1).bind fun x _ => ?_
    obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
    refine (Runs.prefixB _ _ _).bind fun q _ => ?_
    obtain ⟨_, T⟩ := q
    refine (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
      (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => ?_
    refine (Runs.andB ((Runs.codeB _ _).bind fun _ _ => (Runs.codeB _ _).bind fun _ _ =>
      Runs.bitsWinB hb _ _ _ _)).bind fun c _ => ?_
    refine (Runs.iteT_of_block (BranchRuns.block (BranchRuns.compBitsB hR1 hS1) c)
      (BranchRuns.block (BranchRuns.compGroupsT (I := I) (fun R' S' y h1 h2 h3 h4 =>
        Runs.compFromWithB (ColsOf.shape A (ColsOf.shape A hRk a1) h1) (ColsOf.shape B hR1 h2)
          (ColsOf.shape B hS1 h3) (ColsOf.shape C (ColsOf.shape C hSv a4) h4) _ y)
        (fun m R' S' y hR hS hy => Typed.compFromWithB hR hS hy)
        (fun R' S' y n fg U s' h => Pushes.ns (Pushes.compFromWithB _ R' S' y) h)) c)).mono
      fun U ⟨u1, u2⟩ => ⟨u1.trans a1, u2.trans a4⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.compSelBody _ (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))).mono
      fun _ _ => trivial

/-- **`compTB` of a closed `S` runs** where `s {}` runs, answering a table of `R`'s key shape and `S`'s value side. -/
theorem Runs.compTB_closed {A B C : Obj} {R : TabB} {s : Dom → Bld TabB} (hRk : ColsOf A R.key)
    (hR : ColsOf B R.val) (hs : Runs I (fun S => ColsOf B S.key ∧ ColsOf C S.val) (s {}))
    (ran : Option (Nat × Cols)) :
    Runs I (fun U => ColsOf A U.key ∧ ColsOf C U.val) (compTB R s false ran) := by
  unfold compTB
  simp only [Bool.false_eq_true, if_false]
  exact (Runs.tryCatch _ hs).bind fun S ⟨hk, hv⟩ =>
    (Runs.compSelB hRk hR hk hv (by decide)).mono fun U ⟨u1, u2⟩ => ⟨ColsOf.shape _ hRk u1, ColsOf.shape _ hv u2⟩

/-- **A fold's round body `foldElse` runs** on tables of the shapes of the state `R0`, `Q0`, `O0`, answering as many
    registers as the state has, where its `step` runs on an accumulator and an element of the state's sides. -/
theorem runs_foldElse {E V : Obj} (left : Bool) {step : TabB → TabB → Bld TabB}
    (hstep : ∀ Q el, ColsOf (.arr E) Q.key → ColsOf V Q.val → ColsOf (.arr E) el.key → ColsOf E el.val →
      Runs I (fun U => ColsOf (.arr E) U.key ∧ ColsOf V U.val) (step Q el))
    {R0 Q0 O0 : TabB} (hRk0 : ColsOf (.arr E) R0.key) (hRv0 : ColsOf (.arr E) R0.val)
    (hQk0 : ColsOf (.arr E) Q0.key) (hQv0 : ColsOf V Q0.val)
    (hOk0 : ColsOf (.arr E) O0.key) (hOv0 : ColsOf V O0.val) {R Q O : TabB}
    (eRk : Cols.shape R.key = Cols.shape R0.key) (eRv : Cols.shape R.val = Cols.shape R0.val)
    (eQk : Cols.shape Q.key = Cols.shape Q0.key) (eQv : Cols.shape Q.val = Cols.shape Q0.val)
    (eOk : Cols.shape O.key = Cols.shape O0.key) (eOv : Cols.shape O.val = Cols.shape O0.val) :
    Runs I (fun re : Array Nat => re.size = (R0.regs ++ Q0.regs ++ O0.regs).length)
      (foldElse (peelB E left) step R Q O) := by
  have cRk := ColsOf.shape _ hRk0 eRk
  have cRv := ColsOf.shape _ hRv0 eRv
  have cQk := ColsOf.shape _ hQk0 eQk
  have cQv := ColsOf.shape _ hQv0 eQv
  have cOk := ColsOf.shape _ hOk0 eOk
  have cOv := ColsOf.shape _ hOv0 eOv
  · unfold foldElse diffB
    refine (runs_peelB E left cRk cRv).bind fun ⟨el, R'⟩ ⟨hElk, hElv, hR'k, hR'v⟩ => ?_
    refine (hstep Q el cQk cQv hElk hElv).bind fun S ⟨hSk, hSv⟩ =>
      (Runs.packT S _).bind fun S' ⟨hS'k_s, hS'v_s⟩ =>
      (Runs.coreflB el.n el.key).bind fun D ⟨hDk_s, hDv_s⟩ =>
      (runs_compB (ColsOf.shape _ hElk hDk_s) (ColsOf.shape _ hElk hDv_s) cQk cQv).bind fun C ⟨hCk_s, hCv_s⟩ =>
      (Runs.selectB (fun _ _ _ => Runs.mapB _ _ _ _ _ _ _ _)
        (fun _ _ _ _ ha _ hc => Typed.mapB ha hc hc)
        cQk cQv (ColsOf.shape _ hElk (hCk_s.trans hDk_s)) (ColsOf.shape _ cQv hCv_s)).bind fun X ⟨hXk_s, hXv_s⟩ =>
      (Runs.unionB cOk cOv (ColsOf.shape _ cQk hXk_s) (ColsOf.shape _ cQv hXv_s)).bind fun U ⟨hUk_s, hUv_s⟩ =>
      (Runs.packT U _).bind fun U' ⟨hU'k_s, hU'v_s⟩ => ?_
    rw [tabsRegs_eq, pure_bind]
    refine Runs.pure ?_
    simp only [List.size_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have eR : R'.regs.length = R0.regs.length := by
      simp only [TabB.regs_eq, List.length_cons, List.length_append,
        (ColsOf.shapeEq _ hR'k hRk0).2, (ColsOf.shapeEq _ hR'v hRv0).2]
    have eQ : S'.regs.length = Q0.regs.length := by
      simp only [TabB.regs_eq, List.length_cons, List.length_append,
        (ColsOf.shapeEq _ (ColsOf.shape _ hSk hS'k_s) hQk0).2,
        (ColsOf.shapeEq _ (ColsOf.shape _ hSv hS'v_s) hQv0).2]
    have eO : U'.regs.length = O0.regs.length := by
      simp only [TabB.regs_eq, List.length_cons, List.length_append,
        (ColsOf.shapeEq _ (ColsOf.shape _ cOk (hU'k_s.trans hUk_s)) hOk0).2,
        (ColsOf.shapeEq _ (ColsOf.shape _ cOv (hU'v_s.trans hUv_s)) hOv0).2]
    rw [eR, eQ, eO, Nat.add_assoc]

/-- `mapFoldB`'s round body: `runs_foldElse` at its step `snoc ∘ (𝟙 × (el ≫ R1))`. -/
theorem runs_foldElse_map {A B : Obj} (R1 : TabB) (hRk : ColsOf A R1.key) (hRv : ColsOf B R1.val)
    {R0 Q0 O0 : TabB} (hRk0 : ColsOf (.arr A) R0.key) (hRv0 : ColsOf (.arr A) R0.val)
    (hQk0 : ColsOf (.arr A) Q0.key) (hQv0 : ColsOf (.arr B) Q0.val)
    (hOk0 : ColsOf (.arr A) O0.key) (hOv0 : ColsOf (.arr B) O0.val) {R Q O : TabB}
    (eRk : Cols.shape R.key = Cols.shape R0.key) (eRv : Cols.shape R.val = Cols.shape R0.val)
    (eQk : Cols.shape Q.key = Cols.shape Q0.key) (eQv : Cols.shape Q.val = Cols.shape Q0.val)
    (eOk : Cols.shape O.key = Cols.shape O0.key) (eOv : Cols.shape O.val = Cols.shape O0.val) :
    Runs I (fun re : Array Nat => re.size = (R0.regs ++ Q0.regs ++ O0.regs).length)
      (foldElse (peelB A true) (fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R1))) R Q O) :=
  runs_foldElse true (fun Q el hQk hQv hElk hElv => (runs_compB hElk hElv hRk hRv).bind fun c ⟨hck_s, hcv_s⟩ =>
      (runs_pairB (.arr A) (.arr B) B hQk hQv (ColsOf.shape _ hElk hck_s) (ColsOf.shape _ hRv hcv_s)).bind
        fun p ⟨hpk, hpv⟩ => runs_snocB B hpk hpv)
    hRk0 hRv0 hQk0 hQv0 hOk0 hOv0 eRk eRv eQk eQv eOk eOv

private theorem foldElseRuns_map {A B : Obj} (R1 : TabB) (hRk : ColsOf A R1.key) (hRv : ColsOf B R1.val)
    (R0 Q0 O0 : TabB) (hRk0 : ColsOf (.arr A) R0.key) (hRv0 : ColsOf (.arr A) R0.val)
    (hQk0 : ColsOf (.arr A) Q0.key) (hQv0 : ColsOf (.arr B) Q0.val)
    (hOk0 : ColsOf (.arr A) O0.key) (hOv0 : ColsOf (.arr B) O0.val) :
    FoldElseRuns I (peelB A true) (fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R1))) R0 Q0 O0 := by
  intro R Q O eRk eRv eQk eQv eOk eOv m fg hfo
  obtain ⟨re, ⟨js, n', fs', gs', pre'⟩, he, -, hp, hs⟩ :=
    runs_foldElse_map (I := I) R1 hRk hRv hRk0 hRv0 hQk0 hQv0 hOk0 hOv0 eRk eRv eQk eQv eOk eOv
      (#[], m, fg.1, fg.2, fun _ => Pure.pure none)
  obtain ⟨_, _, hf, hG, -⟩ := grows_foldElse_map (I := I) A B R1 R Q O _ _ _ he hfo (by simp [Instr.callsB])
  simp only at hp; subst hp
  exact ⟨re, js, n', (fs', gs'), he, hs, hf, hG⟩

private theorem stepSpec_map (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {base : Array Val} {Rv : Tab A B} {R1 : TabB} (hRk : ColsOf A R1.key) (hRv : ColsOf B R1.val)
    (wR : Rv.WF) (hR : TabHolds R1 Rv base) :
    StepSpecFrom I base (K := .arr A) (E := A) (V := .arr B)
      (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R1))) := by
  intro P el S Q El fg rs kk out hbase hQk hQv hElk hElv hQ hEl wP wEl hst hfo hIg hkk
  obtain ⟨c, hc_comp, hst⟩ := Except.bind_eq_ok'.1 hst
  obtain ⟨p, hp_pair, hsnoc⟩ := Except.bind_eq_ok'.1 hst
  have wc : c.WF := Tab.comp_wf hc_comp wEl wR
  have wp : p.WF := Tab.pair_wf hp_pair wP wc
  dsimp only
  simp only [bind_assoc]
  have hR_rs : TabHolds R1 Rv rs := mapM_extends hbase hR
  refine compWithB_builds hc h63 (.arr A) A B (bound := Tab.blockRows)
    (packT_tabSpecWF h63) wEl wR hElk hElv hRk hRv hEl hR_rs
    (Tab.compWith_eq_from (bound := Tab.blockRows) hc_comp wEl wR) hfo
    fun fg1 C1 ys1 he1 hf1 ho1 hCk_s hCv_s hC1 => ?_
  have hCk : ColsOf (.arr A) C1.key := ColsOf.shape _ hElk hCk_s
  have hCv : ColsOf B C1.val := ColsOf.shape _ hRv hCv_s
  refine pairB_builds hc h63 wP wc hQk hQv hCk hCv hQ.app hC1 hp_pair ho1
    fun fg2 P1 ys2 he2 hf2 ho2 hPk hPv hP1 => ?_
  refine snocB_builds hc h63 hsnoc wp hPk hPv hP1 ho2
    fun fg3 U ys3 he3 hf3 ho3 hUk hUv hU => ?_
  obtain ⟨e1, he1'⟩ := he1
  obtain ⟨e2, he2'⟩ := he2
  obtain ⟨e3, he3'⟩ := he3
  simpa only [Array.append_assoc] using hkk fg3 U (ys1 ++ ys2 ++ ys3)
    ⟨e1 ++ e2 ++ e3, by rw [he3', he2', he1']; simp only [Array.append_assoc]⟩
    (hf1.trans (hf2.trans hf3)) ho3 hUk hUv (by simpa only [Array.append_assoc] using hU)

/-- **`mapFoldB` builds `Tab.map`'s left fold**: `funT2_builds`, `arrCol`, `m + 2`, `nilB_builds`,
    `zeroB_builds`, `foldLoop_builds` (`foldElse_builds_from` over `peelB_left_builds` + `compWithB_builds` +
    `pairB_builds` + `snocB_builds`, and `FoldElseRuns`), and `three` extracting `Y`. -/
theorem mapFoldB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {Iv : Tab (.arr A) (.arr A)} {Rv : Tab A B} {P0 Z Y : Tab (.arr A) (.arr B)}
    {I' R' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hB : ∃ c, ColsOf B c)
    (hIk : ColsOf (.arr A) I'.key) (hIv : ColsOf (.arr A) I'.val) (hI : TabHolds I' Iv rs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (wI : Iv.WF) (wR : Rv.WF)
    (hP0 : Tab.nil (B := B) Iv.key = .ok P0) (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hfo : Ordered fg.1) (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (mapFoldB A B I' R' >>= kk) rs out := by
  unfold mapFoldB
  obtain ⟨I1, R1, hUs, hsI1, hsI2, hsR1, hsR2, hr1, hs1⟩ := tabsAt_two I' R' rs.size
  have hcI : ColsOf (.arr A) I1.key := ColsOf.shape _ hIk hsI1
  have hcIv : ColsOf (.arr A) I1.val := ColsOf.shape _ hIv hsI2
  have hcRk : ColsOf A R1.key := ColsOf.shape _ hRk hsR1
  have hcRv : ColsOf B R1.val := ColsOf.shape _ hRv hsR2
  let pvl : List Val := tabVals Iv ++ tabVals Rv
  let RegA : List Nat := I'.regs ++ R'.regs
  have hA : tabsRegs [I', R'] = Pure.pure RegA := by rw [tabsRegs_eq]; simp [RegA]
  have hAm : RegA.mapM (fun i => rs[i]?) = some pvl := by
    simp only [RegA, pvl]; rw [List.mapM_append, hI, hR]; rfl
  have ha : ∀ who, RegA.toArray.mapM (reg rs who) = .ok pvl.toArray := fun _ => reads_of hAm
  have hAl : RegA.length = pvl.length := mapM_get_length hAm
  let P : TabB → Prop := fun W => ColsOf (.arr A) W.key ∧ ColsOf (.arr B) W.val
  let o : Array Val := (tabVals Y).toArray
  let stepB := fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R1))
  let bodyB : Bld TabB := do
    let (m, _, _, _) ← arrCol "F" I1.key
    foldRoundsB (peelB A true) stepB (← call1 (kernel% USize.add) #[m, ← lit (.size 2)])
      I1 (← nilB B I1.n I1.key) (← zeroB (.arr A) (.arr B))
  have hBld : ∃ fg1, Builds abiOf I fg fg1 (bodyB >>= answerRegs P) (rs ++ pvl.toArray) o := by
    have g : (I1.regs ++ R1.regs).mapM (fun i => (rs ++ pvl.toArray)[i]?) = some pvl := by
      rw [hr1, hs1, List.range'_append_1, ← List.length_append, show (I'.regs ++ R'.regs).length = pvl.length from hAl]
      exact mapM_range_append rs pvl
    obtain ⟨gI, gR⟩ := mapM_split (by rw [hr1, List.length_range']; exact mapM_get_length hI) g
    have eI : I1.regs = I1.n :: (Cols.regs I1.key ++ Cols.regs I1.val) := by simp [TabB.regs, Cols.regs_append]
    rw [eI] at gI
    obtain ⟨hnI, gIkv⟩ := mapM_get_cons gI
    obtain ⟨gIk, _⟩ := mapM_split (ColsOf.regs_length hcI Iv.key) gIkv
    obtain ⟨t, ht⟩ := Vals.regVals_arr Iv.key
    obtain ⟨p, mm, lo, hi, f, hIk_eq, -⟩ := id hcI
    have hcol : Cols.regs I1.key = mm :: (lo :: hi :: Cols.regs f) := by rw [hIk_eq]; simp [Cols.regs, Col.regs]
    have hmm : (rs ++ pvl.toArray)[mm]? = some (.size Iv.key.1) := by
      have := gIk; rw [hcol, ht] at this; exact (mapM_get_cons this).1
    have harr : arrCol "F" I1.key = Pure.pure (mm, lo, hi, f) := by rw [hIk_eq]; rfl
    dsimp only [bodyB]
    simp only [bind_assoc, harr, pure_bind]
    refine litE fun z Rz hz hEz => ?_
    refine Builds.bind1F (Free.call1 _ _) (addB_builds (a := mm) (b := z) (av := Iv.key.1) (bv := 2) (hEz hmm) hz)
      fun c Rc hc_add hEc => ?_
    have e_add : Extends (rs ++ pvl.toArray) Rc := fun h => hEc (hEz h)
    refine nilB_builds h63 hP0 hcI hB (e_add hnI) (mapM_extends e_add gIk) hfo
      fun fg2 U ys2 he2 hf2 ho2 hUk hUv hU => ?_
    refine zeroB_builds hZ hUk hUv fun U2 ys3 hU2k hU2v hU2 => ?_
    have hcR : ((Rc ++ ys2) ++ ys3)[c]? = some (.size (Iv.key.1 + 2)) := get_app (get_app hc_add)
    have hRI : TabHolds I1 Iv (Rc ++ ys2 ++ ys3) := by
      unfold TabHolds; rw [eI]; exact mapM_get_app (mapM_get_app (mapM_extends e_add gI))
    have hPU : TabHolds U P0 (Rc ++ ys2 ++ ys3) := by unfold TabHolds; exact mapM_get_app hU
    have hOU : TabHolds U2 Z (Rc ++ ys2 ++ ys3) := by unfold TabHolds; exact hU2
    have hA3 : tabsRegs [I1, U, U2] = Pure.pure (I1.regs ++ U.regs ++ U2.regs) := by rw [tabsRegs_eq]; simp
    have hgR_ext : TabHolds R1 Rv (Rc ++ ys2 ++ ys3) :=
      mapM_extends (fun h => get_app (get_app (e_add h))) gR
    have hStep : StepSpecFrom I (Rc ++ ys2 ++ ys3) (K := .arr A) (E := A) (V := .arr B)
        (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv))) stepB :=
      stepSpec_map hc h63 hcRk hcRv wR hgR_ext
    have hElse : FoldElseSpecFrom I (Rc ++ ys2 ++ ys3) Tab.peelL
        (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv))) (peelB A true) stepB :=
      foldElse_builds_from tagOff_total h63 (peelL_spec hc h63) hStep
        (fun _ _ h w => Tab.peelL_wf h w)
        (fun P el T h wP wEl => by
          obtain ⟨c, h1, h2⟩ := Except.bind_eq_ok'.1 h
          obtain ⟨p, h3, h4⟩ := Except.bind_eq_ok'.1 h2
          exact Tab.snoc_wf h4 (Tab.pair_wf h3 wP (Tab.comp_wf h1 wEl wR)))
    rw [foldRoundsB_eq]
    simp only [hA3, bind_assoc, pure_bind]
    obtain ⟨fg3, r', p', _, hL⟩ := foldLoop_builds_from hElse (fun _ _ h w => Tab.peelL_wf h w)
      (fun P el T h wP wEl => by
        obtain ⟨c, h1, h2⟩ := Except.bind_eq_ok'.1 h
        obtain ⟨p, h3, h4⟩ := Except.bind_eq_ok'.1 h2
        exact Tab.snoc_wf h4 (Tab.pair_wf h3 wP (Tab.comp_wf h1 wEl wR)))
      hcI hcIv hUk hUv hU2k hU2v
      (foldElseRuns_map R1 hcRk hcRv I1 U U2 hcI hcIv hUk hUv hU2k hU2v)
      (fun h => h) ho2 (hf2.2.2 hIg) hcR hRI hPU hOU wI (Tab.nil_wf hP0 wI.1) (Tab.zero_wf hZ) hY
    refine ⟨fg3, Builds.bind hL fun s xs hs => ?_⟩
    obtain ⟨Rr, Qq, Oo, h3, hOk, hOv, hOo⟩ := three_read hcI hcIv hUk hUv hU2k hU2v r' p' Y (holds_of_reg (hs ""))
    simp only [h3, pure_bind]
    exact Builds.answerRegs (P := P) ⟨hOk, hOv⟩ (tabsRegs_eq _) fun who => by simpa [o] using reads_of (who := who) hOo
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hBld
  have hm1 : AllGe rs.size I1.regs := fun a ha => by rw [hr1, List.mem_range'_1] at ha; omega
  have hm2 : AllGe rs.size R1.regs := fun a ha => by rw [hs1, List.mem_range'_1] at ha; omega
  have hTy_body : Typed rs.size (fun _ => True) bodyB := by
    dsimp only [bodyB]
    have hm1n : rs.size ≤ I1.n := hm1 _ (by simp [TabB.regs])
    have hm1k : AllGe rs.size (Cols.regs I1.key) := fun a ha => hm1 a (by simp [TabB.regs, Cols.regs_append, ha])
    refine (Typed.arrCol _ _ hm1k).bind fun ⟨mm, lo, hi, f⟩ ⟨hmm, _⟩ =>
      (Typed.lit _).bind fun l hl =>
      (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind fun kc _ =>
      (typed_nilB B hm1n hm1k).bind fun Q hQ => (Typed.zeroB (.arr A) (.arr B)).bind fun O hO =>
      Typed.foldRoundsB (fun m R Q O hRr hQr _ => typed_foldElse_map A B R1 R Q O hRr hQr) _ hm1 hQ hO
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := RegA.length) (rs := rs) hTy_body
  refine funT_builds (P := P) (Us := [I1, R1]) (ctys := ctys) (o := o) hA ha (by simpa [RegA] using hUs) (hB1 #[]) hfo
    (fun Ts => by
      rcases Ts with _ | ⟨I0', _ | ⟨R0', _ | ⟨_, _⟩⟩⟩ <;> try exact Grows.throw _
      refine Grows.bind (by unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _) fun _ =>
        (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
        (grows_nilB _ _ _).bind fun _ => (Grows.zeroB _ _).bind fun _ =>
        Grows.foldRoundsB (fun R Q O => grows_foldElse_map A B R0' R Q O) _ _ _ _)
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys h hR hy is) ?_
  intro U' ⟨hsk', hsv'⟩ fg2 Rr W ys he hf ho' hRr hW
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : Rr.toList.length = ([U'].flatMap TabB.regs).length := by
    have h1 := mapM_ok_size (hRr "")
    simp only [o, List.size_toArray] at h1
    simp [h1, TabB.regs_length hsk' hsv' Y]
  obtain ⟨V', f1, f2, -, f4, f5⟩ := u4 Rr.toList [] hl
  rw [List.append_nil] at f1
  obtain rfl : W = V' := by
    have := pure_inj (hW.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hRr "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e1', he1⟩ := he
  exact hkk fg2 W ys ⟨a1 ++ e1', by rw [he1, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e1', he1⟩ hf)) ho'
    (ColsOf.shape _ hsk' f4) (ColsOf.shape _ hsv' f5) (by simpa [o] using hread)

/-! ### `Runs` of `mapFoldB`: the run the `iteT` branch not taken needs -/

theorem Runs.noneAtomB (z : Nat) (t : QAtomicType) (p : String) :
    Runs I (fun r => ∃ e, r = [.atom p t e]) (Plan.noneAtomB z t p) := by
  unfold Plan.noneAtomB
  exact (Runs.wordsB _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun e _ => Runs.pure ⟨e, rfl⟩

/-- `defaultColsB` runs on a side of `A` with a plan layout, answering columns of `A`. -/
theorem Runs.defaultColsB (A : Obj) :
    ∀ {o : Bool} {n : USize} (x : ValsB o A n) {c0 : Cols} (p : String), ColsOf A c0 →
    Runs I (ColsOf A) (Plan.defaultColsB A x p) := by
  match A with
  | .fix _ => intro o n x c0 p hA; exact hA.elim
  | .atom t =>
    intro o n x c0 p _
    simp only [Plan.defaultColsB]
    exact (Runs.lit _).bind fun r _ => Runs.pure ⟨p, r, rfl⟩
  | .prod a b =>
    intro o n x c0 p hA
    obtain ⟨_, _, -, hca, hcb⟩ := hA
    simp only [Plan.defaultColsB]
    exact (Runs.defaultColsB a x.1 _ hca).bind fun U hU => (Runs.defaultColsB b x.2 _ hcb).bind fun U2 hU2 =>
      Runs.pure ⟨U, U2, rfl, hU, hU2⟩
  | .arr b | .set b | .nonEmpty b =>
    intro o n x c0 p hA
    obtain ⟨k, lo, hi, f⟩ := x
    obtain ⟨_, _, _, _, _, -, hcf⟩ := hA
    simp only [Plan.defaultColsB, bind_assoc, pure_bind]
    exact (Runs.lit _).bind fun r0 _ => (Runs.lit _).bind fun r1 _ => (Runs.lit _).bind fun r2 _ =>
      (Runs.defaultColsB b f _ hcf).bind fun U hU => Runs.pure ⟨p, r0, r1, r2, U, rfl, hU⟩
  | .one => intro o n x c0 p _; simp only [Plan.defaultColsB]; exact Runs.pure rfl
  | .sum a b =>
    intro o n x c0 p hA
    cases hv : ValsB.view x with
    | opt h e =>
      simp only [Plan.defaultColsB, hv, bind_assoc, pure_bind]
      exact (Runs.lit _).bind fun r _ => Runs.pure (by simp only [ColsOf, h]; exact ⟨p, r, rfl⟩)
    | gen h tag l rr =>
      simp only [ColsOf, h] at hA
      obtain ⟨_, _, _, _, -, hca, hcb⟩ := hA
      simp only [Plan.defaultColsB, hv, bind_assoc, pure_bind]
      exact (Runs.lit _).bind fun rt _ => (Runs.defaultColsB a l _ hca).bind fun U hU =>
        (Runs.defaultColsB b rr _ hcb).bind fun U2 hU2 =>
        Runs.pure (by simp only [ColsOf, h]; exact ⟨p, rt, U, U2, rfl, hU, hU2⟩)

/-- `noneB` runs on a side of `A` with a plan layout whose `Vals.none` exists, answering columns of `A`. -/
theorem Runs.noneB (z : Nat) (A : Obj) :
    ∀ {c0 : Cols} {x : Vals A 0} (p : String), ColsOf A c0 → Vals.none A = .ok x →
    Runs I (ColsOf A) (Plan.noneB z A p) := by
  match A with
  | .fix _ => intro c0 x p hA; exact hA.elim
  | .atom t =>
    intro c0 x p _ _
    unfold Plan.noneB
    exact (Runs.noneAtomB z t p).mono fun _ ⟨e, h⟩ => ⟨p, e, h⟩
  | .prod a b =>
    intro c0 x p hA hx
    obtain ⟨_, _, -, hca, hcb⟩ := hA
    unfold Vals.none at hx
    obtain ⟨xa, ha, hx⟩ := except_bind_ok hx
    obtain ⟨xb, hb, -⟩ := except_bind_ok hx
    unfold Plan.noneB
    exact (Runs.noneB z a _ hca ha).bind fun U hU => (Runs.noneB z b _ hcb hb).bind fun U2 hU2 =>
      Runs.pure ⟨U, U2, rfl, hU, hU2⟩
  | .nonEmpty b =>
    intro c0 x p hA hx
    obtain ⟨_, _, _, _, _, -, hcf⟩ := hA
    unfold Vals.none at hx
    obtain ⟨f, hf, -⟩ := except_bind_ok hx
    unfold Plan.noneB
    simp only [hf, bind_assoc, pure_bind]
    exact (Runs.wordsB _ _).bind fun _ _ => (Runs.lit _).bind fun r0 _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun lo _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun hi _ =>
      (Runs.defaultColsB b f _ hcf).bind fun U hU => Runs.pure ⟨p, r0, lo, hi, U, rfl, hU⟩
  | .arr b | .set b =>
    intro c0 x p hA hx
    obtain ⟨_, _, _, _, _, -, hcf⟩ := hA
    unfold Vals.none at hx
    obtain ⟨_, -, hx⟩ := except_bind_ok hx
    obtain ⟨_, -, hx⟩ := except_bind_ok hx
    obtain ⟨f, hf, -⟩ := except_bind_ok hx
    unfold Plan.noneB
    exact (Runs.wordsB _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun lo _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun hi _ =>
      (Runs.noneB z b _ hcf hf).bind fun U hU => Runs.pure ⟨p, z, lo, hi, U, rfl, hU⟩
  | .one => intro c0 x p _ _; unfold Plan.noneB; exact Runs.pure rfl
  | .sum a b =>
    intro c0 x p hA hx
    unfold Vals.none at hx
    unfold Plan.noneB
    split at hx
    · rename_i t hband
      simp only [hband]
      exact (Runs.noneAtomB z t p).mono fun _ ⟨e, h⟩ => by simp only [ColsOf, hband]; exact ⟨p, e, h⟩
    · rename_i hband
      simp only [ColsOf, hband] at hA
      obtain ⟨_, _, _, _, -, hca, hcb⟩ := hA
      obtain ⟨_, -, hx⟩ := except_bind_ok hx
      obtain ⟨xa, ha, hx⟩ := except_bind_ok hx
      obtain ⟨xb, hb, -⟩ := except_bind_ok hx
      simp only [hband, bind_assoc, pure_bind]
      exact (Runs.wordsB _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun tg _ =>
        (Runs.noneB z a _ hca ha).bind fun U hU => (Runs.noneB z b _ hcb hb).bind fun U2 hU2 =>
        Runs.pure (by simp only [ColsOf, hband]; exact ⟨p, tg, U, U2, rfl, hU, hU2⟩)

theorem Runs.zeroB {A B : Obj} {cA cB : Cols} {xa : Vals A 0} {xb : Vals B 0} (hcA : ColsOf A cA)
    (hcB : ColsOf B cB) (ha : Vals.none A = .ok xa) (hb : Vals.none B = .ok xb) :
    Runs I (fun T => ColsOf A T.key ∧ ColsOf B T.val) (Plan.zeroB A B) := by
  unfold Plan.zeroB
  exact (Runs.lit _).bind fun z _ => (Runs.noneB z A _ hcA ha).bind fun k hk =>
    (Runs.noneB z B _ hcB hb).bind fun v hv => Runs.pure ⟨hk, hv⟩

theorem Runs.nilB (B : Obj) (n : Nat) {X cB : Cols} {xb : Vals B 0} (hcB : ColsOf B cB)
    (hb : Vals.none B = .ok xb) :
    Runs I (fun U => Cols.shape U.key = Cols.shape X ∧ ColsOf (.arr B) U.val) (Plan.nilB B n X) := by
  unfold Plan.nilB
  refine (Runs.funV (Q := fun U => Cols.shape U.key = Cols.shape X ∧ ColsOf (.arr B) U.val)
    (fun n' X' Ts' hX' _ => ?_) (fun m n' X' Ts' hn _ _ => ?_)).mono
    fun V ⟨U, ⟨hk, hv⟩, h1, h2⟩ => ⟨h1.trans hk, ColsOf.shape _ hv h2⟩
  · exact (Runs.wordsB _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun zz _ =>
      (Runs.lit _).bind fun z0 _ => (Runs.noneB z0 B _ hcB hb).bind fun f hf =>
      (Runs.canonT _).mono fun U ⟨hk, hv⟩ => ⟨hk.trans hX', ColsOf.shape _ ⟨"", z0, zz, zz, f, rfl, hf⟩ hv⟩
  · exact Typed.wordsB.bind fun c hc => (Typed.mapB hn hc hc).bind fun _ _ => (Typed.lit _).bind fun z0 hz0 =>
      (Typed.noneB hz0 B ".e").bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial

/-- `foldRoundsB` runs when its round body `foldElse` runs on tables of the state's shapes, answering a table of
    `out`'s shape. -/
theorem Runs.foldRoundsB {peelB : TabB → Bld (TabB × TabB)} {stepB : TabB → TabB → Bld TabB} (k : Nat)
    {rest P out : TabB}
    (hE : ∀ R Q O : TabB, Cols.shape R.key = Cols.shape rest.key → Cols.shape R.val = Cols.shape rest.val →
      Cols.shape Q.key = Cols.shape P.key → Cols.shape Q.val = Cols.shape P.val → Cols.shape O.key = Cols.shape out.key →
      Cols.shape O.val = Cols.shape out.val →
      Runs I (fun re : Array Nat => re.size = (rest.regs ++ P.regs ++ out.regs).length) (foldElse peelB stepB R Q O)) :
    Runs I (fun T => Cols.shape T.key = Cols.shape out.key ∧ Cols.shape T.val = Cols.shape out.val)
      (Plan.foldRoundsB peelB stepB k rest P out) := by
  rw [foldRoundsB_eq]
  have hA : tabsRegs [rest, P, out] = Pure.pure (rest.regs ++ P.regs ++ out.regs) := by rw [tabsRegs_eq]; simp
  rw [hA, pure_bind]
  refine (Runs.loop fun n => ?_).bind fun s hs => ?_
  · obtain ⟨R, Q, O, h3, s1, s2, s3, s4, s5, s6, -⟩ := tabsAt_three rest P out
      (List.range' n (rest.regs ++ P.regs ++ out.regs).toArray.size) (by simp [Nat.add_assoc])
    unfold foldRound
    simp only [List.toList_toArray, h3, pure_bind]
    exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
      (Runs.ite (k := (rest.regs ++ P.regs ++ out.regs).toArray.size) (Runs.pure (by simp))
        ((hE R Q O s1 s2 s3 s4 s5 s6).mono fun re h => by simpa using h)).bind fun _ hnx => Runs.pure hnx
  · obtain ⟨R, Q, O, h3, -, -, -, -, s5, s6, -⟩ := tabsAt_three rest P out s.toList (by simp at hs; simp [hs, Nat.add_assoc])
    rw [h3, pure_bind]
    exact Runs.pure ⟨s5, s6⟩

/-- The `funT` body of `mapFoldB` (`EmitC.lean:1671-1676`), exposed so its typing is one lemma for `Runs.mapFoldB` and
    `Typed.mapFoldBAny`; each states it against `Plan.mapFoldB` unfolded, so a drift fails to elaborate. -/
def mapFoldBody (A B : Obj) : List TabB → Bld TabB
  | [I, R] => do
    let (m, _, _, _) ← arrCol "F" I.key
    foldRoundsB (peelB A true) (fun acc el => do snocB B (← pairB (.arr A) (.arr B) B acc (← compB el R)))
      (← call1 (kernel% USize.add) #[m, ← lit (.size 2)]) I (← nilB B I.n I.key) (← zeroB (.arr A) (.arr B))
  | _ => throw "F(R)'s fold: not two tables"

/-- `mapFoldBody` on tables above `m`: `arrCol`, `lit`, `call1`, `nilB`, `zeroB`, `foldRoundsB` over
    `typed_foldElse_map`. -/
theorem Typed.mapFoldBody {m : Nat} (A B : Obj) {Us : List TabB} (hU : AllGe m (Us.flatMap TabB.regs)) :
    Typed m (fun _ => True) (Plan.mapFoldBody A B Us) := by
  rcases Us with _ | ⟨I1, _ | ⟨R1, _ | ⟨_, _⟩⟩⟩ <;> try exact Typed.throw _
  have hm1 : AllGe m I1.regs := fun a ha => hU a (by simp [ha])
  have hm1n : m ≤ I1.n := hm1 _ (by simp [TabB.regs])
  have hm1k : AllGe m (Cols.regs I1.key) := fun a ha => hm1 a (by simp [TabB.regs, Cols.regs_append, ha])
  exact (Typed.arrCol _ _ hm1k).bind fun ⟨mm, lo, hi, f⟩ ⟨hmm, _⟩ =>
    (Typed.lit _).bind fun l hl =>
    (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind fun _ _ =>
    (typed_nilB B hm1n hm1k).bind fun Q hQ => (Typed.zeroB (.arr A) (.arr B)).bind fun O hO =>
    Typed.foldRoundsB (fun m R Q O hRr hQr _ => typed_foldElse_map A B R1 R Q O hRr hQr) _ hm1 hQ hO

/-- **`mapFoldB` runs** on tables `I'` (arrays of `A`, both sides) and `R'` (`A ⟶ B`) where `B` has a plan layout and
    `𝟘` at `[A] ⟶ [B]` exists, answering a table `[A] ⟶ [B]`: `funT`, `nilB`, `zeroB`, `foldRoundsB` over
    `runs_foldElse_map`. -/
theorem Runs.mapFoldB {A B : Obj} {I' R' : TabB} (hIk : ColsOf (.arr A) I'.key) (hIv : ColsOf (.arr A) I'.val)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hB : ∃ c, ColsOf B c)
    (hZ : ∃ Z : Tab (.arr A) (.arr B), Tab.zero = .ok Z) :
    Runs I (fun U => ColsOf (.arr A) U.key ∧ ColsOf (.arr B) U.val) (Plan.mapFoldB A B I' R') := by
  obtain ⟨cB, hcB⟩ := hB
  obtain ⟨Z, hZ⟩ := hZ
  unfold Tab.zero at hZ
  obtain ⟨xa, ha, hZ⟩ := except_bind_ok hZ
  obtain ⟨xb, hb, -⟩ := except_bind_ok hZ
  have hb' := hb
  unfold Vals.none at hb'
  obtain ⟨_, -, hb'⟩ := except_bind_ok hb'
  obtain ⟨_, -, hb'⟩ := except_bind_ok hb'
  obtain ⟨_, hnB, -⟩ := except_bind_ok hb'
  have hcaB : ColsOf (.arr B) [.arr "" 0 0 0 cB] := ⟨"", 0, 0, 0, cB, rfl, hcB⟩
  unfold Plan.mapFoldB
  refine (Runs.funT (Q := fun U => ColsOf (.arr A) U.key ∧ ColsOf (.arr B) U.val) ?_ ?_).mono
    fun V ⟨U, ⟨hk, hv⟩, h1, h2⟩ => ⟨ColsOf.shape _ hk h1, ColsOf.shape _ hv h2⟩
  · intro Us hUs
    rcases Us with _ | ⟨I1, _ | ⟨R1, _ | ⟨_, _⟩⟩⟩
    · simp at hUs
    · simp at hUs
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hUs
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hUs
      have cI := ColsOf.shape _ hIk h1
      have cIv := ColsOf.shape _ hIv h2
      have cRk := ColsOf.shape _ hRk h3
      have cRv := ColsOf.shape _ hRv h4
      obtain ⟨p, mm, lo, hi, f, hIk_eq, -⟩ := id cI
      have harr : arrCol "F" I1.key = Pure.pure (mm, lo, hi, f) := by rw [hIk_eq]; rfl
      simp only [harr, pure_bind]
      exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
        (Runs.nilB B I1.n hcB hnB).bind fun Q ⟨hQk_s, hQv⟩ =>
        (Runs.zeroB (A := .arr A) (B := .arr B) cI hcaB ha hb).bind fun O ⟨hOk, hOv⟩ =>
        (Runs.foldRoundsB _ fun R Q' O' e1 e2 e3 e4 e5 e6 =>
          runs_foldElse_map R1 cRk cRv cI cIv (ColsOf.shape _ cI hQk_s) hQv hOk hOv e1 e2 e3 e4 e5 e6).mono
        fun T ⟨t1, t2⟩ => ⟨ColsOf.shape _ hOk t1, ColsOf.shape _ hOv t2⟩
    · simp at hUs
  · exact fun m Us hU => Typed.mapFoldBody A B hU

/-- `mapFoldB` is typed above any `m`, whatever registers `I'`, `R'` hold: its body is never spliced (`lit`, `call1`
    come first). -/
theorem Typed.mapFoldBAny {m : Nat} (A B : Obj) (I' R' : TabB) :
    Typed m (fun V => AllGe m V.regs) (Plan.mapFoldB A B I' R') := by
  unfold Plan.mapFoldB
  refine Typed.funTNS (fun Us hU => Typed.mapFoldBody A B hU) fun Us n fg U s' h => Pushes.ns ?_ h
  rcases Us with _ | ⟨I1, _ | ⟨R1, _ | ⟨_, _⟩⟩⟩ <;> try exact Pushes.throw _
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol _ _ fun a _ => z a)) fun ⟨mm, _, _, _⟩ => ?_
  dsimp only
  refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun l => Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _)
    fun _ => Pushes.typed (Q := fun _ => True) ?_
  exact (typed_nilB B (z _) fun a _ => z a).bind fun Q hQ => (Typed.zeroB (.arr A) (.arr B)).bind fun O hO =>
    Typed.foldRoundsB (fun m R Q O hRr hQr _ => typed_foldElse_map A B R1 R Q O hRr hQr) _ (fun a _ => z a) hQ hO

/-- `mapFoldB` only appends plan functions: `funT` over `arrCol`, `lit`, `call1`, `nilB`, `zeroB`, `foldRoundsB`. -/
theorem Grows.mapFoldB (A B : Obj) (I' R' : TabB) : Grows I (Plan.mapFoldB A B I' R') := by
  unfold Plan.mapFoldB
  refine Grows.funT fun Ts => ?_
  rcases Ts with _ | ⟨I0', _ | ⟨R0', _ | ⟨_, _⟩⟩⟩ <;> try exact Grows.throw _
  refine Grows.bind (by unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _) fun _ =>
    (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (grows_nilB _ _ _).bind fun _ => (Grows.zeroB _ _).bind fun _ =>
    Grows.foldRoundsB (fun R Q O => grows_foldElse_map A B R0' R Q O) _ _ _ _

end Rel.Lang.Plan
