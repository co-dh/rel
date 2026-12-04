module

public import Rel.Lang.PlanSound

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

private theorem kids_slotsOk (k : Nat) (A : Obj) {Γ : Slots}
    {C D : Obj} (t : Tm C D) (h : t.SlotsOk Γ) : ((t.kids k A).getD .zero).SlotsOk Γ := by
  have hm (X Y : Obj) : (Tm.memAt X Y).SlotsOk Γ := by
    cases X <;> simp only [Tm.memAt] <;> (try split) <;> (try subst_vars) <;> trivial
  have hi (X Y : Obj) : (Tm.idAt X Y).SlotsOk Γ := by
    unfold Tm.idAt; split <;> (try subst_vars) <;> trivial
  induction t
  case arg f x _ _ =>
    cases f <;> unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;>
      simp_all (config := {decide := true}) [Tm.SlotsOk, hm, hi]
  all_goals unfold Tm.kids <;> (try dsimp only) <;> (repeat' split) <;> (try subst_vars) <;>
    simp_all [Tm.SlotsOk]

private def compKnown {A B C : Obj} (d : Bool) (M : Tab A B) : Except String (Known B C) :=
  if d then (fun p => { dom := some p }) <$> Vals.nub M.val else pure {}

private def compRound {A B C : Obj} (d : Bool) (T : Known B C → Except String (Tab B C))
    (M : Tab A B) : Except String (Tab A C) := do
  M.compSel Tab.bitsMax (← T (← compKnown d M))

/-- A builder that supplies a table to its continuation, tracking the registers and functions it preserves. -/
private def BuildsTable (I : Array Fun × Array Fun → Prop) {A B : Obj} (T : Tab A B) (b : Bld TabB)
    (fg : Array Fun × Array Fun) (rs : Array Val) : Prop :=
  ∀ {kk : TabB → Bld (Array Nat)} {out : Array Val},
    (∀ (fg' : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg'.1 = fg.1 ++ e) →
      GExt I fg fg' → Ordered fg'.1 → ColsOf A W.key → ColsOf B W.val → TabHolds W T (rs ++ ys) →
      ∃ fg'', Builds abiOf I fg' fg'' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (b >>= kk) rs out

private theorem compRound_sound {Γ : Slots} {A B C : Obj} {d : Bool}
    {M : Tab A B} {T : Known B C → Except String (Tab B C)} {S : Tab A C}
    {s : Dom → Bld TabB} {R0 : Array Val} {Q : Shape → Prop} {R : Core.Rel B.El C.El}
    (bs : BldSound Γ R0 Q s R T) (hq : Q (d, false, false))
    (hb : ∃ c, ColsOf B c) (hc : ∃ c, ColsOf C c) (wM : M.WF) (hS : compRound d T M = .ok S)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hsel : CompSelSpec (Slots.Ok Γ) A B C (CompSelTot A B C) Tab.bitsMax) :
    S.WF ∧ (∀ a c, S.Holds a c ↔ ∃ b, M.Holds a b ∧ R b c) ∧
    ∀ {M' fg rs}, Extends R0 rs → ColsOf A M'.key → ColsOf B M'.val → TabHolds M' M rs →
      Ordered fg.1 → Slots.Ok Γ fg → BuildsTable (Slots.Ok Γ) S (compTB M' s d) fg rs := by
  obtain ⟨K, hK, hS⟩ := GenK.bind_ok hS
  obtain ⟨X, hX, hS⟩ := GenK.bind_ok hS
  have ctx : K.WF ∧ Q K.shape ∧ K.ran = none ∧ K.pairs = none ∧
      (∀ a b, M.Holds a b → K.den.1 b b) ∧
      ∀ {rs}, CompTBDom (fun D R => Extends rs R ∧ DomHolds D K R) none M rs d := by
    cases d with
    | false =>
      have e : K = {} := (Except.ok.inj hK).symm
      subst K
      exact ⟨Known.wf_empty, hq, rfl, rfl, fun _ _ _ => rfl, fun {rs} => ⟨(fun h => h), trivial, trivial, trivial⟩⟩
    | true =>
      unfold compKnown at hK
      simp only [↓reduceIte] at hK
      rcases hn : Vals.nub M.val with _ | ⟨n, y⟩
      · simp [hn, Functor.map, Except.map] at hK
      simp only [hn, Functor.map, Except.map, Except.ok.injEq] at hK
      subst K
      refine ⟨⟨Vals.nub_wf hn wM.2, trivial, trivial⟩, hq, rfl, rfl, ?_, fun {rs} => ⟨n, y, hn, ?_⟩⟩
      · intro a b ⟨i, _, hi⟩
        obtain ⟨j, hj⟩ := (Vals.nub_rows hn wM.2 b).2 ⟨i, hi⟩
        exact ⟨j, hj.symm, hj.symm⟩
      · intro n' cs ys hcs hr
        obtain ⟨hrn, hrc⟩ := mapM_get_cons hr
        exact ⟨get_app, ⟨hrn, hcs, hrc⟩, trivial, trivial⟩
  obtain ⟨wK, oq, kr, kp, covers, dom⟩ := ctx
  obtain ⟨wX, rX, bX⟩ := bs oq hb hc wK X hX
  refine ⟨Tab.compSel_wf hS wM wX, ?_, fun {M' fg rs} hR hk hv hM ho hs {kk out} hkk => ?_⟩
  · intro a c
    rw [Tab.compSel_holds hS wM wX]
    exact exists_congr fun b => and_congr_right fun hm => rX b c (covers a b hm)
      (by simp [Known.den, kr, Core.Rel.id]) (by simp [Known.on, kp])
  · exact compTB_builds (D := fun D R => Extends rs R ∧ DomHolds D K R) hsel h63
      (fun h => bX (fun hr => h.1 (hR hr)) h.2) hk hv hM dom hS ⟨wM, wX, compSel_pre hS⟩ ho hs hkk

private theorem typedCorefl {m n : Nat} (cs : Cols) :
    Typed m (fun U => AllGe m U.regs) (coreflB n cs) := by
  unfold coreflB
  refine (Typed.nubBAny n cs).bind fun ⟨k, cols⟩ ⟨hn, hc⟩ => Typed.pure ?_
  intro a ha
  simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append, or_self] at ha
  exact ha.elim (fun e => e ▸ hn) (hc a)

private theorem typedCompTB {m : Nat} {s : Dom → Bld TabB}
    (hs : ∀ D, Typed m (fun _ => True) (s D)) (T : TabB) (d : Bool) :
    Typed m (fun U => AllGe m U.regs) (compTB T s d) := by
  unfold compTB
  refine Typed.bind (Q := fun _ => True) ?_ fun S _ => Typed.compSelBAny _ T S
  split
  · exact (Typed.nubBAny _ _).bind fun _ _ => hs _
  · exact Typed.tryCatch (hs _) fun e =>
      Typed.tryCatch ((Typed.nubBAny _ _).bind fun _ _ => hs _) fun _ => Typed.throw e

private theorem typedCompBAny {m : Nat} (R S : TabB) :
    Typed m (fun U => AllGe m U.regs) (compB R S) := by
  rw [compB, compWithB_eq]
  refine Typed.funTNS (fun _ h => (Typed.compWithBody h).mono fun _ _ => trivial) ?_
  intro Us n fg U st h
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> try exact Pushes.ns (Pushes.throw _) h
  exact Pushes.ns (Pushes.bind (k := 0) (l := 2)
    (Pushes.typed (Typed.groupsB (m := 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)))
    (Pushes.compFromWithB _ R S)) h

private theorem growsCompB (R S : TabB) : Grows I (compB R S) := by
  rw [compB, compWithB_eq]
  exact Grows.funT (Grows.compWithBody _)

private theorem typedMu {m : Nat} (msg : String) (cap : Nat) {f : TabB → Bld TabB}
    (hf : ∀ T, AllGe m T.regs → Typed m (fun U => AllGe m U.regs) (f T >>= unionB T))
    {Z : TabB} (hz : AllGe m Z.regs) : Typed m (fun U => AllGe m U.regs) (muB msg cap f Z) := by
  rw [muB_eq, fixB_eq]
  exact Typed.funT (by simpa using hz) fun _ => Typed.fixBody (Typed.muStep hf) (fun _ => Typed.packT)

private theorem typedNu {m : Nat} {f : TabB → Bld TabB}
    (hf : ∀ T, AllGe m T.regs → Typed m (fun U => AllGe m U.regs) (f T >>= interB T))
    (top : TabB) : Typed m (fun U => AllGe m U.regs) (nuB f top) := by
  rw [nuB_eq]
  refine (Typed.canonTAny top).bind fun T hT => (Typed.lit _).bind fun l hl =>
    (Typed.call1 (args := #[T.n, l]) ?_).bind fun c _ => ?_
  · simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false]
    intro a ha; rcases ha with rfl | rfl
    · exact hT.tabN
    · exact hl
  rw [fixB_eq]
  exact Typed.funT (by simpa using hT) fun _ => Typed.fixBody (Typed.nuStep hf) (fun _ => Typed.packT)

private theorem typedZero {A B : Obj} {m : Nat} (σ : Vars) :
    Typed m (fun U => AllGe m U.regs) (tabB σ {} (.zero : Tm A B)) := by
  rw [tabB]
  exact Typed.funT (by simp [AllGe]) fun _ _ => by rw [nodeB]; exact Typed.zeroB A B

private theorem growsZero {A B : Obj} (σ : Vars) :
    Grows I (tabB σ {} (.zero : Tm A B)) := by
  rw [tabB]
  exact Grows.funT fun _ => by rw [nodeB]; exact Grows.zeroB A B

private theorem hyloCap : USize.size - 1 < USize.size := by
  have := USize.size_pos
  omega

private theorem sizeHylo_eq : sizeB (USize.size - 1) = lit (.size (USize.size - 1).toUSize) := by
  simp [sizeB, hyloCap]

private theorem buildsComp {A B C : Obj} {R : Tab A B} {S : Tab B C} {T : Tab A C}
    {R' S' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (wR : R.WF) (wS : S.WF) (hT : R.comp S = .ok T)
    (rk : ColsOf A R'.key) (rv : ColsOf B R'.val) (sk : ColsOf B S'.key) (sv : ColsOf C S'.val)
    (hR : TabHolds R' R rs) (hS : TabHolds S' S rs) (ho : Ordered fg.1) :
    BuildsTable I T (compB R' S') fg rs := by
  intro kk out hk
  exact compWithB_builds hc h63 A B C (packT_tabSpecWF h63) wR wS rk rv sk sv hR hS
    (Tab.compWith_eq_from hT wR wS) ho fun fg' W ys he hf ho' wk wv hw =>
      hk fg' W ys he hf ho' (ColsOf.shape A rk wk) (ColsOf.shape C sv wv) hw

private theorem buildsDom {A B : Obj} {C : Tab A B} {P : Tab A A} {C' : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (ck : ColsOf A C'.key)
    (hC : TabHolds C' C rs) (hP : C.dom = .ok P) (ho : Ordered fg.1) :
    BuildsTable I P (coreflB C'.n C'.key) fg rs := by
  intro kk out hk
  obtain ⟨n, key, -⟩ := hC.parts ck
  obtain ⟨z, hz, hsc⟩ := ascPre_total C.key
  exact coreflB_dom_builds h63 ck key n hP hz hsc ho fun fg' W ys he hf ho' wk wv hw =>
    hk fg' W ys he hf ho' (ColsOf.shape A ck wk) (ColsOf.shape A ck wv) hw

private theorem buildsRan {A B : Obj} {C : Tab A B} {P : Tab B B} {C' : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (ck : ColsOf A C'.key) (cv : ColsOf B C'.val)
    (hC : TabHolds C' C rs) (hP : C.ran = .ok P) (ho : Ordered fg.1) :
    BuildsTable I P (coreflB C'.n C'.val) fg rs := by
  intro kk out hk
  obtain ⟨n, -, val⟩ := hC.parts ck
  obtain ⟨z, hz, hsc⟩ := ascPre_total C.val
  exact coreflB_ran_builds h63 cv val n hP hz hsc ho fun fg' W ys he hf ho' wk wv hw =>
    hk fg' W ys he hf ho' (ColsOf.shape B cv wk) (ColsOf.shape B cv wv) hw

private theorem buildsIdU {A : Obj} {nv : USize} {X : Vals A nv} {E : Tab A A}
    {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {cs : Cols}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hX : SideHolds A rs (some (n, cs)) (some ⟨nv, X⟩))
    (hE : Tab.idU X = .ok E) (ho : Ordered fg.1) :
    BuildsTable I E (coreflB n cs) fg rs := by
  intro kk out hk
  obtain ⟨hn, hcs, hx⟩ := hX
  obtain ⟨z, hz, hsc⟩ := ascPre_total X
  exact coreflB_dom_builds (R := ⟨nv, X, X⟩) h63 hcs hx hn hE hz hsc ho
    fun fg' W ys he hf ho' wk wv hw => hk fg' W ys he hf ho' (ColsOf.shape A hcs wk) (ColsOf.shape A hcs wv) hw

private theorem buildsMu {Γ : Slots} {A B : Obj} {R0 rs : Array Val} {σ : Vars}
    {fg : Array Fun × Array Fun} {f : Tab A B → Except String (Tab A B)} {step : TabB → Bld TabB}
    {msg w : String} {cap c : Nat} {cv : USize} {Y : Tab A B}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hA : ∃ a, ColsOf A a) (hB : ∃ a, ColsOf B a)
    (hf : TabSpec (Slots.Ok Γ) R0 A B f step) (wf : ∀ X T, X.WF → f X = .ok T → T.WF)
    (hg : ∀ T, Grows (Slots.Ok Γ) (step T))
    (ht : ∀ m T, AllGe m T.regs → Typed m (fun U => AllGe m U.regs) (step T >>= unionB T))
    (hR : Extends R0 rs) (hr : rs[c]? = some (.size cv)) (hcap : cv.toNat = cap - 1)
    (hY : Tab.mu w cap f = .ok Y) (ho : Ordered fg.1) (hi : Slots.Ok Γ fg) :
    BuildsTable (Slots.Ok Γ) Y (do muB msg c step (← tabB σ {} (.zero : Tm A B))) fg rs := by
  have hinit := hY
  unfold Tab.mu at hinit
  obtain ⟨Z, hZ, -⟩ := GenK.bind_ok hinit
  obtain ⟨-, -, bz⟩ := bldSound_top (bldSound_zero (σ := σ) (ω := fun _ _ _ _ => True) (R0 := R0) (ρ := fun _ _ _ => 𝟘))
    (by rw [PlanOk]; exact ⟨Z, hZ⟩) hA hB hZ
  intro kk out hk
  simp only [bind_assoc]
  exact bz hR ho hi fun fg1 Z' ys he1 hf1 ho1 zk zv hz =>
    muB_builds hf wf hg ht (packT_tabSpecWF h63) (fun T => Grows.packT T _) (fun _ _ => Typed.packT)
      (binSpec_union hc h63 A B) (fun X F _ _ => unionPre_total X F)
      (fun h => get_app (hR h)) zk zv hZ hz (get_app hr) hcap hY ho1 (hf1.2.2 hi)
      fun fg2 W ys' he2 hf2 ho2 wk wv hw => by
        have := hk fg2 W (ys ++ ys') (FExt.trans he1 he2) (hf1.trans hf2) ho2
          (ColsOf.shape A zk wk) (ColsOf.shape B zv wv) (by simpa only [Array.append_assoc] using hw)
        simpa only [Array.append_assoc] using this

private def reachRound {A : Obj} (D : Tab A A) (ch : Tab A A → Except String (Tab A A))
    (N : Tab A A) : Except String (Tab A A) := do
  D.union (← (← ch N).ran)

private def cycleRound {A : Obj} (C P : Tab A A) : Except String (Tab A A) := do
  (← C.comp P).dom

private def reachB (Dt : TabB) (ch : TabB → Bld TabB) (N : TabB) : Bld TabB := do
  let C ← ch N
  unionB Dt (← coreflB C.n C.val)

private def cycleB (C P : TabB) : Bld TabB := do
  let CP ← compB C P
  coreflB CP.n CP.key

private theorem reachSpec {I : Array Fun × Array Fun → Prop} [FunsClosed I] {A : Obj}
    {D : Tab A A} {D' : TabB} {rs : Array Val} {ch : Tab A A → Except String (Tab A A)} {bch : TabB → Bld TabB}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (dk : ColsOf A D'.key) (dv : ColsOf A D'.val)
    (hD : TabHolds D' D rs) (hch : TabSpec I rs A A ch bch) :
    TabSpec I rs A A (reachRound D ch) (reachB D' bch) := by
  intro N T N' fg R kk out hR nk nv hN wN hT ho hi hk
  obtain ⟨C, hC, hT⟩ := GenK.bind_ok hT
  obtain ⟨P, hP, hT⟩ := GenK.bind_ok hT
  simp only [reachB, bind_assoc]
  refine hch hR nk nv hN wN hC ho hi fun fg1 W ys he1 hf1 ho1 wk wv hw => ?_
  refine buildsRan h63 wk wv hw hP ho1 fun fg2 Z zs he2 hf2 ho2 zk zv hz => ?_
  exact (binSpec_union hc h63 A A) dk dv zk zv (mapM_get_app (mapM_get_app (mapM_extends hR hD))) hz hT
    (unionPre_total D P) ho2 fun fg3 U us he3 hf3 ho3 uk uv hu => by
      have := hk fg3 U (ys ++ zs ++ us) (FExt.trans (FExt.trans he1 he2) he3) ((hf1.trans hf2).trans hf3) ho3
        (ColsOf.shape A dk uk) (ColsOf.shape A dv uv) (by simpa only [Array.append_assoc] using hu)
      simpa only [Array.append_assoc] using this

private theorem cycleSpec {I : Array Fun × Array Fun → Prop} [FunsClosed I] {A : Obj}
    {C : Tab A A} {C' : TabB} {rs : Array Val}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (ck : ColsOf A C'.key) (cv : ColsOf A C'.val)
    (hC : TabHolds C' C rs) (wC : C.WF) :
    TabSpec I rs A A (cycleRound C) (cycleB C') := by
  intro P T P' fg R kk out hR pk pv hP wP hT ho _ hk
  obtain ⟨CP, hCP, hT⟩ := GenK.bind_ok hT
  simp only [cycleB, bind_assoc]
  refine buildsComp hc h63 wC wP hCP ck cv pk pv (mapM_extends hR hC) hP ho fun fg1 W ys he1 hf1 ho1 wk _ hw => ?_
  exact buildsDom h63 wk hw hT ho1 fun fg2 U zs he2 hf2 ho2 uk uv hu => by
    have := hk fg2 U (ys ++ zs) (FExt.trans he1 he2) (hf1.trans hf2) ho2 uk uv
      (by simpa only [Array.append_assoc] using hu)
    simpa only [Array.append_assoc] using this

private theorem buildsLit {fg : Array Fun × Array Fun} {x : Val} {rs out : Array Val} {kk : Nat → Bld (Array Nat)}
    (hk : ∀ r R, R[r]? = some x → Extends rs R → ∃ fg', Builds abiOf I fg fg' (kk r) R out) :
    ∃ fg', Builds abiOf I fg fg' (lit x >>= kk) rs out := by
  obtain ⟨fg', h⟩ := hk rs.size (rs.push x) (by simp) (fun h => get_push h)
  exact ⟨fg', Builds.lit h⟩

private theorem buildsCall {fg : Array Fun × Array Fun} {k : Kernel} {f : Array Val → Except String (Array Val)}
    {args : Array Nat} {vs rs out : Array Val} {v : Val} {kk : Nat → Bld (Array Nat)}
    (hk : abiOf k.sym = some k) (hf : k.run = .inl f) (ha : args.mapM (reg rs k.sym) = .ok vs)
    (ho : f vs = .ok #[v]) (hs : k.res.size = 1)
    (hc : ∀ r R, R[r]? = some v → Extends rs R → ∃ fg', Builds abiOf I fg fg' (kk r) R out) :
    ∃ fg', Builds abiOf I fg fg' (call1 k args >>= kk) rs out := by
  obtain ⟨fg', h⟩ := hc rs.size (rs.push v) (by simp) (fun h => get_push h)
  exact ⟨fg', Builds.call1 hk hf ha ho hs h⟩

private theorem buildsCycleGuard {A : Obj} {cyc : Tab A A} {N' C' : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {b : Bld (Array Nat)} {out : Array Val} (w : String)
    (hC : TabHolds C' cyc rs) (hz : cyc.n = 0)
    (hb : ∀ R, Extends rs R → ∃ fg', Builds abiOf I fg fg' b R out) :
    ∃ fg', Builds abiOf I fg fg'
      (do
        guard (← call1 (kernel% USize.decEq) #[C'.n, ← lit (.size 0)]) (GenK.cycleMsg w) #[C'.n, N'.n]
        b) rs out := by
  change ∃ fg', Builds abiOf I fg fg' (lit (.size 0) >>= fun l =>
    call1 (kernel% USize.decEq) #[C'.n, l] >>= fun c => guard c (GenK.cycleMsg w) #[C'.n, N'.n] >>= fun _ => b) rs out
  refine buildsLit fun z R hr he => buildsCall (vs := #[.size cyc.n, .size 0]) (v := .bit true)
    (by abiK) (by rop) ?_ ?_ rfl fun c R' hbit he' => ?_
  · rw [List.mapM_toArray]
    simp only [List.mapM_cons, List.mapM_nil, reg, he hC.count, hr]
    rfl
  · simp [arg, hz]; rfl
  · obtain ⟨fg', hk⟩ := hb R' fun h => he' (he h)
    exact ⟨fg', Builds.guard hbit hk⟩

private theorem buildsAddTwo {fg : Array Fun × Array Fun} {rs out : Array Val}
    {n : Nat} {nv : USize} {kk : Nat → Bld (Array Nat)}
    (hn : rs[n]? = some (.size nv))
    (hk : ∀ r R, R[r]? = some (.size (nv + 2)) → Extends rs R → ∃ fg', Builds abiOf I fg fg' (kk r) R out) :
    ∃ fg', Builds abiOf I fg fg' ((do call1 (kernel% USize.add) #[n, ← lit (.size 2)]) >>= kk) rs out := by
  simp only [bind_assoc]
  refine buildsLit fun l R hr he => buildsCall (vs := #[.size nv, .size 2]) (v := .size (nv + 2))
    (by abiK) (by rop) ?_ ?_ rfl fun c R' hSz he' => hk c R' hSz fun h => he' (he h)
  · rw [List.mapM_toArray]
    simp only [List.mapM_cons, List.mapM_nil, reg, he hn, hr]
    rfl
  · simp [arg]; rfl

private def boundVars (A B : Obj) (k : Nat) (σ : Vars) (X : TabB) : Vars :=
  (k, false, loopVar A B X) :: σ

private def childB {A : Obj} (σ : Vars) (ch : Tm A A) (N : TabB) : Bld TabB :=
  compTB N (tabB σ · ch) (ch.dem σ.dem [])

private def valueB {A B : Obj} (k : Nat) (σ : Vars) (b : Tm A B) (N Y : TabB) : Bld TabB :=
  compTB N (tabB (boundVars A B k σ Y) · b) (b.dem (boundVars A B k σ Y).dem [])

private def hyloB {A B : Obj} (k : Nat) (w : String) (b : Tm A B) (ch : Tm A A)
    (σ : Vars) (n : Nat) (X : Cols) : Bld TabB := do
  let D ← coreflB n X
  let N ← muB (Tab.capMsg w USize.size) (← sizeB (USize.size - 1)) (reachB D (childB σ ch))
    (← tabB σ {} (.zero : Tm A A))
  let C ← childB σ ch N
  let cyc ← nuB (cycleB C) N
  guard (← call1 (kernel% USize.decEq) #[cyc.n, ← lit (.size 0)]) (GenK.cycleMsg w) #[cyc.n, N.n]
  compB D (← muB s!"{w} ran its cap of its nodes' count + 3 rounds without reaching a fixed point"
    (← call1 (kernel% USize.add) #[N.n, ← lit (.size 2)]) (valueB k σ b N) (← tabB σ {} (.zero : Tm A B)))

private theorem nodeB_hylo_eq {A B : Obj} (σ : Vars) (D : Dom) (k : Nat) (w : String) (b : Tm A B) :
    nodeB σ D (.hylo k w b) = (known "hylo" D.dom >>= fun p =>
      match b.kids k A with
      | none => throw s!"Tm.gen: {w} gives the hylo no children (Tm.kids)"
      | some ch => hyloB k w b ch σ p.1 p.2) := by
  rw [nodeB]
  apply congrArg (fun f : Nat × Cols → Bld TabB => known "hylo" D.dom >>= f)
  funext p
  rcases p with ⟨n, cs⟩
  dsimp only
  split
  · rename_i h; rw [h]
  · rename_i c h; rw [h]; rfl

private theorem knownGrows (w : String) (d : Option (Nat × Cols)) : Grows I (known w d) := by
  cases d
  · exact Grows.throw _
  · exact Grows.pure _

private theorem knownTyped {m : Nat} (w : String) (d : Option (Nat × Cols)) :
    Typed m (fun _ => True) (known w d) := by
  cases d
  · exact Typed.throw _
  · exact Typed.pure trivial

private theorem hyloB_grows {Γ : Slots} {A B : Obj} {σ : Vars} {k : Nat} {w : String} {b : Tm A B} {ch : Tm A A}
    (gch : ∀ D, Grows (Slots.Ok Γ) (tabB σ D ch))
    (gb : ∀ Y D, Grows (Slots.Ok Γ) (tabB (boundVars A B k σ Y) D b)) (n : Nat) (X : Cols) :
    Grows (Slots.Ok Γ) (hyloB k w b ch σ n X) := by
  have gc N : Grows (Slots.Ok Γ) (childB σ ch N) := Grows.compTB gch _ _ _
  unfold hyloB
  refine (Grows.coreflB n X).bind fun D => (Grows.sizeB _).bind fun cap => (growsZero σ).bind fun Z =>
    (Grows.muB (fun N => (gc N).bind fun C => (Grows.coreflB C.n C.val).bind fun P => Grows.unionB D P) _ cap Z).bind
      fun N => (gc N).bind fun C => (Grows.nuB (fun P => (growsCompB C P).bind fun CP => Grows.coreflB CP.n CP.key) N).bind
      fun cyc => (Grows.lit _).bind fun z => (Grows.call1 _ _).bind fun c => (Grows.guard c _ _).bind fun _ =>
      (Grows.lit _).bind fun l => (Grows.call1 _ _).bind fun cap' => (growsZero σ).bind fun Z' => ?_
  exact (Grows.muB (fun Y => Grows.compTB (gb Y) N _ _) _ cap' Z').bind fun Y => growsCompB D Y

private theorem freshPair {m x y : Nat} (hx : m ≤ x) (hy : m ≤ y) :
    ∀ a ∈ (#[x, y] : Array Nat), m ≤ a := by
  simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false]
  intro a ha; rcases ha with rfl | rfl <;> assumption

private theorem hyloB_typed {A B : Obj} {σ : Vars} {k : Nat} {w : String} {b : Tm A B} {ch : Tm A A}
    {m : Nat} (tch : ∀ D, Typed m (fun _ => True) (tabB σ D ch))
    (tb : ∀ Y D, Typed m (fun _ => True) (tabB (boundVars A B k σ Y) D b)) (n : Nat) (X : Cols) :
    Typed m (fun _ => True) (hyloB k w b ch σ n X) := by
  have tc N : Typed m (fun U => AllGe m U.regs) (childB σ ch N) := typedCompTB tch N _
  unfold hyloB
  rw [sizeHylo_eq]
  refine (typedCorefl X).bind fun D _ => (Typed.lit _).bind fun cap _ =>
    (typedZero (A := A) (B := A) σ).bind fun Z hZ => ?_
  have tr N (_ : AllGe m N.regs) : Typed m (fun U => AllGe m U.regs) (reachB D (childB σ ch) N >>= unionB N) := by
    simp only [reachB, bind_assoc]
    exact (tc N).bind fun C _ => (typedCorefl C.val).bind fun P _ =>
      (Typed.unionBAny D P).bind fun U _ => Typed.unionBAny N U
  refine (typedMu _ cap tr hZ).bind fun N hN => (tc N).bind fun C _ => ?_
  have tn P (_ : AllGe m P.regs) : Typed m (fun U => AllGe m U.regs) (cycleB C P >>= interB P) := by
    simp only [cycleB, bind_assoc]
    exact (typedCompBAny C P).bind fun CP _ => (typedCorefl CP.key).bind fun U _ =>
      Typed.selectBAny (keepSpec_inter (I := fun _ => True)).2.2.1 P U
  refine (typedNu tn N).bind fun cyc hcyc => (Typed.lit _).bind fun z hz =>
    (Typed.call1 (k := kernel% USize.decEq) (freshPair hcyc.tabN hz)).bind fun c hct =>
    (Typed.guard hct (freshPair hcyc.tabN hN.tabN)).bind fun _ _ => ?_
  have tv Y (_ : AllGe m Y.regs) : Typed m (fun U => AllGe m U.regs) (valueB k σ b N Y >>= unionB Y) :=
    (typedCompTB (tb Y) N _).bind fun U _ => Typed.unionBAny Y U
  exact (Typed.lit _).bind fun l hl => (Typed.call1 (k := kernel% USize.add) (freshPair hN.tabN hl)).bind fun cap' _ =>
    (typedZero (A := A) (B := B) σ).bind fun Z' hZ' => (typedMu _ cap' tv hZ').bind fun Y _ =>
      (typedCompBAny D Y).mono fun _ _ => trivial

private def hyloModel {A B : Obj} (w : String) {n : USize} (X : Vals A n)
    (child : Tab A A → Except String (Tab A A))
    (value : Tab A A → Tab A B → Except String (Tab A B)) : Except String (Tab A B) := do
  let D ← Tab.idU X
  let N ← Tab.mu w USize.size (reachRound D child)
  let C ← child N
  let cyc ← Tab.nu (cycleRound C) N
  if cyc.n ≠ 0 then throw (GenK.cycleMsg w)
  else D.comp (← Tab.mu w ((N.n + 2).toNat + 1) (value N))

/-- A successful hylo plan represents the least fixed point on the demanded domain. The induction hypothesis
    supplies the plans for the body and the (possibly synthesized) child relation from `Tm.kids`. -/
theorem nodeSound_hylo {A B : Obj} (k : Nat) (w : String) (b : Tm A B)
    (ih : ∀ {C E : Obj} (u : Tm C E), u.size < (Tm.hylo k w b).size → NodeSound u)
    (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h64 : System.Platform.numBits = 64) (hbits : Tab.bitsMax < 2 ^ 32) :
    NodeSound (.hylo k w b) := by
  cases ech : b.kids k A with
  | none =>
    refine ⟨fun Γ _ σ _ => ⟨fun D => ?_, fun m D => ?_⟩,
      fun _ _ _ => .error s!"Tm.gen: {w} gives the hylo no children (Tm.kids)",
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e => nomatch e⟩
    · rw [nodeB_hylo_eq]
      simp only [ech]
      exact (knownGrows (I := Slots.Ok Γ) _ _).bind fun _ => Grows.throw _
    · rw [nodeB_hylo_eq]
      simp only [ech]
      exact (knownTyped _ _).bind fun _ _ => Typed.throw _
  | some ch =>
    have sz : ch.size ≤ b.size := by simpa only [ech, Option.getD_some] using Tm.size_kids k A b
    have ich := ih ch (by simp only [Tm.size]; omega)
    have ib := ih b (by simp only [Tm.size]; omega)
    have hn σ D : nodeB σ D (.hylo k w b) = (known "hylo" D.dom >>= fun p => hyloB k w b ch σ p.1 p.2) := by
      rw [nodeB_hylo_eq]
      simp only [ech]
    have slots {Γ} (hs : (Tm.hylo k w b).SlotsOk Γ) : ch.SlotsOk Γ :=
      by simpa only [ech, Option.getD_some] using kids_slotsOk k A b hs
    have gt : ∀ Γ, (Tm.hylo k w b).SlotsOk Γ → ∀ σ, VarsGrow Γ σ →
        (∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.hylo k w b))) ∧
        ∀ m D, Typed m (fun _ => True) (nodeB σ D (.hylo k w b)) := by
      intro Γ hs σ hg
      have gch := ich.grows (slots hs) hg
      have gb Y := ib.grows hs (hg.loop (k := k) (A := A) (B := B) Y)
      refine ⟨fun D => ?_, fun m D => ?_⟩
      · rw [hn]
        refine (knownGrows _ _).bind fun p => ?_
        exact hyloB_grows gch.1 (fun Y => (gb Y).1) p.1 p.2
      · rw [hn]
        refine (knownTyped _ _).bind fun p _ => ?_
        exact hyloB_typed (gch.2 m) (fun Y => (gb Y).2 m) p.1 p.2
    obtain ⟨TC, hTC⟩ := ich.2
    obtain ⟨TB, hTB⟩ := ib.2
    refine ⟨gt, fun δ θ K => match K.dom with
      | none => .error "hylo: needs a domain"
      | some ⟨_, X⟩ => hyloModel w X (compRound (ch.dem δ []) (TC δ θ))
        (fun N Y => compRound (b.dem (δ.bind k false) []) (TB (δ.bind k false) (θ.bind k Y)) N), ?_⟩
    intro Γ hs σ ω ρ θ R0 hg hv K hok hA hB wK U hU
    rw [PlanOk] at hok
    simp only [ech, Option.getD_some, Option.isSome_some] at hok
    obtain ⟨hdom, pol, _, _, _, och, ob⟩ := hok
    rcases ek : K.dom with _ | ⟨nv, X⟩
    · simp [Known.shape, ek] at hdom
    simp only [ek] at hU
    let child := compRound (A := A) (ch.dem σ.dem []) (TC σ.dem θ)
    let value (N : Tab A A) (Y : Tab A B) :=
      compRound (b.dem (σ.dem.bind k false) []) (TB (σ.dem.bind k false) (θ.bind k Y)) N
    change hyloModel w X child value = .ok U at hU
    obtain ⟨D, hD, hU⟩ := GenK.bind_ok hU
    obtain ⟨N, hN, hU⟩ := GenK.bind_ok hU
    obtain ⟨C, hC, hU⟩ := GenK.bind_ok hU
    obtain ⟨cyc, hcyc, hU⟩ := GenK.bind_ok hU
    have zcyc : cyc.n = 0 := by
      by_cases h : cyc.n = 0
      · exact h
      · simp only [if_pos h] at hU
        cases hU
    simp only [zcyc, ne_eq, not_true_eq_false, if_false] at hU
    obtain ⟨Y, hY, hU⟩ := GenK.bind_ok hU
    have wX := wK.1
    rw [ek] at wX
    have wD := Tab.idU_wf hD wX
    let chBuilder := childB σ ch
    have chSound {M T} (wM : (M : Tab A A).WF) (e : child M = .ok T) :=
      compRound_sound (Q := fun s => PlanOk σ ω s ch) (T := TC σ.dem θ) (s := fun D => tabB σ D ch)
        (R := ch.den ρ) (hTC Γ (slots hs) σ ω ρ θ R0 hg hv) och hA hA wM e h63
        (compSelB_builds hT hT.catOff h63 h64 hbits A A A (packT_tabSpecWF h63))
    have hChSpec : TabSpec (Slots.Ok Γ) R0 A A child chBuilder :=
      fun hR hk hv hM wM e ho hi => (chSound wM e).2.2 hR hk hv hM ho hi
    have reachSound (M T : Tab A A) (wM : M.WF) (e : reachRound D child M = .ok T) :
        T.WF ∧ ∀ a a', T.Holds a a' ↔ D.Holds a a' ∨ (a = a' ∧ ∃ x y, M.Holds x y ∧ ch.den ρ y a) := by
      obtain ⟨E, hE, e⟩ := GenK.bind_ok e
      obtain ⟨P, hP, e⟩ := GenK.bind_ok e
      obtain ⟨wE, rE, -⟩ := chSound wM hE
      have wP := Tab.ran_wf hP wE
      refine ⟨Tab.union_wf e wD wP, fun a a' => ?_⟩
      rw [Tab.union_holds e wD wP, Tab.ran_holds hP wE.2]
      exact or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun x => rE x a))
    have reachWF M T (e : reachRound D child M = .ok T) (wM : M.WF) := (reachSound M T wM e).1
    have wN := Tab.mu_wf reachWF hN
    have coreD a a' (h : D.Holds a a') := ((Tab.idU_holds hD wX a a').1 h).1
    obtain ⟨coreN, incl, closed⟩ := Tab.hyloNodes_holds (CH := ch.den ρ) coreD
      (fun M T wM e => (reachSound M T wM e).2) reachWF hN
    have bodySoundAt {M T : Tab A B} {M' : TabB} {rs : Array Val}
        (hR : Extends R0 rs) (mk : ColsOf A M'.key) (mv : ColsOf B M'.val) (hm : TabHolds M' M rs)
        (wM : M.WF) (e : value N M = .ok T) := by
      have ed := Vars.dem_loop (σ := σ) (k := k) (b := loopVar A B M')
      let σ' := boundVars A B k σ M'
      let ρ' := ρ.bind k (rep M)
      let θ' := θ.bind k M
      have hsound := compRound_sound (Q := fun s => PlanOk σ' (ω.bind k fun A' B' _ => A' = A ∧ B' = B) s b) (T := TB σ'.dem θ') (s := fun D => tabB σ' D b)
        (R := b.den ρ') (hTB Γ hs σ' _ ρ' θ' rs (hg.loop (k := k) (A := A) (B := B) M')
          (hv.loop hR wM mk mv hm)) (ob M') hA hB wN
        (by simpa only [σ', boundVars, θ', ed] using e) h63
        (compSelB_builds hT hT.catOff h63 h64 hbits A A B (packT_tabSpecWF h63))
      exact hsound
    have bodySpec {rs : Array Val} {N' : TabB} (nk : ColsOf A N'.key) (nv : ColsOf A N'.val) (hn : TabHolds N' N rs)
        (hb : Extends R0 rs) : TabSpec (Slots.Ok Γ) rs A B (value N) (valueB k σ b N') := by
      intro M T M' fg R kk out hR mk mv hM wM e ho hi hk
      exact (bodySoundAt (fun h => hR (hb h)) mk mv hM wM e).2.2 (fun h => h) nk nv (mapM_extends hR hn) ho hi hk
    have bodySound M T (wM : (M : Tab A B).WF) (e : value N M = .ok T) :
        T.WF ∧ ∀ a b', T.Holds a b' ↔ N.Holds a a ∧ b.den (ρ.bind k (rep M)) a b' := by
      obtain ⟨M', mk, mv, hm⟩ := TabHolds.exists M R0 hA hB
      obtain ⟨wt, sem, -⟩ := bodySoundAt get_app mk mv hm wM e
      refine ⟨wt, fun a b' => (sem a b').trans ?_⟩
      exact ⟨fun ⟨a', hn, hb⟩ => by obtain rfl := coreN a a' hn; exact ⟨hn, hb⟩, fun ⟨hn, hb⟩ => ⟨a, hn, hb⟩⟩
    have bodyWF M T (e : value N M = .ok T) (wM : M.WF) := (bodySound M T wM e).1
    have wY := Tab.mu_wf bodyWF hY
    refine ⟨Tab.comp_wf hU wD wY, ?_, ?_⟩
    · let Φ : Core.Rel A.El B.El → Core.Rel A.El B.El := fun R => b.den (ρ.bind k R)
      have monoΦ : Core.Rel.Monotonic Φ := fun _ _ h => Tm.den_mono pol h
      obtain ⟨below, fixed⟩ := Tab.mu_holds (F := fun R a b' => N.Holds a a ∧ Φ R a b')
        (fun M T wM e => (bodySound M T wM e).2) bodyWF
        (fun R => ∀ a b', R a b' → Core.Rel.mu Φ a b') (fun _ _ h => h.elim)
        (fun R below a b' h => h.elim (below a b') fun h =>
          Core.Rel.le_iff.1 (Core.Rel.mu_prefixed monoΦ) a b'
            (Core.Rel.le_iff.1 (monoΦ R (Core.Rel.mu Φ) (Core.Rel.le_iff.2 below)) a b' h.2)) hY
      have least : Core.Rel.mu Φ ⊑ fun a b' => N.Holds a a → Y.Holds a b' :=
        Core.Rel.mu_le <| Core.Rel.le_iff.2 fun a b' h hn => fixed a b' ⟨hn,
          (Tm.den_local k ρ (fun a b' => N.Holds a a → Y.Holds a b') (rep Y) b ch ech a
            (fun a' c b'' => ⟨fun hy => hy (closed a a' hn c), fun hy _ => hy⟩) b').1 h⟩
      intro a b' ha _ _
      have hDa := (Tab.idU_holds hD wX a a).2 ⟨rfl, (GenK.side_some ek a).1 ha⟩
      show U.Holds a b' ↔ Core.Rel.mu Φ a b'
      rw [Tab.comp_holds hU wD wY]
      exact ⟨fun ⟨a', hd, hy⟩ => by obtain rfl := coreD a a' hd; exact below a b' hy,
        fun h => ⟨a, hDa, Core.Rel.le_iff.1 least a b' h (incl a hDa)⟩⟩
    · intro Dm rs fg kk out hR hm ho hi hk
      have hside := hm.1
      rw [ek] at hside
      revert hside
      rcases ed : Dm.dom with _ | ⟨n, cols⟩
      · exact False.elim
      intro hside
      obtain ⟨g, ty⟩ := gt Γ hs σ hg
      show ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (tabB σ Dm (.hylo k w b) >>= kk) rs out
      rw [tabB]
      refine funTab0C_builds ho (fun _ => g Dm) (ty _ Dm) (fun kt ot hkt => ?_) hk
      rw [hn, ed]
      simp only [known, pure_bind, hyloB, sizeHylo_eq, bind_assoc]
      refine buildsIdU h63 hside hD ho fun fgD D' ysD _ hfD hoD dk dv hd => ?_
      let R := rs ++ ysD
      have hreach : TabSpec (Slots.Ok Γ) R A A (reachRound D child) (reachB D' chBuilder) :=
        reachSpec hT.catOff h63 dk dv hd (fun he => hChSpec (fun h => he (get_app (hR h))))
      have gr (M : TabB) : Grows (Slots.Ok Γ) (reachB D' chBuilder M) :=
        (Grows.compTB (ich.grows (slots hs) hg).1 M _ _).bind fun C' =>
          (Grows.coreflB C'.n C'.val).bind fun P => Grows.unionB D' P
      have tr m (M : TabB) (hM : AllGe m M.regs) :
          Typed m (fun T => AllGe m T.regs) (reachB D' chBuilder M >>= unionB M) := by
        simp only [reachB, bind_assoc]
        exact (typedCompTB ((ich.grows (slots hs) hg).2 m) M _).bind fun C' _ =>
          (typedCorefl C'.val).bind fun P _ => (Typed.unionBAny D' P).bind fun T _ => Typed.unionBAny M T
      refine buildsLit fun c R1 hr1 hx1 => ?_
      have capEq : (USize.size - 1).toUSize.toNat = USize.size - 1 := USize.toNat_ofNat_of_lt' hyloCap
      rw [← bind_assoc]
      refine buildsMu (σ := σ) hT.catOff h63 hA hA hreach (fun M T wM e => reachWF M T e wM)
        gr tr hx1 hr1 capEq hN hoD (hfD.2.2 hi) ?_
      intro fgN N' ysN _ hfN hoN nk nv hn
      have extDN : Extends R (R1 ++ ysN) := fun h => get_app (hx1 h)
      refine (chSound wN hC).2.2 (fun h => extDN (get_app (hR h))) nk nv hn hoN (hfN.2.2 (hfD.2.2 hi)) ?_
      intro fgC C' ysC _ hfC hoC ck cv hc
      have wC := (chSound wN hC).1
      have cwf P T (wP : (P : Tab A A).WF) (e : cycleRound C P = .ok T) : T.WF := by
        obtain ⟨CP, hCP, e⟩ := GenK.bind_ok e
        exact Tab.dom_wf e (Tab.comp_wf hCP wC wP)
      have cg P : Grows (Slots.Ok Γ) (cycleB C' P) :=
        (growsCompB C' P).bind fun CP => Grows.coreflB CP.n CP.key
      have ct m P (_ : AllGe m P.regs) : Typed m (fun U => AllGe m U.regs) (cycleB C' P >>= interB P) := by
        -- Both cycle inputs are fresh in the surrounding build. In a round the edge table is captured.
        simp only [cycleB, bind_assoc]
        exact (typedCompBAny C' P).bind fun CP _ => (typedCorefl CP.key).bind fun T _ =>
          Typed.selectBAny (keepSpec_inter (I := fun _ => True)).2.2.1 P T
      refine nuB_builds h63 (cycleSpec hT.catOff h63 ck cv hc wC) cwf cg ct (packT_tabSpecWF h63)
        (fun T => Grows.packT T _) (fun _ _ => Typed.packT) (binSpec_inter hT h63 interKeep_total A A)
        (fun X F _ _ => interPre_total X F) (fun h => h) wN nk nv (mapM_get_app hn)
        (canOK_total N) (fun T h => canon_n_add2 h63 wN h) hcyc hoC (hfC.2.2 (hfN.2.2 (hfD.2.2 hi))) ?_
      intro fgP P' ysP _ hfP hoP _ _ hp
      have extDP : Extends R (((R1 ++ ysN) ++ ysC) ++ ysP) := fun h => get_app (get_app (extDN h))
      have hnP : TabHolds N' N (((R1 ++ ysN) ++ ysC) ++ ysP) := mapM_get_app (mapM_get_app hn)
      have hguard : ∀ {kk : Bld (Array Nat)},
          (∀ R2, Extends (((R1 ++ ysN) ++ ysC) ++ ysP) R2 → ∃ fg', Builds abiOf (Slots.Ok Γ) fgP fg' kk R2 ot) →
          ∃ fg', Builds abiOf (Slots.Ok Γ) fgP fg'
            (do guard (← call1 (kernel% USize.decEq) #[P'.n, ← lit (.size 0)]) (GenK.cycleMsg w) #[P'.n, N'.n]; kk)
            (((R1 ++ ysN) ++ ysC) ++ ysP) ot := buildsCycleGuard (N' := N') w hp zcyc
      refine hguard fun R2 hx2 => ?_
      rw [← bind_assoc]
      refine buildsAddTwo (I := Slots.Ok Γ) (hx2 hnP.count) fun c' R3 hr3 hx3 => ?_
      have extD3 : Extends R R3 := fun h => hx3 (hx2 (extDP h))
      have gs M : Grows (Slots.Ok Γ) (valueB k σ b N' M) :=
        Grows.compTB (ib.grows hs (hg.loop (k := k) (A := A) (B := B) M)).1 _ _ _
      have ts m M (_ : AllGe m M.regs) : Typed m (fun U => AllGe m U.regs) (valueB k σ b N' M >>= unionB M) :=
        (typedCompTB ((ib.grows hs (hg.loop (k := k) (A := A) (B := B) M)).2 m) N' _).bind fun T _ => Typed.unionBAny M T
      rw [← bind_assoc]
      refine buildsMu (σ := σ) hT.catOff h63 hA hB (bodySpec nk nv hnP (fun h => extDP (get_app (hR h))))
        (fun M T wM e => bodyWF M T e wM) gs ts (fun h => hx3 (hx2 h)) hr3 (by omega)
        hY hoP (hfP.2.2 (hfC.2.2 (hfN.2.2 (hfD.2.2 hi)))) ?_
      intro fgY Y' ysY _ _ hoY yk yv hy
      refine buildsComp hT.catOff h63 wD wY hU dk dv yk yv (mapM_get_app (mapM_extends extD3 hd)) hy hoY ?_
      intro fgU U' ysU _ _ _ uk uv hu
      exact ⟨fgU, hkt fgU U' _ (fun h => get_app (get_app (extD3 (get_app h)))) uk uv hu⟩

end Rel.Lang.Plan
