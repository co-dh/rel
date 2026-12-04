module

public import Rel.Lang.RowB.MapFoldB
public import Rel.Lang.PlanSpecCross
public import Rel.Lang.PlanSpecCompSel
public import Rel.Lang.PlanSpecLdivSel
public import Rel.Lang.PlanSpecCorefl
public import Rel.Lang.PlanSpecExpand
public import Rel.Lang.PlanSpecPrefix
public import Rel.Lang.PlanSpecPackSplit

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- Gathering rows of an array side keeps its payload count: only the widths `lo`, `hi` are gathered. -/
private theorem gather_arr_count {A : Obj} {o : Bool} {n m : USize} {ix : Enc} {x : ValsB o (.arr A) n}
    {y : ValsB o (.arr A) m} (h : ValsB.gather m ix x = .ok y) : y.1 = x.1 := by
  obtain ⟨c, lo, hi, f⟩ := x
  simp only [ValsB.gather] at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases h; rfl

/-- `Tab.idU` of cells keeps their payload count (`Vals.nub` gathers rows), so `tabCellsMap`'s fold count
    `m + 2` does not wrap where `m < 2^63`. -/
private theorem idU_rounds {A : Obj} {n : USize} {X : Vals (.arr A) n} {Iv : Tab (.arr A) (.arr A)}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h : Tab.idU X = .ok Iv) (hm : X.1.toNat < 2 ^ 63) :
    (Iv.key.1 + 2).toNat = Iv.key.1.toNat + 2 := by
  have hk : Iv.key.1 = X.1 := by
    unfold Tab.idU Tab.dom at h
    cases hn : Vals.nub X with
    | error e => rw [hn] at h; cases h
    | ok r =>
      rw [hn] at h; cases h
      unfold Vals.nub at hn
      split at hn; · cases hn
      obtain ⟨_, -, hn⟩ := except_bind_ok hn
      obtain ⟨_, -, hn⟩ := except_bind_ok hn
      obtain ⟨⟨_, _⟩, -, hn⟩ := except_bind_ok hn
      dsimp only at hn
      obtain ⟨⟨_, _, _⟩, -, hn⟩ := except_bind_ok hn
      dsimp only at hn
      obtain ⟨_, -, hn⟩ := except_bind_ok hn
      cases hg : ValsB.gather _ _ X with
      | error e => rw [hg] at hn; cases hn
      | ok y => rw [hg] at hn; cases hn; exact gather_arr_count hg
  have hs := USize.toNat_lt_size (2 ^ 63 : USize)
  rw [h63] at hs
  have hs64 : USize.size = 2 ^ 64 := by rcases USize.size_eq with e | e <;> rw [e] at hs ⊢ <;> omega
  have h2 : (2 : USize).toNat = 2 := by
    first | (simp only [USize.toNat_ofNat]; omega) | (rw [USize.toNat_ofNat']; omega) | simp
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt (by change _ < USize.size; rw [hk, hs64]; omega)]

/-- The `funV` body of `cellsMapB` (`EmitC.lean:1757-1769`), named so `cellsMapB_builds` factors through it. -/
def cellsMapBody (A B : Obj) (n : Nat) (X : Cols) (R : TabB) : Bld TabB := do
  let (m, lo, hi, f) ← arrCol "F" X
  cellsBoundB "map" n m
  let w ← mapB .sub n hi lo
  let (T, G, u) ← expandB n w
  let v ← gatherCols T (← mapB .add T (← gatherB T G n lo) u) m f
  let C ← compB ⟨T, [.atom "" .i64 (← posB)], v⟩ R
  let fn ← andB (← call1 (kernel% USize.decEq) #[C.n, T]) do
    call1 (kernel% USize.decEq) #[(← nubB C.n C.key).1, T]
  iteT fn X [.arr "" T lo hi (← repath B ".e" C.val)] (do
      let (lo', hi') ← cellsLayB n w (← prefixB .add n w).1
      canonT ⟨n, X, [.arr "" T lo' hi' (← repath B ".e" C.val)]⟩)
    (do mapFoldB A B (← coreflB n X) R)

/-- `Tab.map` as the plan computes it: the positions' images in order where each has exactly one, else the left fold
    over `idU X`, `m + 2` rounds (`idU_rounds`: the plan's `USize` count). -/
def tabCellsMap {A B : Obj} {n : USize} (R : Tab A B) (X : Vals (.arr A) n) :
    Except String (Tab (.arr A) (.arr B)) :=
  match X with
  | ⟨m, lo, hi, f⟩ => do
    if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"map: {n} cells over {m} elements past 2^63"
    let w ← colMap .sub n hi.enc lo.enc
    let (T, G, u) ← expand n w
    let v ← ValsB.gather T (← colMap .add T (← kgather T G n lo.enc) u) f
    let C ← (⟨T, ← Arr.pos T, v⟩ : Tab .long A).comp R
    if C.n == T && (← C.dom).n == T then Tab.canon (⟨n, X, ← Vals.cells n w C.val⟩ : Tab (.arr A) (.arr B))
    else do
      let Iv ← Tab.idU X
      Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp R))) (Iv.key.1.toNat + 2)
        Iv (← Tab.nil Iv.key) (← Tab.zero)

/-- `cellsMapBody` only appends plan functions. -/
theorem Grows.cellsMapBody (A B : Obj) (n : Nat) (X : Cols) (R : TabB) : Grows I (Plan.cellsMapBody A B n X R) := by
  unfold Plan.cellsMapBody
  refine Grows.bind (by unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _) fun ⟨_, _, _, _⟩ => ?_
  refine (Grows.cellsBoundB _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.expandB _ _).bind fun ⟨_, _, _⟩ => ?_
  refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.gatherCols _ _ _ _).bind fun _ => ?_
  refine Grows.posB.bind fun _ => ?_
  refine (show Grows I (compB _ _) by
    rw [compB, compWithB_eq]; exact Grows.funT fun Us => Grows.compWithBody _ Us).bind fun _ => ?_
  refine (Grows.call1 _ _).bind fun _ => ?_
  refine (Grows.andB ((Grows.nubB _ _).bind fun _ => Grows.call1 _ _)).bind fun _ => ?_
  refine (Grows.repath _ _ _).bind fun _ => ?_
  refine Grows.iteT ?_ ((Grows.coreflB _ _).bind fun _ => Grows.mapFoldB _ _ _ _)
  refine (Grows.prefixB _ _ _).bind fun _ => ?_
  refine (Grows.cellsLayB _ _ _).bind fun ⟨_, _⟩ => ?_
  exact (Grows.repath _ _ _).bind fun _ => Grows.canonT _

/-- `cellsMapBody` reads and writes registers at or above `m` when `n`, `X` and `R` are there; the fold branch reads
    whatever `coreflB` answers (`Typed.mapFoldBAny`). -/
theorem Typed.cellsMapBody {m : Nat} (A B : Obj) {n : Nat} {X : Cols} {R : TabB} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) (hR : AllGe m R.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.cellsMapBody A B n X R) := by
  unfold Plan.cellsMapBody
  refine (Typed.arrCol "F" _ hX).bind fun ⟨mm, lo, hi, f⟩ hx => ?_
  dsimp only at hx ⊢
  refine (Typed.cellsBoundB hn hx.1).bind fun _ _ => ?_
  refine (Typed.mapB hn hx.2.2.1 hx.2.1).bind fun w hw => ?_
  refine (Typed.expandB hn hw).bind fun ⟨T, G, u⟩ ht => ?_
  dsimp only at ht ⊢
  refine Typed.gatherB.bind fun _ hg => ?_
  refine (Typed.mapB ht.1 hg ht.2.2).bind fun ix _ => ?_
  refine (Typed.gatherCols (ix := ix) ht.1 mm f hx.1 hx.2.2.2).bind fun v hv => ?_
  refine Typed.posB.bind fun p hp => ?_
  have hpk : AllGe m (Cols.regs [.atom "" .i64 p]) := fun a ha => by
    simp [Cols.regs, Col.regs] at ha; subst ha; exact hp
  have hD : AllGe m ([(⟨T, [.atom "" .i64 p], v⟩ : TabB), R].flatMap TabB.regs) := fun a ha => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ha
    exact ha.elim (AllGe.mkTab (T := ⟨T, [.atom "" .i64 p], v⟩) ht.1 hpk hv a) (hR a)
  refine (show Typed m (fun U => AllGe m U.regs) (compB _ _) by
    rw [compB, compWithB_eq]; exact Typed.funT hD fun _ hU => Typed.compWithBody hU).bind fun C hC => ?_
  refine (Typed.call1 (k := kernel% USize.decEq) (args := #[C.n, T]) (by
    intro r hr; simp at hr; rcases hr with rfl | rfl
    · exact hC.tabN
    · exact ht.1)).bind fun c hc => ?_
  refine (Typed.andB hc ((Typed.nubB C.key hC.tabN hC.tabK).bind fun k hk => Typed.call1 (by
    intro r hr; simp at hr; rcases hr with rfl | rfl
    · exact hk.1
    · exact ht.1))).bind fun fn hfn => ?_
  refine (Typed.repath B ".e" _ hC.tabV).bind fun _ _ => ?_
  refine Typed.iteT hfn ?_ ((Typed.coreflBAny _ _).bind fun _ _ => Typed.mapFoldBAny A B _ _)
  refine (Typed.prefixB hn hw).bind fun pl hpl => ?_
  refine (Typed.cellsLayB hn hw hpl.1).bind fun ⟨_, _⟩ _ => ?_
  exact (Typed.repath B ".e" _ hC.tabV).bind fun _ _ => Typed.canonTAny _

private theorem kgather_pos_eq (m : USize) (ix : Enc) {T : USize} {p : Arr .i64 T} (hp : Arr.pos T = .ok p) :
    kgather m ix T p.enc = kgather m ix T .pos := by
  have hsh : shiftCol T 0 = .ok p.enc := by
    unfold Arr.pos at hp
    split at hp
    · next h => injection hp with h'; subst h'; exact h
    · cases hp
  obtain ⟨hv, -, hnul⟩ := colMap_closed (by simp [kscanStream]) hsh (Or.inl rfl)
  obtain ⟨-, -, -, hsz, hget⟩ := colMap_enc hsh (by simp [kscanStream]) (by decide) (Or.inl rfl)
  have hok1 : foROk T p.enc = true := by
    cases hpe : p.enc with
    | pos => rfl
    | foR md pk => simp only [hpe, Enc.Valid] at hv; simp [foROk, hv]
  have hraw : Enc.raw .i64 T p.enc = Enc.raw .i64 T .pos := by
    refine Array.ext_getElem? fun i => ?_
    by_cases hi : i < T.toNat
    · obtain ⟨x, y, v, w, hx, _, hv', hw', ho⟩ := hget i hi
      simp only [chain, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Op.eval, Rel.Enc.raw, Array.getElem?_map, Array.getElem?_range, hi] at hx hv' hw' ho ⊢
      subst hx hv' hw'
      simpa using ho
    · have h1 : ¬ i < (Enc.raw .i64 T p.enc).size := by omega
      have h2 : ¬ i < (Enc.raw .i64 T .pos).size := by simp [Rel.Enc.raw]; omega
      simp [Array.getElem?_eq_none (Nat.le_of_not_lt h1), Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  simp only [kgather, foRWords, hok1, ↓reduceIte, if_pos (by rfl : foROk T .pos = true),
    hraw, hnul, Bool.false_eq_true, show hasNul .pos = false from rfl]

private theorem arrGather_pos_eq (m : USize) (ix : Enc) {T : USize} {p : Arr .i64 T} (hp : Arr.pos T = .ok p) :
    Arr.gather m ix p = Arr.gather m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) := by
  have he : kgather m ix T p.enc = kgather m ix T (Arr.enc (⟨.pos, trivial, rfl⟩ : Arr .i64 T)) :=
    kgather_pos_eq m ix hp
  unfold Arr.gather
  split <;> split
  · next o1 h1 o2 h2 => rw [h1, h2] at he; injection he with h; subst h; rfl
  · next o1 h1 s2 h2 => rw [h1, h2] at he; cases he
  · next s1 h1 o2 h2 => rw [h1, h2] at he; cases he
  · next s1 h1 s2 h2 => rw [h1, h2] at he; exact congrArg Except.error (Except.error.inj he)

private theorem except_bind_congr {α β : Type} (m : Except String α) {f g : α → Except String β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) :=
  match m with | .error _ => rfl | .ok x => h x

-- Each `Tab.comp*` step gets its own lemma: proved together they time out (the earlier attempt).
private theorem compExpand_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (x) :
    Tab.compExpand (⟨T, p, v⟩ : Tab .long A) R x =
      Tab.compExpand (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R x := by
  have heq : ∀ (m : USize) (ix : Enc), ValsB.gather (o := false) (A := .long) m ix p =
      ValsB.gather (o := false) (A := .long) m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) :=
    fun m ix => arrGather_pos_eq m ix hp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := x
  unfold Tab.compExpand
  exact except_bind_congr _ fun (T0, G0, u0) => except_bind_congr _ fun ft => except_bind_congr _ fun ct =>
    except_bind_congr _ fun iR => except_bind_congr _ fun qS => except_bind_congr _ fun pq =>
    except_bind_congr _ fun iS => by simp only [heq]

private theorem keep_pos_eq {A : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (hp : Arr.pos T = .ok p) (b) :
    Tab.keep (⟨T, p, v⟩ : Tab .long A) b = Tab.keep (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) b := by
  have heq : ∀ (m : USize) (ix : Enc), ValsB.gather (o := false) (A := .long) m ix p =
      ValsB.gather (o := false) (A := .long) m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) :=
    fun m ix => arrGather_pos_eq m ix hp
  unfold Tab.keep
  exact except_bind_congr _ fun (M, sel) => by simp only [heq]

private theorem compBlock_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (c j) :
    Tab.compBlock (⟨T, p, v⟩ : Tab .long A) R c j =
      Tab.compBlock (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R c j := by
  simp only [Tab.compBlock, keep_pos_eq hp]

private theorem compBlocks_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (nb bid) :
    Tab.compBlocks (⟨T, p, v⟩ : Tab .long A) R nb bid =
      Tab.compBlocks (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R nb bid := by
  -- rewrite only the `compBlock` calls: `split` on `2 ^ 63 ≤ nb` timed out in the kernel
  simp only [Tab.compBlocks, compBlock_pos_eq R hp]

private theorem compWith_pos_eq {A B : Obj} (bound : Nat) {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) :
    Tab.compWith bound (⟨T, p, v⟩ : Tab .long A) R =
      Tab.compWith bound (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R := by
  unfold Tab.compWith
  split
  · unfold Tab.compOne; exact except_bind_congr _ (compExpand_pos_eq R hp)
  · refine except_bind_congr _ fun x => ?_
    unfold Tab.compFrom
    exact except_bind_congr _ fun opt => match opt with
      | none => compExpand_pos_eq R hp x | some (nb, bid) => compBlocks_pos_eq R hp nb bid

/-- **The `mapFoldB` branch of `cellsMapBody`'s `iteT`** builds the fold `Y` where the bit in `wn` is clear: the `then`
    branch `t` only runs (`BranchRuns`); `coreflB` builds `Tab.idU X`, `mapFoldB_builds` the fold over it. -/
private theorem cellsMap_else_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {Iv : Tab (.arr A) (.arr A)} {P0 Z Y : Tab (.arr A) (.arr B)}
    {n wn : Nat} {cs vs : Cols} {R' : TabB} {t : Bld TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hB : ∃ c, ColsOf B c) (hcs : ColsOf (.arr A) cs) (hvs : ColsOf (.arr B) vs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (wR : Rv.WF) (wX : Vals.WF X) (hI : Tab.idU X = .ok Iv) (hP0 : Tab.nil (B := B) Iv.key = .ok P0)
    (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hwn : rs[wn]? = some (.bit false)) (ht : BranchRuns I cs vs t) (htg : Grows I t) (hfo : Ordered fg.1)
    (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (iteT wn cs vs t (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  have wI := Tab.idU_wf hI wX
  simp only [Tab.idU, Tab.dom, Functor.map, Except.map] at hI
  split at hI; · cases hI
  rename_i dv hdv
  obtain ⟨mD, vD⟩ := dv
  cases hI
  obtain ⟨re, je, n', fg1, hr, h11, h12⟩ := ht wn rs.size fg (fun _ => Pure.pure none)
  have ho1 : Ordered fg1.1 :=
    ((Grows.iteFlat (I := I) (Grows.funT fun _ => htg)) _ _ _ hr hfo (by simp [Instr.callsB])).1
  refine iteT_false_builds (T := Y) hcs hvs hwn hr ⟨h11, h12⟩ (fun kt ot hc' => ?_)
    fun fg4 U ys e4 g4 u1 u2 hu => hkk fg4 U ys e4 g4 (ColsOf.shape _ hcs u1) (ColsOf.shape _ hvs u2) hu
  refine funTab0_builds (Y := Y) ho1 (fun _ => (Grows.coreflB n cs).bind fun _ => Grows.mapFoldB A B _ R')
    ((Typed.coreflBAny n cs).bind fun I' _ => (Typed.mapFoldBAny A B I' R').mono fun _ _ => trivial)
    (fun kt' ot' h' => ?_)
    fun fg5 W ys5 _ _ _ u1 u2 hu => ⟨fg5, hc' fg5 W (rs ++ ys5) (fun h => get_app h) u1 u2 hu⟩
  rw [bind_assoc]
  obtain ⟨z, hz, hzs⟩ := zMax_ok nv
  refine coreflB_builds (.arr A) h63 hcs hx hn hdv hz
    (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) ho1 ?_
  intro fg3 Ib ys3 _ hf3 ho3 s1 s2 hrI
  exact mapFoldB_builds hc h63 (Iv := ⟨mD, vD, vD⟩) hB (ColsOf.shape _ hcs s1) (ColsOf.shape _ hcs s2) hrI hRk hRv hR.app wI wR hP0 hZ
    hY ho3 (hf3.2.2 (h12.2.2 hIg))
    fun fg4 W ys4 _ _ _ k4 v4 h4 => ⟨fg4, h' fg4 W ((rs ++ ys3) ++ ys4) (fun h => get_app (get_app h)) k4 v4 h4⟩

/-- **The `then` branch of `cellsMapBody`'s `iteT` runs** from any registers (what `cellsMap_else_builds` asks):
    `prefixB` reads only `n`, `w` (`TypedE`), so it is typed above any level. -/
private theorem cellsMap_then_runs {A B : Obj} {n w T lo hi : Nat} {X Cv Cv' : Cols} (hX : ColsOf (.arr A) X)
    (hC : ColsOf B Cv) (hC' : ColsOf B Cv') :
    BranchRuns I X [.arr "" T lo hi Cv'] (do
      let (lo', hi') ← cellsLayB n w (← prefixB .add n w).1
      canonT ⟨n, X, [.arr "" T lo' hi' (← repath B ".e" Cv)]⟩) := by
  obtain ⟨r, hr, hrC, -⟩ := repath_eq B (pre := ".e") hC
  simp only [hr, pure_bind]
  have hv : ColsOf (.arr B) [.arr "" T lo hi Cv'] := ⟨"", T, lo, hi, Cv', rfl, hC'⟩
  have hv' : ∀ lo' hi', ColsOf (.arr B) [.arr "" T lo' hi' r] := fun lo' hi' => ⟨"", T, lo', hi', r, rfl, hrC⟩
  refine BranchRuns.of ((Runs.prefixB _ _ _).bind fun p _ => (Runs.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ _ =>
    (Runs.canonT _).mono fun U ⟨h1, h2⟩ => IteFits.of_colsOf hX hv
      (ColsOf.shape _ hX h1) (ColsOf.shape _ (hv' lo' hi') h2)) fun m => ?_
  exact ((TypedE.prefixB (D := fun d => d = n ∨ d = w) (fun _ h => h)).bindT fun p hp =>
    (TypedE.cellsLayB (.inr (.inl rfl)) (.inr (.inr rfl)) hp.1).bind fun ⟨lo', hi'⟩ _ =>
      ((Typed.canonTAny _).mono fun _ _ => trivial).toE).typed

/-- **A clear first bit** (`C.n ≠ T`): `andB` only builds the duplicate test, and `iteT` builds the fold. -/
private theorem cellsMap_ne_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {Iv : Tab (.arr A) (.arr A)} {P0 Z Y : Tab (.arr A) (.arr B)}
    {n c0 cn T : Nat} {cs vs ck : Cols} {R' : TabB} {t : Bld TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hB : ∃ c, ColsOf B c) (hcs : ColsOf (.arr A) cs) (hvs : ColsOf (.arr B) vs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (wR : Rv.WF) (wX : Vals.WF X) (hI : Tab.idU X = .ok Iv) (hP0 : Tab.nil (B := B) Iv.key = .ok P0)
    (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hb : rs[c0]? = some (.bit false)) (ht : BranchRuns I cs vs t) (htg : Grows I t) (hfo : Ordered fg.1)
    (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (andB c0 (do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) >>= fun fn =>
      iteT fn cs vs t (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  obtain ⟨fg1, he1, hf1, ho1, hB1⟩ := andB_false_builds (I := I) (rs := rs)
    (d := do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) hb
    ((Runs.nubB _ _).bind fun _ _ => Runs.call1 _ (by rfl)) ((Grows.nubB _ _).bind fun _ => Grows.call1 _ _) hfo
  refine Builds.bind1F (Free.andB _ _) hB1 fun fn Q hfn m => ?_
  exact cellsMap_else_builds hc h63 hB hcs hvs hRk hRv (mapM_extends m hR) (mapM_extends m hx) (m hn) wR wX hI hP0 hZ
    hY hfn ht htg ho1 (hf1.2.2 hIg)
    fun fg2 W ys e g k v h => hkk fg2 W (Q ++ ys) (fun h' => get_app (m h')) (FExt.trans he1 e) (hf1.trans g) k v h

/-- **A duplicate key** (`C.n = T`, the keys' `nub` shorter): `andB` runs the duplicate test, and `iteT` builds the
    fold. -/
private theorem cellsMap_dup_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv Cnv Tv mv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {Iv : Tab (.arr A) (.arr A)}
    {P0 Z Y : Tab (.arr A) (.arr B)} {ckv : Vals .long Cnv} {y : Vals .long mv}
    {n c0 cn T : Nat} {cs vs ck : Cols} {R' : TabB} {t : Bld TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hB : ∃ c, ColsOf B c) (hcs : ColsOf (.arr A) cs) (hvs : ColsOf (.arr B) vs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (hck : ColsOf .long ck) (hckv : (Cols.regs ck).mapM (fun i => rs[i]?) = some ckv.regVals)
    (hcn : rs[cn]? = some (.size Cnv)) (hT : rs[T]? = some (.size Tv)) (hnub : Vals.nub ckv = .ok ⟨mv, y⟩)
    (hne : mv ≠ Tv)
    (wR : Rv.WF) (wX : Vals.WF X) (hI : Tab.idU X = .ok Iv) (hP0 : Tab.nil (B := B) Iv.key = .ok P0)
    (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hb : rs[c0]? = some (.bit true)) (ht : BranchRuns I cs vs t) (htg : Grows I t) (hfo : Ordered fg.1)
    (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (andB c0 (do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) >>= fun fn =>
      iteT fn cs vs t (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  obtain ⟨z, hz, hzs⟩ := zMax_ok Cnv
  have hD : ∃ fg1, Builds abiOf I fg fg1 ((do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) >>= fun r =>
      Pure.pure #[r]) rs #[.bit false] := by
    simp only [bind_assoc]
    refine nubB_builds .long h63 hck hckv hcn hnub hz
      (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) hfo ?_
    intro fg2 k cs' ys _ _ _ _ hr
    obtain ⟨hk, -⟩ := mapM_get_cons hr
    dsimp only
    refine decEq_buildsE hk (get_app hT) fun r R h _ => ⟨fg2, Builds.pure fun who => ?_⟩
    simp [reg, h, hne]; rfl
  obtain ⟨fg1, hD⟩ := hD
  have ho1 : Ordered fg1.1 :=
    Builds.ordered hD (((Grows.nubB _ _).bind fun _ => Grows.call1 _ _).bind fun _ => Grows.pure _) hfo
  refine Builds.bind1F (Free.andB _ _) (andB_buildsG hb hD) fun fn Q hfn m => ?_
  exact cellsMap_else_builds hc h63 hB hcs hvs hRk hRv (mapM_extends m hR) (mapM_extends m hx) (m hn) wR wX hI hP0 hZ
    hY hfn ht htg ho1 (hD.2.1.2.2 hIg)
    fun fg2 W ys e g k v h => hkk fg2 W (Q ++ ys) (fun h' => get_app (m h')) (FExt.trans hD.1 e) (hD.2.1.trans g) k v h

/-- **Both bits set** (`C` has one row per position): `iteT` builds the `then` table, the canonical form of `X` paired
    with the images laid out by the widths (`prefixB`, `cellsLayB`); the fold branch only runs. -/
private theorem cellsMap_then_builds (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj} {nv Tv : USize}
    {X : Vals (.arr A) nv} {wc : Enc} {pay : Vals B Tv} {Y : Vals (.arr B) nv} {u : Tab (.arr A) (.arr B)}
    {n w T lo hi c : Nat} {cs Cv p : Cols} {R' : TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hY : Vals.cells nv wc pay = .ok Y)
    (hu : Tab.canon (⟨nv, X, Y⟩ : Tab (.arr A) (.arr B)) = .ok u)
    (hcs : ColsOf (.arr A) cs) (hC : ColsOf B Cv) (hp : ColsOf B p) (hr : repath B ".e" Cv = pure p)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hB : ∃ c, ColsOf B c)
    (hZ : ∃ Z : Tab (.arr A) (.arr B), Tab.zero = .ok Z)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (hw : rs[w]? = some (Reg.put wc)) (hT : rs[T]? = some (.size Tv))
    (hv : (Cols.regs p).mapM (fun i => rs[i]?) = some pay.regVals) (hc : rs[c]? = some (.bit true))
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W u Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (iteT c cs [.arr "" T lo hi p] (do
        let (lo', hi') ← cellsLayB n w (← prefixB .add n w).1
        canonT ⟨n, cs, [.arr "" T lo' hi' (← repath B ".e" Cv)]⟩)
      (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  have htr := cellsMap_then_runs (I := I) (n := n) (w := w) (T := T) (lo := lo) (hi := hi) (Cv' := p) hcs hC hp
  simp only [hr, pure_bind] at htr ⊢
  have hvs : ColsOf (.arr B) [.arr "" T lo hi p] := ⟨"", T, lo, hi, p, rfl, hp⟩
  have hvs' : ∀ lo' hi', ColsOf (.arr B) [.arr "" T lo' hi' p] := fun lo' hi' => ⟨"", T, lo', hi', p, rfl, hp⟩
  -- the fold branch only runs
  have her : BranchRuns I cs [.arr "" T lo hi p] (do mapFoldB A B (← coreflB n cs) R') := by
    refine BranchRuns.of ((Runs.coreflB _ _).bind fun U ⟨h1, h2⟩ =>
      (Runs.mapFoldB (ColsOf.shape _ hcs h1) (ColsOf.shape _ hcs h2) hRk hRv hB hZ).mono fun V ⟨k1, k2⟩ =>
        IteFits.of_colsOf hcs hvs k1 k2) fun m => ?_
    exact (Typed.coreflBAny _ _).bind fun _ _ => (Typed.mapFoldBAny A B _ _).mono fun _ _ => trivial
  obtain ⟨P, lo1, hi1, f7, f6, rfl, hP, hlo, hhi⟩ := cells_kernels hY
  obtain ⟨z0, r0, hz0, hk0, hr0e⟩ := colPrefix_kscan hP
  have hr0 : nv ≠ 0 → r0.2.isSome :=
    kscan_last_isSome (w := 8) rfl (Rel.Verify.kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inl rfl)) hk0
  subst hr0e
  refine iteT_true_builds (T := u) hcs hvs hc (fun kt ot hc' => ?_)
    (fun fg1 _ _ => her c rs.size fg1 _)
    (fun fg2 U ys e g u1 u2 hu' => hkk fg2 U (rs ++ ys) (fun h => get_app h) e g (ColsOf.shape _ hcs u1)
      (ColsOf.shape _ hvs u2) hu')
  refine funTab0_builds (Y := u) hfo
    (fun _ => (Grows.prefixB _ _ _).bind fun _ => (Grows.cellsLayB _ _ _).bind fun ⟨_, _⟩ => Grows.canonT _)
    (((TypedE.prefixB (D := fun d => d = n ∨ d = w) (fun _ h => h)).bindT fun q hq =>
      (TypedE.cellsLayB (.inr (.inl rfl)) (.inr (.inr rfl)) hq.1).bind fun ⟨_, _⟩ _ =>
        ((Typed.canonTAny _).mono fun _ _ => trivial).toE).typed)
    (fun kt' ot' h' => ?_)
    fun fg5 W ys5 _ _ _ u1 u2 hu' => ⟨fg5, hc' fg5 W (rs ++ ys5) (fun h => get_app h) u1 u2 hu'⟩
  simp only [bind_assoc]
  refine prefixB_builds (by rop) hn hw hz0 hk0 hr0 hfo fun fg2 q l ys _ _ ho2 hq _ => ?_
  dsimp only
  refine Builds.bind2F (Free.cellsLayB _ _ _)
    (cellsLayB_builds (get_app hn) (get_app hw) hq hlo hhi) fun lo' hi' Q hlo' hhi' m => ?_
  have m' : Extends rs Q := fun h => m (get_app h)
  obtain ⟨zc, hzc, hzs⟩ := zMax_ok nv
  have hreg : (TabB.mk n cs [.arr "" T lo' hi' p]).regs.mapM (fun i => Q[i]?) =
      some (.size nv :: (X.regVals ++ ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨Tv, lo1, hi1, pay⟩)) := by
    have e : (TabB.mk n cs [.arr "" T lo' hi' p]).regs = n :: (Cols.regs cs ++ T :: lo' :: hi' :: Cols.regs p) := by
      simp [TabB.regs, Cols.regs_append, Cols.regs, Col.regs]
    rw [e, List.mapM_cons, List.mapM_append]
    simp only [List.mapM_cons, mapM_extends m' hx, mapM_extends m' hv, m' hn, m' hT, hlo', hhi']
    rfl
  refine canonT_builds (R := (⟨nv, X, ⟨Tv, lo1, hi1, pay⟩⟩ : Tab (.arr A) (.arr B))) h63 hcs (hvs' _ _) hreg hu hzc
    (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) ho2 ?_
  intro fg3 U ys3 _ _ _ s1 s2 hrU
  exact ⟨fg3, h' fg3 U (Q ++ ys3) (fun h => get_app (m' h)) (ColsOf.shape _ hcs s1)
    (ColsOf.shape _ (hvs' _ _) s2) hrU⟩

end Rel.Lang.Plan
