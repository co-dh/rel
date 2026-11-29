module

public import Rel.Lang.PlanSpecPackArr

@[expose] public section

/-! # `packB` builds `ValsB.pack` (E9c-x)

The induction on the object `A` of `PackIHo o k A`: the atom, one, fix (vacuous: `ColsOf (.fix _) = False`) and product
cases here; `packB` of a list of columns is the head's, then the tail's (`packB_cons`, `packB_append`). -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel Rel.Verify

theorem packB_nil (o : Bool) (k n : Nat) : packB o k n [] = pure [] := by unfold packB; rfl

/-- `packB` of a cons: the head's, then the tail's (`attach` is only the termination proof). -/
theorem packB_cons (o : Bool) (k n : Nat) (c : Col) (cs : Cols) :
    packB o k n (c :: cs) = (do let c' ← packB o k n [c]; let cs' ← packB o k n cs; pure (c' ++ cs')) := by
  rw [packB.eq_1 o k n (c :: cs), packB.eq_1 o k n [c], packB.eq_1 o k n cs]
  simp only [List.attach_cons, List.mapM_cons, List.attach_nil, List.mapM_nil, List.map_nil, List.mapM_map,
    Function.comp_def, bind_assoc, pure_bind, List.cons_append, List.nil_append]
  congr 1
  · cases c <;> rfl
  · funext x
    congr 1
    congr 1
    funext ⟨c0, hc0⟩
    cases c0 <;> rfl

theorem packB_append (o : Bool) (k n : Nat) (c1 c2 : Cols) :
    packB o k n (c1 ++ c2) = (do let a ← packB o k n c1; let b ← packB o k n c2; pure (a ++ b)) := by
  induction c1 with
  | nil => simp [packB_nil]
  | cons c c1 ih =>
    rw [List.cons_append, packB_cons, ih, packB_cons o k n c c1]
    simp only [bind_assoc, pure_bind, List.append_assoc]

theorem packB_sum (o : Bool) (k n : Nat) (p : String) (tag : Nat) (x y : Cols) :
    packB o k n [.sum p tag x y] =
      (do let x' ← packB true k n x; let y' ← packB true k n y; pure [.sum p tag x' y']) := by
  rw [packB.eq_1 o k n [.sum p tag x y]]
  simp only [List.attach_cons, List.attach_nil, List.mapM_cons, bind_assoc, pure_bind]
  rfl

theorem omapM_append {α β : Type} {f : α → Option β} :
    ∀ {l1 l2 : List α} {vs : List β}, (l1 ++ l2).mapM f = some vs →
      ∃ v1 v2, l1.mapM f = some v1 ∧ l2.mapM f = some v2 ∧ vs = v1 ++ v2
  | [], l2, vs, h => ⟨[], vs, rfl, h, rfl⟩
  | a :: l1, l2, vs, h => by
    rw [List.cons_append, omapM_cons] at h
    obtain ⟨v, ws, hv, hw, rfl⟩ := h
    obtain ⟨v1, v2, e1, e2, rfl⟩ := omapM_append hw
    exact ⟨v :: v1, v2, omapM_cons.mpr ⟨_, _, hv, e1, rfl⟩, e2, rfl⟩

theorem omapM_append_mk {α β : Type} {f : α → Option β} {l1 l2 : List α} {v1 v2 : List β}
    (h1 : l1.mapM f = some v1) (h2 : l2.mapM f = some v2) : (l1 ++ l2).mapM f = some (v1 ++ v2) := by
  simp [List.mapM_append, h1, h2]

theorem packB_atom (o : Bool) (k : Nat) (t : QAtomicType) : PackIHo o k (.atom t) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  obtain ⟨p, e, rfl⟩ := hA
  have hy : x = y := Except.ok.inj hp
  subst hy
  rw [packB_atoms o k n _ (by simp)]
  simp only [pure_bind]
  exact hkk fg rs _ ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => h) rfl hx

theorem packB_one (o : Bool) (k : Nat) : PackIHo o k .one := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  obtain rfl : cs = [] := hA
  rw [packB_nil]
  simp only [pure_bind]
  exact hkk fg rs [] ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => h) rfl rfl

theorem packB_fix (o : Bool) (k : Nat) (F) : PackIHo o k (.fix F) := by
  intro nv x y P cs fg rs n kk out hA
  exact hA.elim

/-- A band sum is one `Opt` column: `ValsB.pack` leaves it alone and `packB` leaves its atom column alone. The general
sum is not here: its summands are `o = true` cells whose `WFOn` holds on the owned rows only (`sumWFOf`), not the
`fun _ => True` that `PackIHo` takes. -/
theorem packB_sum_band {o : Bool} {k : Nat} {a b : Obj} {t : QAtomicType} (h : Obj.band a b = some t) :
    PackIHo o k (.sum a b) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  simp only [ColsOf, h] at hA
  obtain ⟨p, e, rfl⟩ := hA
  have hy : x = y := by
    rcases hv : ValsB.view x with ⟨h', xo⟩ | ⟨h', tg, xa, xb⟩
    · simp only [ValsB.pack, hv] at hp; exact Except.ok.inj hp
    · exact absurd (h'.symm.trans h) (by simp)
  subst hy
  rw [packB_atoms o k n _ (by simp)]
  simp only [pure_bind]
  exact hkk fg rs _ ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => h) rfl hx

/-- A general sum: `packB` recurses on both summands at `o = true`, where `WFOn` holds on the rows of the side whose tag
is that summand's (`sumWFOf`), the mask `P ∧ tag = false` resp. `P ∧ tag = true`. -/
theorem packB_sum_gen {o : Bool} {k : Nat} {a b : Obj} (h : Obj.band a b = none) (ihA : PackIHo true k a)
    (ihB : PackIHo true k b) : PackIHo o k (.sum a b) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  simp only [ColsOf, h] at hA
  obtain ⟨p, tag, cx, cy, rfl, hA1, hA2⟩ := hA
  rcases hv : ValsB.view x with ⟨h', xo⟩ | ⟨h', tg, xa, xb⟩
  · exact absurd (h'.symm.trans h) (by simp)
  have hxe : x.regVals = Reg.put tg.enc :: (xa.regVals ++ xb.regVals) := by simp only [ValsB.regVals, hv]
  simp only [ValsB.pack, hv] at hp
  rcases h1 : ValsB.pack k xa with e | ya
  · rw [h1] at hp; cases hp
  rcases h2 : ValsB.pack k xb with e' | yb
  · rw [h1, h2] at hp; cases hp
  rw [h1, h2] at hp
  have hy := Except.ok.inj hp
  subst hy
  have hye : (ValsB.ofGen (o := o) h tg ya yb).regVals = Reg.put tg.enc :: (ya.regVals ++ yb.regVals) := by
    simp only [ValsB.regVals, ValsB.view_ofGen]
  simp only [ValsB.WFOn, hv, sumWFOf] at hW
  obtain ⟨-, hWa, hWb⟩ := hW
  simp only [Cols.regs, Col.regs, List.append_nil, List.cons_append, List.nil_append, hxe] at hx
  obtain ⟨ht, hx⟩ := mapM_get_cons hx
  obtain ⟨v1, v2, e1, e2, hv12⟩ := omapM_append hx
  obtain ⟨rfl, rfl⟩ := List.append_inj hv12 ((hA1.regs_length xa).symm.trans (omapM_length e1))
  rw [packB_sum]
  simp only [bind_assoc, pure_bind]
  refine ihA hA1 e1 hn (fun h => nomatch h) hWa h1 hfo ?_
  intro fg2 R cs1' ⟨a, ha⟩ hge ho hE hs hr
  refine ihB hA2 (mapM_extends hE e2) (hE hn) (fun h => nomatch h) hWb h2 ho ?_
  intro fg3 R3 cs2' ⟨b, hb⟩ hge3 ho3 hE3 hs3 hr3
  refine hkk fg3 R3 [.sum p tag cs1' cs2'] ⟨a ++ b, by rw [hb, ha, Array.append_assoc]⟩ (hge.trans hge3) ho3
    (fun h => hE3 (hE h)) ?_ ?_
  · simp only [Cols.shape_eq_map, List.map_cons, List.map_nil, Col.shape] at hs hs3 ⊢
    rw [hs, hs3]
  · rw [hye]
    simp only [Cols.regs, Col.regs, List.append_nil, List.cons_append, List.nil_append]
    exact omapM_cons.mpr ⟨_, _, hE3 (hE ht), omapM_append_mk (mapM_extends hE3 hr) hr3, rfl⟩

theorem packB_prod{o : Bool} {k : Nat} {A B : Obj} (ihA : PackIHo o k A) (ihB : PackIHo o k B) :
    PackIHo o k (.prod A B) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  obtain ⟨c1, c2, rfl, hA1, hA2⟩ := hA
  obtain ⟨x1, x2⟩ := x
  obtain ⟨hW1, hW2⟩ := hW
  have key : ∃ y1 y2, ValsB.pack k x1 = .ok y1 ∧ ValsB.pack k x2 = .ok y2 ∧ y = (y1, y2) := by
    simp only [ValsB.pack] at hp
    rcases h1 : ValsB.pack k x1 with e | a
    · rw [h1] at hp; cases hp
    rcases h2 : ValsB.pack k x2 with e' | b
    · rw [h1, h2] at hp; cases hp
    · rw [h1, h2] at hp
      exact ⟨a, b, rfl, rfl, (Except.ok.inj hp).symm⟩
  obtain ⟨y1, y2, hp1, hp2, rfl⟩ := key
  simp only [Cols.regs_append, ValsB.regVals] at hx
  obtain ⟨v1, v2, e1, e2, hv⟩ := omapM_append hx
  obtain ⟨rfl, rfl⟩ := List.append_inj hv ((hA1.regs_length x1).symm.trans (omapM_length e1))
  rw [packB_append]
  simp only [bind_assoc, pure_bind]
  refine ihA hA1 e1 hn hP hW1 hp1 hfo ?_
  intro fg2 R cs1' ⟨a, ha⟩ hge ho hE hs hr
  refine ihB hA2 (mapM_extends hE e2) (hE hn) hP hW2 hp2 ho ?_
  intro fg3 R3 cs2' ⟨b, hb⟩ hge3 ho3 hE3 hs3 hr3
  refine hkk fg3 R3 (cs1' ++ cs2') ⟨a ++ b, by rw [hb, ha, Array.append_assoc]⟩ (hge.trans hge3) ho3
    (fun h => hE3 (hE h)) ?_ ?_
  · simp only [Cols.shape_eq_map, List.map_append] at hs hs3 ⊢
    rw [hs, hs3]
  · simp only [Cols.regs_append, ValsB.regVals]
    exact omapM_append_mk (mapM_extends hE3 hr) hr3

/-- **`packB` builds `ValsB.pack`** at every object and ownership, on the rows `P` the side is well-formed on (`Obj` is
nested, so the recursion is structural, not `induction`). -/
theorem packB_builds {k : Nat} (hk : k.toUSize.toNat = k) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    ∀ (A : Obj) (o : Bool), PackIHo o k A
  | .atom t, o => packB_atom o k t
  | .one, o => packB_one o k
  | .fix F, o => packB_fix o k F
  | .prod A B, o => packB_prod (packB_builds hk h63 A o) (packB_builds hk h63 B o)
  | .arr B, false => packArr_builds_false hk h63 (packB_builds hk h63 B false)
  | .arr B, true => packArr_builds_true hk h63 (packB_builds hk h63 B false)
  | .sum a b, o => by
    cases hb : Obj.band a b with
    | some t => exact packB_sum_band hb
    | none => exact packB_sum_gen hb (packB_builds hk h63 a true) (packB_builds hk h63 b true)

/-- **`packT` builds `Tab.pack`** on well-formed tables: `funTab_builds` at the body, whose key and value `packB`s are
`packB_builds` at `k = 2` (`PackIHo false`, all rows well-formed). -/
theorem packT_tabSpecWF (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj} :
    TabSpecWF A B Tab.pack (fun T => packT T) := by
  intro X S X' fg rs kk out hK hV hX hW hp hfo hkk
  have hk2 : (2 : Nat).toUSize.toNat = 2 := by
    show (USize.ofNat 2).toNat = 2
    refine USize.toNat_ofNat_of_lt' ?_
    rcases USize.size_eq with h | h <;> rw [h] <;> decide
  have hpv : ([X'].flatMap TabB.regs).mapM (fun i => rs[i]?) = some (tabVals X) := by
    simpa [TabHolds] using hX
  obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [X'] rs.size []
  rw [List.append_nil] at hUs
  have hall := mapM_range_append rs (tabVals X)
  rw [← mapM_get_length hpv, ← hreg] at hall
  have hge : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
  obtain ⟨U, rfl⟩ : ∃ U, Us = [U] := by
    have hl : Us.length = 1 := by simpa using congrArg List.length hsh
    rcases Us with _ | ⟨U, _ | ⟨U2, Us⟩⟩ <;> simp at hl
    exact ⟨U, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
  obtain ⟨hsk, hsv⟩ := hsh
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall hge
  have hUk : ColsOf A U.key := ColsOf.shape A hK hsk
  have hUv : ColsOf B U.val := ColsOf.shape B hV hsv
  have hall' : U.regs.mapM (fun i => (rs ++ (tabVals X).toArray)[i]?) = some (tabVals X) := hall
  obtain ⟨hn, hx⟩ := mapM_get_cons hall'
  simp only [Cols.regs_append] at hx
  obtain ⟨hx1, hx2⟩ := mapM_split (ColsOf.regs_length hUk X.key) hx
  have hm : AllGe rs.size U.regs := hge
  have hnm : rs.size ≤ U.n := hm _ (by rw [TabB.regs_eq]; simp)
  have hkm : AllGe rs.size (Cols.regs U.key) := fun a ha => hm a (by rw [TabB.regs_eq]; simp [ha])
  have hvm : AllGe rs.size (Cols.regs U.val) := fun a ha => hm a (by rw [TabB.regs_eq]; simp [ha])
  -- the pack answer
  simp only [Tab.pack, pure, Except.pure] at hp
  rcases hy1 : ValsB.pack 2 X.key with e | y1
  · rw [hy1] at hp; cases hp
  rcases hy2 : ValsB.pack 2 X.val with e' | y2
  · rw [hy1, hy2] at hp; cases hp
  rw [hy1, hy2] at hp
  obtain rfl := Except.ok.inj hp
  unfold Plan.packT
  refine funTab_builds (K := X'.key) (V := X'.val) (Y := (⟨X.n, y1, y2⟩ : Tab A B)) hK hV (fun _ => reads_of hpv) hUs hfo
    (fun Us => ?_) ?_ (fun kt ot h' => ?_) hkk
  · rcases Us with _ | ⟨T1, _ | ⟨T2, Us⟩⟩ <;> try exact Grows.throw _
    exact (Grows.packB _ _ _ _).bind fun _ => (Grows.packB _ _ _ _).bind fun _ => Grows.pure _
  · exact (Typed.packB 2 false _ _ hnm hkm).bind fun _ _ => (Typed.packB 2 false _ _ hnm hvm).bind fun _ _ =>
      Typed.pure trivial
  · dsimp only
    simp only [bind_assoc, pure_bind]
    refine packB_builds hk2 h63 A false (P := fun _ => True) hUk hx1 (mapM_get_cons hall').1 (fun _ _ => trivial) hW.1 hy1 hfo ?_
    intro fg2 R cs1 ⟨a, ha⟩ hge1 ho1 hE1 hs1 hr1
    refine packB_builds hk2 h63 B false (P := fun _ => True) (ColsOf.shape B hUv rfl) (mapM_extends hE1 hx2)
      (hE1 (mapM_get_cons hall').1) (fun _ _ => trivial) hW.2 hy2 ho1 ?_
    intro fg3 R3 cs2 ⟨b, hb⟩ hge3 ho3 hE3 hs3 hr3
    refine ⟨fg3, h' fg3 ⟨U.n, cs1, cs2⟩ R3 (fun h => hE3 (hE1 h)) (hs1.trans hsk) (hs3.trans hsv) ?_⟩
    simp only [TabHolds, TabB.regs, Cols.regs_append, tabVals, List.mapM_cons, List.mapM_append, hE3 (hE1 hn),
      mapM_extends hE3 hr1, hr3]
    rfl

/-- **`compB` builds `Tab.compPairs`**, one block or many: `compWithB_builds` at `compPairs_eq_compFrom`. -/
theorem compPairsB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (a b c : Obj) : CompPairsSpec compB a b c :=
  fun hLk hLv hSk hSv hL hS hLW hSW hp hpre hpost hw hfo hkk =>
    compWithB_builds hc h63 a b c (packT_tabSpecWF h63) hLW hSW hLk hLv hSk hSv hL hS (compPairs_eq_compFrom hp) hpre hpost hw hfo
      fun fg2 W ys he hf ho2 hsk hsv hr => hkk fg2 W ys he hf ho2 (ColsOf.shape a hLk hsk) (ColsOf.shape c hSv hsv) hr

/-- **`pairB` builds `Tab.pair`**: the rebracketing of the key (`repath`) keeps the registers, and `compB` builds the
    `compPairs` of the rebracketed `R` with `S` (`compPairsB_builds`). -/
theorem pairB_builds {A B C : Obj} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {fg : Array Fun × Array Fun} {R : Tab A B}
    {S : Tab A C} {T : Tab A (.prod B C)} {RB SB : TabB} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hRW : R.WF) (hSW : S.WF) (hRk : ColsOf A RB.key) (hRv : ColsOf B RB.val) (hSk : ColsOf A SB.key) (hSv : ColsOf C SB.val)
    (hR : RB.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)))
    (hS : SB.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)))
    (hp : R.pair S = .ok T) (hfo : Ordered fg.1)
    (hpre : CompPre (.prod A B) A C ⟨R.n, (R.key, R.val), R.key⟩ S)
    (hpost : ∀ T' : Tab (.prod A B) C, Tab.compPairs (⟨R.n, (R.key, R.val), R.key⟩ : Tab (.prod A B) A) S = .ok T' →
      CompPost (.prod A B) A C ⟨R.n, (R.key, R.val), R.key⟩ T')
    (hw : CompWithPre (.prod A B) A C Tab.blockRows ⟨R.n, (R.key, R.val), R.key⟩ S)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf A U.key → ColsOf (.prod B C) U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (pairB A B C RB SB >>= kk) rs out := by
  simp only [Tab.pair, Functor.map, Except.map] at hp
  split at hp
  · cases hp
  rename_i T' hT'
  cases hp
  simp only [TabB.regs] at hR hS
  obtain ⟨hn, hx⟩ := mapM_get_cons hR
  simp only [Cols.regs_append] at hx
  obtain ⟨hx1, hx2⟩ := mapM_split (ColsOf.regs_length hRk R.key) hx
  obtain ⟨k1, e1, g1, r1⟩ := repath_eq A (pre := ".1") hRk
  obtain ⟨v1, e2, g2, r2⟩ := repath_eq B (pre := ".2") hRv
  unfold pairB
  simp only [bind_assoc, e1, e2, pure_bind]
  refine compPairsB_builds hc h63 (.prod A B) A C (L := ⟨R.n, (R.key, R.val), R.key⟩) (TL := ⟨RB.n, k1 ++ v1, RB.key⟩)
    ?_ ?_ hSk hSv ?_ ?_ (show Vals.WF (A := .prod A B) (R.key, R.val) ∧ Vals.WF R.key from ⟨⟨hRW.1, hRW.2⟩, hRW.1⟩) hSW hT' hpre (hpost _ hT') hw hfo ?_
  · exact ⟨k1, v1, rfl, g1, g2⟩
  · exact hRk
  · simp only [TabB.regs, Cols.regs_append, r1, r2, List.mapM_cons, hn, List.mapM_append, hx2, hx1]
    rfl
  · exact hS
  · intro fg2 U ys he hf ho hU1 hU2 hU
    obtain ⟨c1, c2, h, h1, h2⟩ := hU1
    obtain ⟨c1', e3, g3, r3⟩ := repath_eq A (pre := "") h1
    obtain ⟨c2', e4, g4, r4⟩ := repath_eq B (pre := ".1") h2
    obtain ⟨v', e5, g5, r5⟩ := repath_eq C (pre := ".2") hU2
    have ht : U.key.take (objWidth A) = c1 := by rw [h]; simp [← ColsOf.length_eq h1]
    have hd : U.key.drop (objWidth A) = c2 := by rw [h]; simp [← ColsOf.length_eq h1]
    simp only [ht, hd, e3, e4, e5, pure_bind]
    refine hkk fg2 ⟨U.n, c1', c2' ++ v'⟩ ys he hf ho g3 ⟨c2', v', rfl, g4, g5⟩ ?_
    simp only [TabB.regs, h, Cols.regs_append, r3, r4, r5] at hU ⊢
    simpa [ValsB.regVals, List.append_assoc] using hU

end Rel.Lang.Plan
