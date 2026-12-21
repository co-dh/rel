module


public import Rel.Run.Fix
public import Rel.Run.Power

public import Rel.RepStruct




public import Rel.RepTabArith

public import Rel.Lang.Laws.Eunion

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of the operators of `Rel/Run/Div.lean` (`ldiv`, `rdiv`, `lam`, `E`, `nil`, `lt`, `leq`), and the checks
of those, `Rel/Run/Fix.lean`'s, `Rel/Run/Power.lean`'s and `Rel/Run/List.lean`'s operators on `foR` tables against their
denotations (`Rel/Lang/Den.lean`) on lists, as sets. -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc

namespace Tab
variable {A B C : Obj}

/-- **`nil D` denotes `nilDen` on `D`**: each key of `D` to the empty array. -/
theorem nil_holds {n : USize} {D : Vals A n} {T : Tab A (.arr B)} (h : Tab.nil D = .ok T) (hD : Vals.WF D)
    (a : A.El) (ys : List B.El) : T.Holds a ys ↔ (∃ i, D.row i = a) ∧ ys = [] := by
  unfold Tab.nil at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i z hz; split at h; · cases h
  obtain rfl := Except.ok.inj h
  simp only [Tab.Holds, ValsB.row]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, h2.symm⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, h2.symm⟩⟩

/-- The order of the atom `t` (`<` at `s`, else `≤`): `ltAt` or `leAt`. -/
abbrev ordAt (s : Bool) (t : QAtomicType) (a c : (Obj.atom t).El) : Prop :=
  if s then Lang.ltAt t a c else Lang.leAt t a c

/-- `ordOp_iff` at an ordered atom `t` widened through `Op.cast r .i64` (`r` its `ordNum`): the signed order of the
widened words is `iordAt`, whichever stored words hold the two values (`castWord_ofBits`). -/
private theorem iord_iff {s : Bool} {t r : QAtomicType} (hr : t.ordNum = some r)
    (hw : ∀ {n : USize} (e : Enc), wideCol t n e = colMap .first n e e .i64 t [(.cast r .i64, 0)])
    (hl : ∀ a c, ordAt s t a c ↔ Lang.iordAt (if s then .lt else .le) t a c)
    {n : USize} (x y : Arr t n) {a' b' : Enc} (ha : wideCol t n x.enc = .ok a') (hb : wideCol t n y.enc = .ok b')
    (i : Fin n.toNat) :
    (∃ e : Bool, (if s then Op.lt else Op.le).eval ((raw .i64 n a')[i.1]?.getD 0) ((raw .i64 n b')[i.1]?.getD 0) =
      .ok (if e then 1 else 0)) ∧
    (ordAt s t (x.get i) (y.get i) ↔
      (if s then Op.lt else Op.le).eval ((raw .i64 n a')[i.1]?.getD 0) ((raw .i64 n b')[i.1]?.getD 0) = .ok 1) := by
  rw [hw] at ha hb
  -- row `i` of a widened column is `castWord r .i64` of the stored word (`colMap_chain`, `first` keeping it)
  have row : ∀ {e o : Enc}, colMap .first n e e .i64 t [(.cast r .i64, 0)] = .ok o →
      QAtomicType.castWord r .i64 ((raw t n e)[i.1]?.getD 0) = (raw .i64 n o)[i.1]?.getD 0 := fun h => by
    obtain ⟨X, _, v, w, hX, -, hv, hw', ho⟩ := (colMap_chain h).2.2.2 i.1 i.2
    cases hX; cases hv; cases hw'
    simp [ho]
  have ea := row ha
  have eb := row hb
  have hs : t.ordNum.isSome := by rw [hr]; rfl
  rw [← ea, ← eb, hl, Arr.get_word x hs i, Arr.get_word y hs i]
  refine ⟨by cases s <;> exact ⟨_, rfl⟩, ⟨?_, fun h => ⟨r, _, _, hr, rfl, rfl, h⟩⟩⟩
  rintro ⟨r', x', y', hr', hx, hy, h⟩
  rw [hr, Option.some.injEq] at hr'; subst hr'
  rwa [QAtomicType.castWord_ofBits hr hx, QAtomicType.castWord_ofBits hr hy] at h

/-- The order `Op` of an atom is a comparison, never the stream `.first` (`colMap .first` is not a map). -/
theorem ordOp_ne {s : Bool} {t : QAtomicType} {op : Op} (h : ordOp s t = .ok op) : op ≠ .first ∧ op ≠ .null ∧ op.nulFold = none := by
  unfold ordOp at h
  repeat' split at h
  all_goals first | (cases h; decide) | cases h

/-- **`ordOp s t` tests `ordAt s t` on the `wideCol` words**, at every atom: a bit, `1` exactly where the order holds
(`Int64`'s on the stored words at `i64`, IEEE's on the `f64` words at a float atom, `Int64`'s on the widened words at
any other ordered atom: `iord_iff`; `ordOp` refuses an atom with no order). -/
theorem ordOp_iff {s : Bool} {t : QAtomicType} {op : Op} (hop : ordOp s t = .ok op) {n : USize} (x y : Arr t n)
    {a' b' : Enc} (ha : wideCol t n x.enc = .ok a') (hb : wideCol t n y.enc = .ok b') (i : Fin n.toNat) :
    (∃ e : Bool, op.eval ((raw .i64 n a')[i.1]?.getD 0) ((raw .i64 n b')[i.1]?.getD 0) = .ok (if e then 1 else 0)) ∧
    (ordAt s t (x.get i) (y.get i) ↔ op.eval ((raw .i64 n a')[i.1]?.getD 0) ((raw .i64 n b')[i.1]?.getD 0) = .ok 1) := by
  cases t <;> simp (config := { decide := true }) only [ordOp, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure, reduceCtorEq, Except.ok.injEq, ite_true, ite_false] at hop
  case u8 | char | i16 | i32 | date | i8 | datetime =>
    subst hop; exact iord_iff rfl (fun _ => rfl) (fun _ _ => by cases s <;> exact Iff.rfl) x y ha hb i
  case i64 =>
    simp only [wideCol, widen, ite_true, pure, Except.pure, Except.ok.injEq] at ha hb
    subst ha hb hop
    rw [Arr.get_i64, Arr.get_i64]
    generalize (raw .i64 n x.enc)[i.1]?.getD 0 = A; generalize (raw .i64 n y.enc)[i.1]?.getD 0 = B
    cases s
    · refine ⟨⟨_, rfl⟩, ?_⟩
      show A.toInt64 ≤ B.toInt64 ↔ Except.ok (if decide (A.toInt64 ≤ B.toInt64) = true then 1 else 0) = _
      by_cases h : A.toInt64 ≤ B.toInt64 <;> simp [h]
    · refine ⟨⟨_, rfl⟩, ?_⟩
      show A.toInt64 < B.toInt64 ↔ Except.ok (if decide (A.toInt64 < B.toInt64) = true then 1 else 0) = _
      by_cases h : A.toInt64 < B.toInt64 <;> simp [h]
  case f32 | f64 =>
    subst hop
    simp only [ordAt, Lang.ltAt, Lang.leAt, Lang.fordAt, wideCol_word x ha (by decide) i,
      wideCol_word y hb (by decide) i, Option.some.injEq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨⟨_, rfl⟩, fun ⟨_, _, e1, e2, h⟩ => e1 ▸ e2 ▸ h, fun h => ⟨_, _, rfl, rfl, h⟩⟩

/-- **`cmpPairs op X` is `X ∩ ordAt s t`**, `op` the order `ordOp s t`: row `i` of `X` kept where `op` answers `1`. -/
theorem cmpPairs_holds {s : Bool} {t : QAtomicType} {op : Op} (hop : ordOp s t = .ok op)
    {X T : Tab (.atom t) (.atom t)} (h : cmpPairs op X = .ok T) (a c : (Obj.atom t).El) :
    T.Holds a c ↔ X.Holds a c ∧ ordAt s t a c := by
  unfold cmpPairs at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i ka hka
  split at h; · cases h
  rename_i kv hkv
  split at h; · cases h
  rename_i w hw
  obtain ⟨-, -, -, hev⟩ := colMap_raw hw (kscanStream_ne (ordOp_ne hop).1 _ _ _) (ordOp_ne hop).2.1 (Or.inl (ordOp_ne hop).2.2)
  have hwv : ∀ i : Fin X.n.toNat, (raw .i64 X.n w)[i.1]?.getD 0 < 2 ∧
      ((raw .i64 X.n w)[i.1]?.getD 0 ≠ 0 ↔ ordAt s t (X.key.row i) (X.val.row i)) := by
    intro i
    obtain ⟨⟨e, he⟩, hP⟩ := ordOp_iff hop X.key X.val hka hkv i
    rw [Vals.row_atom, Vals.row_atom, hP, he, ← Except.ok.inj (he.symm.trans (hev i.1 i.2))]
    cases e <;> simp
  rw [keep_holds h (fun i hi => (hwv ⟨i, hi⟩).1)]
  simp only [Tab.Holds]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨⟨i, rfl, rfl⟩, (hwv i).2.1 hi⟩
  · rintro ⟨⟨i, rfl, rfl⟩, hr⟩
    exact ⟨i, (hwv i).2.2 hr, rfl, rfl⟩

/-- **`cmpAt lt t X` is the coreflexive `ordDen lt` on `X`**: row `i` of `X` kept where `ordOp lt t` answers `1`,
    as in `cmpPairs_holds`. -/
theorem cmpAt_holds {lt : Bool} {t : QAtomicType} {n : USize} {X : Vals (.prod (.atom t) (.atom t)) n}
    {T : Tab (.prod (.atom t) (.atom t)) (.prod (.atom t) (.atom t))} (h : cmpAt lt t X = .ok T)
    (a b : (Obj.prod (.atom t) (.atom t)).El) : T.Holds a b ↔ (∃ i, X.row i = a) ∧ Lang.ordDen lt (.atom t) a b := by
  unfold cmpAt at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i ka hka
  split at h; · cases h
  rename_i kv hkv
  split at h; · cases h
  rename_i op hop
  split at h; · cases h
  rename_i w hw
  obtain ⟨-, -, -, hev⟩ := colMap_raw hw (kscanStream_ne (ordOp_ne hop).1 _ _ _) (ordOp_ne hop).2.1 (Or.inl (ordOp_ne hop).2.2)
  have hwv : ∀ i : Fin n.toNat, (raw .i64 n w)[i.1]?.getD 0 < 2 ∧
      ((raw .i64 n w)[i.1]?.getD 0 ≠ 0 ↔ ordAt lt t (X.1.row i) (X.2.row i)) := by
    intro i
    obtain ⟨⟨e, he⟩, hP⟩ := ordOp_iff hop X.1 X.2 hka hkv i
    rw [Vals.row_atom, Vals.row_atom, hP, he, ← Except.ok.inj (he.symm.trans (hev i.1 i.2))]
    cases e <;> simp
  rw [keep_holds h (fun i hi => (hwv ⟨i, hi⟩).1)]
  simp only [Tab.Holds, Lang.ordDen_iff]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨i, rfl⟩, rfl, (hwv i).2.1 hi⟩
  · rintro ⟨⟨i, rfl⟩, rfl, ho⟩; exact ⟨i, (hwv i).2.2 ho, rfl, rfl⟩

/-- **A row `s` of `cmpOps` on the pairs `X`** denotes `ordDen` of its order there (`cmpAt_holds`); no row at a pair of
    two atoms or of non-atoms. -/
theorem cmpOp_den {B : Obj} {n : USize} {X : Vals (.prod B B) n} {T : Tab (.prod B B) (.prod B B)} {s : String}
    {lt : Bool} (hs : cmpOps.lookup s = some lt) (h : cmpOp s X = .ok T) (a b : (Obj.prod B B).El) :
    T.Holds a b ↔ (∃ i, X.row i = a) ∧ Lang.ordDen lt B a b := by
  cases B
  case atom t =>
    simp only [cmpOp, hs] at h
    rw [dif_pos (by simp), dif_pos (by simp), dif_pos (by simp)] at h
    exact cmpAt_holds h a b
  all_goals simp [cmpOp, hs] at h

/-- **A row of `cmpOps` keeps `Tab.WF`**: `X` keyed to itself, `keep`. -/
theorem cmpOp_wf {s : String} {B : Obj} {n : USize} {X : Vals (.prod B B) n} {T : Tab (.prod B B) (.prod B B)}
    (h : cmpOp s X = .ok T) (hX : Vals.WF X) : T.WF := by
  rcases hl : cmpOps.lookup s with _ | lt <;> cases B <;> simp only [cmpOp, hl] at h
  case some.atom t =>
    rw [dif_pos (by simp), dif_pos (by simp), dif_pos (by simp)] at h
    change cmpAt lt t X = .ok T at h
    simp only [cmpAt, bind, Except.bind_eq_ok'] at h
    obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
    exact keep_wf h ⟨hX, hX⟩
  all_goals cases h

/-- **`cmpOn op K L` is `K ≫ ordAt s t ≫ L`**: `cmpPairs` of `cross K L`. -/
theorem cmpOn_holds {s : Bool} {t : QAtomicType} {op : Op} (hop : ordOp s t = .ok op)
    {n m : USize} {K : Vals (.atom t) n} {L : Vals (.atom t) m} {T : Tab (.atom t) (.atom t)} (h : cmpOn op K L = .ok T)
    (hK : Vals.WF K) (hL : Vals.WF L) (a c : (Obj.atom t).El) :
    T.Holds a c ↔ (∃ i, K.row i = a) ∧ (∃ j, L.row j = c) ∧ ordAt s t a c := by
  unfold cmpOn at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i X hX
  rw [cmpPairs_holds hop h, cross_holds hX hK hL, and_assoc]

/-- **`lt t K L` denotes `K ≫ ltAt t ≫ L`**. -/
theorem lt_holds {t : QAtomicType} {n m : USize} {K : Vals (.atom t) n} {L : Vals (.atom t) m}
    {T : Tab (.atom t) (.atom t)} (h : Tab.lt t K L = .ok T) (hK : Vals.WF K) (hL : Vals.WF L)
    (a c : (Obj.atom t).El) : T.Holds a c ↔ (∃ i, K.row i = a) ∧ (∃ j, L.row j = c) ∧ Lang.ltAt t a c := by
  unfold Tab.lt at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  exact cmpOn_holds (s := true) (by assumption) h hK hL a c

/-- **`leq t K L` denotes `K ≫ leAt t ≫ L`**. -/
theorem leq_holds {t : QAtomicType} {n m : USize} {K : Vals (.atom t) n} {L : Vals (.atom t) m}
    {T : Tab (.atom t) (.atom t)} (h : Tab.leq t K L = .ok T) (hK : Vals.WF K) (hL : Vals.WF L)
    (a c : (Obj.atom t).El) : T.Holds a c ↔ (∃ i, K.row i = a) ∧ (∃ j, L.row j = c) ∧ Lang.leAt t a c := by
  unfold Tab.leq at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  exact cmpOn_holds (s := false) (by assumption) h hK hL a c

/-- The keys of `dom U` are the keys of `U`. -/
theorem dom_key {k v : Obj} {U : Tab k v} {d : Tab k k} (hd : U.dom = .ok d) (hU : Vals.WF U.key)
    (x : k.El) : (∃ i, d.key.row i = x) ↔ ∃ y, U.Holds x y := by
  constructor
  · rintro ⟨i, rfl⟩; exact ((dom_holds hd hU _ _).1 ⟨i, rfl, rfl⟩).2
  · intro hv; obtain ⟨i, hi, -⟩ := (dom_holds hd hU x x).2 ⟨rfl, hv⟩; exact ⟨i, hi⟩

/-- **`lt` on both sides `dom U` denotes `ltDen`**: `lt_holds` at `K = L = dom U`. -/
theorem lt_dom_holds {t : QAtomicType} {U d T : Tab (.atom t) (.atom t)} (hd : U.dom = .ok d) (hU : U.WF)
    (h : Tab.lt t d.key d.key = .ok T) (a c : (Obj.atom t).El) : T.Holds a c ↔ Lang.ltDen t U.Holds a c := by
  have wd := dom_wf hd hU
  rw [lt_holds h wd.1 wd.1, dom_key hd hU.1, dom_key hd hU.1]; exact (Lang.ltDen_iff _ _ _ _).symm

/-- **`leq` on both sides `dom U` denotes `leqDen`**: `leq_holds` at `K = L = dom U`. -/
theorem leq_dom_holds {t : QAtomicType} {U d T : Tab (.atom t) (.atom t)} (hd : U.dom = .ok d) (hU : U.WF)
    (h : Tab.leq t d.key d.key = .ok T) (a c : (Obj.atom t).El) : T.Holds a c ↔ Lang.leqDen t U.Holds a c := by
  have wd := dom_wf hd hU
  rw [leq_holds h wd.1 wd.1, dom_key hd hU.1, dom_key hd hU.1]; exact (Lang.leqDen_iff _ _ _ _).symm



/-- **`memAt X` denotes `∋` on the arrays `X` with each element's offset**: each cell `xs` of `X` to each
`(xs[k], k)`. Cell `i` is `[lo, hi)`, `0 ≤ lo ≤ hi ≤ m` (`Vals.WF`); EXPAND of the widths `hi - lo`
(`expand_spec`) puts output row `Σ_{<i} w + k` at cell `i`, payload row `lo + k` and offset `k`. -/
theorem memAt_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.prod B .long)} (h : Tab.memAt X = .ok T)
    (hX : Vals.WF X) (xs : List B.El) (p : (Obj.prod B .long).El) :
    T.Holds xs p ↔ (∃ i, X.row i = xs) ∧ ∃ k : Fin xs.length, p = (xs[k], Int64.ofNat k.1) := by
  obtain ⟨m, lo, up, f⟩ := X
  dsimp only [Tab.memAt] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨wd, hwd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨Tn, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sg, hsg, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨y, hy, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ua, hua, h⟩ := h
  obtain rfl := Except.ok.inj h
  replace hix := colArr_ok hix
  replace hua := colArr_ok hua
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hm63 : m.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  -- each cell's bounds as integers, `SN ≤ EN`
  obtain ⟨Lf, hLf⟩ : ∃ F : Nat → Int, ∀ i, F i = ((raw .i64 n lo.enc)[i]?.getD 0).toInt64.toInt := ⟨_, fun _ => rfl⟩
  obtain ⟨Hf, hHf⟩ : ∃ F : Nat → Int, ∀ i, F i = ((raw .i64 n up.enc)[i]?.getD 0).toInt64.toInt := ⟨_, fun _ => rfl⟩
  obtain ⟨SN, hSN⟩ : ∃ F : Nat → Nat, ∀ i, F i = (Lf i).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨EN, hEN⟩ : ∃ F : Nat → Nat, ∀ i, F i = max (min (Hf i).toNat m.toNat) (SN i) := ⟨_, fun _ => rfl⟩
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = EN i - SN i := ⟨_, fun _ => rfl⟩
  have hL63 : ∀ i, Lf i < 2 ^ 63 := fun i => by
    rw [hLf, Verify.toInt_toInt64]; have := ((raw .i64 n lo.enc)[i]?.getD 0).toNat_lt; split <;> omega
  -- the words `lo`, `hi - lo`: `0 ≤ lo ≤ hi ≤ m` (`Vals.WF`), so `lo = SN`, `hi = EN`
  have hW : ∀ i < n.toNat, 0 ≤ Lf i ∧ Lf i ≤ Hf i ∧ Hf i ≤ m.toNat := fun i hi => by
    have := hX.2.2.1 ⟨i, hi⟩ trivial; rwa [ColB.get_i64 lo (Arr.flat lo _), ColB.get_i64 up (Arr.flat up _), ← hLf, ← hHf] at this
  have hsw : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 := by
    intro i hi
    obtain ⟨h63, hv⟩ := toInt64_nonneg (x := (raw .i64 n lo.enc)[i]?.getD 0) (by rw [← hLf]; have := hW i hi; omega)
    rw [← hLf] at hv; rw [hSN, hv, Int.toNat_natCast]; simp
  have hew : ∀ i < n.toNat, (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64 := by
    intro i hi
    have := hW i hi
    obtain ⟨h63, hv⟩ := toInt64_nonneg (x := (raw .i64 n up.enc)[i]?.getD 0) (by rw [← hHf]; omega)
    rw [← hHf] at hv
    rw [← UInt64.ofNat_toNat (x := (raw .i64 n up.enc)[i]?.getD 0), hEN, hSN]; congr 1; omega
  have hww : ∀ i < n.toNat, (raw .i64 n wd)[i]?.getD 0 = (wN i).toUInt64 := by
    intro i hi
    have es := (colMap_raw hwd).2.2.2 i hi
    rw [hew i hi, hsw i hi] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, hwN]; exact (UInt64.ofNat_sub (by rw [hEN]; omega)).symm
  have hwm : ∀ i, wN i ≤ m.toNat := fun i => by rw [hwN, hEN]; omega
  have hsum : ∀ k, ((List.range k).map wN).sum ≤ k * m.toNat := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ', Nat.succ_mul]; have := hwm k; omega
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by have := hsum n.toNat; omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  -- cell `i` as a list: element `k` is payload row `SN i + k` below its width `wN i`
  have hsome : ∀ (i : Fin n.toNat) (k : Nat) (hk : k < wN i.1), (ValsB.row (A := .arr B) ⟨m, lo, up, f⟩ i)[k]? =
      some (ValsB.row f ⟨SN i.1 + k, by have := hW i.1 i.2; rw [hwN, hEN] at hk; omega⟩) := fun i k hk => by
    have hb := hX.2.2.1 i trivial
    have e1 : (lo.get i).toInt = Lf i.1 := by rw [ColB.get_i64 lo (Arr.flat lo _), hLf]
    have e2 : (up.get i).toInt = Hf i.1 := by rw [ColB.get_i64 up (Arr.flat up _), hHf]
    have := hW i.1 i.2
    simp only [ValsB.row]
    rw [sliceRows_getElem? lo up i _ hb, dif_pos (by rw [hwN, hEN, hSN] at hk; omega)]
    exact congrArg (some ∘ ValsB.row f) (Fin.ext (by simp only; rw [hSN]; omega))
  have hnone : ∀ (i : Fin n.toNat) (k : Nat), wN i.1 ≤ k → (ValsB.row (A := .arr B) ⟨m, lo, up, f⟩ i)[k]? = none :=
      fun i k hk => by
    have hb := hX.2.2.1 i trivial
    have e1 : (lo.get i).toInt = Lf i.1 := by rw [ColB.get_i64 lo (Arr.flat lo _), hLf]
    have e2 : (up.get i).toInt = Hf i.1 := by rw [ColB.get_i64 up (Arr.flat up _), hHf]
    have := hW i.1 i.2
    simp only [ValsB.row]
    rw [sliceRows_getElem? lo up i _ hb, dif_neg (by rw [hwN, hEN, hSN] at hk; omega)]
  have hlen : ∀ i : Fin n.toNat, (ValsB.row (A := .arr B) ⟨m, lo, up, f⟩ i).length = wN i.1 := fun i => by
    rcases Nat.lt_trichotomy (ValsB.row (A := .arr B) ⟨m, lo, up, f⟩ i).length (wN i.1) with hl | hl | hl
    · have := hsome i _ hl; rw [List.getElem?_eq_none (Nat.le_refl _)] at this; cases this
    · exact hl
    · have := hnone i _ (Nat.le_refl _); rw [List.getElem?_eq_none_iff] at this; omega
  -- row `t` of cell `g`'s run reads cell `g`, element `SN g + (t - Σ_{<g} w)`, offset `t - Σ_{<g} w`
  have hrow : ∀ g < n.toNat, ∀ t, ((List.range g).map wN).sum ≤ t → t < ((List.range g).map wN).sum + wN g →
      ((raw .i64 Tn G)[t]?.getD 0).toNat = g ∧
        ((raw .i64 Tn ix.enc)[t]?.getD 0).toNat = SN g + (t - ((List.range g).map wN).sum) ∧
        (raw .i64 Tn ua.enc)[t]?.getD 0 = (t - ((List.range g).map wN).sum).toUInt64 := by
    intro g hg t h1 h2
    obtain ⟨hG, hu⟩ := hrun g hg t h1 h2
    have hgS : ((List.range g).map wN).sum + wN g ≤ ((List.range n.toNat).map wN).sum := by
      rw [← sum_range_succ']; exact sum_range_mono wN hg
    have htT : t < Tn.toNat := by omega
    have hEm : EN g ≤ m.toNat ∨ wN g = 0 := by rw [hwN, hEN]; omega
    have hsgt := (kgather_word hsg lo.plain t htT).2
    rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), hsw g hg] at hsgt
    have es := (colMap_raw hix).2.2.2 t htT
    rw [hsgt, hu] at es
    simp only [Op.eval, Except.ok.injEq] at es
    have ex : (raw .i64 Tn ix.enc)[t]?.getD 0 = (SN g + (t - ((List.range g).map wN).sum)).toUInt64 := by
      rw [← es, ← UInt64.ofNat_add]
    refine ⟨by rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)], ?_, ?_⟩
    · rw [ex, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; rw [hSN]; have := hL63 g; omega)]
    · have eu := (colMap_raw hua).2.2.2 t htT
      rw [ex, hsgt] at eu
      simp only [Op.eval, Except.ok.injEq] at eu
      rw [← eu, ← ex, ← es]; grind
  simp only [Tab.Holds]
  constructor
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨g, hg, h1, h2⟩ := exists_group wN n.toNat t (by rw [← hTn]; exact t.2)
    obtain ⟨hG, hI, hO⟩ := hrow g hg t h1 h2
    obtain ⟨i, hi, hxi⟩ := ValsB.gather_row _ hx t
    obtain ⟨j, hj, hyj⟩ := ValsB.gather_row _ hy t
    have ei : i = ⟨g, hg⟩ := Fin.ext (by rw [← hi, hG])
    subst ei
    have hk : t.1 - ((List.range g).map wN).sum < (ValsB.row (A := .arr B) ⟨m, lo, up, f⟩ ⟨g, hg⟩).length := by
      rw [hlen]; show _ < wN g; omega
    refine ⟨⟨_, hxi.symm⟩, ⟨t.1 - ((List.range g).map wN).sum, by rw [hxi]; exact hk⟩, ?_⟩
    have hs := hsome ⟨g, hg⟩ (t.1 - ((List.range g).map wN).sum) (by show _ < wN g; omega)
    rw [List.getElem?_eq_some_iff] at hs; obtain ⟨_, hs⟩ := hs
    refine Prod.ext ?_ ?_
    · show ValsB.row y t = _
      simp only [Fin.getElem_fin]
      rw [hyj, List.getElem_of_eq hxi, hs]
      exact congrArg _ (Fin.ext (by rw [← hj, hI]))
    · dsimp only [ValsB.row]; erw [ColB.get_i64 (o := false) ua (Arr.flat ua _), hO]; rfl
  · rintro ⟨⟨i, rfl⟩, k, rfl⟩
    have hk : k.1 < wN i.1 := by rw [← hlen]; exact k.2
    have hgS : ((List.range i.1).map wN).sum + wN i.1 ≤ ((List.range n.toNat).map wN).sum := by
      rw [← sum_range_succ']; exact sum_range_mono wN i.2
    have ht : ((List.range i.1).map wN).sum + k.1 < Tn.toNat := by omega
    obtain ⟨hG, hI, hO⟩ := hrow i.1 i.2 (((List.range i.1).map wN).sum + k.1) (by omega) (by omega)
    obtain ⟨i', hi', hxi⟩ := ValsB.gather_row _ hx ⟨_, ht⟩
    obtain ⟨j', hj', hyj⟩ := ValsB.gather_row _ hy ⟨_, ht⟩
    have ei : i' = i := Fin.ext (by rw [← hi', hG])
    subst ei
    refine ⟨⟨_, ht⟩, hxi, ?_⟩
    have hs := hsome i' k.1 hk
    rw [List.getElem?_eq_some_iff] at hs; obtain ⟨_, hs⟩ := hs
    refine Prod.ext ?_ ?_
    · show ValsB.row y _ = _
      simp only [Fin.getElem_fin]
      rw [hyj, hs]
      exact congrArg _ (Fin.ext (by rw [← hj', hI, Nat.add_sub_cancel_left]))
    · dsimp only [ValsB.row]; erw [ColB.get_i64 (o := false) ua (Arr.flat ua _), hO, Nat.add_sub_cancel_left]; rfl

theorem memAt_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.prod B .long)} (h : Tab.memAt X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  obtain ⟨m, lo, hi, f⟩ := X
  dsimp only [Tab.memAt] at h
  split at h; · cases h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨_, _, _⟩, -, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨y, hy, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  obtain rfl := Except.ok.inj h
  exact ⟨Vals.gather_wf hx hX, Vals.gather_wf hy hX.2.2.2.1, trivial⟩

/-- **`mem X` is canonical**: its last step is `canon` (`Tab.Canonical`), of `memAt X` without the offset. -/
theorem mem_canonical {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) B} (h : Tab.mem X = .ok T)
    (hX : Vals.WF X) : ∃ U : Tab (.arr B) B, U.canon = .ok T ∧ U.WF := by
  simp only [Tab.mem, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
  have wt := memAt_wf ht hX
  exact ⟨_, h, wt.1, wt.2.1⟩

theorem mem_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) B} (h : Tab.mem X = .ok t) (hX : Vals.WF X) :
    t.WF := by
  obtain ⟨U, hU, wU⟩ := mem_canonical h hX
  exact canon_wf hU wU

/-- **`mem X` denotes `∋` on the arrays `X`**: each cell of `X` to each of its elements, `memAt_holds` with the
offset dropped. -/
theorem mem_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) B} (h : Tab.mem X = .ok T) (hX : Vals.WF X)
    (xs : List B.El) (b : B.El) : T.Holds xs b ↔ (∃ i, X.row i = xs) ∧ b ∈ xs := by
  simp only [Tab.mem, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
  have wt := memAt_wf ht hX
  rw [canon_holds h ⟨wt.1, wt.2.1⟩]
  have e : (⟨t.n, t.key, t.val.1⟩ : Tab (.arr B) B).Holds xs b ↔ ∃ u, t.Holds xs (b, u) := by
    simp only [Tab.Holds]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨_, i, h1, Prod.ext h2 rfl⟩, fun ⟨_, i, h1, h2⟩ => ⟨i, h1, congrArg Prod.fst h2⟩⟩
  rw [e]
  simp only [memAt_holds ht hX, List.mem_iff_getElem]
  constructor
  · rintro ⟨u, hX', k, hk⟩; exact ⟨hX', k.1, k.2, (congrArg Prod.fst hk).symm⟩
  · rintro ⟨hX', k, hk, rfl⟩; exact ⟨_, hX', ⟨k, hk⟩, rfl⟩

end Tab

/-- **`Vals.cat` answers below `2^63` rows** (its guard), whatever its inputs. -/
theorem Vals.cat_lt {B : Obj} {n : USize} {X Y Z : Vals (.arr B) n} (h : Vals.cat X Y = .ok Z) :
    n.toNat < 2 ^ 63 := by
  obtain ⟨m₁, lo₁, up₁, f₁⟩ := X
  obtain ⟨m₂, lo₂, up₂, f₂⟩ := Y
  simp only [Vals.cat] at h
  split at h; · cases h
  omega

/-- The cells of `Z` lie one after another in row order: `lo` is the widths `wN` of the rows before, `hi` adds row
`i`'s, so two such sides with rows of equal lengths have the same bounds. -/
def Vals.Dense {B : Obj} {n : USize} (Z : Vals (.arr B) n) : Prop :=
  match Z with
  | ⟨_, lo, hi, _⟩ => ∃ wN : Nat → Nat, (∀ i, (ValsB.row Z i).length = wN i.1) ∧ ∀ i : Fin n.toNat,
      (raw .i64 n lo.enc)[i.1]?.getD 0 = ((List.range i.1).map wN).sum.toUInt64 ∧
      (raw .i64 n hi.enc)[i.1]?.getD 0 = (((List.range i.1).map wN).sum + wN i.1).toUInt64

/-- **`Vals.cat` joins cell by cell**, below `2^63` cells (its guard): output element `d` of cell `i` (`expand_spec`)
reads the joined payload (`ValsB.concat_row`) at `SN₁ + d` where `d < w₁`, else at `m₁ + SN₂ + (d - w₁)`. -/
theorem Vals.cat_row {B : Obj} {n : USize} {X Y Z : Vals (.arr B) n} (h : Vals.cat X Y = .ok Z)
    (hX : Vals.WF X) (hY : Vals.WF Y) :
    n.toNat < 2 ^ 63 ∧ (∀ i, ValsB.row Z i = ValsB.row X i ++ ValsB.row Y i) ∧ Vals.Dense Z := by
  obtain ⟨m₁, lo₁, up₁, f₁⟩ := X
  obtain ⟨m₂, lo₂, up₂, f₂⟩ := Y
  simp only [Vals.cat] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨N, hpl, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨F, hF, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₁, hw₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₂, hw₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ga, hga, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sm, hsm, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨dd, hdd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gd, hgd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨b, hbb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gw, hgw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ab, hab, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cab, hcab, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨g, hg, h⟩ := h
  simp only [Vals.cells, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨P', hP', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lo', hlo', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hi', hhi', h⟩ := h
  cases h
  have hNn := catRows_ok hpl
  have hm₁ : m₁.toNat < 2 ^ 63 := by omega
  have hm₂ : m₂.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  have hmU : m₁.toUInt64 = m₁.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp <;> omega)
  obtain ⟨S₁, E₁, hse₁', hb₁, hrow₁⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm₁ f₁
  obtain ⟨S₂, E₂, hse₂', hb₂, hrow₂⟩ := cellSpan_spec (fun i => hY.2.2.1 i trivial) hm₂ f₂
  have hw₁w : ∀ i < n.toNat, (raw .i64 n w₁)[i]?.getD 0 = (E₁ i - S₁ i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw₁).2.2.2 i hi
    rw [(hse₁' i hi).2, (hse₁' i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es]; exact (UInt64.ofNat_sub (hb₁ i).1).symm
  have hw₂w : ∀ i < n.toNat, (raw .i64 n w₂)[i]?.getD 0 = (E₂ i - S₂ i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw₂).2.2.2 i hi
    rw [(hse₂' i hi).2, (hse₂' i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es]; exact (UInt64.ofNat_sub (hb₂ i).1).symm
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = (E₁ i - S₁ i) + (E₂ i - S₂ i) := ⟨_, fun _ => rfl⟩
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw (hF := Or.inr (nulFree₂ ((colMap_closed (by lockstep) hw₁).2.2) ((colMap_closed (by lockstep) hw₂).2.2)))).2.2.2 i hi
    rw [hw₁w i hi, hw₂w i hi] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, hwN, ← UInt64.ofNat_add]
  have hwm : ∀ i, wN i ≤ m₁.toNat + m₂.toNat := fun i => by have := hb₁ i; have := hb₂ i; rw [hwN]; omega
  have hsum : ∀ k, ((List.range k).map wN).sum ≤ k * (m₁.toNat + m₂.toNat) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ', Nat.succ_mul]; have := hwm k; omega
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by have := hsum n.toNat; omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  have hP'w := colPrefix_add_sum hP' wN hww
  have hgS : ∀ i : Fin n.toNat, ((List.range i.1).map wN).sum + wN i.1 ≤ ((List.range n.toNat).map wN).sum :=
    fun i => by rw [← sum_range_succ']; exact sum_range_mono wN i.2
  have hlo : ∀ i : Fin n.toNat, (raw .i64 n lo'.enc)[i.1]?.getD 0 = ((List.range i.1).map wN).sum.toUInt64 :=
    fun i => by
    have := hgS i
    have es := (colMap_raw (colArr_ok hlo')).2.2.2 i.1 i.2
    rw [hP'w i.1 i.2, hww i.1 i.2, sum_range_succ'] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, ← UInt64.ofNat_sub (by omega), Nat.add_sub_cancel]
  have hhi : ∀ i : Fin n.toNat,
      (raw .i64 n hi'.enc)[i.1]?.getD 0 = (((List.range i.1).map wN).sum + wN i.1).toUInt64 := fun i => by
    rw [scanArr_first_word hhi' i.1 i.2, Option.getD_some, hP'w i.1 i.2]
    simp [List.range_succ]
  -- the cells lie one after another (`Vals.Dense`): `lo`, `hi` are the widths `wN` summed
  refine ⟨hn63, fun i => ?_, wN, fun i => ?_, fun i => ⟨hlo i, hhi i⟩⟩
  rotate_left
  · have hgSi := hgS i
    rw [Vals.row_cell lo' hi' g i (hlo i) (hhi i) (by omega) (by omega) (by omega), List.length_map,
      List.length_range', Nat.add_sub_cancel_left]
  · have hgS := hgS i
    have hlo := hlo i
    have hhi := hhi i
    rw [Vals.row_cell lo' hi' g i hlo hhi (by omega) (by omega) (by omega), hrow₁ i, hrow₂ i, Nat.add_sub_cancel_left]
    apply List.ext_getElem (by simp [hwN])
    intro d h1 _
    simp only [List.length_map, List.length_range'] at h1
    have ht : ((List.range i.1).map wN).sum + d < T.toNat := by omega
    rw [List.getElem_map, List.getElem_range', Nat.one_mul, dif_pos ht]
    obtain ⟨j, hj, hgj⟩ := ValsB.gather_row F hg ⟨_, ht⟩
    rw [hgj, ValsB.concat_row hNn f₁ f₂ hF hX.2.2.2.1 hY.2.2.2.1 _ (by split <;> trivial)]
    obtain ⟨hG, hu⟩ := hrun i.1 i.2 (((List.range i.1).map wN).sum + d) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hu
    have hGi : ((raw .i64 T G)[((List.range i.1).map wN).sum + d]?.getD 0).toNat = i.1 := by
      rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    have hwl : E₁ i.1 - S₁ i.1 < 2 ^ 63 := by have := hb₁ i.1; omega
    have hd63 : d < 2 ^ 63 := by omega
    -- the words at output row `t`: `a = S₁ + d`, `b = S₂ + m₁ - w₁ + d`, `c = [d < w₁]`
    have hat : (raw .i64 T a)[((List.range i.1).map wN).sum + d]?.getD 0 = (S₁ i.1 + d).toUInt64 := by
      have es := (colMap_raw ha).2.2.2 _ ht
      rw [(kgather_word hga lo₁.plain _ ht).2, hGi, (hse₁' i.1 i.2).1, hu] at es
      simp only [Op.eval, Except.ok.injEq] at es
      rw [← es, ← UInt64.ofNat_add]
    have hddw : (raw .i64 n dd)[i.1]?.getD 0 = (S₂ i.1 + m₁.toNat - (E₁ i.1 - S₁ i.1)).toUInt64 := by
      have es1 := (colMap_post hsm).2 _ i.2
      rw [(hse₂' i.1 i.2).1, hmU] at es1
      have es := (colMap_raw hdd).2.2.2 _ i.2
      simp only [Op.eval, Except.ok.injEq] at es1 es; rw [UInt64.add_comm] at es1
      have := hb₁ i.1
      rw [← es, ← es1, hw₁w i.1 i.2, ← UInt64.ofNat_add, ← UInt64.ofNat_sub (by omega)]
    have hbt : (raw .i64 T b)[((List.range i.1).map wN).sum + d]?.getD 0 =
        (S₂ i.1 + m₁.toNat - (E₁ i.1 - S₁ i.1) + d).toUInt64 := by
      have es := (colMap_raw hbb).2.2.2 _ ht
      rw [(kgather_word hgd ((colMap_closed (by lockstep) hdd).2.2) _ ht).2, hGi, hddw, hu] at es
      simp only [Op.eval, Except.ok.injEq] at es
      rw [← es, ← UInt64.ofNat_add]
    have hct : (raw .i64 T c)[((List.range i.1).map wN).sum + d]?.getD 0 =
        if d < E₁ i.1 - S₁ i.1 then 1 else 0 := by
      have es := (colMap_raw hc).2.2.2 _ ht
      rw [(kgather_word hgw ((colMap_closed (by lockstep) hw₁).2.2) _ ht).2, hGi, hw₁w i.1 i.2,
        hu, eval_lt_nat hd63 hwl] at es
      exact (Except.ok.inj es).symm
    have hixt : (raw .i64 T ix)[((List.range i.1).map wN).sum + d]?.getD 0 =
        if d < E₁ i.1 - S₁ i.1 then (S₁ i.1 + d).toUInt64
          else (S₂ i.1 + m₁.toNat - (E₁ i.1 - S₁ i.1) + d).toUInt64 := by
      have e1 := (colMap_raw hab).2.2.2 _ ht
      have e2 := (colMap_raw hcab).2.2.2 _ ht
      have e3 := (colMap_raw hix).2.2.2 _ ht
      rw [hat, hbt] at e1; rw [hct, ← Except.ok.inj e1] at e2; rw [hbt, ← Except.ok.inj e2] at e3
      simp only [Op.eval, Except.ok.injEq] at e3
      rw [← e3]; split
      · rw [UInt64.one_mul, UInt64.add_comm, UInt64.sub_add_cancel]
      · simp
    rw [hixt] at hj
    by_cases hd : d < E₁ i.1 - S₁ i.1
    · have hS : S₁ i.1 + d < m₁.toNat := by have := hb₁ i.1; omega
      rw [if_pos hd, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj
      rw [List.getElem_append_left (by simpa using hd), List.getElem_map, List.getElem_range', Nat.one_mul,
        dif_pos (by omega), dif_pos hS]
      congr 1; exact Fin.ext hj.symm
    · have hS : S₂ i.1 + (d - (E₁ i.1 - S₁ i.1)) < m₂.toNat := by
        have := hb₁ i.1; have := hb₂ i.1; rw [hwN] at h1; omega
      rw [if_neg hd, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj
      rw [List.getElem_append_right (by simpa using hd), List.getElem_map, List.getElem_range', Nat.one_mul,
        dif_neg (by omega)]
      simp only [List.length_map, List.length_range']
      rw [dif_pos hS]
      congr 1; apply Fin.ext; simp only; have := hb₁ i.1; omega

/-- **`Vals.tau` lays row `i` out as the cell `[i, i + 1)`** over `x`, as the words of `lo` and `hi`. -/
theorem Vals.tau_spec {B : Obj} {n : USize} {x : Vals B n} {y : Vals (.arr B) n} (h : Vals.tau x = .ok y) :
    ∃ lo hi : Arr .i64 n, y = ⟨n, lo, hi, x⟩ ∧ ∀ i : Fin n.toNat,
      (raw .i64 n lo.enc)[i.1]?.getD 0 = i.1.toUInt64 ∧ (raw .i64 n hi.enc)[i.1]?.getD 0 = (i.1 + 1).toUInt64 := by
  simp only [Vals.tau, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨P, hP, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hi, hhi, h⟩ := h
  cases h
  refine ⟨P, hi, rfl, fun i => ⟨?_, ?_⟩⟩
  · cases hP; exact raw_pos_word i.2
  · have es := (colMap_post (colArr_ok hhi)).2 i.1 i.2
    rw [raw_pos_word i.2] at es
    simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, UInt64.add_comm]; exact (UInt64.ofNat_add _ _).symm

/-- **`Vals.tau` keeps `Vals.WF`**: the cell `[i, i + 1)` is inside the `n` rows of `x`, `n` below `2^63`. -/
theorem Vals.tau_wf {B : Obj} {n : USize} {x : Vals B n} {y : Vals (.arr B) n} (h : Vals.tau x = .ok y)
    (hn : n.toNat < 2 ^ 63) (hx : Vals.WF x) : Vals.WF y := by
  have hv : Enc.Valid n (ColB.enc y.2.1) ∧ Enc.Valid n (ColB.enc y.2.2.1) := by
    simp only [Vals.tau, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hp, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨u, hu, h⟩ := h
    simp only [Arr.pos, Except.ok.injEq] at hp; subst hp; cases h
    exact ⟨trivial, colMap_valid (colArr_ok hu)⟩
  obtain ⟨lo, hi, rfl, hb⟩ := Vals.tau_spec h
  exact ⟨trivial, trivial, fun i _ => cell_wf_nat (hb i).1 (hb i).2 (by omega) (by omega) hn, hx, hv⟩

/-- **`Vals.tau` reads each row as its one-element cell** `[i, i + 1)` over `x`, `n` below `2^63`. -/
theorem Vals.tau_row {B : Obj} {n : USize} {x : Vals B n} {y : Vals (.arr B) n} (h : Vals.tau x = .ok y)
    (hn : n.toNat < 2 ^ 63) (i : Fin n.toNat) : ValsB.row y i = [ValsB.row x i] := by
  obtain ⟨P, hi, rfl, hb⟩ := Vals.tau_spec h
  rw [Vals.row_cell P hi x i (hb i).1 (hb i).2 (by omega) (by omega) hn, Nat.add_sub_cancel_left]
  simp

/-- **`Vals.tau`'s one-element cells lie one after another** (`Vals.Dense`, every width `1`). -/
theorem Vals.tau_dense {B : Obj} {n : USize} {x : Vals B n} {y : Vals (.arr B) n} (h : Vals.tau x = .ok y)
    (hn : n.toNat < 2 ^ 63) : Vals.Dense y := by
  have hr := Vals.tau_row h hn
  obtain ⟨lo, hi, rfl, hb⟩ := Vals.tau_spec h
  have hs : ∀ k, ((List.range k).map fun _ => 1).sum = k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [sum_range_succ', ih]
  exact ⟨fun _ => 1, fun i => by rw [hr i]; rfl, fun i => by rw [hs]; exact hb i⟩

/-- **`Vals.zip` zips cell by cell**: output element `d` of cell `i` (`expand_spec` over the widths `min w₁ w₂`)
reads `X`'s payload at `SN₁ + d` and `Y`'s at `SN₂ + d`. -/
theorem Vals.zip_row {A B : Obj} {n : USize} {X : Vals (.arr A) n} {Y : Vals (.arr B) n}
    {Z : Vals (.arr (.prod A B)) n} (h : Vals.zip X Y = .ok Z) (hX : Vals.WF X) (hY : Vals.WF Y) :
    ∀ i, ValsB.row Z i = (ValsB.row X i).zip (ValsB.row Y i) := by
  obtain ⟨m₁, lo₁, up₁, f₁⟩ := X
  obtain ⟨m₂, lo₂, up₂, f₂⟩ := Y
  simp only [Vals.zip] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₁, hw₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₂, hw₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨g₁, hg₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a₁, ha₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨g₂, hg₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a₂, ha₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨y, hy, h⟩ := h
  simp only [Vals.cells, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨P', hP', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lo', hlo', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hi', hhi', h⟩ := h
  cases h
  intro i
  have hm₁ : m₁.toNat < 2 ^ 63 := by omega
  have hm₂ : m₂.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  obtain ⟨S₁, E₁, hse₁', hb₁, hrow₁⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm₁ f₁
  obtain ⟨S₂, E₂, hse₂', hb₂, hrow₂⟩ := cellSpan_spec (fun i => hY.2.2.1 i trivial) hm₂ f₂
  have hw₁w : ∀ i < n.toNat, (raw .i64 n w₁)[i]?.getD 0 = (E₁ i - S₁ i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw₁).2.2.2 i hi
    rw [(hse₁' i hi).2, (hse₁' i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es]; exact (UInt64.ofNat_sub (hb₁ i).1).symm
  have hw₂w : ∀ i < n.toNat, (raw .i64 n w₂)[i]?.getD 0 = (E₂ i - S₂ i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw₂).2.2.2 i hi
    rw [(hse₂' i hi).2, (hse₂' i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es]; exact (UInt64.ofNat_sub (hb₂ i).1).symm
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = min (E₁ i - S₁ i) (E₂ i - S₂ i) := ⟨_, fun _ => rfl⟩
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw (hF := Or.inr (nulFree₂ ((colMap_closed (by lockstep) hw₁).2.2) ((colMap_closed (by lockstep) hw₂).2.2)))).2.2.2 i hi
    rw [hw₁w i hi, hw₂w i hi] at es
    have h1 := hb₁ i; have h2 := hb₂ i
    have e : Op.eval .min (E₁ i - S₁ i).toUInt64 (E₂ i - S₂ i).toUInt64 = .ok (wN i).toUInt64 := by
      show Except.ok (if (E₂ i - S₂ i).toUInt64.toInt64 < (E₁ i - S₁ i).toUInt64.toInt64 then (E₂ i - S₂ i).toUInt64
        else (E₁ i - S₁ i).toUInt64) = _
      simp only [Int64.lt_iff_toInt_lt, toInt64_toInt_nat (show E₂ i - S₂ i < 2 ^ 63 by omega),
        toInt64_toInt_nat (show E₁ i - S₁ i < 2 ^ 63 by omega), hwN]
      split <;> congr 2 <;> omega
    rw [e] at es; exact (Except.ok.inj es).symm
  have hwm : ∀ i, wN i ≤ m₁.toNat + m₂.toNat := fun i => by have := hb₁ i; have := hb₂ i; rw [hwN]; omega
  have hsum : ∀ k, ((List.range k).map wN).sum ≤ k * (m₁.toNat + m₂.toNat) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ', Nat.succ_mul]; have := hwm k; omega
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by have := hsum n.toNat; omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  have hP'w := colPrefix_add_sum hP' wN hww
  have hgS : ((List.range i.1).map wN).sum + wN i.1 ≤ ((List.range n.toNat).map wN).sum := by
    rw [← sum_range_succ']; exact sum_range_mono wN i.2
  have hlo : (raw .i64 n lo'.enc)[i.1]?.getD 0 = ((List.range i.1).map wN).sum.toUInt64 := by
    have es := (colMap_raw (colArr_ok hlo')).2.2.2 i.1 i.2
    rw [hP'w i.1 i.2, hww i.1 i.2, sum_range_succ'] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, ← UInt64.ofNat_sub (by omega), Nat.add_sub_cancel]
  have hhi : (raw .i64 n hi'.enc)[i.1]?.getD 0 = (((List.range i.1).map wN).sum + wN i.1).toUInt64 := by
    rw [scanArr_first_word hhi' i.1 i.2, Option.getD_some, hP'w i.1 i.2]
    simp [List.range_succ]
  rw [Vals.row_cell lo' hi' (B := .prod A B) (f := ((x, y) : Vals (.prod A B) T)) i hlo hhi (by omega) (by omega)
    (by omega), hrow₁ i, hrow₂ i, Nat.add_sub_cancel_left]
  apply List.ext_getElem (by simp [hwN])
  intro d h1 _
  simp only [List.length_map, List.length_range'] at h1
  have ht : ((List.range i.1).map wN).sum + d < T.toNat := by omega
  have hd₁ : d < E₁ i.1 - S₁ i.1 := by rw [hwN] at h1; omega
  have hd₂ : d < E₂ i.1 - S₂ i.1 := by rw [hwN] at h1; omega
  have hS₁ : S₁ i.1 + d < m₁.toNat := by have := hb₁ i.1; omega
  have hS₂ : S₂ i.1 + d < m₂.toNat := by have := hb₂ i.1; omega
  rw [List.getElem_map, List.getElem_range', Nat.one_mul, dif_pos ht, List.getElem_zip, List.getElem_map,
    List.getElem_map, List.getElem_range', List.getElem_range', Nat.one_mul, dif_pos hS₁, dif_pos hS₂]
  obtain ⟨hG, hu⟩ := hrun i.1 i.2 (((List.range i.1).map wN).sum + d) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at hu
  have hGi : ((raw .i64 T G)[((List.range i.1).map wN).sum + d]?.getD 0).toNat = i.1 := by
    rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  have ha₁t : (raw .i64 T a₁)[((List.range i.1).map wN).sum + d]?.getD 0 = (S₁ i.1 + d).toUInt64 := by
    have es := (colMap_raw ha₁).2.2.2 _ ht
    rw [(kgather_word hg₁ lo₁.plain _ ht).2, hGi, (hse₁' i.1 i.2).1, hu] at es
    simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, ← UInt64.ofNat_add]
  have ha₂t : (raw .i64 T a₂)[((List.range i.1).map wN).sum + d]?.getD 0 = (S₂ i.1 + d).toUInt64 := by
    have es := (colMap_raw ha₂).2.2.2 _ ht
    rw [(kgather_word hg₂ lo₂.plain _ ht).2, hGi, (hse₂' i.1 i.2).1, hu] at es
    simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, ← UInt64.ofNat_add]
  obtain ⟨j₁, hj₁, hxj⟩ := ValsB.gather_row f₁ hx ⟨_, ht⟩
  obtain ⟨j₂, hj₂, hyj⟩ := ValsB.gather_row f₂ hy ⟨_, ht⟩
  rw [ha₁t, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj₁
  rw [ha₂t, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj₂
  show (ValsB.row x ⟨_, ht⟩, ValsB.row y ⟨_, ht⟩) = _
  have e1 : j₁ = ⟨S₁ i.1 + d, hS₁⟩ := Fin.ext hj₁.symm
  have e2 : j₂ = ⟨S₂ i.1 + d, hS₂⟩ := Fin.ext hj₂.symm
  rw [hxj, hyj, e1, e2]


/-- **`Vals.cat` keeps `Vals.WF`**: widths `w₁ + w₂ ≤ m₁ + m₂` over the joined payloads gathered. -/
theorem Vals.cat_wf {B : Obj} {n : USize} {X Y Z : Vals (.arr B) n} (h : Vals.cat X Y = .ok Z) (hX : Vals.WF X)
    (hY : Vals.WF Y) : Vals.WF Z := by
  obtain ⟨m₁, lo₁, up₁, f₁⟩ := X
  obtain ⟨m₂, lo₂, up₂, f₂⟩ := Y
  simp only [Vals.cat] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨N, hpl, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨F, hF, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₁, hw₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₂, hw₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ga, hga, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sm, hsm, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨dd, hdd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gd, hgd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨b, hbb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gw, hgw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ab, hab, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cab, hcab, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨g, hg, h⟩ := h
  have hNn := catRows_ok hpl
  have hm₁ : m₁.toNat < 2 ^ 63 := by omega
  have hm₂ : m₂.toNat < 2 ^ 63 := by omega
  obtain ⟨S₁, E₁, hse₁', hb₁, -⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm₁ f₁
  obtain ⟨S₂, E₂, hse₂', hb₂, -⟩ := cellSpan_spec (fun i => hY.2.2.1 i trivial) hm₂ f₂
  refine Vals.cells_expand_wf hex h (m₁.toNat + m₂.toNat) (fun i hi => ?_) (by omega) (by omega)
    (Vals.gather_wf hg (Vals.concat_wf hNn hF hX.2.2.2.1 hY.2.2.2.1))
  obtain ⟨x₁, y₁⟩ := cellSpan_width hse₁' hb₁ hw₁ i hi
  obtain ⟨x₂, y₂⟩ := cellSpan_width hse₂' hb₂ hw₂ i hi
  have es := (colMap_raw hw (hF := Or.inr (nulFree₂ ((colMap_closed (by lockstep) hw₁).2.2) ((colMap_closed (by lockstep) hw₂).2.2)))).2.2.2 i hi
  rw [x₁, x₂] at es; simp only [Op.eval, Except.ok.injEq] at es
  rw [← es, ← UInt64.ofNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega

/-- **`Vals.zip` keeps `Vals.WF`**: widths `min w₁ w₂`, each one of `w₁ ≤ m₁`, `w₂ ≤ m₂`, over both payloads
gathered. -/
theorem Vals.zip_wf {A B : Obj} {n : USize} {X : Vals (.arr A) n} {Y : Vals (.arr B) n}
    {Z : Vals (.arr (.prod A B)) n} (h : Vals.zip X Y = .ok Z) (hX : Vals.WF X) (hY : Vals.WF Y) : Vals.WF Z := by
  obtain ⟨m₁, lo₁, up₁, f₁⟩ := X
  obtain ⟨m₂, lo₂, up₂, f₂⟩ := Y
  simp only [Vals.zip] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₁, hw₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w₂, hw₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨g₁, hg₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a₁, ha₁, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨g₂, hg₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a₂, ha₂, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨y, hy, h⟩ := h
  have hm₁ : m₁.toNat < 2 ^ 63 := by omega
  have hm₂ : m₂.toNat < 2 ^ 63 := by omega
  obtain ⟨S₁, E₁, hse₁', hb₁, -⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm₁ f₁
  obtain ⟨S₂, E₂, hse₂', hb₂, -⟩ := cellSpan_spec (fun i => hY.2.2.1 i trivial) hm₂ f₂
  refine Vals.cells_expand_wf hex h (m₁.toNat + m₂.toNat) (fun i hi => ?_) (by omega) (by omega)
    ⟨Vals.gather_wf hx hX.2.2.2.1, Vals.gather_wf hy hY.2.2.2.1⟩
  obtain ⟨x₁, y₁⟩ := cellSpan_width hse₁' hb₁ hw₁ i hi
  obtain ⟨x₂, y₂⟩ := cellSpan_width hse₂' hb₂ hw₂ i hi
  have es := (colMap_raw hw (hF := Or.inr (nulFree₂ ((colMap_closed (by lockstep) hw₁).2.2) ((colMap_closed (by lockstep) hw₂).2.2)))).2.2.2 i hi
  rw [x₁, x₂] at es; simp only [Op.eval, Except.ok.injEq] at es
  rw [← es]; split <;> rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] <;> omega

namespace Tab
variable {K B : Obj}

/-- **`cat P` denotes `P ≫ cat`**: each `(xs, ys)` of `P` to `xs ++ ys` (`Vals.cat_row`). -/
theorem cat_holds {P : Tab K (.prod (.arr B) (.arr B))} {T : Tab K (.arr B)} (h : Tab.cat P = .ok T) (hP : P.WF)
    (k : K.El) (zs : List B.El) : T.Holds k zs ↔ ∃ p, P.Holds k p ∧ zs = p.1 ++ p.2 := by
  simp only [Tab.cat, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z, hZ, h⟩ := h
  obtain rfl := Except.ok.inj h
  obtain ⟨-, hrow, -⟩ := Vals.cat_row hZ hP.2.1 hP.2.2
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩; exact ⟨_, ⟨j, rfl, rfl⟩, hrow j⟩
  · rintro ⟨p, ⟨j, rfl, rfl⟩, rfl⟩; exact ⟨j, rfl, hrow j⟩

/-- **`snoc P` denotes `P ≫ snoc`**: each `(xs, a)` of `P` to `xs ++ [a]` (`Vals.cat_row` after `Vals.tau_row`). -/
theorem snoc_holds {P : Tab K (.prod (.arr B) B)} {T : Tab K (.arr B)} (h : Tab.snoc P = .ok T) (hP : P.WF)
    (k : K.El) (ys : List B.El) : T.Holds k ys ↔ ∃ p, P.Holds k p ∧ ys = p.1 ++ [p.2] := by
  simp only [Tab.snoc, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z, hZ, h⟩ := h
  obtain rfl := Except.ok.inj h
  obtain ⟨hn, hrow, -⟩ := Vals.cat_row hZ hP.2.1 (Vals.tau_wf ht (Vals.cat_lt hZ) hP.2.2)
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩; exact ⟨_, ⟨j, rfl, rfl⟩, by rw [hrow j, Vals.tau_row ht hn j]; rfl⟩
  · rintro ⟨p, ⟨j, rfl, rfl⟩, rfl⟩; exact ⟨j, rfl, by rw [hrow j, Vals.tau_row ht hn j]; rfl⟩

/-- **`cons P` denotes `P ≫ cons`**: each `(a, xs)` of `P` to `a :: xs` (`Vals.cat_row` after `Vals.tau_row`). -/
theorem cons_holds {P : Tab K (.prod B (.arr B))} {T : Tab K (.arr B)} (h : Tab.cons P = .ok T) (hP : P.WF)
    (k : K.El) (ys : List B.El) : T.Holds k ys ↔ ∃ p, P.Holds k p ∧ ys = p.1 :: p.2 := by
  simp only [Tab.cons, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z, hZ, h⟩ := h
  obtain rfl := Except.ok.inj h
  obtain ⟨hn, hrow, -⟩ := Vals.cat_row hZ (Vals.tau_wf ht (Vals.cat_lt hZ) hP.2.1) hP.2.2
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩; exact ⟨_, ⟨j, rfl, rfl⟩, by rw [hrow j, Vals.tau_row ht hn j]; rfl⟩
  · rintro ⟨p, ⟨j, rfl, rfl⟩, rfl⟩; exact ⟨j, rfl, by rw [hrow j, Vals.tau_row ht hn j]; rfl⟩

/-- **`zip P` denotes `P ≫ zip`**: each `(xs, ys)` of `P` to `xs.zip ys` (`Vals.zip_row`). -/
theorem zip_holds {A : Obj} {P : Tab K (.prod (.arr A) (.arr B))} {T : Tab K (.arr (.prod A B))}
    (h : Tab.zip P = .ok T) (wP : P.WF) (k : K.El) (zs : (Obj.arr (.prod A B)).El) :
    T.Holds k zs ↔ ∃ p, P.Holds k p ∧ zs = p.1.zip p.2 := by
  simp only [Tab.zip, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z, hZ, h⟩ := h
  obtain rfl := Except.ok.inj h
  have hrow := Vals.zip_row hZ wP.2.1 wP.2.2
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩; exact ⟨_, ⟨j, rfl, rfl⟩, hrow j⟩
  · rintro ⟨p, ⟨j, rfl, rfl⟩, rfl⟩; exact ⟨j, rfl, hrow j⟩

/-- **`length X` denotes `length` on the arrays `X`**: each cell `[SN, EN)` (`cellSpan_spec`) to its width
`EN - SN`. -/
theorem length_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) .long} (h : Tab.length X = .ok T)
    (hX : Vals.WF X) (xs : List B.El) (w : Int64) :
    T.Holds xs w ↔ (∃ i, X.row i = xs) ∧ w = Int64.ofNat xs.length ∧ xs.length < 2 ^ 63 := by
  obtain ⟨m, lo, up, f⟩ := X
  dsimp only [Tab.length] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨wd, hwd, h⟩ := h
  obtain rfl := Except.ok.inj h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hw1, hb1, hrow⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm63 f
  have hv : ∀ i : Fin n.toNat,
      ValsB.row (o := false) (A := .long) wd i = Int64.ofNat (ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i).length := by
    intro i
    have es := (colMap_raw (colArr_ok hwd)).2.2.2 i.1 i.2
    rw [(hw1 i.1 i.2).2, (hw1 i.1 i.2).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [hrow i, List.length_map, List.length_range', Vals.row_atom, Arr.get_i64, ← es,
      ← UInt64.ofNat_sub (hb1 i).1]
    rfl
  have hl : ∀ i : Fin n.toNat, (ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i).length < 2 ^ 63 := by
    intro i
    have h1 := (hb1 i).1; have h3 := (hb1 i).2.2
    rw [hrow i, List.length_map, List.length_range']; omega
  simp only [Tab.Holds]
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact ⟨⟨i, rfl⟩, hv i, hl i⟩
  · rintro ⟨⟨i, rfl⟩, rfl, -⟩; exact ⟨i, rfl, hv i⟩

end Tab

/-- A `foR` column read as booleans is its words read at `i64`, each cut to its low bit. -/
theorem raw_u1_foR (n : USize) (md pk : ByteArray) :
    raw .u1 n (.foR md pk : Enc) = (raw .i64 n (.foR md pk : Enc)).map fun w => UInt64.ofNat (w.toNat % 2) := by
  simp only [raw, QAtomicType.width, Array.map_map]
  refine Array.ext (by simp) fun j _ _ => ?_
  simp

/-- Folding `op` over columns of `n` words reversed, at row `n - 1 - i`, is folding it over the columns at row `i`. -/
theorem foldlM_reverse_row {op : Op} {n i : Nat} (hi : i < n) : ∀ (l : List (Array UInt64)) (a : UInt64),
    (∀ x ∈ l, x.size = n) → (l.map (·.reverse)).foldlM (fun a x => op.eval a (x[n - 1 - i]?.getD 0)) a =
      l.foldlM (fun a x => op.eval a (x[i]?.getD 0)) a
  | [], _, _ => rfl
  | x :: l, a, hl => by
    have hx := hl x List.mem_cons_self
    simp only [List.map_cons, List.foldlM_cons]
    rw [Array.getElem?_reverse (by omega), hx, show n - 1 - (n - 1 - i) = i by omega]
    congr 1; funext b; exact foldlM_reverse_row hi l b fun y hy => hl y (List.mem_cons_of_mem _ hy)

/-- **The backward `kscan`** (`rev`, `raw_kscan` read in forward row order): row `i` of the answer, read at `t`, is the
cut of `out[i]`, which is `op` folded over the columns after the first at row `i`, from the next row's `out[i + 1]`, or
from the first column's row `i` where `seg` starts a segment there (the last row always). -/
theorem raw_kscan_rev {op : Op} (hnl : op ≠ .null) {s t : QAtomicType} {w : Nat} (ht : t.width = some w) {n : USize} {seg : Enc}
    {es : List (USize × Enc)} {r : Enc × Option UInt64} (hs : kscanStream op es [] [] = false)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false) (h : kscan op true s t n seg es = .ok r) :
    ∃ c cs, es.map (·.2) = c :: cs ∧ ∃ out : Array UInt64, out.size = n.toNat ∧
      r.1.raw t n = out.map (fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) ∧
      ∀ i (hi : i < out.size), (cs.map (·.raw s n)).foldlM (fun a x => op.eval a (x[i]?.getD 0))
        (if i + 1 < n.toNat ∧ (seg.raw .u1 n)[i]?.getD 0 = 0 then out[i + 1]?.getD 0 else (c.raw s n)[i]?.getD 0) =
          .ok out[i] := by
  obtain ⟨hg, hxs, c, cs, hec, out, hos, he, -, hrow⟩ := raw_kscan op hnl true s t w ht n seg es r hs hF h
  simp only [if_true] at he hrow
  refine ⟨c, cs, hec, out.reverse, by simp [hos], by rw [he], fun i hi => ?_⟩
  simp only [Array.size_reverse] at hi
  have := hrow (n.toNat - 1 - i) (by omega)
  have hall : ∀ y ∈ c :: cs, (y.raw s n).size = n.toNat := fun y hy => by
    rw [← hec] at hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact (hxs p hp).2
  have hcs : ∀ x ∈ cs.map (raw s n), x.size = n.toNat := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hall y (List.mem_cons_of_mem _ hy)
  have hc := hall c List.mem_cons_self
  rw [foldlM_reverse_row (by omega) _ _ hcs, Array.getElem?_reverse (by omega), Array.getElem?_reverse (by omega), hg,
    hc, show n.toNat - 1 - (n.toNat - 1 - i) = i by omega] at this
  have e : out.reverse[i] = out[n.toNat - 1 - i]'(by omega) := by simp [Array.getElem_reverse, hos]
  rw [e]
  by_cases hl : i + 1 < n.toNat
  · have e2 : out.reverse[i + 1]? = out[n.toNat - 1 - i - 1]? := by
      rw [Array.getElem?_reverse (by omega), hos]; congr 1
    rw [e2]
    simpa only [show 0 < n.toNat - 1 - i by omega, true_and, hl] using this
  · simpa only [show ¬ 0 < n.toNat - 1 - i by omega, false_and, hl, if_false] using this

/-- **A long `a + b` is exact** when it is not the null and does not overflow (`a` and `b` of one sign, `a + b` of the
other): exactly when `a + b` lies strictly inside `(-2^63, 2^63)`. -/
theorem Int64.add_exact_iff (a b : Int64) : (a + b ≠ Alg.nul ∧ ¬((a < 0 ↔ b < 0) ∧ ¬(a < 0 ↔ a + b < 0))) ↔
    -2 ^ 63 < a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 63 := by
  have := Int64.le_toInt a; have := Int64.toInt_lt a; have := Int64.le_toInt b; have := Int64.toInt_lt b
  have hs := Int64.toInt_add a b
  rw [Int.bmod_def] at hs
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero, ne_eq, ← Int64.toInt_inj, Alg.nul, Int64.toInt_minValue, hs]
  split at hs <;> omega

/-- **The rows EXPAND names group `g` are its run** `[Σ_{<g} w, Σ_{<g} w + w g)` (`expand_spec`). -/
theorem expand_group_run {K T : USize} {w G u : Enc} (h : expand K w = .ok (T, G, u)) (wN : Nat → Nat)
    (hw : ∀ g < K.toNat, (raw .i64 K w)[g]?.getD 0 = (wN g).toUInt64)
    (hs : ((List.range K.toNat).map wN).sum < 2 ^ 63) (hK : K.toNat < 2 ^ 63) : ∀ g < K.toNat,
    (List.range T.toNat).filter (fun k => ((raw .i64 T G)[k]?.getD 0).toNat = g) =
      List.range' ((List.range g).map wN).sum (wN g) := fun g hg => by
  obtain ⟨hTn, hrun⟩ := expand_spec h wN hw hs hK
  obtain ⟨off, hoff⟩ : ∃ F : Nat → Nat, ∀ g, F g = ((List.range g).map wN).sum := ⟨_, fun _ => rfl⟩
  simp only [← hoff] at hrun hTn ⊢
  have hgS : off g + wN g ≤ T.toNat := by
    rw [hTn, hoff, hoff, ← sum_range_succ']; exact sum_range_mono wN hg
  have hnot : ∀ t < T.toNat, (t < off g ∨ off g + wN g ≤ t) → ((raw .i64 T G)[t]?.getD 0).toNat ≠ g :=
    fun t ht ho => by
      obtain ⟨g', hg', h1, h2⟩ := exists_group wN K.toNat t (by rw [← hoff, ← hTn]; exact ht)
      simp only [← hoff] at h1 h2
      rw [(hrun g' hg' t h1 h2).1, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; rintro rfl; omega
  rw [List.range_eq_range', show T.toNat = off g + (wN g + (T.toNat - off g - wN g)) by omega,
    ← List.range'_append_1, ← List.range'_append_1, List.filter_append, List.filter_append,
    List.filter_eq_nil_iff.2 (fun t ht => by
      rw [List.mem_range'_1] at ht; simpa using hnot t (by omega) (by omega)),
    List.filter_eq_self.2 (fun t ht => by
      rw [List.mem_range'_1] at ht
      have := (hrun g hg t (by omega) (by omega)).1
      simp [this, UInt64.toNat_ofNat_of_lt' (show g < 2 ^ 64 by omega)]),
    List.filter_eq_nil_iff.2 (fun t ht => by
      rw [List.mem_range'_1] at ht; simpa using hnot t (by omega) (by omega))]
  simp

theorem eval_ne_word {a b o : UInt64} (h : Op.eval .ne a b = .ok o) : o = if a ≠ b then 1 else 0 := by
  have e : Op.eval .ne a b = .ok (if (a != b) = true then 1 else 0) := rfl
  rw [e, Except.ok.injEq] at h; rw [← h]; simp only [bne_iff_ne]

theorem eval_lt_word {a b o : UInt64} (h : Op.eval .lt a b = .ok o) : o = if a.toInt64 < b.toInt64 then 1 else 0 := by
  have e : Op.eval .lt a b = .ok (if decide (a.toInt64 < b.toInt64) = true then 1 else 0) := rfl
  rw [e, Except.ok.injEq] at h; rw [← h]; simp only [decide_eq_true_eq]

/-- **A row's filled value and bad word** (`Tab.sum`, `Tab.sums`): the value `v` is `v0` with the null word read as
`0` (owner decision O), and the bad word is `0`/`1`, `0` exactly when `v` and the sum `W` are not the null (`v`
never is) and `W = (W - v) + v` did not wrap (the signs of `v`, `W - v` agree and differ from `W`'s). -/
theorem badWord_spec {N : USize} {v0 nn v W sv d sd e1 sw e2 ovf eW bad : Enc}
    (hnn : colMap .first N v0 v0 .i64 .i64 [] [(.ne, 0x8000000000000000)] = .ok nn) (hv : colMap .mul N v0 nn = .ok v)
    (hsv : colMap .first N v v .i64 .i64 [] [(.gt, 0)] = .ok sv) (hd : colMap .sub N W v = .ok d)
    (hsd : colMap .first N d d .i64 .i64 [] [(.gt, 0)] = .ok sd) (he1 : colMap .eq N sv sd = .ok e1)
    (hsw : colMap .first N W W .i64 .i64 [] [(.gt, 0)] = .ok sw)
    (he2 : colMap .ne N sv sw = .ok e2) (hovf : colMap .and N e1 e2 = .ok ovf)
    (heW : colMap .first N W W .i64 .i64 [] [(.eq, 0x8000000000000000)] = .ok eW)
    (hbad : colMap .or N ovf eW = .ok bad) :
    ∀ t < N.toNat, ((raw .i64 N v)[t]?.getD 0).toInt64 = (if ((raw .i64 N v0)[t]?.getD 0).toInt64 = Alg.nul then 0
        else ((raw .i64 N v0)[t]?.getD 0).toInt64) ∧
      ((raw .i64 N bad)[t]?.getD 0 = 0 ∨ (raw .i64 N bad)[t]?.getD 0 = 1) ∧
      ((raw .i64 N bad)[t]?.getD 0 = 0 ↔ ((raw .i64 N v)[t]?.getD 0).toInt64 ≠ Alg.nul ∧
        ((raw .i64 N W)[t]?.getD 0).toInt64 ≠ Alg.nul ∧
        ¬((((raw .i64 N v)[t]?.getD 0).toInt64 < 0 ↔
            ((raw .i64 N W)[t]?.getD 0 - (raw .i64 N v)[t]?.getD 0).toInt64 < 0) ∧
          ¬(((raw .i64 N v)[t]?.getD 0).toInt64 < 0 ↔ ((raw .i64 N W)[t]?.getD 0).toInt64 < 0))) := by
  intro t ht
  have hn : ∀ x : UInt64, x = 0x8000000000000000 ↔ x.toInt64 = Alg.nul := fun x =>
    ⟨fun h => by rw [h]; decide, fun h => by rw [← UInt64.toUInt64_toInt64 x, h]; decide⟩
  have hnn' := eval_ne_word ((colMap_post hnn).2 t ht)
  have hv' := (colMap_raw hv).2.2.2 t ht; simp only [Op.eval, Except.ok.injEq] at hv'
  have hfill : ((raw .i64 N v)[t]?.getD 0).toInt64 = (if ((raw .i64 N v0)[t]?.getD 0).toInt64 = Alg.nul then 0
      else ((raw .i64 N v0)[t]?.getD 0).toInt64) := by
    rw [← hv', hnn']
    by_cases e : (raw .i64 N v0)[t]?.getD 0 = 0x8000000000000000
    · rw [if_neg (by rw [e]; exact not_not.2 rfl), if_pos ((hn _).1 e)]; simp
    · rw [if_pos (Ne.symm e), if_neg (fun h => e ((hn _).2 h))]; simp
  have hvn : ((raw .i64 N v)[t]?.getD 0).toInt64 ≠ Alg.nul := by
    rw [hfill]; split; · decide
    · assumption
  refine ⟨hfill, ?_⟩
  -- `(.gt, 0)` reads `x < 0`, `(.eq, c)` reads `c = x`: the post step's constant is the left operand
  have lt0 : ∀ {a e : Enc}, colMap .first N a a .i64 .i64 [] [(.gt, 0)] = .ok e →
      (raw .i64 N e)[t]?.getD 0 = if ((raw .i64 N a)[t]?.getD 0).toInt64 < (0 : UInt64).toInt64 then 1 else 0 :=
    fun h => eval_lt_word (b := 0) ((colMap_post h).2 t ht)
  have hsv' := lt0 hsv
  have hd' := (colMap_raw hd).2.2.2 t ht; simp only [Op.eval, Except.ok.injEq] at hd'
  have hsd' := lt0 hsd
  have he1' := eval_eq_word ((colMap_raw he1).2.2.2 t ht)
  have hsw' := lt0 hsw
  have he2' := eval_ne_word ((colMap_raw he2).2.2.2 t ht)
  have hovf' := (colMap_raw hovf).2.2.2 t ht; simp only [Op.eval, Except.ok.injEq] at hovf'
  have heW' := eval_eq_word ((colMap_post heW).2 t ht)
  simp only [eq_comm (a := (0x8000000000000000 : UInt64))] at heW'
  have hbad' := (colMap_raw hbad).2.2.2 t ht; simp only [Op.eval, Except.ok.injEq] at hbad'
  rw [← hd'] at hsd'
  rw [← hbad', ← hovf', he1', he2', hsv', hsd', hsw', heW']
  simp only [hn, show (0 : UInt64).toInt64 = 0 from rfl]
  generalize ((raw .i64 N W)[t]?.getD 0 - (raw .i64 N v)[t]?.getD 0).toInt64 = q
  generalize ((raw .i64 N W)[t]?.getD 0).toInt64 = sW
  generalize ((raw .i64 N v)[t]?.getD 0).toInt64 = sV at hvn ⊢
  by_cases p1 : sV < 0 <;> by_cases p2 : q < 0 <;> by_cases p3 : sW < 0 <;> by_cases p4 : sW = Alg.nul <;>
    simp (config := { decide := true }) [p1, p2, p3, p4, hvn]

/-- An `i64` column gathered (`Arr.gather`) reads at `j` the word of `x` at `ix[j]`. -/
theorem Arr.gather_raw {m n : USize} {ix : Enc} (x : ColB false .i64 n) {y : Arr .i64 m} (h : Arr.gather m ix x = .ok y)
    (j : Fin m.toNat) : ∃ i : Fin n.toNat, ((raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧
      (raw .i64 m y.enc)[j.1]?.getD 0 = (raw .i64 n x.enc)[i.1]?.getD 0 := by
  obtain ⟨i, hi, e⟩ := Arr.gather_row x h j
  rw [Arr.get_i64, Arr.get_i64] at e
  exact ⟨i, hi, by simpa [ColB.enc] using congrArg Int64.toUInt64 e⟩

namespace Tab
variable {B : Obj}

/-- **`uncons` keeps `Tab.WF`**: the rest of a non-empty cell `[SN, EN)` is `[SN + 1, EN)`, `EN ≤ m`
(`cellSpan_where`). -/
private theorem uncons_pre_wf {n m M : USize} {lo up : ColB false .i64 n} {f : Vals B m} {lt sel : Enc}
    {sM l eM : Arr .i64 M} {gX : Vals (.arr B) M} {gf : Vals B M}
    (hX : Vals.WF (A := .arr B) (n := n) ⟨m, (lo, up, f)⟩) (hm63 : m.toNat < 2 ^ 63)
    (hlt : colMap Op.lt n lo.enc up.enc = .ok lt) (hwh : whereCol n lt = .ok (M, sel))
    (hsM : Arr.gather M sel lo = .ok sM) (hgX : ValsB.gather M sel (A := .arr B) (n := n) ⟨m, (lo, up, f)⟩ = .ok gX)
    (hgf : ValsB.gather M sM.enc f = .ok gf)
    (hl : colArr Op.first M sM.enc sM.enc .i64 .i64 [] [(Op.add, 1)] = .ok l)
    (heM : Arr.gather M sel up = .ok eM) :
    Tab.WF (⟨M, gX, (gf, ⟨m, (l, eM, f)⟩)⟩ : Tab (.arr B) (.prod B (.arr B))) := by
  obtain ⟨SN, EN, hw1, hb1, -, hsel, -⟩ := cellSpan_where (fun i => hX.2.2.1 i trivial) hlt hwh hm63 f
  refine ⟨Vals.gather_wf hgX hX, Vals.gather_wf hgf hX.2.2.2.1, trivial, trivial, fun j _ => ?_, hX.2.2.2.1,
    colMap_valid (colArr_ok hl), ColB.valid_gathered (o := false) heM⟩
  obtain ⟨i, hi, es⟩ := Arr.gather_raw lo hsM j
  obtain ⟨i', hi', ee⟩ := Arr.gather_raw up heM j
  obtain rfl : i = i' := Fin.ext (hi.symm.trans hi')
  have hlt' := (hsel j.1 j.2).2
  rw [hi] at hlt'
  have hEm : EN i ≤ m.toNat := by have := hb1 i; omega
  have hlw : (raw .i64 M l.enc)[j.1]?.getD 0 = (SN i + 1).toUInt64 := by
    have es' := (colMap_post (colArr_ok hl)).2 j.1 j.2
    rw [es, (hw1 i i.2).1] at es'
    simp only [Op.eval, Except.ok.injEq] at es'
    rw [← es', UInt64.add_comm]; exact (UInt64.ofNat_add _ _).symm
  exact cell_wf_nat hlw (ee.trans (hw1 i i.2).2) (by omega) hEm hm63

theorem uncons_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.prod B (.arr B))} (h : Tab.uncons X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  obtain ⟨m, lo, up, f⟩ := X
  simp only [Tab.uncons] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hwh, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sM, hsM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gX, hgX, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gf, hgf, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eM, heM, h⟩ := h
  exact canon_wf h (uncons_pre_wf hX (by omega) hlt hwh hsM hgX hgf hl heM)

/-- **`unsnoc` keeps `Tab.WF`**: the front of a non-empty cell `[SN, EN)` is `[SN, EN - 1)`, `EN ≤ m`
(`cellSpan_where`). -/
private theorem unsnoc_pre_wf {n m M : USize} {lo up : ColB false .i64 n} {f : Vals B m} {lt sel : Enc}
    {eM l sM : Arr .i64 M} {gX : Vals (.arr B) M} {gf : Vals B M}
    (hX : Vals.WF (A := .arr B) (n := n) ⟨m, (lo, up, f)⟩) (hm63 : m.toNat < 2 ^ 63)
    (hlt : colMap Op.lt n lo.enc up.enc = .ok lt) (hwh : whereCol n lt = .ok (M, sel))
    (heM : Arr.gather M sel up = .ok eM)
    (hl : colArr Op.first M eM.enc eM.enc .i64 .i64 [] [(Op.add, 0 - 1)] = .ok l)
    (hgX : ValsB.gather M sel (A := .arr B) (n := n) ⟨m, (lo, up, f)⟩ = .ok gX) (hsM : Arr.gather M sel lo = .ok sM)
    (hgf : ValsB.gather M l.enc f = .ok gf) :
    Tab.WF (⟨M, gX, (⟨m, (sM, l, f)⟩, gf)⟩ : Tab (.arr B) (.prod (.arr B) B)) := by
  obtain ⟨SN, EN, hw1, hb1, -, hsel, -⟩ := cellSpan_where (fun i => hX.2.2.1 i trivial) hlt hwh hm63 f
  refine ⟨Vals.gather_wf hgX hX, ⟨trivial, trivial, fun j _ => ?_, hX.2.2.2.1, ColB.valid_gathered (o := false) hsM,
    colMap_valid (colArr_ok hl)⟩, Vals.gather_wf hgf hX.2.2.2.1⟩
  obtain ⟨i, hi, es⟩ := Arr.gather_raw lo hsM j
  obtain ⟨i', hi', ee⟩ := Arr.gather_raw up heM j
  obtain rfl : i = i' := Fin.ext (hi.symm.trans hi')
  have hlt' := (hsel j.1 j.2).2
  rw [hi] at hlt'
  have hEm : EN i ≤ m.toNat := by have := hb1 i; omega
  have hlw : (raw .i64 M l.enc)[j.1]?.getD 0 = (EN i - 1).toUInt64 := by
    have es' := (colMap_post (colArr_ok hl)).2 j.1 j.2
    rw [ee, (hw1 i i.2).2] at es'
    simp only [Op.eval, Except.ok.injEq] at es'
    rw [← es', neg_add_word]; exact (UInt64.ofNat_sub (a := EN i) (b := 1) (by omega)).symm
  exact cell_wf_nat (es.trans (hw1 i i.2).1) hlw (by omega) (by omega) hm63

theorem unsnoc_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.prod (.arr B) B)} (h : Tab.unsnoc X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  obtain ⟨m, lo, up, f⟩ := X
  simp only [Tab.unsnoc] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hwh, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eM, heM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gX, hgX, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sM, hsM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gf, hgf, h⟩ := h
  exact canon_wf h (unsnoc_pre_wf hX (by omega) hlt hwh heM hl hgX hsM hgf)

/-- **`uncons X` denotes `cons°` on the arrays `X`**: each non-empty cell of `X` to its head and its tail. -/
theorem uncons_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.prod B (.arr B))}
    (h : Tab.uncons X = .ok T) (hX : Vals.WF X) (xs : List B.El) (p : (Obj.prod B (.arr B)).El) :
    T.Holds xs p ↔ (∃ i, X.row i = xs) ∧ xs = p.1 :: p.2 := by
  obtain ⟨m, lo, up, f⟩ := X
  dsimp only [Tab.uncons] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hw, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sM, hsM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hd, hhd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lo', hlo', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eM, heM, h⟩ := h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  rw [canon_holds h (uncons_pre_wf hX hm63 hlt hw hsM hK hhd hlo' heM)]
  obtain ⟨SN, EN, hw1, hb1, hrow, hsel, hall⟩ := cellSpan_where (fun i => hX.2.2.1 i trivial) hlt hw hm63 f
  let g : Nat → B.El := fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt
  have hcons : ∀ i : Fin n.toNat, SN i < EN i →
      ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i = g (SN i) :: (List.range' (SN i + 1) (EN i - SN i - 1)).map g := by
    intro i c; rw [hrow i, show EN i - SN i = (EN i - SN i - 1) + 1 by omega, List.range'_succ]; rfl
  have hJ : ∀ j : Fin M.toNat, ∃ i : Fin n.toNat, SN i < EN i ∧ ((raw .i64 M sel)[j.1]?.getD 0).toNat = i ∧
      K.row j = ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i ∧
      ValsB.row (o := false) (A := .prod B (.arr B)) (hd, ⟨m, lo', eM, f⟩) j =
        (g (SN i), (List.range' (SN i + 1) (EN i - SN i - 1)).map g) := by
    intro j
    obtain ⟨i, hi, hKi⟩ := ValsB.gather_row _ hK j
    obtain ⟨hin, c⟩ := hsel j.1 j.2
    rw [hi] at c
    obtain ⟨i2, hi2, hs2⟩ := Arr.gather_raw lo hsM j
    obtain ⟨i3, hi3, he3⟩ := Arr.gather_raw up heM j
    have e2 : i = i2 := Fin.ext (hi.symm.trans hi2)
    have e3 : i = i3 := Fin.ext (hi.symm.trans hi3)
    subst e2 e3
    rw [(hw1 _ i.2).1] at hs2
    rw [(hw1 _ i.2).2] at he3
    have hEm : EN i ≤ m.toNat := by have := hb1 i; omega
    obtain ⟨i4, hi4, hd4⟩ := ValsB.gather_row _ hhd j
    have e4 : i4.1 = SN i := by rw [← hi4, hs2, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hb1 i; omega)]
    have hlo : (raw .i64 M lo'.enc)[j.1]?.getD 0 = (SN i + 1).toUInt64 := by
      have es := (colMap_post (colArr_ok hlo')).2 j.1 j.2
      rw [hs2] at es
      simp only [Op.eval, Except.ok.injEq] at es
      have := (hb1 i).2.1; rw [← es]; apply UInt64.toNat_inj.mp; simp <;> omega
    refine ⟨i, c, hi, hKi, ?_⟩
    show (hd.row j, ValsB.row (o := false) (A := .arr B) ⟨m, lo', eM, f⟩ j) = _
    rw [hd4, Vals.row_cell lo' eM f j hlo he3 (by omega) hEm hm63,
      show EN i - (SN i + 1) = EN i - SN i - 1 by omega]
    simp only [g]; rw [dif_pos (by omega)]
    congr 2; exact Fin.ext e4
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨i, c, -, hKi, hv⟩ := hJ j
    rw [hv, hKi]; exact ⟨⟨i, rfl⟩, hcons i c⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩
    have c : SN i < EN i := by
      have := congrArg List.length hx; rw [hrow i] at this; simp at this; omega
    obtain ⟨k, hk, hki⟩ := hall i i.2 c
    obtain ⟨i', -, hi', hKi, hv⟩ := hJ ⟨k, hk⟩
    have e' : i' = i := Fin.ext (by rw [← hi', hki])
    subst e'
    rw [hcons i' c, List.cons.injEq] at hx
    exact ⟨⟨k, hk⟩, hKi, by rw [hv, hx.1, hx.2]⟩

/-- **`unsnoc X` denotes `snoc°` on the arrays `X`**: each non-empty cell of `X` to its front and its last element. -/
theorem unsnoc_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.prod (.arr B) B)}
    (h : Tab.unsnoc X = .ok T) (hX : Vals.WF X) (xs : List B.El) (p : (Obj.prod (.arr B) B).El) :
    T.Holds xs p ↔ (∃ i, X.row i = xs) ∧ xs = p.1 ++ [p.2] := by
  obtain ⟨m, lo, up, f⟩ := X
  dsimp only [Tab.unsnoc] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hw, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eM, heM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sM, hsM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨tl, htl, h⟩ := h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  rw [canon_holds h (unsnoc_pre_wf hX hm63 hlt hw heM hl hK hsM htl)]
  obtain ⟨SN, EN, hw1, hb1, hrow, hsel, hall⟩ := cellSpan_where (fun i => hX.2.2.1 i trivial) hlt hw hm63 f
  let g : Nat → B.El := fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt
  have hsnoc : ∀ i : Fin n.toNat, SN i < EN i →
      ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i = (List.range' (SN i) (EN i - SN i - 1)).map g ++ [g (EN i - 1)] := by
    intro i c
    obtain ⟨L, hL⟩ : ∃ L, EN i - SN i = L + 1 := ⟨EN i - SN i - 1, by omega⟩
    rw [hrow i, hL, List.range'_concat, List.map_append, Nat.add_sub_cancel, Nat.one_mul,
      show SN i + L = EN i - 1 by omega]
    rfl
  have hJ : ∀ j : Fin M.toNat, ∃ i : Fin n.toNat, SN i < EN i ∧ ((raw .i64 M sel)[j.1]?.getD 0).toNat = i ∧
      K.row j = ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i ∧
      ValsB.row (o := false) (A := .prod (.arr B) B) (⟨m, sM, l, f⟩, tl) j =
        ((List.range' (SN i) (EN i - SN i - 1)).map g, g (EN i - 1)) := by
    intro j
    obtain ⟨i, hi, hKi⟩ := ValsB.gather_row _ hK j
    obtain ⟨hin, c⟩ := hsel j.1 j.2
    rw [hi] at c
    obtain ⟨i2, hi2, hs2⟩ := Arr.gather_raw lo hsM j
    obtain ⟨i3, hi3, he3⟩ := Arr.gather_raw up heM j
    have e2 : i = i2 := Fin.ext (hi.symm.trans hi2)
    have e3 : i = i3 := Fin.ext (hi.symm.trans hi3)
    subst e2 e3
    rw [(hw1 _ i.2).1] at hs2
    rw [(hw1 _ i.2).2] at he3
    have hEm : EN i ≤ m.toNat := by have := hb1 i; omega
    have hlw : (raw .i64 M l.enc)[j.1]?.getD 0 = (EN i - 1).toUInt64 := by
      have es := (colMap_post (colArr_ok hl)).2 j.1 j.2
      rw [he3] at es
      simp only [Op.eval, Except.ok.injEq] at es
      rw [← es, neg_add_word]; exact (UInt64.ofNat_sub (a := EN i) (b := 1) (by omega)).symm
    obtain ⟨i4, hi4, ht4⟩ := ValsB.gather_row _ htl j
    have e4 : i4.1 = EN i - 1 := by rw [← hi4, hlw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hb1 i; omega)]
    refine ⟨i, c, hi, hKi, ?_⟩
    show (ValsB.row (o := false) (A := .arr B) ⟨m, sM, l, f⟩ j, tl.row j) = _
    rw [ht4, Vals.row_cell sM l f j hs2 hlw (by omega) (by omega) hm63, show EN i - 1 - SN i = EN i - SN i - 1 by omega]
    simp only [g]; rw [dif_pos (by omega)]
    exact congrArg (fun r => (_, f.row r)) (Fin.ext e4)
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨i, c, -, hKi, hv⟩ := hJ j
    rw [hv, hKi]; exact ⟨⟨i, rfl⟩, hsnoc i c⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩
    have c : SN i < EN i := by
      have := congrArg List.length hx; rw [hrow i] at this; simp at this; omega
    obtain ⟨k, hk, hki⟩ := hall i i.2 c
    obtain ⟨i', -, hi', hKi, hv⟩ := hJ ⟨k, hk⟩
    have e' : i' = i := Fin.ext (by rw [← hi', hki])
    subst e'
    rw [hsnoc i' c] at hx
    obtain ⟨h1, h2⟩ := List.append_inj' hx rfl
    exact ⟨⟨k, hk⟩, hKi, by rw [hv, h1, (List.cons.inj h2).1]⟩

/-- **`uncat` keeps `Tab.WF`**: split `d ≤ EN - SN` of cell `[SN, EN)` (`expand_spec` of the counts `EN - SN + 1`) is
`[SN, SN + d)` and `[SN + d, EN)`, inside `m` (`cellSpan_start_le` where the cell is empty). -/
private theorem uncat_pre_wf {n m Tn : USize} {lo up : ColB false .i64 n} {f : Vals B m} {w G u : Enc}
    {sG mid eG : Arr .i64 Tn} {K : Vals (.arr B) Tn}
    (hX : Vals.WF (A := .arr B) (n := n) ⟨m, (lo, up, f)⟩) (hb : ¬2 ^ 63 ≤ n.toNat * (m.toNat + 1) + n.toNat + m.toNat + 1)
    (hw : colMap Op.sub n up.enc lo.enc .i64 .i64 [] [(Op.add, 1)] = .ok w)
    (hex : expand n w = .ok (Tn, G, u)) (hsG : Arr.gather Tn G lo = .ok sG)
    (hmid : colArr Op.add Tn sG.enc u = .ok mid) (hK : ValsB.gather Tn G (A := .arr B) (n := n) ⟨m, (lo, up, f)⟩ = .ok K)
    (heG : Arr.gather Tn G up = .ok eG) :
    Tab.WF (⟨Tn, K, (⟨m, (sG, mid, f)⟩, ⟨m, (mid, eG, f)⟩)⟩ : Tab (.arr B) (.prod (.arr B) (.arr B))) := by
  have hm63 : m.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hse', hb1, -⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm63 f
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = EN i - SN i + 1 := ⟨_, fun _ => rfl⟩
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64 := fun i hi => by
    -- one `kscan`: `hi - lo`, then `+ 1` (`colMap_chain`)
    obtain ⟨-, -, -, hr⟩ := colMap_chain hw
    obtain ⟨x', y', v, W, hx, hy, e1, e2, ho⟩ := hr i hi
    cases hx; cases hy
    rw [(hse' i hi).2, (hse' i hi).1] at e1; simp only [Op.eval, Except.ok.injEq] at e1
    simp only [chain, List.foldlM, Op.eval, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e2
    rw [ho, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1), ← e2, ← e1, hwN, ← UInt64.ofNat_sub (hb1 i).1,
      UInt64.add_comm]
    exact (UInt64.ofNat_add _ _).symm
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by
    have := sum_range_le_mul (wN := wN) (k := n.toNat) (c := m.toNat + 1) fun i _ => by have := hb1 i; rw [hwN]; omega
    omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  -- row `t` is split `d` of its cell `g`: `sG = SN g`, `mid = SN g + d`, `eG = EN g`, `SN g + d ≤ EN g ≤ m`
  have hJ : ∀ t : Fin Tn.toNat, ∃ a d b : Nat, (raw .i64 Tn sG.enc)[t.1]?.getD 0 = a.toUInt64 ∧
      (raw .i64 Tn mid.enc)[t.1]?.getD 0 = (a + d).toUInt64 ∧ (raw .i64 Tn eG.enc)[t.1]?.getD 0 = b.toUInt64 ∧
      a + d ≤ b ∧ b ≤ m.toNat := fun t => by
    obtain ⟨g, hg, h1, h2⟩ := exists_group wN n.toNat t (by rw [← hTn]; exact t.2)
    obtain ⟨hG, hu⟩ := hrun g hg t h1 h2
    have hGg : ((raw .i64 Tn G)[t.1]?.getD 0).toNat = g := by rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    obtain ⟨i2, hi2, hs2⟩ := Arr.gather_raw lo hsG t
    obtain ⟨i3, hi3, he3⟩ := Arr.gather_raw up heG t
    obtain rfl : i2 = ⟨g, hg⟩ := Fin.ext (hi2.symm.trans hGg)
    obtain rfl : i3 = ⟨g, hg⟩ := Fin.ext (hi3.symm.trans hGg)
    rw [(hse' g hg).1] at hs2
    rw [(hse' g hg).2] at he3
    have hd : t.1 - ((List.range g).map wN).sum ≤ EN g - SN g := by rw [hwN] at h2; omega
    have hmw : (raw .i64 Tn mid.enc)[t.1]?.getD 0 = (SN g + (t.1 - ((List.range g).map wN).sum)).toUInt64 := by
      have es := (colMap_raw (colArr_ok hmid)).2.2.2 _ t.2
      rw [hs2, hu] at es; simp only [Op.eval, Except.ok.injEq] at es
      rw [← es, ← UInt64.ofNat_add]
    have hSm := cellSpan_start_le (fun i => hX.2.2.1 i trivial) ⟨g, hg⟩
    rw [(hse' g hg).1, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hb1 g; omega)] at hSm
    have hd' : SN g + (t.1 - ((List.range g).map wN).sum) ≤ EN g := by have := hb1 g; omega
    refine ⟨SN g, _, EN g, hs2, hmw, he3, hd', ?_⟩
    have := hb1 g; omega
  refine ⟨Vals.gather_wf hK hX, ⟨trivial, trivial, fun t _ => ?_, hX.2.2.2.1, ColB.valid_gathered (o := false) hsG, colMap_valid (colArr_ok hmid)⟩,
    ⟨trivial, trivial, fun t _ => ?_, hX.2.2.2.1, colMap_valid (colArr_ok hmid), ColB.valid_gathered (o := false) heG⟩⟩
  · obtain ⟨a, d, b, ha, hd, -, hab, hbm⟩ := hJ t
    exact cell_wf_nat ha hd (by omega) (by omega) hm63
  · obtain ⟨a, d, b, -, hd, hb', hab, hbm⟩ := hJ t
    exact cell_wf_nat hd hb' hab hbm hm63

/-- **`uncat X` is `canon` of a well-formed table**: so a `Λ` of it is `lamOf` (`Tab.tails`), and it keeps `Tab.WF`. -/
theorem uncat_canonical {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.prod (.arr B) (.arr B))}
    (h : Tab.uncat X = .ok t) (hX : Vals.WF X) : ∃ R : Tab (.arr B) (.prod (.arr B) (.arr B)), R.canon = .ok t ∧ R.WF := by
  obtain ⟨m, lo, up, f⟩ := X
  dsimp only [Tab.uncat] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨Tn, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sG, hsG, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨mid, hmid, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eG, heG, h⟩ := h
  exact ⟨_, h, uncat_pre_wf hX hb hw hex hsG hmid hK heG⟩

theorem uncat_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.prod (.arr B) (.arr B))}
    (h : Tab.uncat X = .ok t) (hX : Vals.WF X) : t.WF :=
  let ⟨_, hc, w⟩ := uncat_canonical h hX; canon_wf hc w


/-- **`uncat X` denotes `cat°` on the arrays `X`**: each cell of `X` to each of its splits. Cell `i` is `[SN, EN)`
(`cellSpan_spec`); EXPAND of the widths `EN - SN + 1` puts split `d` of cell `i` at row `Σ_{<i} w + d`, which reads
the slices `[SN, SN + d)` and `[SN + d, EN)` of the payload. -/
theorem uncat_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.prod (.arr B) (.arr B))}
    (h : Tab.uncat X = .ok T) (hX : Vals.WF X) (xs : List B.El) (p : (Obj.prod (.arr B) (.arr B)).El) :
    T.Holds xs p ↔ (∃ i, X.row i = xs) ∧ xs = p.1 ++ p.2 := by
  obtain ⟨m, lo, up, f⟩ := X
  dsimp only [Tab.uncat] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨Tn, G, u⟩, hex, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sG, hsG, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨mid, hmid, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eG, heG, h⟩ := h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  rw [canon_holds h (uncat_pre_wf hX hb hw hex hsG hmid hK heG)]
  obtain ⟨SN, EN, hse', hb1, hrow⟩ := cellSpan_spec (fun i => hX.2.2.1 i trivial) hm63 f
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = EN i - SN i + 1 := ⟨_, fun _ => rfl⟩
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64 := fun i hi => by
    -- one `kscan`: `hi - lo`, then `+ 1` (`colMap_chain`)
    obtain ⟨-, -, -, hr⟩ := colMap_chain hw
    obtain ⟨x', y', v, W, hx, hy, e1, e2, ho⟩ := hr i hi
    cases hx; cases hy
    rw [(hse' i hi).2, (hse' i hi).1] at e1; simp only [Op.eval, Except.ok.injEq] at e1
    simp only [chain, List.foldlM, Op.eval, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e2
    rw [ho, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1), ← e2, ← e1, hwN, ← UInt64.ofNat_sub (hb1 i).1,
      UInt64.add_comm]
    exact (UInt64.ofNat_add _ _).symm
  have hwm : ∀ i, wN i ≤ m.toNat + 1 := fun i => by have := hb1 i; rw [hwN]; omega
  have hsum : ∀ k, ((List.range k).map wN).sum ≤ k * (m.toNat + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ', Nat.succ_mul]; have := hwm k; omega
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by have := hsum n.toNat; omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  -- split `d` of cell `g`: its row's key is cell `g`, its two slices join to cell `g`, the first of length `d`
  have hJ : ∀ g (hg : g < n.toNat) d, d ≤ EN g - SN g → ∃ ht : ((List.range g).map wN).sum + d < Tn.toNat,
      K.row ⟨_, ht⟩ = ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ ⟨g, hg⟩ ∧
      (ValsB.row (o := false) (A := .prod (.arr B) (.arr B)) (⟨m, sG, mid, f⟩, ⟨m, mid, eG, f⟩) ⟨_, ht⟩).1 ++
        (ValsB.row (o := false) (A := .prod (.arr B) (.arr B)) (⟨m, sG, mid, f⟩, ⟨m, mid, eG, f⟩) ⟨_, ht⟩).2 =
          ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ ⟨g, hg⟩ ∧
      (ValsB.row (o := false) (A := .prod (.arr B) (.arr B)) (⟨m, sG, mid, f⟩, ⟨m, mid, eG, f⟩) ⟨_, ht⟩).1.length = d := by
    intro g hg d hd
    have hgS : ((List.range g).map wN).sum + wN g ≤ ((List.range n.toNat).map wN).sum := by
      rw [← sum_range_succ']; exact sum_range_mono wN hg
    have hdw : d < wN g := by rw [hwN]; omega
    have ht : ((List.range g).map wN).sum + d < Tn.toNat := by omega
    refine ⟨ht, ?_⟩
    obtain ⟨hG, hu⟩ := hrun g hg (((List.range g).map wN).sum + d) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hu
    have hGg : ((raw .i64 Tn G)[((List.range g).map wN).sum + d]?.getD 0).toNat = g := by
      rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    obtain ⟨i1, hi1, hK1⟩ := ValsB.gather_row _ hK ⟨_, ht⟩
    obtain ⟨i2, hi2, hs2⟩ := Arr.gather_raw lo hsG ⟨_, ht⟩
    obtain ⟨i3, hi3, he3⟩ := Arr.gather_raw up heG ⟨_, ht⟩
    have e1 : i1 = ⟨g, hg⟩ := Fin.ext (hi1.symm.trans hGg)
    have e2 : i2 = ⟨g, hg⟩ := Fin.ext (hi2.symm.trans hGg)
    have e3 : i3 = ⟨g, hg⟩ := Fin.ext (hi3.symm.trans hGg)
    subst e1 e2 e3
    rw [(hse' g hg).1] at hs2
    rw [(hse' g hg).2] at he3
    have hmw : (raw .i64 Tn mid.enc)[((List.range g).map wN).sum + d]?.getD 0 = (SN g + d).toUInt64 := by
      have es := (colMap_raw (colArr_ok hmid)).2.2.2 _ ht
      rw [hs2, hu] at es; simp only [Op.eval, Except.ok.injEq] at es
      rw [← es, ← UInt64.ofNat_add]
    have hb := hb1 g
    show K.row ⟨_, ht⟩ = _ ∧ ValsB.row (o := false) (A := .arr B) ⟨m, sG, mid, f⟩ ⟨_, ht⟩ ++
      ValsB.row (o := false) (A := .arr B) ⟨m, mid, eG, f⟩ ⟨_, ht⟩ = _ ∧ (ValsB.row (o := false) (A := .arr B) ⟨m, sG, mid, f⟩ ⟨_, ht⟩).length = d
    rw [Vals.row_span sG mid f _ hs2 hmw (by omega) (by omega) (by omega) hm63,
      Vals.row_span mid eG f _ hmw he3 (by omega) (by omega) (by omega) hm63, hrow ⟨g, hg⟩,
      Nat.add_sub_cancel_left, ← List.map_append, List.range'_append_1,
      show d + (EN g - (SN g + d)) = EN g - SN g by omega]
    exact ⟨hK1.trans (hrow ⟨g, hg⟩), rfl, by simp⟩
  simp only [Tab.Holds]
  constructor
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨g, hg, h1, h2⟩ := exists_group wN n.toNat t (by rw [← hTn]; exact t.2)
    obtain ⟨ht, hk, hv, -⟩ := hJ g hg (t - ((List.range g).map wN).sum) (by rw [hwN] at h2; omega)
    have et : (⟨_, ht⟩ : Fin Tn.toNat) = t := Fin.ext (by simp only; omega)
    rw [et] at hk hv
    exact ⟨⟨_, hk.symm⟩, hk.trans hv.symm⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩
    have hd : p.1.length ≤ EN i - SN i := by
      have := congrArg List.length hx; rw [hrow i] at this; simp at this; omega
    obtain ⟨ht, hk, hv, hl⟩ := hJ i i.2 _ hd
    obtain ⟨e1, e2⟩ := List.append_inj (hv.trans hx) hl
    exact ⟨⟨_, ht⟩, hk, Prod.ext e1 e2⟩

/-- A round's split of what is left at each key (`peelL` by `uncons`, `peelR` by `unsnoc`), given the law of its
converse `u`: the element read now and the rest, each the pairs `rest ≫ u` projected (`foldRounds_holds`' `hpeel`). -/
theorem peel_holds {K E C : Obj} {rest : Tab K (.arr E)} {u : Tab (.arr E) C} {c : Tab K C}
    {o₁ : Tab C E} {o₂ : Tab C (.arr E)} {el : Tab K E} {rest' : Tab K (.arr E)} (Pe : (Obj.arr E).El → C.El → Prop)
    (fst : C.El → E.El) (snd : C.El → (Obj.arr E).El)
    (hu : ∀ r q, u.Holds r q ↔ (∃ i, rest.val.row i = r) ∧ Pe r q) (hc : rest.comp u = .ok c)
    (h₁ : ∀ q x, o₁.Holds q x ↔ (∃ i, c.val.row i = q) ∧ x = fst q)
    (h₂ : ∀ q r', o₂.Holds q r' ↔ (∃ i, c.val.row i = q) ∧ r' = snd q)
    (he : c.comp o₁ = .ok el) (hr : c.comp o₂ = .ok rest') (hrest : rest.WF) (huw : u.WF) (hw₁ : o₁.WF)
    (hw₂ : o₂.WF) :
    (∀ k x, el.Holds k x ↔ ∃ r q, rest.Holds k r ∧ Pe r q ∧ fst q = x) ∧
    ∀ k r', rest'.Holds k r' ↔ ∃ r q, rest.Holds k r ∧ Pe r q ∧ snd q = r' := by
  have hc' : ∀ k q, c.Holds k q ↔ ∃ r, rest.Holds k r ∧ Pe r q := fun k q => by
    rw [comp_holds hc hrest huw]
    exact exists_congr fun r => and_congr_right fun ⟨i, _, hi⟩ => (hu r q).trans (and_iff_right ⟨i, hi⟩)
  have side {D : Obj} {o : Tab C D} (p : C.El → D.El) (ho : ∀ q y, o.Holds q y ↔ (∃ i, c.val.row i = q) ∧ y = p q)
      (hwo : o.WF) {t : Tab K D} (ht : c.comp o = .ok t) (k : K.El) (y : D.El) :
      t.Holds k y ↔ ∃ r q, rest.Holds k r ∧ Pe r q ∧ p q = y := by
    rw [comp_holds ht (comp_wf hc hrest huw) hwo]
    constructor
    · rintro ⟨q, hq, hy⟩
      obtain ⟨r, hr, hp⟩ := (hc' k q).1 hq
      exact ⟨r, q, hr, hp, ((ho q y).1 hy).2.symm⟩
    · rintro ⟨r, q, hr, hp, rfl⟩
      obtain ⟨i, -, hi⟩ := (hc' k q).2 ⟨r, hr, hp⟩
      exact ⟨q, (hc' k q).2 ⟨r, hr, hp⟩, (ho q _).2 ⟨⟨i, hi⟩, rfl⟩⟩
  exact ⟨side fst h₁ hw₁ he, side snd h₂ hw₂ hr⟩

/-- **`peelL` is `cons°` on what is left** (`uncons_holds`): `x` the head of a key's array, the rest its tail. -/
theorem peelL_holds {K E : Obj} {rest : Tab K (.arr E)} {el : Tab K E} {rest' : Tab K (.arr E)}
    (h : peelL rest = .ok (el, rest')) (hrest : rest.WF) :
    (∀ k x, el.Holds k x ↔ ∃ r r', rest.Holds k r ∧ r = x :: r') ∧
    ∀ k r', rest'.Holds k r' ↔ ∃ r x, rest.Holds k r ∧ r = x :: r' := by
  unfold peelL at h; simp only [bind, Except.bind_eq_ok'] at h
  obtain ⟨u, hu, c, hc, o₁, ho₁, a, ha, o₂, ho₂, b, hb, h⟩ := h
  cases h
  have wu := uncons_wf hu hrest.2
  have wc := comp_wf hc hrest wu
  obtain ⟨h1, h2⟩ := peel_holds (C := .prod E (.arr E)) (fun r q => r = q.1 :: q.2) Prod.fst Prod.snd
    (uncons_holds hu hrest.2) hc (outl_holds ho₁ wc.2) (outr_holds ho₂ wc.2) ha hb hrest wu (outl_wf ho₁ wc.2) (outr_wf ho₂ wc.2)
  exact ⟨fun k x => (h1 k x).trans ⟨fun ⟨r, q, hr, hp, hx⟩ => ⟨r, q.2, hr, hx ▸ hp⟩,
      fun ⟨r, r', hr, hp⟩ => ⟨r, (x, r'), hr, hp, rfl⟩⟩,
    fun k r' => (h2 k r').trans ⟨fun ⟨r, q, hr, hp, hx⟩ => ⟨r, q.1, hr, hx ▸ hp⟩,
      fun ⟨r, x, hr, hp⟩ => ⟨r, (x, r'), hr, hp, rfl⟩⟩⟩

/-- **`peelR` is `snoc°` on what is left** (`unsnoc_holds`): `x` the last element of a key's array, the rest its
front. -/
theorem peelR_holds {K E : Obj} {rest : Tab K (.arr E)} {el : Tab K E} {rest' : Tab K (.arr E)}
    (h : peelR rest = .ok (el, rest')) (hrest : rest.WF) :
    (∀ k x, el.Holds k x ↔ ∃ r r', rest.Holds k r ∧ r = r' ++ [x]) ∧
    ∀ k r', rest'.Holds k r' ↔ ∃ r x, rest.Holds k r ∧ r = r' ++ [x] := by
  unfold peelR at h; simp only [bind, Except.bind_eq_ok'] at h
  obtain ⟨u, hu, c, hc, o₂, ho₂, a, ha, o₁, ho₁, b, hb, h⟩ := h
  cases h
  have wu := unsnoc_wf hu hrest.2
  have wc := comp_wf hc hrest wu
  obtain ⟨h1, h2⟩ := peel_holds (C := .prod (.arr E) E) (fun r q => r = q.1 ++ [q.2]) Prod.snd Prod.fst
    (unsnoc_holds hu hrest.2) hc (outr_holds ho₂ wc.2) (outl_holds ho₁ wc.2) ha hb hrest wu (outr_wf ho₂ wc.2) (outl_wf ho₁ wc.2)
  exact ⟨fun k x => (h1 k x).trans ⟨fun ⟨r, q, hr, hp, hx⟩ => ⟨r, q.1, hr, hx ▸ hp⟩,
      fun ⟨r, r', hr, hp⟩ => ⟨r, (r', x), hr, hp, rfl⟩⟩,
    fun k r' => (h2 k r').trans ⟨fun ⟨r, q, hr, hp, hx⟩ => ⟨r, q.2, hr, hx ▸ hp⟩,
      fun ⟨r, x, hr, hp⟩ => ⟨r, (r', x), hr, hp, rfl⟩⟩⟩

end Tab


/-- **`r \ s` is `canon` of a well-formed table**: the groups of `Q = r° ≫ ⟨𝟙, s⟩` gathered (`compOne_wf`), `∪` the
vacuous part (`cross_wf` of `ran`s), `∪` being `canon` of the concatenation. -/
theorem Tab.ldivOf_canon {A B C : Obj} {r : Tab A B} {s : Tab A C} {UB : Tab B B} {UC : Tab C C} {t : Tab B C}
    (h : ldivOf r s UB UC = .ok t) (hr : r.WF) (hs : s.WF) (hB : UB.WF) (hC : UC.WF) :
    ∃ U : Tab B C, U.canon = .ok t ∧ U.WF := by
  simp only [Tab.ldivOf, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i Q hQ
  have wQ := compOne_wf hQ ⟨hr.2, hr.1⟩ ⟨hs.1, hs.1, hs.2⟩
  okSplit
  have wX := Vals.cross_wf ‹_› (diff_wf ‹_› (ran_wf ‹_› hB) (ran_wf ‹_› hr)).1 (ran_wf ‹_› hC).1
  simp only [Tab.union, bind, Except.bind] at h
  split at h; · cases h
  refine ⟨_, h, concat_wf ‹_› ⟨Vals.gather_wf ‹_› wQ.1, Vals.gather_wf ‹_› wQ.2.2⟩ ?_⟩
  exact wX

/-- **`r \ s` keeps `Tab.WF`** (`Tab.ldivOf_canon`). -/
theorem Tab.ldivOf_wf {A B C : Obj} {r : Tab A B} {s : Tab A C} {UB : Tab B B} {UC : Tab C C} {t : Tab B C}
    (h : ldivOf r s UB UC = .ok t) (hr : r.WF) (hs : s.WF) (hB : UB.WF) (hC : UC.WF) : t.WF :=
  let ⟨_, hU, hUw⟩ := ldivOf_canon h hr hs hB hC; canon_wf hU hUw

/-- **`ldivOf` holds as `ldivDen`** on canonical `r`, `s`: a pair `(b, c)` of the counting stage has as many
`r`-witnesses `a` of `b` with `s a c` as `r`-witnesses of `b` at all, so (rows being distinct) every one; the vacuous
`b`s come from the `CROSS`. -/
theorem Tab.ldivOf_holds {A B C : Obj} {r : Tab A B} {s : Tab A C} {UB : Tab B B} {UC : Tab C C} {T : Tab B C}
    (hr : ∃ R : Tab A B, R.canon = .ok r ∧ R.WF) (hs : ∃ S : Tab A C, S.canon = .ok s ∧ S.WF)
    (h : Tab.ldivOf r s UB UC = .ok T)
    (hrw : r.WF) (hsw : s.WF) (hUB : UB.WF) (hUC : UC.WF) (b : B.El) (c : C.El) :
    T.Holds b c ↔ Lang.ldivDen r.Holds s.Holds UB.Holds UC.Holds b c := by
  classical
  have hw : (Tab.mk r.n r.val r.key).WF ∧ (Tab.mk s.n s.key (s.key, s.val) : Tab A (.prod A C)).WF :=
    ⟨⟨hrw.2, hrw.1⟩, hsw.1, ⟨hsw.1, hsw.2⟩⟩
  obtain ⟨R, hr, hRw⟩ := hr; obtain ⟨S, hs, hSw⟩ := hs
  rw [show r.Holds = R.Holds from funext fun a => funext fun b => propext (canon_holds hr hRw a b),
    show s.Holds = S.Holds from funext fun a => funext fun c => propext (canon_holds hs hSw a c)]
  unfold Tab.ldivOf at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Q, hQ, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨es, hes, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨vs, p⟩, hasc, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨k, g, f⟩, hseen, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sg1, hsg1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c1, hc1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cnt, hcnt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨N, hcat, h⟩ := h; try dsimp only at h
  split at h
  · rw [Except.bind_eq_ok'] at h; obtain ⟨_, h', -⟩ := h; cases h'
  rename_i hN63
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨bs, hbs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨bv, bp⟩, hbasc, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨bk, bg, bf⟩, hbseen, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sg2, hsg2, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cR, hcR, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨code, hcode, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨q, hq, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨qa, hqa, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cq, hcq, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨d, hd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨eqc, heqc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hM, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨X1, hX1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y1, hY1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ub, hub, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨rr, hrr, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨df, hdf, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨uc, huc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨Tv, xc, yc⟩, hcr, h⟩ := h
  have wQ := compOne_wf hQ hw.1 hw.2
  rw [union_holds h ⟨Vals.gather_wf hX1 wQ.1, Vals.gather_wf hY1 wQ.2.2⟩ (Vals.cross_wf hcr
    (diff_wf hdf (ran_wf hub hUB) (ran_wf hrr hrw)).1 (ran_wf huc hUC).1)]
  simp only [Tab.Holds, Vals.cross_rows hcr]
  have hP : (∃ j, X1.row j = b ∧ Y1.row j = c) ↔
      (∃ a, R.Holds a b ∧ S.Holds a c) ∧ ∀ a, R.Holds a b → S.Holds a c := by
    have hU64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
    have hNn := catRows_ok hcat
    have hzr := fun c => ValsB.concat_row hNn r.val Q.key hz hrw.2 (compOne_wf hQ hw.1 hw.2).1 c (by split <;> trivial)
    have hNU := N.toNat_lt_size
    obtain ⟨π1, gr1, fs1, hkN, hp1, -, hsur1, hcnt1, hg1, hf1, hrow1⟩ := group_rows (A := .prod B C) (N := Q.n) (x := (Q.key, (Q.val : Vals A Q.n × Vals C Q.n).2)) ⟨wQ.1, wQ.2.2⟩ hes hasc hseen
    obtain ⟨π2, gr2, fs2, hbkN, hp2, hinj2, hsur2, hcnt2, hg2, -, hrow2⟩ := group_rows (Vals.concat_wf hNn hz hrw.2 (compOne_wf hQ hw.1 hw.2).1) hbs hbasc hbseen
    have hK : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
    have hbK : bk.toUSize.toNat = bk := USize.toNat_ofNat_of_lt' (by omega)
    have hnU : r.n.toUInt64 = r.n.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp <;> omega)
    -- the gathered columns hold no null: a grade, a kseen group column, a fold, a gather of a grade
    have hpN := kasc_plain hasc
    have hqN : hasNul q = false := by rw [kgather_plain hq hpN]; exact hasNul_wordsFoR _
    have hbgN := (kseen_plain hbseen).1
    have hcodeN := kscatter_plain hcode hbgN
    have hcRN : hasNul cR = false := Tab.groupFold_plain hcR
    ------------------------------------------------------------------ `Q`'s rows, `r`'s rows
    have hQh : ∀ a, Q.Holds b (a, c) ↔ R.Holds a b ∧ S.Holds a c := fun a => by
      obtain ⟨U₀, hU₀, hUw₀, hH₀⟩ := compOne_canon hQ hw.1 hw.2; rw [canon_holds hU₀ hUw₀, hH₀]
      constructor
      · rintro ⟨a', ⟨i, h1, h2⟩, ⟨j, h3, h4⟩⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj (show (s.key.row j, s.val.row j) = (a, c) from h4)
        exact ⟨(canon_holds hr hRw a b).1 ⟨i, h2.trans (h3.symm.trans e1), h1⟩, (canon_holds hs hSw a c).1 ⟨j, e1, e2⟩⟩
      · rintro ⟨hab, hac⟩
        obtain ⟨i, h1, h2⟩ := (canon_holds hr hRw a b).2 hab
        obtain ⟨j, h3, h4⟩ := (canon_holds hs hSw a c).2 hac
        exact ⟨a, ⟨i, h2, h1⟩, ⟨j, h3, show (s.key.row j, s.val.row j) = (a, c) by rw [h3, h4]⟩⟩
    obtain ⟨U, hUc, hUw, -⟩ := compOne_canon hQ hw.1 hw.2
    have hQd : ∀ i i' : Fin Q.n.toNat, Q.key.row i = Q.key.row i' → Q.val.row i = Q.val.row i' → i = i' :=
      fun i i' e1 e2 => Classical.byContradiction fun hne => Tab.canon_distinct hUc hUw hne (by rw [e1, e2])
    have hrd : ∀ i i' : Fin r.n.toNat, r.key.row i = r.key.row i' → r.val.row i = r.val.row i' → i = i' :=
      fun i i' e1 e2 => Classical.byContradiction fun hne => Tab.canon_distinct hr hRw hne (by rw [e1, e2])
    ------------------------------------------------------------------ the finite count
    obtain ⟨P1, hP1⟩ : ∃ P : Nat → Bool, ∀ i, P i =
        decide (∃ h : i < Q.n.toNat, Q.key.row ⟨i, h⟩ = b ∧ Q.val.2.row ⟨i, h⟩ = c) := ⟨_, fun _ => rfl⟩
    obtain ⟨P2, hP2⟩ : ∃ P : Nat → Bool, ∀ i, P i = decide (∃ h : i < r.n.toNat, r.val.row ⟨i, h⟩ = b) :=
      ⟨_, fun _ => rfl⟩
    have hfin : (List.range Q.n.toNat).countP P1 = (List.range N.toNat).countP P2 ↔
        ∀ a, R.Holds a b → S.Holds a c := by
      obtain ⟨f1, hf1'⟩ : ∃ F : Nat → Option A.El, ∀ i,
          F i = if h : i < Q.n.toNat then some (Q.val.1.row ⟨i, h⟩) else none := ⟨_, fun _ => rfl⟩
      obtain ⟨f2, hf2'⟩ : ∃ F : Nat → Option A.El, ∀ i,
          F i = if h : i < r.n.toNat then some (r.key.row ⟨i, h⟩) else none := ⟨_, fun _ => rfl⟩
      have m1 : ∀ y, y ∈ ((List.range Q.n.toNat).filter P1).map f1 ↔ ∃ a, y = some a ∧ Q.Holds b (a, c) := by
        intro y; simp only [List.mem_map, List.mem_filter, List.mem_range, hP1, decide_eq_true_eq]
        constructor
        · rintro ⟨i, ⟨hi, hi', h1, h2⟩, rfl⟩
          rw [hf1', dif_pos hi]
          exact ⟨_, rfl, ⟨i, hi⟩, h1, show (Q.val.1.row ⟨i, hi⟩, Q.val.2.row ⟨i, hi⟩) = _ by rw [h2]⟩
        · rintro ⟨a, rfl, ⟨i, h1, h2⟩⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj (show (Q.val.1.row i, Q.val.2.row i) = (a, c) from h2)
          exact ⟨i.1, ⟨i.2, i.2, h1, e2⟩, by rw [hf1', dif_pos i.2]; exact congrArg some e1⟩
      have m2 : ∀ y, y ∈ ((List.range N.toNat).filter P2).map f2 ↔ ∃ a, y = some a ∧ R.Holds a b := by
        intro y; simp only [List.mem_map, List.mem_filter, List.mem_range, hP2, decide_eq_true_eq]
        constructor
        · rintro ⟨i, ⟨-, hi, h1⟩, rfl⟩
          rw [hf2', dif_pos hi]; exact ⟨_, rfl, (canon_holds hr hRw _ _).1 ⟨⟨i, hi⟩, rfl, h1⟩⟩
        · rintro ⟨a, rfl, hab⟩
          obtain ⟨i, h1, h2⟩ := (canon_holds hr hRw a b).2 hab
          exact ⟨i.1, ⟨by have := i.2; omega, i.2, h2⟩, by rw [hf2', dif_pos i.2]; exact congrArg some h1⟩
      have d1 : (((List.range Q.n.toNat).filter P1).map f1).Nodup := by
        refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i i'} hi hi' hne e => hne ?_)
          (List.Pairwise.filter P1 List.nodup_range))
        simp only [List.mem_filter, List.mem_range, hP1, decide_eq_true_eq] at hi hi'
        obtain ⟨-, hi, h1, h2⟩ := hi
        obtain ⟨-, hi', h1', h2'⟩ := hi'
        rw [hf1', hf1', dif_pos hi, dif_pos hi'] at e
        have := hQd ⟨i, hi⟩ ⟨i', hi'⟩ (h1.trans h1'.symm)
          (show (Q.val.1.row _, Q.val.2.row _) = (Q.val.1.row _, Q.val.2.row _) by rw [Option.some.inj e, h2, h2'])
        exact congrArg Fin.val this
      have d2 : (((List.range N.toNat).filter P2).map f2).Nodup := by
        refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i i'} hi hi' hne e => hne ?_)
          (List.Pairwise.filter P2 List.nodup_range))
        simp only [List.mem_filter, List.mem_range, hP2, decide_eq_true_eq] at hi hi'
        obtain ⟨-, hi, h1⟩ := hi
        obtain ⟨-, hi', h1'⟩ := hi'
        rw [hf2', hf2', dif_pos hi, dif_pos hi'] at e
        exact congrArg Fin.val (hrd ⟨i, hi⟩ ⟨i', hi'⟩ (Option.some.inj e) (h1.trans h1'.symm))
      have sub : ((List.range Q.n.toNat).filter P1).map f1 ⊆ ((List.range N.toNat).filter P2).map f2 :=
        fun y hy => by obtain ⟨a, rfl, hq⟩ := (m1 y).1 hy; exact (m2 _).2 ⟨a, rfl, ((hQh a).1 hq).1⟩
      have := nodup_length_eq_iff d1 d2 sub
      simp only [List.length_map] at this
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter, this]
      constructor
      · intro hs a hab
        obtain ⟨a', e, hq⟩ := (m1 _).1 (hs ((m2 _).2 ⟨a, rfl, hab⟩))
        cases e; exact ((hQh a).1 hq).2
      · intro hall y hy
        obtain ⟨a, rfl, hab⟩ := (m2 y).1 hy
        exact (m1 _).2 ⟨a, rfl, (hQh a).2 ⟨hab, hall a hab⟩⟩
    ------------------------------------------------------------------ the words of `cnt`, `d`, `eqc`
    have hcntw : ∀ G < k, (raw .i64 k.toUSize cnt)[G]?.getD 0 =
        ((List.range Q.n.toNat).countP fun q => gr1 q == G && true).toUInt64 :=
      fun G hG => fold_add_count (Tab.groupFold_ok (fn := (· + ·)) (fun _ _ => rfl) hseen hsg1 hcnt).1
        (Tab.groupFold_ok (fn := (· + ·)) (fun _ _ => rfl) hseen hsg1 hcnt).2.2 gr1 (fun _ => true) (fun q hq => (hg1 q hq).1)
        (fun q hq => by have := (hg1 q hq).2; omega) (fun q hq => by rw [colConst_raw hc1]; simp [hq]) G (by omega)
    have hcntG : ∀ G < k, ∀ h : π1 (fs1 G) < Q.n.toNat, Q.key.row ⟨_, h⟩ = b → Q.val.2.row ⟨_, h⟩ = c →
        ((List.range Q.n.toNat).countP fun q => gr1 q == G && true) = (List.range Q.n.toNat).countP P1 := by
      intro G hG h hb hc
      rw [← hcnt1 P1]
      refine List.countP_congr fun q hq => ?_
      have hq := List.mem_range.1 hq
      obtain ⟨-, hfn, hfg⟩ := hf1 G hG
      have e := hrow1 q hq (fs1 G) hfn
      rw [hfg] at e
      simp only [Bool.and_true, beq_iff_eq, hP1, decide_eq_true_eq]
      rw [e]
      constructor
      · intro hr'
        obtain ⟨e1, e2⟩ := Prod.mk.inj (show (Q.key.row _, Q.val.2.row _) = (Q.key.row _, Q.val.2.row _) from
          hr' (hp1 q hq).2 h)
        exact ⟨(hp1 q hq).2, e1.trans hb, e2.trans hc⟩
      · rintro ⟨h', e1, e2⟩ h1 h2
        show (Q.key.row _, Q.val.2.row _) = (Q.key.row _, Q.val.2.row _)
        rw [e1, e2, hb, hc]
    have hltw : ∀ q < N.toNat, (raw .i64 N lt)[q]?.getD 0 = if decide (π2 q < r.n.toNat) then 1 else 0 :=
      fun q hq => by
        have e : Op.lt.eval ((raw .i64 N bp)[q]?.getD 0) r.n.toUInt64 = _ := (colMap_post hlt).2 q hq
        rw [(hp2 q hq).1, hnU,
          eval_lt_nat (by have := (hp2 q hq).2; omega) (by omega), Except.ok.injEq] at e
        rw [← e]; simp
    have hqw : ∀ G < k, (raw .i64 k.toUSize q)[G]?.getD 0 = (π1 (fs1 G)).toUInt64 := fun G hG => by
      obtain ⟨hfw, hfn, -⟩ := hf1 G hG
      rw [(kgather_word hq hpN G (by omega)).2, hfw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), (hp1 _ hfn).1]
    have hdG : ∀ G < k, ∀ h : π1 (fs1 G) < Q.n.toNat, Q.key.row ⟨_, h⟩ = b →
        (raw .i64 k.toUSize d)[G]?.getD 0 = ((List.range N.toNat).countP P2).toUInt64 := by
      intro G hG h hb
      have hqaw : (raw .i64 k.toUSize qa)[G]?.getD 0 = (r.n.toNat + π1 (fs1 G)).toUInt64 := by
        have e := (colMap_post hqa).2 G (by omega)
        rw [hqw G hG] at e
        simp only [Op.eval, Except.ok.injEq] at e
        rw [← e, hnU, ← UInt64.ofNat_add]
      obtain ⟨q2, hq2, hpq2⟩ := hsur2 (r.n.toNat + π1 (fs1 G)) (by omega)
      have hcqw : (raw .i64 k.toUSize cq)[G]?.getD 0 = (gr2 q2).toUInt64 := by
        rw [(kgather_word hcq hcodeN G (by omega)).2, hqaw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), ← hpq2,
          scatter_last_at hcode hbgN π2 (fun q hq => (hp2 q hq).1) (fun q hq => (hp2 q hq).2) hinj2 q2 hq2,
          (hg2 q2 hq2).1]
      have hgq := (hg2 q2 hq2).2
      rw [(kgather_word hd hcRN G (by omega)).2, hcqw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        fold_add_count (Tab.groupFold_ok (fn := (· + ·)) (fun _ _ => rfl) hbseen hsg2 hcR).1
          (Tab.groupFold_ok (fn := (· + ·)) (fun _ _ => rfl) hbseen hsg2 hcR).2.2 gr2 (fun q => decide (π2 q < r.n.toNat))
          (fun q hq => (hg2 q hq).1)
          (fun q hq => by have := (hg2 q hq).2; omega) hltw (gr2 q2) (by omega), ← hcnt2 P2]
      have hz2 : ∀ h2 : π2 q2 < N.toNat, z.row ⟨_, h2⟩ = b := fun h2 => by
        rw [hzr, dif_neg (show ¬ π2 q2 < r.n.toNat by omega)]
        have : (⟨π2 q2 - r.n.toNat, by omega⟩ : Fin Q.n.toNat) = ⟨π1 (fs1 G), h⟩ := Fin.ext (by simp only; omega)
        rw [this]; exact hb
      congr 1
      refine List.countP_congr fun q' hq' => ?_
      have hq' := List.mem_range.1 hq'
      have e := hrow2 q' hq' q2 hq2
      rw [hP2]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, e, iff_true]
      constructor
      · rintro ⟨hr', hl⟩
        have hzq : z.row ⟨π2 q', (hp2 q' hq').2⟩ = r.val.row ⟨π2 q', hl⟩ := by rw [hzr, dif_pos hl]
        exact ⟨hl, hzq.symm.trans ((hr' (hp2 q' hq').2 (hp2 q2 hq2).2).trans (hz2 _))⟩
      · rintro ⟨hl, hv⟩
        have hzq : z.row ⟨π2 q', (hp2 q' hq').2⟩ = r.val.row ⟨π2 q', hl⟩ := by rw [hzr, dif_pos hl]
        exact ⟨fun h1 h2 => by rw [hz2 h2]; exact hzq.trans hv, hl⟩
    -- `Op.eval .eq` is `if a == x then 1 else 0` by definition (its `w` is private to `Rel.Kernel.Op`)
    have heqe : ∀ G < k, Except.ok (if (raw .i64 k.toUSize cnt)[G]?.getD 0 == (raw .i64 k.toUSize d)[G]?.getD 0
        then (1 : UInt64) else 0) = (.ok ((raw .i64 k.toUSize eqc)[G]?.getD 0) : Except String UInt64) :=
      fun G hG => (colMap_raw heqc).2.2.2 G (by omega)
    have hb2 : ∀ G < k, (raw .i64 k.toUSize eqc)[G]?.getD 0 < 2 := fun G hG => by
      rw [← Except.ok.inj (heqe G hG)]; split <;> decide
    have heqw : ∀ G < k, (raw .i64 k.toUSize eqc)[G]?.getD 0 ≠ 0 ↔
        (raw .i64 k.toUSize cnt)[G]?.getD 0 = (raw .i64 k.toUSize d)[G]?.getD 0 := fun G hG => by
      rw [← Except.ok.inj (heqe G hG)]
      split
      · exact ⟨fun _ => beq_iff_eq.1 ‹_›, fun _ => by decide⟩
      · exact ⟨fun h' => absurd rfl h', fun e => absurd (beq_iff_eq.2 e) ‹_›⟩
    have hsel := whereCol_spec hM (fun G hG => hb2 G (by omega))
    have hsz := whereCol_size hM
    have hcl : ∀ G < k, ((List.range Q.n.toNat).countP P1 : Nat).toUInt64 =
        ((List.range N.toNat).countP P2 : Nat).toUInt64 ↔
        (List.range Q.n.toNat).countP P1 = (List.range N.toNat).countP P2 := fun G _ => by
      have := List.countP_le_length (p := P1) (l := List.range Q.n.toNat)
      have := List.countP_le_length (p := P2) (l := List.range N.toNat)
      simp only [List.length_range] at *
      constructor
      · intro e; have := congrArg UInt64.toNat e
        rwa [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this
      · intro e; rw [e]
    ------------------------------------------------------------------ the kept groups
    constructor
    · rintro ⟨j, hj1, hj2⟩
      obtain ⟨i, hi, hxi⟩ := ValsB.gather_row _ hX1 j
      obtain ⟨i', hi', hyi⟩ := ValsB.gather_row _ hY1 j
      have e : i = i' := Fin.ext (by rw [← hi, hi'])
      subst e
      have hjM : j.1 < (raw .i64 M sel).size := by rw [hsz]; exact j.2
      have hG := List.mem_map_of_mem (f := UInt64.toNat) (Array.getElem_mem_toList hjM)
      rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq] at hG
      obtain ⟨hGk, hGne⟩ := hG
      rw [hK] at hGk
      have hixw := (kgather_word hix hqN j.1 j.2).2
      rw [Array.getElem?_eq_getElem hjM, Option.getD_some, hqw _ hGk] at hixw
      generalize ((raw .i64 M sel)[j.1]'hjM).toNat = G at hGk hGne hixw
      obtain ⟨-, hfn, -⟩ := hf1 G hGk
      have hπ := (hp1 _ hfn).2
      have ei : i = ⟨π1 (fs1 G), hπ⟩ := Fin.ext (by rw [← hi, hixw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)])
      subst ei
      have hb' : Q.key.row ⟨_, hπ⟩ = b := hxi.symm.trans hj1
      have hc' : Q.val.2.row ⟨_, hπ⟩ = c := hyi.symm.trans hj2
      have hall := hfin.1 ((hcl G hGk).1 (by
        rw [← hcntG G hGk hπ hb' hc', ← hcntw G hGk, ← hdG G hGk hπ hb']; exact (heqw G hGk).1 hGne))
      exact ⟨⟨_, ((hQh _).1 ⟨_, hb', show (Q.val.1.row _, Q.val.2.row _) = _ by rw [hc']⟩)⟩, hall⟩
    · rintro ⟨⟨a0, hab, hac⟩, hall⟩
      obtain ⟨i, h1, h2⟩ := (hQh a0).2 ⟨hab, hac⟩
      obtain ⟨-, e2⟩ := Prod.mk.inj (show (Q.val.1.row i, Q.val.2.row i) = (a0, c) from h2)
      obtain ⟨q0, hq0, hπq⟩ := hsur1 i.1 i.2
      have hG := (hg1 q0 hq0).2
      obtain ⟨-, hfn, hfg⟩ := hf1 (gr1 q0) hG
      have hπ := (hp1 _ hfn).2
      have hrr := (hrow1 (fs1 (gr1 q0)) hfn q0 hq0).1 hfg hπ (hp1 _ hq0).2
      obtain ⟨eb, ec⟩ := Prod.mk.inj (show (Q.key.row _, Q.val.2.row _) = (Q.key.row _, Q.val.2.row _) from hrr)
      have hfi : (⟨π1 q0, (hp1 _ hq0).2⟩ : Fin Q.n.toNat) = i := Fin.ext hπq
      rw [hfi] at eb ec
      have hb' : Q.key.row ⟨_, hπ⟩ = b := eb.trans h1
      have hc' : Q.val.2.row ⟨_, hπ⟩ = c := ec.trans e2
      have hne : (raw .i64 k.toUSize eqc)[gr1 q0]?.getD 0 ≠ 0 := (heqw _ hG).2 (by
        rw [hcntw _ hG, hcntG _ hG hπ hb' hc', hdG _ hG hπ hb']; exact (hcl _ hG).2 (hfin.2 hall))
      have hm : gr1 q0 ∈ (raw .i64 M sel).toList.map UInt64.toNat := by
        rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq, hK]; exact ⟨hG, hne⟩
      obtain ⟨w, hw, hwi⟩ := List.mem_map.1 hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hj' : j < (raw .i64 M sel).size := by simpa using hj
      have hjM : j < M.toNat := by rw [← hsz]; exact hj'
      simp only [Array.getElem_toList] at hwi
      have hixw := (kgather_word hix hqN j hjM).2
      rw [Array.getElem?_eq_getElem hj', Option.getD_some, hwi, hqw _ hG] at hixw
      obtain ⟨i1, hi1, hx1⟩ := ValsB.gather_row _ hX1 ⟨j, hjM⟩
      obtain ⟨i2, hi2, hy2⟩ := ValsB.gather_row _ hY1 ⟨j, hjM⟩
      have e1 : i1 = ⟨_, hπ⟩ := Fin.ext (by rw [← hi1, hixw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)])
      have e2 : i2 = ⟨_, hπ⟩ := Fin.ext (by rw [← hi2, hixw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)])
      subst e1 e2
      exact ⟨⟨j, hjM⟩, hx1.trans hb', hy2.trans hc'⟩
  have hD : (∃ i, df.key.row i = b) ↔ (∃ b', UB.Holds b' b) ∧ ¬∃ a, R.Holds a b := by
    constructor
    · rintro ⟨i, rfl⟩
      have h1 := (diff_holds hdf (ran_wf hub hUB) (ran_wf hrr hrw) _ _).1 ⟨i, rfl, rfl⟩
      obtain ⟨e, hb⟩ := (ran_holds hub hUB.2 _ _).1 h1.1
      rw [← e] at h1
      exact ⟨hb, fun ⟨a, ha⟩ => h1.2 ((ran_holds hrr hrw.2 _ _).2 ⟨rfl, a, (canon_holds hr hRw _ _).2 ha⟩)⟩
    · rintro ⟨hb, hn⟩
      obtain ⟨i, h1, -⟩ := (diff_holds hdf (ran_wf hub hUB) (ran_wf hrr hrw) b b).2 ⟨(ran_holds hub hUB.2 b b).2 ⟨rfl, hb⟩, fun h' =>
        hn (((ran_holds hrr hrw.2 b b).1 h').2.imp fun a ha => (canon_holds hr hRw a b).1 ha)⟩
      exact ⟨i, h1⟩
  have hU : (∃ j, uc.key.row j = c) ↔ ∃ c', UC.Holds c' c := by
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨e, hc⟩ := (ran_holds huc hUC.2 _ _).1 ⟨j, rfl, rfl⟩
      exact hc
    · intro hc
      obtain ⟨j, h1, -⟩ := (ran_holds huc hUC.2 c c).2 ⟨rfl, hc⟩
      exact ⟨j, h1⟩
  -- v4.33 matches `Core.Rel` against `R.Holds`'s function type at `.implicit`, where it does not unfold
  erw [Lang.ldivDen_iff]
  rw [hP, hD, hU]
  by_cases hb : ∃ a, R.Holds a b
  · constructor
    · rintro (⟨-, hall⟩ | ⟨⟨-, hn⟩, -⟩)
      · exact ⟨hall, Or.inl hb⟩
      · exact absurd hb hn
    · rintro ⟨hall, -⟩
      obtain ⟨a, ha⟩ := hb
      exact Or.inl ⟨⟨a, ha, hall a ha⟩, hall⟩
  · constructor
    · rintro (⟨⟨a, ha, -⟩, -⟩ | ⟨⟨hb', -⟩, hc'⟩)
      · exact absurd ⟨a, ha⟩ hb
      · exact ⟨fun a ha => absurd ⟨a, ha⟩ hb, Or.inr ⟨hb', hc'⟩⟩
    · rintro ⟨-, (ha | ⟨hb', hc'⟩)⟩
      · exact absurd ha hb
      · exact Or.inr ⟨⟨hb', hb⟩, hc'⟩

/-- **`ldiv` holds as `ldivDen`**: `ldivOf_holds` at `canon R`, `canon S`. -/
theorem Tab.ldiv_holds {A B C : Obj} {R : Tab A B} {S : Tab A C} {UB : Tab B B} {UC : Tab C C} {T : Tab B C}
    (h : Tab.ldiv R S UB UC = .ok T) (hRw : R.WF) (hSw : S.WF) (hUB : UB.WF) (hUC : UC.WF)
    (b : B.El) (c : C.El) :
    T.Holds b c ↔ Lang.ldivDen R.Holds S.Holds UB.Holds UC.Holds b c := by
  simp only [Tab.ldiv, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨r, hr, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨s, hs, h⟩ := h
  rw [ldivOf_holds ⟨R, hr, hRw⟩ ⟨S, hs, hSw⟩ h (canon_wf hr hRw) (canon_wf hs hSw) hUB hUC,
    show r.Holds = R.Holds from funext fun a => funext fun b => propext
    (canon_holds hr hRw a b), show s.Holds = S.Holds from funext fun a => funext fun c => propext
    (canon_holds hs hSw a c)]

/-! ## Checks on `foR` tables -/


/-! ## `Λ` and `E`: `lam_holds`, `E_holds` -/

namespace Tab
variable {A B : Obj}

/-- **`lamOf D r` is `canon` of one row per key `a` of `D`, its cell the rows of `r` with key `a`, in `r`'s
order**: `L` lists those rows' positions ascending. GROUP over `D ++ r.key` (`sorted_groups`): group `G` holds
the sorted positions `[Fs, Fs + cnt)`, its `D` rows first (`[Fs, Fs + cD)`, `kasc` stable) and then its `r` rows,
ascending in `r` (`hmono`); the cell `[Fs + cD, Fs + cnt)` of the payload reads `r` at `p - n`. -/
theorem lamOf_canon {n : USize} {D : Vals A n} {r : Tab A B} {T : Tab A (.arr B)} (h : Tab.lamOf D r = .ok T)
    (wD : Vals.WF D) (wr : r.WF) :
    ∃ U : Tab A (.arr B), U.canon = .ok T ∧ U.WF ∧ ∀ a ys,
      U.Holds a ys ↔ (∃ i, D.row i = a) ∧
      ∃ L : List Nat, L.Pairwise (· < ·) ∧ (∀ j, j ∈ L ↔ ∃ hj : j < r.n.toNat, r.key.row ⟨j, hj⟩ = a) ∧
        ys = L.map fun j => if hj : j < r.n.toNat then r.val.row ⟨j, hj⟩ else B.dflt := by
  dsimp only [Tab.lamOf] at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨N, hcat, h⟩ := h; try dsimp only at h
  split at h; · cases h
  rename_i hN
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨es, hes, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨vs, p⟩, hasc, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨k, g, f⟩, hseen, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cD, hcD, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨m, pay⟩, hpay, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨mc, hmc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lo0, hlo0, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lo, hlo, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c1, hc1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cnt, hcnt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hi0, hhi0, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hi, hhi, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨b, hb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hwh, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨fs, hfs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨iD, hiD, h⟩ := h
  ------------------------------------------------------------------ the sorted rows and their groups
  have hNn := catRows_ok hcat
  have wz := Vals.concat_wf hNn hz wD wr.1
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hNU := N.toNat_lt_size
  obtain ⟨cs, hcs, hp, hkq⟩ := kasc_grade hasc (ValsB.cols_wf _ hes)
  have hpN := kasc_plain hasc
  obtain ⟨hperm, hsort⟩ := ascGrade_spec N.toNat (ascKeys N es)
  obtain ⟨hk, hg, hf⟩ := kseen_ok hseen
  generalize ascGrade N.toNat (ascKeys N es) = ps at hp hkq hperm hsort
  generalize seenKey N ((es.map (·.1)).zip vs) = Kk at hk hg hf hkq
  have hlen : ps.length = N.toNat := by simpa using hperm.length_eq
  have hpsN : ∀ q < N.toNat, ps[q]?.getD 0 < N.toNat := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem _))
  have hkN : k ≤ N.toNat := by rw [hk]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hK : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  have hpw : ∀ q < N.toNat, (raw .i64 N p)[q]?.getD 0 = (ps[q]?.getD 0).toUInt64 := fun q hq => by
    rw [hp]; simp [List.getElem?_eq_getElem (show q < ps.length by omega)]
  have hgw : ∀ q < N.toNat, (raw .i64 N g)[q]?.getD 0 = (Verify.groupOf Kk N.toNat q).toUInt64 := fun q hq => by
    rw [hg, (wordsFoR_closed _ (by simp)).2.1]; simp [hq]
  have hfw : ∀ G < k, (raw .i64 k.toUSize f)[G]?.getD 0 = ((firstsOf Kk N.toNat)[G]?.getD 0).toUInt64 :=
    fun G hG => by
      rw [hf, (wordsFoR_closed _ (by rw [hK, hk]; simp)).2.1]
      simp [List.getElem?_eq_getElem (show G < (firstsOf Kk N.toNat).length by omega)]
  have hgr : ∀ q < N.toNat, Verify.groupOf Kk N.toNat q < k := fun q hq => by
    have := groupOf_lt (g := Kk) (m := N.toNat) hq; omega
  have fs' := firsts_spec Kk N.toNat
  have hn63 : N.toNat < 2 ^ 63 := by omega
  have hnN : n.toNat ≤ N.toNat := by omega
  have hps : ∀ q (hq : q < N.toNat), ps[q]?.getD 0 = ps[q]'(by omega) := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hnU : n.toUInt64 = n.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp <;> omega)
  have hltw : ∀ q < N.toNat, (raw .i64 N lt)[q]?.getD 0 =
      if decide (ps[q]?.getD 0 < n.toNat) then 1 else 0 := fun q hq => by
    have e := (colMap_post hlt).2 q hq
    -- `gt` with the constant on its left is `lt` with it on its right, by `Op.eval`
    change Op.lt.eval ((raw .i64 N p)[q]?.getD 0) n.toUInt64 = _ at e
    rw [hpw q hq, hnU, eval_lt_nat (by have := hpsN q hq; omega) (by omega), Except.ok.injEq] at e
    rw [← e]; simp
  obtain ⟨cDN, hcDN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range N.toNat).countP
      fun q => Verify.groupOf Kk N.toNat q == G && decide (ps[q]?.getD 0 < n.toNat) := ⟨_, rfl⟩
  obtain ⟨cntN, hcntN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range N.toNat).countP
      fun q => Verify.groupOf Kk N.toNat q == G && true := ⟨_, rfl⟩
  have hcDw : ∀ G < k, (raw .i64 k.toUSize cD)[G]?.getD 0 = (cDN G).toUInt64 := fun G hG => by
    rw [scatter_add_count hcD ((colMap_closed (by lockstep) hlt).2.2) (Verify.groupOf Kk N.toNat) (fun q => decide (ps[q]?.getD 0 < n.toNat)) hgw
      (fun q hq => by have := hgr q hq; omega) hltw G (by omega), hcDN]
  have hcntw : ∀ G < k, (raw .i64 k.toUSize cnt)[G]?.getD 0 = (cntN G).toUInt64 := fun G hG => by
    rw [scatter_add_count hcnt (kscatter_plain hc1 rfl) (Verify.groupOf Kk N.toNat) (fun _ => true) hgw
      (fun q hq => by have := hgr q hq; omega) (fun q hq => by rw [colConst_raw hc1]; simp [hq]) G (by omega), hcntN]
  have hle : ∀ G, cDN G ≤ cntN G := fun G => by
    rw [hcDN, hcntN]; exact List.countP_mono_left fun x _ hx => by simp at hx ⊢; exact hx.1
  obtain ⟨Fs, hFs⟩ : ∃ F : Nat → Nat, ∀ G, F G = (firstsOf Kk N.toNat)[G]?.getD 0 := ⟨_, fun _ => rfl⟩
  have hKks : ∀ q (hq : q < ps.length), Kk q = (ascKeys N es).map (·[ps[q]]?.getD 0) := fun q hq => by
    rw [hkq q hq]; simp [seenKey]
  have sg : ∀ G < k, (∀ q, (q < N.toNat ∧ Verify.groupOf Kk N.toNat q = G) ↔ Fs G ≤ q ∧ q < Fs G + cntN G) ∧
      (∀ q, (q < N.toNat ∧ Verify.groupOf Kk N.toNat q = G ∧ ps[q]?.getD 0 < n.toNat) ↔
        Fs G ≤ q ∧ q < Fs G + cDN G) := by
    intro G hG
    have hG' : G < (firstsOf Kk N.toNat).length := by omega
    have := sorted_groups (n := n.toNat) hlen hsort (fun q hq => hKks q hq) hG'
    rw [hFs, List.getElem?_eq_getElem hG', Option.getD_some, hcntN, hcDN]; exact this
  have hFsG : ∀ G < k, Fs G < N.toNat ∧ Verify.groupOf Kk N.toNat (Fs G) = G := fun G hG => by
    have hG' : G < (firstsOf Kk N.toNat).length := by omega
    rw [hFs, List.getElem?_eq_getElem hG', Option.getD_some]
    exact ⟨(fs'.2.1 _).1 (List.getElem_mem _) |>.1, fs'.2.2.2.1 G hG'⟩
  have hcN : ∀ G < k, Fs G < Fs G + cntN G ∧ Fs G + cntN G ≤ N.toNat := fun G hG => by
    obtain ⟨sgA, -⟩ := sg G hG
    have h1 := ((sgA (Fs G)).1 (hFsG G hG)).2
    have h2 := ((sgA (Fs G + cntN G - 1)).2 ⟨by omega, by omega⟩).1
    omega
  have hgD : ∀ G < k, 0 < cDN G → ps[Fs G]?.getD 0 < n.toNat := fun G hG hc =>
    ((sg G hG).2 (Fs G)).2 ⟨Nat.le_refl _, by omega⟩ |>.2.2
  -- rows of the same group are equal rows of `z`, and back
  have grp_row : ∀ q (hq : q < N.toNat) q' (hq' : q' < N.toNat),
      Verify.groupOf Kk N.toNat q = Verify.groupOf Kk N.toNat q' →
      z.row ⟨_, hpsN q hq⟩ = z.row ⟨_, hpsN q' hq'⟩ := fun q hq q' hq' e => by
    have eK := (fs'.2.2.1 q hq q' hq').1 e
    rw [hkq q (by omega), hkq q' (by omega), ← hps q hq, ← hps q' hq'] at eK
    exact ValsB.row_of_codes z _ wz hes hcs _ _ trivial trivial eK
  have row_grp : ∀ q (hq : q < N.toNat) q' (hq' : q' < N.toNat),
      z.row ⟨_, hpsN q hq⟩ = z.row ⟨_, hpsN q' hq'⟩ →
      Verify.groupOf Kk N.toNat q = Verify.groupOf Kk N.toNat q' := fun q hq q' hq' e => by
    have eK := ValsB.codes_of_row z _ wz hes hcs _ _ trivial trivial e
    have eK2 : Kk q = Kk q' := by rw [hkq q (by omega), hkq q' (by omega), ← hps q hq, ← hps q' hq']; exact eK
    exact (fs'.2.2.1 q hq q' hq').2 eK2
  have hinv : ∀ i < N.toNat, ∃ q, ∃ hq : q < N.toNat, ps[q]?.getD 0 = i := fun i hi => by
    obtain ⟨q, hq, e⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (List.mem_range.2 hi))
    exact ⟨q, by omega, by rw [hps q (by omega)]; exact e⟩
  have zD : ∀ i (hi : i < n.toNat), z.row ⟨i, by omega⟩ = D.row ⟨i, hi⟩ := fun i hi => by
    rw [ValsB.concat_row hNn D r.key hz wD wr.1 _ (by split <;> trivial), dif_pos hi]
  have zR : ∀ j (hj : j < r.n.toNat), z.row ⟨n.toNat + j, by omega⟩ = r.key.row ⟨j, hj⟩ := fun j hj => by
    rw [ValsB.concat_row hNn D r.key hz wD wr.1 _ (by split <;> trivial), dif_neg (by simp)]; simp only [Nat.add_sub_cancel_left]
  -- within a group, sorted positions read ascending input rows (`kasc` is stable)
  have hmono : ∀ q q', q < q' → q' < N.toNat →
      Verify.groupOf Kk N.toNat q = Verify.groupOf Kk N.toNat q' → ps[q]?.getD 0 < ps[q']?.getD 0 := by
    intro q q' hlt' hq' e
    have eK := (fs'.2.2.1 q (by omega) q' hq').1 e
    rw [hKks q (by omega), hKks q' (by omega)] at eK
    have := (List.pairwise_iff_getElem.1 hsort) q q' (by omega) (by omega) hlt'
    rw [hps q (by omega), hps q' hq']
    exact this.2 (lexLe_of_keys _ eK.symm)
  -- the cell of group `G`: the input rows of its sorted positions `[Fs + cD, Fs + cnt)`, less `n`
  obtain ⟨Ln, hLn⟩ : ∃ F : Nat → List Nat, ∀ G, F G =
      (List.range' (Fs G + cDN G) (cntN G - cDN G)).map (fun q => ps[q]?.getD 0 - n.toNat) := ⟨_, fun _ => rfl⟩
  have hLin : ∀ G < k, ∀ q, Fs G + cDN G ≤ q → q < Fs G + cntN G →
      q < N.toNat ∧ Verify.groupOf Kk N.toNat q = G ∧ n.toNat ≤ ps[q]?.getD 0 := fun G hG q h1 h2 => by
    obtain ⟨sgA, sgR⟩ := sg G hG
    obtain ⟨hq, hqG⟩ := (sgA q).2 ⟨by omega, h2⟩
    exact ⟨hq, hqG, Nat.le_of_not_lt fun hc => by have := (sgR q).1 ⟨hq, hqG, hc⟩; omega⟩
  have hLp : ∀ G < k, (Ln G).Pairwise (· < ·) := fun G hG => by
    rw [hLn, List.pairwise_map, List.range'_eq_map_range, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) (pairwise_range (cntN G - cDN G))
    rw [List.mem_range] at hx hy
    obtain ⟨-, gx, nx⟩ := hLin G hG (Fs G + cDN G + x) (by omega) (by omega)
    obtain ⟨hy', gy, ny⟩ := hLin G hG (Fs G + cDN G + y) (by omega) (by omega)
    have := hmono (Fs G + cDN G + x) (Fs G + cDN G + y) (by omega) hy' (gx.trans gy.symm)
    omega
  have hLm : ∀ G (hG : G < k) (hi0 : ps[Fs G]?.getD 0 < n.toNat) j,
      j ∈ Ln G ↔ ∃ hj : j < r.n.toNat, r.key.row ⟨j, hj⟩ = D.row ⟨_, hi0⟩ := by
    intro G hG hi0 j
    obtain ⟨hF, hFg⟩ := hFsG G hG
    rw [hLn, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [List.mem_range'_1] at hq
      obtain ⟨hqN, hqG, hnq⟩ := hLin G hG q hq.1 (by omega)
      have hj : ps[q]?.getD 0 - n.toNat < r.n.toNat := by have := hpsN q hqN; omega
      refine ⟨hj, ?_⟩
      rw [← zR _ hj, ← zD _ hi0]
      have := grp_row q hqN (Fs G) hF (hqG.trans hFg.symm)
      simp only [Nat.add_sub_cancel' hnq]; exact this
    · rintro ⟨hj, e⟩
      obtain ⟨q, hq, eq⟩ := hinv (n.toNat + j) (by omega)
      have e' : z.row ⟨_, hpsN q hq⟩ = z.row ⟨_, hpsN (Fs G) hF⟩ := by
        have h1 : z.row ⟨_, hpsN q hq⟩ = z.row ⟨n.toNat + j, by omega⟩ := by simp only [eq]
        rw [h1, zR j hj, e, ← zD _ hi0]
      have hqG := (row_grp q hq (Fs G) hF e').trans hFg
      obtain ⟨sgA, sgR⟩ := sg G hG
      have h1 := (sgA q).1 ⟨hq, hqG⟩
      have h2 : Fs G + cDN G ≤ q := Nat.le_of_not_lt fun hc => by
        have := ((sgR q).2 ⟨h1.1, hc⟩).2.2; omega
      exact ⟨q, List.mem_range'_1.2 ⟨h2, by omega⟩, by omega⟩
  ------------------------------------------------------------------ the words `lo`, `hi`, the kept groups
  have hlow0 : ∀ G < k, (raw .i64 k.toUSize lo0.enc)[G]?.getD 0 = (Fs G + cDN G).toUInt64 := fun G hG => by
    have e := (colMap_raw (colArr_ok hlo0)).2.2.2 G (by omega)
    rw [hfw G hG, hcDw G hG] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, hFs]; exact (UInt64.ofNat_add _ _).symm
  have hhiw0 : ∀ G < k, (raw .i64 k.toUSize hi0.enc)[G]?.getD 0 = (Fs G + cntN G).toUInt64 := fun G hG => by
    have e := (colMap_raw (colArr_ok hhi0)).2.2.2 G (by omega)
    rw [hfw G hG, hcntw G hG] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, hFs]; exact (UInt64.ofNat_add _ _).symm
  -- the payload's row count `m` is `r.n` or `N`; the bounds are clamped to it (`min` with the constant `mc`)
  have hmN : m.toNat ≤ N.toNat := by
    split at hpay
    · cases hpay; omega
    · rw [Except.bind_eq_ok'] at hpay; obtain ⟨_, -, hpay⟩ := hpay
      rw [Except.bind_eq_ok'] at hpay; obtain ⟨_, -, hpay⟩ := hpay
      cases hpay; omega
  have hmU : m.toUInt64 = m.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp <;> omega)
  have hclamp : ∀ {x y : Arr .i64 k.toUSize} {w : Nat → Nat},
      colArr .min k.toUSize x.enc mc.enc (hF := Or.inr (nulFree₂ x.plain mc.plain)) = .ok y →
      (∀ G < k, (raw .i64 k.toUSize x.enc)[G]?.getD 0 = (w G).toUInt64) → (∀ G < k, w G < 2 ^ 63) →
      ∀ G < k, (raw .i64 k.toUSize y.enc)[G]?.getD 0 = (min (w G) m.toNat).toUInt64 := by
    intro x y w hxy hw hw63 G hG
    have e := (colMap_raw (colArr_ok hxy) (hF := Or.inr (nulFree₂ x.plain mc.plain))).2.2.2 G (by omega)
    rw [hw G hG, colConst_raw (constArr_ok hmc), Array.getElem?_replicate, if_pos (by omega), Option.getD_some, hmU,
      eval_min_nat (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hw63 G hG; omega)]; exact hw63 G hG) (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega),
      Except.ok.injEq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hw63 G hG; omega)] at e
    rw [← e]; split <;> congr 1 <;> omega
  have hlow := hclamp hlo hlow0 fun G hG => by have := hcN G hG; have := hle G; omega
  have hhiw := hclamp hhi hhiw0 fun G hG => by have := hcN G hG; omega
  have hbw : ∀ G < k, (raw .i64 k.toUSize b)[G]?.getD 0 = if 0 < cDN G then 1 else 0 := fun G hG => by
    have e := (colMap_post hb).2 G (by omega)
    have := hle G; have := hcN G hG
    rw [hcDw G hG,
      show Op.eval .lt 0 (cDN G).toUInt64 = .ok (if 0 < cDN G then 1 else 0) from
        eval_lt_nat (x := 0) (by omega) (by omega), Except.ok.injEq] at e
    rw [← e]
  have hsel := whereCol_spec hwh (fun G hG => by rw [hbw G (by omega)]; split <;> decide)
  have hsz := whereCol_size hwh
  have hselj : ∀ j < M.toNat, ((raw .i64 M sel)[j]?.getD 0).toNat < k ∧
      0 < cDN ((raw .i64 M sel)[j]?.getD 0).toNat := fun j hj => by
    have hj' : j < (raw .i64 M sel).size := by rw [hsz]; exact hj
    have hGm := List.mem_map_of_mem (f := UInt64.toNat) (Array.getElem_mem_toList hj')
    rw [hsel, List.mem_filter, decide_eq_true_eq, List.mem_range] at hGm
    rw [Array.getElem?_eq_getElem hj', Option.getD_some]
    refine ⟨by omega, ?_⟩
    have := hGm.2; rw [hbw _ (by omega)] at this
    exact Classical.byContradiction fun hc => this (if_neg hc)
  have hselG : ∀ G < k, 0 < cDN G → ∃ j, ∃ hj : j < M.toNat, ((raw .i64 M sel)[j]?.getD 0).toNat = G :=
    fun G hG hc => by
      have hm : G ∈ (raw .i64 M sel).toList.map UInt64.toNat := by
        rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq, hbw G (by omega), if_pos hc]
        exact ⟨by omega, by decide⟩
      obtain ⟨w, hw, hwi⟩ := List.mem_map.1 hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hj' : j < (raw .i64 M sel).size := by simpa using hj
      refine ⟨j, by rw [← hsz]; exact hj', ?_⟩
      simp only [Array.getElem_toList] at hwi
      rw [Array.getElem?_eq_getElem hj', Option.getD_some, hwi]
  have hiDj : ∀ j < M.toNat, (raw .i64 M iD)[j]?.getD 0 =
      (ps[Fs ((raw .i64 M sel)[j]?.getD 0).toNat]?.getD 0).toUInt64 := fun j hj => by
    obtain ⟨hG, -⟩ := hselj j hj
    obtain ⟨hF, -⟩ := hFsG _ hG
    rw [(kgather_word hiD hpN j hj).2, (kgather_word hfs (kseen_plain hseen).2 j hj).2, hfw _ hG, ← hFs, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), hpw _ hF]
  have hgat : ∀ {x : Arr .i64 k.toUSize} {y : Arr .i64 M} {w : Nat → Nat}, Arr.gather M sel x = .ok y →
      (∀ G < k, (raw .i64 k.toUSize x.enc)[G]?.getD 0 = (w G).toUInt64) →
      ∀ j < M.toNat, (raw .i64 M y.enc)[j]?.getD 0 = (w ((raw .i64 M sel)[j]?.getD 0).toNat).toUInt64 := by
    intro x y w hxy hw j hj
    obtain ⟨i, hi, e⟩ := Arr.gather_row x hxy ⟨j, hj⟩
    rw [Arr.get_i64, Arr.get_i64] at e
    have e' := congrArg Int64.toUInt64 e; simp only [UInt64.toUInt64_toInt64] at e'
    rw [e', hw i.1 (by omega)]; rw [hi]
  ------------------------------------------------------------------ the rows of the table before `canon`
  have key : ∀ (y : Vals B m), (∀ q (hq : q < N.toNat), n.toNat ≤ ps[q]?.getD 0 →
        ∃ hm : q < m.toNat, ∃ hj : ps[q]?.getD 0 - n.toNat < r.n.toNat, y.row ⟨q, hm⟩ = r.val.row ⟨_, hj⟩) →
      ∀ {xk : Vals A M} {alo ahi : Arr .i64 M}, ValsB.gather M iD D = .ok xk → Arr.gather M sel lo = .ok alo →
        Arr.gather M sel hi = .ok ahi → ∀ a ys,
        (Tab.mk M xk ⟨m, alo, ahi, y⟩ : Tab A (.arr B)).Holds a ys ↔ (∃ i, D.row i = a) ∧
          ∃ L : List Nat, L.Pairwise (· < ·) ∧ (∀ j, j ∈ L ↔ ∃ hj : j < r.n.toNat, r.key.row ⟨j, hj⟩ = a) ∧
            ys = L.map fun j => if hj : j < r.n.toNat then r.val.row ⟨j, hj⟩ else B.dflt := by
    intro y hy xk alo ahi hxk halo hahi a ys
    have walo := hgat halo hlow
    have wahi := hgat hahi hhiw
    have hcell : ∀ j (hj : j < M.toNat), ValsB.row (o := false) (A := .arr B) ⟨m, alo, ahi, y⟩ ⟨j, hj⟩ =
        (Ln ((raw .i64 M sel)[j]?.getD 0).toNat).map
          fun j => if hj : j < r.n.toNat then r.val.row ⟨j, hj⟩ else B.dflt := by
      intro j hj
      obtain ⟨hG, hc⟩ := hselj j hj
      have wl := walo j hj; have wh := wahi j hj
      generalize ((raw .i64 M sel)[j]?.getD 0).toNat = G at hG hc wl wh ⊢
      have hjU : (j.toUInt64).toNat = j := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := M.toNat_lt_size; omega)
      have hcN' := hcN G hG; have hle' := hle G
      by_cases hne : cDN G < cntN G
      · obtain ⟨hqN, -, hnq⟩ := hLin G hG (Fs G + cntN G - 1) (by omega) (by omega)
        obtain ⟨hm, -, -⟩ := hy _ hqN hnq
        rw [Nat.min_eq_left (show Fs G + cDN G ≤ m.toNat by omega)] at wl
        rw [Nat.min_eq_left (show Fs G + cntN G ≤ m.toNat by omega)] at wh
        have e1 : cellStart (raw .i64 M alo.enc) j.toUInt64 = Fs G + cDN G := by
          unfold cellStart; rw [hjU, wl, toInt64_toInt_nat (by omega)]; omega
        have e2 : cellLen (raw .i64 M alo.enc) (raw .i64 M ahi.enc) j.toUInt64 =
            Fs G + cntN G - (Fs G + cDN G) := by
          unfold cellLen; rw [e1, hjU, wh, toInt64_toInt_nat (by omega)]; omega
        have hc : 0 ≤ (alo.get ⟨j, hj⟩).toInt ∧ (alo.get ⟨j, hj⟩).toInt ≤ (ahi.get ⟨j, hj⟩).toInt ∧
            (ahi.get ⟨j, hj⟩).toInt ≤ (m.toNat : Int) := by
          simp only [Arr.get_i64, wl, wh, toInt64_toInt_nat (show Fs G + cDN G < 2 ^ 63 by omega),
            toInt64_toInt_nat (show Fs G + cntN G < 2 ^ 63 by omega)]; omega
        rw [ValsB.row_arr ⟨j, hj⟩ (Arr.flat alo ⟨j, hj⟩) (Arr.flat ahi ⟨j, hj⟩) hc]; simp only [ColB.enc]; rw [e1, e2,
          show Fs G + cntN G - (Fs G + cDN G) = cntN G - cDN G by omega, hLn, List.map_map]
        refine List.map_congr_left fun q hq => ?_
        rw [List.mem_range'_1] at hq
        obtain ⟨hqN, -, hnq⟩ := hLin G hG q hq.1 (by omega)
        obtain ⟨hm, hj', e⟩ := hy q hqN hnq
        simp only [Function.comp, dif_pos hm, dif_pos hj', e]
      · have e : alo.get ⟨j, hj⟩ = ahi.get ⟨j, hj⟩ := by
          simp only [Arr.get_i64, wl, wh, show cntN G = cDN G by omega]
        rw [Vals.row_empty (o := false) (lo := alo) (hi := ahi) ⟨j, hj⟩ e, hLn, show cntN G - cDN G = 0 by omega]
        rfl
    have hxj : ∀ j (hj : j < M.toNat), ∃ hi0 : ps[Fs ((raw .i64 M sel)[j]?.getD 0).toNat]?.getD 0 < n.toNat,
        xk.row ⟨j, hj⟩ = D.row ⟨_, hi0⟩ := by
      intro j hj
      obtain ⟨hG, hc⟩ := hselj j hj
      have hi0 := hgD _ hG hc
      obtain ⟨i, hi, e⟩ := ValsB.gather_row D hxk ⟨j, hj⟩
      simp only at hi
      rw [hiDj j hj, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hi
      exact ⟨hi0, by rw [e]; congr 1; exact Fin.ext hi.symm⟩
    simp only [Tab.Holds]
    constructor
    · rintro ⟨⟨j, hj⟩, hxa, hys⟩
      obtain ⟨hG, -⟩ := hselj j hj
      obtain ⟨hi0, hx⟩ := hxj j hj
      refine ⟨⟨_, hx.symm.trans hxa⟩, Ln _, hLp _ hG, fun j' => ?_, ?_⟩
      · rw [hLm _ hG hi0, ← hxa, hx]
      · rw [← hys, hcell j hj]
    · rintro ⟨⟨i, rfl⟩, L, hLp', hLm', rfl⟩
      obtain ⟨q, hq, hqi⟩ := hinv i.1 (by omega)
      have hG := hgr q hq
      generalize hGq : Verify.groupOf Kk N.toNat q = G at hG
      have hqD := ((sg G hG).2 q).1 ⟨hq, hGq, by omega⟩
      obtain ⟨j, hj, hjG⟩ := hselG G hG (by omega)
      obtain ⟨hi0, hx⟩ := hxj j hj
      have hcj := hcell j hj
      rw [hjG] at hcj
      simp only [hjG] at hi0 hx
      have hDi : D.row ⟨_, hi0⟩ = D.row i := by
        show D.row ⟨_, hi0⟩ = D.row ⟨i.1, i.2⟩
        rw [← zD _ hi0, ← zD i.1 i.2]
        have := grp_row (Fs G) (hFsG G hG).1 q hq ((hFsG G hG).2.trans hGq.symm)
        simp only [hqi] at this; exact this
      refine ⟨⟨j, hj⟩, hx.trans hDi, ?_⟩
      rw [hcj]
      congr 1
      exact pairwise_eq_of_mem Nat.lt_irrefl (fun _ _ => Nat.lt_asymm) (hLp G hG) hLp' fun j' => by
        rw [hLm G hG hi0, hLm' j', hDi]
  ------------------------------------------------------------------ the payload: `r.val` itself at `r.n = 0`, else at `p - n`
  rw [Except.bind_eq_ok'] at h; obtain ⟨xk, hxk, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨alo, halo, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ahi, hahi, h⟩ := h
  have wpay : Vals.WF pay ∧ ∀ q (hq : q < N.toNat), n.toNat ≤ ps[q]?.getD 0 →
      ∃ hm : q < m.toNat, ∃ hj : ps[q]?.getD 0 - n.toNat < r.n.toNat, pay.row ⟨q, hm⟩ = r.val.row ⟨_, hj⟩ := by
    split at hpay
    · rename_i hr0
      cases hpay
      have := congrArg USize.toNat hr0; simp only [USize.toNat_zero] at this
      exact ⟨wr.2, fun q hq hnq => absurd (hpsN q hq) (by omega)⟩
    rw [Except.bind_eq_ok'] at hpay; obtain ⟨mx, hmx, hpay⟩ := hpay
    rw [Except.bind_eq_ok'] at hpay; obtain ⟨y, hy, hpay⟩ := hpay
    cases hpay
    refine ⟨Vals.gather_wf hy wr.2, fun q hq hnq => ?_⟩
    have hs63 : ps[q]?.getD 0 - n.toNat < 2 ^ 63 := by have := hpsN q hq; omega
    have hmxw : (raw .i64 N mx)[q]?.getD 0 = (ps[q]?.getD 0 - n.toNat).toUInt64 := by
      -- one `kscan`: `p + (0 - n)`, then `max` with `0` (`colMap_chain`)
      obtain ⟨-, -, -, hr⟩ := colMap_chain hmx
      obtain ⟨x', y', v, W, hx, hy', hv, hW, ho⟩ := hr q hq
      cases hx; cases hy'; cases hv
      rw [ho, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1)]
      simp only [chain, List.foldlM, Op.eval, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hW
      rw [hpw q hq, hnU, neg_add_word, ← UInt64.ofNat_sub hnq] at hW
      rw [← hW]; split
      · rfl
      · rename_i hc
        have z0 : (0 : UInt64).toInt64.toInt = 0 := rfl
        change ¬ (0 : UInt64).toInt64 < (ps[q]?.getD 0 - n.toNat).toUInt64.toInt64 at hc
        rw [Int64.lt_iff_toInt_lt, z0, toInt64_toInt_nat hs63] at hc
        have h0 : ps[q]?.getD 0 - n.toNat = 0 := by omega
        rw [h0]; rfl
    obtain ⟨i, hi, e⟩ := ValsB.gather_row r.val hy ⟨q, hq⟩
    simp only at hi
    rw [hmxw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hi
    exact ⟨hq, by omega, by rw [e]; congr 1; exact Fin.ext hi.symm⟩
  -- the cell of a kept group `G` is `[Fs G + cDN G, Fs G + cntN G)` clamped to the payload's `m` rows
  refine ⟨_, h, ⟨Vals.gather_wf hxk wD, trivial, trivial, fun j _ => ?_, wpay.1, ColB.valid_gathered (o := false) halo,
    ColB.valid_gathered (o := false) hahi⟩, key pay wpay.2 hxk halo hahi⟩
  obtain ⟨hG, -⟩ := hselj j.1 j.2
  have wl := hgat halo hlow j.1 j.2; have wh := hgat hahi hhiw j.1 j.2
  generalize ((raw .i64 M sel)[j.1]?.getD 0).toNat = G at hG wl wh
  have hcN' := hcN G hG; have hle' := hle G
  simp only [ColB.get, Arr.get_i64]; rw [wl, wh, toInt64_toInt_nat (by omega), toInt64_toInt_nat (by omega)]
  omega


/-- **`lam D R` denotes `Λ(R)` on the keys `D`, each cell in `R`'s order codes**: `a` of `D` to the list `ys` of its
images under `R`, each once and ascending by the codes `kasc` gives the rows `(a, b)` of `R` (strictly: no two
equal by stored bits). The codes order the images strictly (`keys_of_lexLe`, `ValsB.codes_of_row`), so two such
lists are one (`pairwise_eq_of_mem`), and `lam_canon`'s cell is one (`canon_sorted`). -/
theorem lamOf_holds {n : USize} {D : Vals A n} {R r : Tab A B} {T : Tab A (.arr B)} (hr : R.canon = .ok r)
    (h : Tab.lamOf D r = .ok T) (wD : Vals.WF D) (wr : r.WF) (wR : R.WF) (a : A.El) (ys : List B.El) :
    T.Holds a ys ↔ (∃ i, D.row i = a) ∧ (∀ b, b ∈ ys ↔ R.Holds a b) ∧
      ∀ es, ValsB.cols (A := .prod A B) (R.key, R.val) = .ok es →
        ∃ s : Fin ys.length → Fin R.n.toNat, (∀ u, R.key.row (s u) = a ∧ R.val.row (s u) = ys[u]) ∧
          ∀ u u' : Fin ys.length, u.1 < u'.1 → lexLe (ascKeys R.n es) (s u) (s u') = true ∧
            seenKey R.n es (s u) ≠ seenKey R.n es (s u') := by
  obtain ⟨U, hU, wU, hH⟩ := lamOf_canon h wD wr
  obtain ⟨es0, cs, hes0, hcs⟩ := canon_codes hr
  rw [canon_holds hU wU, hH]
  -- the strict order the codes put on the images of `a`
  have hsk : ∀ i j : Fin R.n.toNat, R.key.row i = R.key.row j → R.val.row i = R.val.row j →
      seenKey R.n es0 i = seenKey R.n es0 j := fun i j e1 e2 =>
    ValsB.codes_of_row (A := .prod A B) (R.key, R.val) _ wR hes0 hcs i j trivial trivial (Prod.ext e1 e2)
  have hks : ∀ i : Nat, seenKey R.n es0 i = (ascKeys R.n es0).map (·[i]?.getD 0) := fun i => by simp [seenKey]
  obtain ⟨lc, hlc⟩ : ∃ F : B.El → B.El → Prop, ∀ x y, F x y ↔ ∃ i j : Fin R.n.toNat, R.key.row i = a ∧
      R.val.row i = x ∧ R.key.row j = a ∧ R.val.row j = y ∧ lexLe (ascKeys R.n es0) i j = true ∧
      seenKey R.n es0 i ≠ seenKey R.n es0 j := ⟨_, fun _ _ => Iff.rfl⟩
  have lirr : ∀ x, ¬lc x x := fun x hx => by
    obtain ⟨i, j, h1, h2, h3, h4, -, hne⟩ := (hlc x x).1 hx
    exact hne (hsk i j (h1.trans h3.symm) (h2.trans h4.symm))
  have lasym : ∀ x y, lc x y → ¬lc y x := fun x y hxy hyx => by
    obtain ⟨i, j, h1, h2, h3, h4, hl, hne⟩ := (hlc x y).1 hxy
    obtain ⟨j', i', h1', h2', h3', h4', hl', -⟩ := (hlc y x).1 hyx
    have ei := hsk i i' (h1.trans h3'.symm) (h2.trans h4'.symm)
    have ej := hsk j' j (h1'.trans h3.symm) (h2'.trans h4.symm)
    rw [hks, hks] at ei ej
    have hji : lexLe (ascKeys R.n es0) j i = true :=
      lexLe_trans _ _ _ _ (lexLe_trans _ _ _ _ (lexLe_of_keys _ ej.symm) hl') (lexLe_of_keys _ ei.symm)
    exact hne (by rw [hks, hks]; exact keys_of_lexLe _ hl hji)
  -- a cell in canonical order satisfies the right-hand side, and every such list is ascending in `lc`
  have fwd : ∀ L : List Nat, L.Pairwise (· < ·) → (∀ j, j ∈ L ↔ ∃ hj : j < r.n.toNat, r.key.row ⟨j, hj⟩ = a) →
      let ys := L.map fun j => if hj : j < r.n.toNat then r.val.row ⟨j, hj⟩ else B.dflt
      (∀ b, b ∈ ys ↔ R.Holds a b) ∧ ∀ es, ValsB.cols (A := .prod A B) (R.key, R.val) = .ok es →
        ∃ s : Fin ys.length → Fin R.n.toNat, (∀ u, R.key.row (s u) = a ∧ R.val.row (s u) = ys[u]) ∧
          ∀ u u' : Fin ys.length, u.1 < u'.1 → lexLe (ascKeys R.n es) (s u) (s u') = true ∧
            seenKey R.n es (s u) ≠ seenKey R.n es (s u') := by
    intro L hLp hLm ys
    refine ⟨fun b => ?_, fun es hes => ?_⟩
    · rw [← canon_holds hr wR, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hj', e⟩ := (hLm j).1 hj
        exact ⟨⟨j, hj'⟩, e, by simp only [dif_pos hj']⟩
      · rintro ⟨j, e1, rfl⟩
        exact ⟨j.1, (hLm j.1).2 ⟨j.2, e1⟩, by simp only [dif_pos j.2]⟩
    · obtain ⟨sel, hrow, hord⟩ := canon_sorted hr hes
      have hLr : ∀ u (hu : u < L.length), L[u] < r.n.toNat := fun u hu => ((hLm _).1 (List.getElem_mem hu)).1
      have hlen : ys.length = L.length := List.length_map _
      refine ⟨fun u => sel ⟨L[u.1]'(by omega), hLr u.1 (by omega)⟩, fun u => ?_, fun u u' hu => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (hrow ⟨L[u.1]'(by omega), hLr u.1 (by omega)⟩)
        refine ⟨e1 ▸ ((hLm _).1 (List.getElem_mem _)).2, ?_⟩
        rw [← e2]; simp only [ys, Fin.getElem_fin, List.getElem_map, dif_pos (hLr u.1 (by omega))]
      · exact hord _ _ (List.pairwise_iff_getElem.1 hLp _ _ (by omega) (by omega) hu)
  have pw : ∀ ys : List B.El, (∀ es, ValsB.cols (A := .prod A B) (R.key, R.val) = .ok es →
      ∃ s : Fin ys.length → Fin R.n.toNat, (∀ u, R.key.row (s u) = a ∧ R.val.row (s u) = ys[u]) ∧
        ∀ u u' : Fin ys.length, u.1 < u'.1 → lexLe (ascKeys R.n es) (s u) (s u') = true ∧
          seenKey R.n es (s u) ≠ seenKey R.n es (s u')) → ys.Pairwise lc := fun ys hy => by
    obtain ⟨s, hs, hord⟩ := hy es0 hes0
    refine List.pairwise_iff_getElem.2 fun u u' hu hu' hlt => (hlc _ _).2 ?_
    obtain ⟨h1, h2⟩ := hs ⟨u, hu⟩; obtain ⟨h3, h4⟩ := hs ⟨u', hu'⟩
    exact ⟨_, _, h1, h2, h3, h4, hord ⟨u, hu⟩ ⟨u', hu'⟩ hlt⟩
  constructor
  · rintro ⟨hD, L, hLp, hLm, rfl⟩
    exact ⟨hD, fwd L hLp hLm⟩
  · rintro ⟨hD, hm, ho⟩
    obtain ⟨L, hLp, hLm⟩ := exists_range_filter r.n.toNat fun j hj => r.key.row ⟨j, hj⟩ = a
    obtain ⟨hm0, ho0⟩ := fwd L hLp hLm
    exact ⟨hD, L, hLp, hLm, pairwise_eq_of_mem lirr lasym (pw ys ho) (pw _ ho0) fun b => by rw [hm, hm0]⟩

/-- **`lam D R` denotes `lamDen R` on the keys `D`** (`Tm.lam`): two rows of one key whose codes ascend strictly
(`lexLe`, distinct `seenKey`) hold values ascending in `B.lt` (`Vals.lamLaw`, `kasc`'s order is `Obj.lt`), so
`lam_holds`'s cell is `B.lt`-ascending, and `lamDen`'s list is that cell (`pairwise_eq_of_mem`). -/
theorem lamOf_den {n : USize} {D : Vals A n} {R r : Tab A B} {T : Tab A (.arr B)} (hr : R.canon = .ok r)
    (h : Tab.lamOf D r = .ok T) (wD : Vals.WF D) (wr : r.WF) (wR : R.WF) (a : A.El) (ys : List B.El) :
    T.Holds a ys ↔ (∃ i, D.row i = a) ∧ Lang.lamDen R.Holds a ys := by
  obtain ⟨U, hU, wU, hH⟩ := lamOf_canon h wD wr
  obtain ⟨es0, cs0, hes0, hcs0⟩ := canon_codes hr
  have lirr : ∀ x, ¬B.lt x x := fun x => List.lt_irrefl _
  have lasym : ∀ x y, B.lt x y → ¬B.lt y x := fun _ _ => List.lt_asymm
  have up : ∀ ys : List B.El, (∀ es, ValsB.cols (A := .prod A B) (R.key, R.val) = .ok es →
      ∃ s : Fin ys.length → Fin R.n.toNat, (∀ u, R.key.row (s u) = a ∧ R.val.row (s u) = ys[u]) ∧
        ∀ u u' : Fin ys.length, u.1 < u'.1 → lexLe (ascKeys R.n es) (s u) (s u') = true ∧
          seenKey R.n es (s u) ≠ seenKey R.n es (s u')) → ys.Pairwise B.lt := fun ys ho => by
    obtain ⟨s, hs, hord⟩ := ho es0 hes0
    refine List.pairwise_iff_getElem.2 fun u u' hu hu' hlt => ?_
    obtain ⟨h1, h2⟩ := hs ⟨u, hu⟩; obtain ⟨h3, h4⟩ := hs ⟨u', hu'⟩
    obtain ⟨hl, hne⟩ := hord ⟨u, hu⟩ ⟨u', hu'⟩ hlt
    have := Vals.lamLaw (A := A) (B := B) (R.key, R.val) wR hes0 hcs0 (s ⟨u, hu⟩) (s ⟨u', hu'⟩) (h1.trans h3.symm) hl hne
    simp only [Fin.getElem_fin] at h2 h4
    rw [← h2, ← h4]; exact this
  rw [lamOf_holds hr h wD wr wR]
  erw [Lang.lamDen_iff]
  constructor
  · rintro ⟨hD, hm, ho⟩; exact ⟨hD, up ys ho, hm⟩
  · rintro ⟨hD, hp, hm⟩
    obtain ⟨L, hLp, hLm⟩ := exists_range_filter r.n.toNat fun j hj => r.key.row ⟨j, hj⟩ = a
    have hT0 := (canon_holds hU wU _ _).2 ((hH _ _).2 ⟨hD, L, hLp, hLm, rfl⟩)
    obtain ⟨-, hm0, ho0⟩ := (lamOf_holds hr h wD wr wR a _).1 hT0
    rw [pairwise_eq_of_mem lirr lasym hp (up _ ho0) fun b => by rw [hm, hm0]]
    exact (lamOf_holds hr h wD wr wR a _).1 hT0

/-- **`lam D R` denotes `lamDen R` on the keys `D`**: `lamOf_den` at `canon R`. -/
theorem lam_den {n : USize} {D : Vals A n} {R : Tab A B} {T : Tab A (.arr B)} (h : Tab.lam D R = .ok T)
    (wD : Vals.WF D) (wR : R.WF) (a : A.El) (ys : List B.El) :
    T.Holds a ys ↔ (∃ i, D.row i = a) ∧ Lang.lamDen R.Holds a ys := by
  simp only [Tab.lam, bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨r, hr, h⟩ := h
  exact lamOf_den hr h wD (canon_wf hr wR) wR a ys

/-- `setify X` unfolded: `lamOf` of `mem X`, which denotes `Λ(∋)` on the arrays `X` (`lam_den` of `mem_holds`), its
cells ascending, read at `P(B)`. -/
theorem setify_parts {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.set B)} (h : Tab.setify X = .ok T)
    (hw : Vals.WF X) : ∃ G u k m lo hi f, Tab.mem X = .ok G ∧ Tab.lamOf X G = .ok ⟨u, k, ⟨m, lo, hi, f⟩⟩ ∧
      T = ⟨u, k, ⟨m, lo, hi, f⟩⟩ ∧
      (∀ xs ys, (⟨u, k, ⟨m, lo, hi, f⟩⟩ : Tab (.arr B) (.arr B)).Holds xs ys ↔
        (∃ i, X.row i = xs) ∧ Lang.lamDen (fun xs b => b ∈ xs : _root_.Rel (Obj.El (.arr B)) (Obj.El B)) xs ys) ∧
      ∀ i, (sliceRows lo hi i (ValsB.row f)).Pairwise B.lt := by
  unfold Tab.setify at h; simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨G, hG, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨u, k, ⟨m, lo, hi, f⟩⟩, hS, h⟩ := h
  cases h
  obtain ⟨U, hU, wU⟩ := mem_canonical hG hw
  have hl : ∀ xs ys, (⟨u, k, ⟨m, lo, hi, f⟩⟩ : Tab (.arr B) (.arr B)).Holds xs ys ↔
      (∃ i, X.row i = xs) ∧ Lang.lamDen (fun xs b => b ∈ xs : _root_.Rel (Obj.El (.arr B)) (Obj.El B)) xs ys := by
    intro xs ys
    rw [lamOf_den hU hS hw (mem_wf hG hw) wU]
    erw [Lang.lamDen_iff, Lang.lamDen_iff]
    have hm' : (∃ i, X.row i = xs) → ∀ b, U.Holds xs b ↔ b ∈ xs := fun hX b =>
      (canon_holds hU wU xs b).symm.trans ((mem_holds hG hw xs b).trans (and_iff_right hX))
    constructor
    · rintro ⟨hX, hp, hm⟩
      exact ⟨hX, hp, fun b => (hm b).trans (hm' hX b)⟩
    · rintro ⟨hX, hp, hm⟩
      exact ⟨hX, hp, fun b => (hm b).trans (hm' hX b).symm⟩
  exact ⟨G, u, k, m, lo, hi, f, hG, hS, rfl, hl, fun i => ((Lang.lamDen_iff _ _ _).1 ((hl _ _).1 ⟨i, rfl, rfl⟩).2).1⟩

/-- **`setify X` denotes `Λ(∋)` on the arrays `X`** (`rowDens`'s `setify`, `lamDen memDen ≫ elemsDen°`): each array
to the set of its members. -/
theorem setify_den {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.set B)} (h : Tab.setify X = .ok T)
    (hw : Vals.WF X) (xs : List B.El) (s : (Obj.set B).El) :
    T.Holds xs s ↔ (∃ i, X.row i = xs) ∧
      Relation.Comp (Lang.lamDen (fun xs b => b ∈ xs : _root_.Rel (Obj.El (.arr B)) (Obj.El B))) (flip Lang.elemsDen) xs s := by
  obtain ⟨G, u, k, m, lo, hi, f, -, -, rfl, hl, hasc⟩ := setify_parts h hw
  have hr : ∀ i, Obj.elems (Obj.setRd B (sliceRows lo hi i (ValsB.row f))) = sliceRows lo hi i (ValsB.row f) :=
    fun i => by rw [Obj.setRd_of_pairwise (hasc i), Obj.elems_setOf]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨hX, hL⟩ := (hl _ _).1 ⟨i, rfl, rfl⟩
    exact ⟨hX, _, hL, (hr i).symm⟩
  · rintro ⟨hX, l, hL, e⟩
    obtain ⟨i, e1, e2⟩ := (hl xs l).2 ⟨hX, hL⟩
    exact ⟨i, e1, Obj.elems_inj ((hr i).trans (e2.trans e))⟩

/-- **`elems X` keeps `Tab.WF`**: the `.arr` clause of `WFOn` is the first four conjuncts of the `.set` one. -/
theorem elems_wf {n : USize} {X : Vals (.set B) n} {t : Tab (.set B) (.arr B)} (h : Tab.elems X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  obtain ⟨m, lo, hi, f⟩ := X
  cases h
  exact ⟨hX, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.2⟩

/-- **`elems X` denotes `elemsDen` on `X`** (`rowDens`): on a `Vals.WF` set column a row's set is `Obj.setOf` of its
slice (the ascending clause of `WFOn`), whose list is the slice the `.arr` reading gives (`row_set`). -/
theorem elems_holds {n : USize} {X : Vals (.set B) n} {T : Tab (.set B) (.arr B)} (h : Tab.elems X = .ok T)
    (hX : Vals.WF X) (s : (Obj.set B).El) (l : List B.El) : T.Holds s l ↔ (∃ i, X.row i = s) ∧ l = Obj.elems s := by
  obtain ⟨m, lo, hi, f⟩ := X
  cases h
  have hr : ∀ i, Obj.elems (Obj.setRd B (sliceRows lo hi i (ValsB.row f))) = sliceRows lo hi i (ValsB.row f) :=
    fun i => by rw [Obj.setRd_of_pairwise (hX.2.2.2.2.1 i trivial), Obj.elems_setOf]
  simp only [Tab.Holds, ValsB.row]
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact ⟨⟨i, rfl⟩, (hr i).symm⟩
  · rintro ⟨⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl, (hr i).symm⟩

theorem nonEmptyToList_wf {n : USize} {X : Vals (.nonEmpty B) n} {T : Tab (.nonEmpty B) (.arr B)}
    (h : Tab.nonEmptyToList X = .ok T) (hX : Vals.WF X) : T.WF := by
  obtain ⟨m, lo, hi, f⟩ := X
  cases h
  exact ⟨hX, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.2⟩

theorem nonEmptyToList_holds {n : USize} {X : Vals (.nonEmpty B) n} {T : Tab (.nonEmpty B) (.arr B)}
    (h : Tab.nonEmptyToList X = .ok T) (hX : Vals.WF X) (xs : (Obj.nonEmpty B).El) (ys : List B.El) :
    T.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ ys = xs.val := by
  obtain ⟨m, lo, hi, f⟩ := X
  cases h
  have hr (i : Fin n.toNat) : (Obj.nonEmptyRd B (sliceRows lo hi i (ValsB.row f))).val =
      sliceRows lo hi i (ValsB.row f) := by
    unfold Obj.nonEmptyRd
    rw [dif_pos (hX.2.2.2.2.1 i trivial)]
  simp only [Tab.Holds, ValsB.row]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨⟨i, rfl⟩, (hr i).symm⟩
  · rintro ⟨⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl, (hr i).symm⟩

/-- `bagify X` unfolded: `lamOf` of `canon (memAt X)`, the offset then dropped from the payload. -/
theorem bagify_parts {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.bag B)} (h : Tab.bagify X = .ok T) :
    ∃ t r u k m lo hi f, Tab.memAt X = .ok t ∧ t.canon = .ok r ∧
      Tab.lamOf X r = .ok (⟨u, k, ⟨m, lo, hi, f⟩⟩ : Tab (.arr B) (.arr (.prod B .long))) ∧ T = ⟨u, k, ⟨m, lo, hi, f.1⟩⟩ := by
  unfold Tab.bagify at h; simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨r, hr, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨u, k, ⟨m, lo, hi, f⟩⟩, hS, h⟩ := h
  exact ⟨t, r, u, k, m, lo, hi, f, ht, hr, hS, (Except.ok.inj h).symm⟩

/-- A `Λ(memAt X)` cell of an array `xs` of `X` holds the members `(xs[k], k)`, each once (`k` below `2^64`), so its
first components are `xs` reordered. -/
theorem memAt_perm {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.prod B .long)} (ht : Tab.memAt X = .ok t)
    (hX : Vals.WF X) (xs : List B.El) (ys : List (Obj.prod B .long).El) (hx : ∃ i, X.row i = xs)
    (ho : Lang.lamDen t.Holds xs ys) : (ys.map Prod.fst).Perm xs := by
  obtain ⟨hp, hm⟩ := (Lang.lamDen_iff _ _ _).1 ho
  have hL : ∀ p, p ∈ ys ↔ p ∈ List.ofFn fun k : Fin xs.length => (xs[k], Int64.ofNat k.1) := fun p => by
    rw [hm, memAt_holds ht hX, List.mem_ofFn]
    exact ⟨fun ⟨_, k, e⟩ => ⟨k, e.symm⟩, fun ⟨k, e⟩ => ⟨hx, k, e.symm⟩⟩
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨m, lo, hi, f⟩ := X
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hlen : (ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i).length < 2 ^ 64 := by
    have := List.length_filterMap_le (fun j : Fin m.toNat => if (ColB.get lo i).toInt ≤ (j.1 : Int) ∧
      (j.1 : Int) < (ColB.get hi i).toInt then some (ValsB.row f j) else none) (List.finRange m.toNat)
    rw [List.length_finRange] at this
    have := m.toNat_lt_size; simp only [ValsB.row, sliceRows]; omega
  have hnL : (List.ofFn fun k : Fin (ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i).length =>
      ((ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i)[k], Int64.ofNat k.1)).Nodup :=
    List.nodup_ofFn.2 fun a b e => Fin.ext (by
      have := congrArg (fun z : Obj.El (.prod B .long) => z.2.toBitVec.toNat) e
      simp at this; omega)
  have hny : ys.Nodup := hp.imp fun {a b} (h : (Obj.prod B .long).lt a b) => by rintro rfl; exact List.lt_irrefl _ h
  have e2 : (List.ofFn fun k : Fin (ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i).length =>
      ((ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i)[k], Int64.ofNat k.1)).map Prod.fst =
      ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i := by
    rw [List.map_ofFn]; exact List.ofFn_getElem
  rw [← e2]; exact ((List.perm_ext_iff_of_nodup hny hnL).2 hL).map _

/-- **`bagify X` denotes `bagifyDen` on `X`**: each array to the bag of its elements, the cell of `Λ(memAt X)` read
without its offsets (`memAt_perm`), which exists as `memAt X` is finite and key-injective (`lamDen_total`). -/
theorem bagify_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.bag B)}
    (h : Tab.bagify X = .ok T) (hX : Vals.WF X) (xs : List B.El) (b : (Obj.bag B).El) :
    T.Holds xs b ↔ (∃ i, X.row i = xs) ∧ b = (xs : Multiset B.El) := by
  obtain ⟨t, r, u, k, m, lo, hi, f, ht, hr, hS, rfl⟩ := bagify_parts h
  have wt := memAt_wf ht hX
  have hl := lamOf_den hr hS hX (canon_wf hr wt) wt
  have hv : ∀ j, sliceRows lo hi j (ValsB.row f.1) = (sliceRows lo hi j (ValsB.row f)).map Prod.fst := fun j => by
    rw [sliceRows_map]; rfl
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨hx, ho⟩ := (hl _ _).1 ⟨j, rfl, rfl⟩
    refine ⟨hx, ?_⟩
    show Multiset.ofList (sliceRows lo hi j (ValsB.row f.1)) = _
    rw [hv]; exact Multiset.coe_eq_coe.2 (memAt_perm ht hX _ _ hx ho)
  · rintro ⟨hx, rfl⟩
    obtain ⟨ys, hys⟩ := Lang.lamDen_total t.Holds xs (List.ofFn fun k : Fin xs.length => (xs[k], Int64.ofNat k.1))
      (fun p hp => by
        obtain ⟨-, k, rfl⟩ := (memAt_holds ht hX xs p).1 hp
        exact List.mem_ofFn.2 ⟨k, rfl⟩)
      fun p q _ _ e => Obj.key_inj _ p q e
    obtain ⟨j, hj1, hj2⟩ := (hl xs ys).2 ⟨hx, hys⟩
    refine ⟨j, hj1, ?_⟩
    show Multiset.ofList (sliceRows lo hi j (ValsB.row f.1)) = _
    rw [hv, show sliceRows lo hi j (ValsB.row f) = ys from hj2]; exact Multiset.coe_eq_coe.2 (memAt_perm ht hX _ _ hx hys)

/-- The selected array column consists exactly of the source's non-empty cells. -/
private theorem toNonEmpty_parts {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.nonEmpty B)}
    (h : Tab.toNonEmpty X = .ok T) (hX : Vals.WF X) :
    ∃ k m lo hi f, T = ⟨k, ⟨m, lo, hi, f⟩, ⟨m, lo, hi, f⟩⟩ ∧
      Vals.WF (A := .arr B) (n := k) ⟨m, lo, hi, f⟩ ∧
      (∀ i : Fin k.toNat, sliceRows lo hi i (ValsB.row f) ≠ []) ∧
      ∀ xs : List B.El, (∃ i : Fin k.toNat, sliceRows lo hi i (ValsB.row f) = xs) ↔
        (∃ j, X.row j = xs) ∧ xs ≠ [] := by
  obtain ⟨m, lo, hi, f⟩ := X
  simp only [Tab.toNonEmpty] at h
  split at h
  · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h
  obtain ⟨lt, hlt, h⟩ := h
  rw [Except.bind_eq_ok'] at h
  obtain ⟨⟨k, sel⟩, hsel, h⟩ := h
  rw [Except.bind_eq_ok'] at h
  obtain ⟨⟨m', lo', hi', f'⟩, hg, h⟩ := h
  cases h
  obtain ⟨SN, EN, -, -, hrow, hkept, hcover⟩ :=
    cellSpan_where (fun i => hX.2.2.1 i trivial) hlt hsel (by omega) f
  have hpos (i : Fin n.toNat) : (ValsB.row (A := .arr B) ⟨m, lo, hi, f⟩ i ≠ []) ↔ SN i < EN i := by
    rw [hrow i]
    simp; omega
  have hread (i : Fin k.toNat) := ValsB.gather_row (A := .arr B) ⟨m, lo, hi, f⟩ hg i
  have hn (i : Fin k.toNat) : sliceRows lo' hi' i (ValsB.row f') ≠ [] := by
    obtain ⟨j, hj, hr⟩ := hread i
    change sliceRows lo' hi' i (ValsB.row f') = _ at hr
    rw [hr, hpos, ← hj]
    exact (hkept i i.isLt).2
  refine ⟨k, m', lo', hi', f', rfl, Vals.gather_wf hg hX, hn, fun xs => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, _, hr⟩ := hread i
    exact ⟨⟨j, hr.symm⟩, hn i⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    obtain ⟨i, hi, e⟩ := hcover j j.isLt ((hpos j).mp hj)
    obtain ⟨j', hj', hr⟩ := hread ⟨i, hi⟩
    obtain rfl : j' = j := Fin.ext (hj'.symm.trans e)
    exact ⟨⟨i, hi⟩, hr⟩

theorem toNonEmpty_wf {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.nonEmpty B)}
    (h : Tab.toNonEmpty X = .ok T) (hX : Vals.WF X) : T.WF := by
  obtain ⟨k, m, lo, hi, f, rfl, hY, hn, -⟩ := toNonEmpty_parts h hX
  exact ⟨hY, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, fun i _ => hn i, hY.2.2.2.2⟩

theorem toNonEmpty_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.nonEmpty B)}
    (h : Tab.toNonEmpty X = .ok T) (hX : Vals.WF X) (xs : List B.El) (ys : (Obj.nonEmpty B).El) :
    T.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ xs = ys.val := by
  obtain ⟨k, m, lo, hi, f, rfl, -, hn, hs⟩ := toNonEmpty_parts h hX
  have hr (i : Fin k.toNat) : (Obj.nonEmptyRd B (sliceRows lo hi i (ValsB.row f))).val =
      sliceRows lo hi i (ValsB.row f) := by
    unfold Obj.nonEmptyRd
    rw [dif_pos (hn i)]
  simp only [Tab.Holds, ValsB.row]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨((hs _).1 ⟨i, rfl⟩).1, (hr i).symm⟩
  · rintro ⟨hrow, rfl⟩
    obtain ⟨i, hi⟩ := (hs _).2 ⟨hrow, ys.property⟩
    exact ⟨i, hi, Subtype.ext ((hr i).trans hi)⟩

/-- **`tau X` denotes `τ` on `X`** (`rowDens`: `Y = [a]`): `lam_den` of `idU_holds`, the one list of
`A.lt`-ascending elements `{a}` being `[a]` (`pairwise_eq_of_mem`). -/
theorem tau_den {A : Obj} {n : USize} {X : Vals A n} {T : Tab A (.arr A)} (h : Tab.tau X = .ok T)
    (wX : Vals.WF X) (a : A.El) (ys : List A.El) : T.Holds a ys ↔ (∃ i, X.row i = a) ∧ ys = [a] := by
  unfold Tab.tau at h; simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨I, hI, h⟩ := h
  rw [lam_den h wX (idU_wf hI wX)]
  erw [Lang.lamDen_iff]
  have lirr : ∀ x, ¬A.lt x x := fun x => List.lt_irrefl _
  have lasym : ∀ x y, A.lt x y → ¬A.lt y x := fun _ _ => List.lt_asymm
  constructor
  · rintro ⟨hX, hp, hm⟩
    refine ⟨hX, pairwise_eq_of_mem lirr lasym hp (List.pairwise_singleton _ _) fun b => (hm b).trans ?_⟩
    rw [idU_holds hI wX, List.mem_singleton]; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hX⟩⟩
  · rintro ⟨hX, rfl⟩
    refine ⟨hX, List.pairwise_singleton _ _, fun b => ?_⟩
    rw [idU_holds hI wX, List.mem_singleton]; exact ⟨fun h => ⟨h.symm, hX⟩, fun h => h.1.symm⟩

end Tab

end Rel

namespace Rel
open  Rel.Kernel Rel.Verify Enc

namespace Tab

/-- **The test `q` agrees with `TQ` on the diagonal of the pairs it is given** (`D.val`): the one hypothesis on a test
`Q` of `est`, `front`, `thinL`, `merge`, which read `Q` only at `p Q p`. -/
def QDiag {k : Obj} (q : Tab k k → Except String (Tab k k)) (TQ : k.El → k.El → Prop) : Prop :=
  ∀ D T, D.WF → q D = .ok T → ∀ p, (∃ i, D.val.row i = p) → (T.Holds p p ↔ TQ p p)

/-- **`diag q D` denotes the rows `p` of a coreflexive `D` with `TQ p p`**, `q` agreeing with `TQ` there. -/
theorem diag_holds {k : Obj} {q : Tab k k → Except String (Tab k k)} {TQ : k.El → k.El → Prop} (hq : QDiag q TQ)
    (hqw : ∀ D t, q D = .ok t → D.WF → t.WF)
    {D Δ : Tab k k} (hD : ∀ p p', D.Holds p p' → p = p') (wD : D.WF) (h : diag q D = .ok Δ) (p p' : k.El) :
    Δ.Holds p p' ↔ p = p' ∧ D.Holds p p ∧ TQ p p := by
  unfold diag at h; simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Q, hQ, h⟩ := h
  rw [inter_holds h (hqw _ _ hQ wD) wD]
  constructor
  · rintro ⟨hqd, hd⟩
    obtain rfl := hD _ _ hd
    obtain ⟨i, -, hv⟩ := id hd
    exact ⟨rfl, hd, (hq _ _ wD hQ p ⟨i, hv⟩).1 hqd⟩
  · rintro ⟨rfl, hd, t⟩
    obtain ⟨i, -, hv⟩ := id hd
    exact ⟨(hq _ _ wD hQ p ⟨i, hv⟩).2 t, hd⟩

end Tab

namespace Tab

/-- **`atIx X` denotes `atOn B i64`** (`Tab.atIx`): the cells `[SN, EN)` of the rows whose index word `kw` is a nonneg
`Int64` below `EN - SN` (`colMap .and` of the two tests, `whereCol`), each to the payload row `SN + kw`. -/
theorem atIx_holds {B : Obj} {n : USize} {X : Vals (.prod (.arr B) .long) n} {T : Tab (.prod (.arr B) .long) B}
    (h : Tab.atIx X = .ok T) (hX : Vals.WF X) (p : (Obj.prod (.arr B) .long).El) (x : B.El) :
    T.Holds p x ↔ (∃ i, X.row i = p) ∧ Lang.atOn B (.atom .i64) p x := by
  obtain ⟨⟨m, lo, up, f⟩, k⟩ := X
  dsimp only [Tab.atIx] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lt, hl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ge, hg, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hwh, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨V, hV, h⟩ := h
  obtain rfl := Except.ok.inj h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hw1, hb1, hrow⟩ := cellSpan_spec (fun i => hX.1.2.2.1 i trivial) hm63 f
  have hwl : ∀ i, EN i - SN i < 2 ^ 63 := fun i => by have := hb1 i; omega
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (EN i - SN i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw).2.2.2 i hi
    rw [(hw1 i hi).2, (hw1 i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es]; exact (UInt64.ofNat_sub (hb1 i).1).symm
  -- row `i` is kept exactly when its index word is a nonneg `Int64` below the cell's width
  have hcw : ∀ i < n.toNat, (raw .i64 n c)[i]?.getD 0 =
      if ((raw .i64 n k.enc)[i]?.getD 0).toNat < 2 ^ 63 ∧ ((raw .i64 n k.enc)[i]?.getD 0).toNat < EN i - SN i
      then 1 else 0 := fun i hi => by
    have e1 := (colMap_raw hl).2.2.2 i hi
    have e2 := (colMap_post hg).2 i hi
    have e3 := (colMap_raw hc).2.2.2 i hi
    rw [hww i hi] at e1
    generalize (raw .i64 n k.enc)[i]?.getD 0 = a0 at e1 e2 ⊢
    have el : Op.eval .lt a0 (EN i - SN i).toUInt64 =
        .ok (if decide (a0.toInt64 < (EN i - SN i).toUInt64.toInt64) = true then 1 else 0) := rfl
    have eg : Op.eval .le 0 a0 = .ok (if decide ((0 : UInt64).toInt64 ≤ a0.toInt64) = true then 1 else 0) := rfl
    have ea : ∀ u v : UInt64, Op.eval .and u v = .ok (u &&& v) := fun _ _ => rfl
    rw [el, Except.ok.injEq] at e1
    rw [eg, Except.ok.injEq] at e2
    rw [ea, Except.ok.injEq] at e3
    rw [← e3, ← e1, ← e2]
    have hA := Verify.toInt_toInt64 a0
    have hE := toInt64_toInt_nat (hwl i)
    have h0 : (0 : UInt64).toInt64.toInt = 0 := rfl
    simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, hE, h0]
    have h64 : a0.toNat < 2 ^ 64 := a0.toBitVec.isLt
    by_cases h1 : a0.toNat < 2 ^ 63
    all_goals simp only [h1, if_true, if_false] at hA
    all_goals repeat' split
    all_goals first | rfl | (exfalso; omega) | (trace_state; sorry)
  obtain ⟨kw, hkw⟩ : ∃ kw : Nat → UInt64, ∀ i, kw i = (raw .i64 n k.enc)[i]?.getD 0 := ⟨_, fun _ => rfl⟩
  have hcw' : ∀ i < n.toNat, (raw .i64 n c)[i]?.getD 0 =
      if (kw i).toNat < 2 ^ 63 ∧ (kw i).toNat < EN i - SN i then 1 else 0 := fun i hi => by rw [hkw, hcw i hi]
  have h2 : ∀ i < n.toNat, (raw .i64 n c)[i]?.getD 0 < 2 := fun i hi => by rw [hcw' i hi]; split <;> decide
  have hsz := whereCol_size hwh
  have hmem : ∀ y, (∃ j < M.toNat, ((raw .i64 M sel)[j]?.getD 0).toNat = y) ↔
      y < n.toNat ∧ (raw .i64 n c)[y]?.getD 0 ≠ 0 := fun y => by
    have hs : y ∈ ((raw .i64 M sel).toList.map UInt64.toNat) ↔
        y ∈ (List.range n.toNat).filter fun i => (raw .i64 n c)[i]?.getD 0 ≠ 0 := by rw [whereCol_spec hwh h2]
    rw [List.mem_iff_getElem] at hs
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.length_map,
      Array.length_toList, hsz, List.getElem_map, Array.getElem_toList] at hs
    rw [← hs]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [Array.getElem?_eq_getElem (by omega)]; rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [Array.getElem?_eq_getElem (by omega)]; rfl⟩
  have haw : ∀ i < n.toNat, (raw .i64 n a)[i]?.getD 0 = (SN i).toUInt64 + kw i := fun i hi => by
    have es := (colMap_raw ha).2.2.2 i hi
    rw [(hw1 i hi).1, ← hkw] at es; simp only [Op.eval, Except.ok.injEq] at es
    exact es.symm
  let g : Nat → B.El := fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt
  have hkv : ∀ i : Fin n.toNat, (ValsB.row (o := false) (A := .long) k i) = (kw i).toInt64 := fun i => by
    show ColB.get k i = _
    rw [ColB.get_i64 k (Arr.flat k _), hkw]
  have hJ : ∀ j : Fin M.toNat, ∃ i : Fin n.toNat, ((kw i).toNat < 2 ^ 63 ∧ (kw i).toNat < EN i - SN i) ∧
      ((raw .i64 M sel)[j.1]?.getD 0).toNat = i ∧
      K.row j = ValsB.row (o := false) (A := .prod (.arr B) .long) (⟨m, lo, up, f⟩, k) i ∧ V.row j = g (SN i + (kw i).toNat) := by
    intro j
    obtain ⟨i, hi, hKi⟩ := ValsB.gather_row _ hK j
    obtain ⟨hin, hx⟩ := (hmem i).1 ⟨j.1, j.2, hi⟩
    have c' : (kw i).toNat < 2 ^ 63 ∧ (kw i).toNat < EN i - SN i := by
      rw [hcw' i hin] at hx; split at hx <;> first | assumption | exact absurd rfl hx
    obtain ⟨i', hi', hVi⟩ := ValsB.gather_row _ hV j
    rw [(kgather_word hix ((colMap_closed (by lockstep) ha).2.2) j.1 j.2).2, hi, haw i i.2] at hi'
    have hb := hb1 i
    refine ⟨i, c', hi, hKi, hVi.trans ?_⟩
    have hS : SN i + (kw i).toNat < m.toNat := by omega
    have hsum : ((SN i).toUInt64 + kw i).toNat = SN i + (kw i).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsum] at hi'
    simp only [g, dif_pos hS]; congr 1; exact Fin.ext hi'.symm
  have hel : ∀ i : Fin n.toNat, ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i =
      (List.range' (SN i) (EN i - SN i)).map g := hrow
  simp only [Tab.Holds, Lang.atOn_iff]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨i, c', -, hKi, hVi⟩ := hJ j
    rw [hKi, hVi]
    have hkn : (ValsB.row (o := false) (A := .long) k i).toInt = (kw i).toNat := by
      rw [hkv i]; exact toInt64_toInt c'.1
    refine ⟨⟨i, rfl⟩, ?_⟩
    show 0 ≤ (ValsB.row (o := false) (A := .long) k i).toInt ∧ Lang.atDen (ValsB.row (o := false) (A := .long) k i).toInt.toNat
      (ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i) (g (SN i + (kw i).toNat))
    rw [hkn, Int.toNat_natCast, hel i, Lang.atDen_iff]
    exact ⟨by omega, by simpa using c'.2, by simp⟩
  · rintro ⟨⟨i, rfl⟩, h0, hk⟩
    obtain ⟨hl, rfl⟩ := (Lang.atDen_iff _ _ _).1 hk
    have h0' : 0 ≤ (ValsB.row (o := false) (A := .long) k i).toInt := h0
    rw [hkv i] at h0'
    obtain ⟨h63, hkn'⟩ := toInt64_nonneg h0'
    have hk' : (ValsB.row (o := false) (A := .long) k i).toInt.toNat < (ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i).length := hl
    have hkn : (ValsB.row (o := false) (A := .long) k i).toInt.toNat = (kw i).toNat := by rw [hkv i, hkn']; simp
    have hP : (kw i).toNat < 2 ^ 63 ∧ (kw i).toNat < EN i - SN i := by
      refine ⟨h63, ?_⟩; rw [hkn, hel i] at hk'; simpa using hk'
    obtain ⟨j, hj, hji⟩ := (hmem i).2 ⟨i.2, by rw [hcw' i i.2, if_pos hP]; decide⟩
    obtain ⟨i', hP', hi', hKi, hVi⟩ := hJ ⟨j, hj⟩
    have e' : i' = i := Fin.ext (by rw [← hi', hji])
    subst e'
    refine ⟨⟨j, hj⟩, hKi, hVi.trans ?_⟩
    change g (SN i' + (kw i').toNat) =
      (ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i')[(ValsB.row (o := false) (A := .long) k i').toInt.toNat]'hk'
    rw [List.getElem_of_eq (hel i') hk', List.getElem_map, List.getElem_range', Nat.one_mul, hkn]

/-- **The row `at` on the pairs `X`** denotes `atOn`: `atIx_holds` at the `i64` index, no row at another object. -/
theorem atRow_den {B N : Obj} {n : USize} {X : Vals (.prod (.arr B) N) n} {T : Tab (.prod (.arr B) N) B}
    (h : Tab.atRow X = .ok T) (hX : Vals.WF X) (p : (Obj.prod (.arr B) N).El) (x : B.El) :
    T.Holds p x ↔ (∃ i, X.row i = p) ∧ Lang.atOn B N p x := by
  cases N
  case atom a => cases a <;> first | exact atIx_holds h hX p x | simp [Tab.atRow] at h
  all_goals simp [Tab.atRow] at h

end Tab

end Rel

namespace Rel
open  Rel.Kernel Rel.Verify Enc

namespace Tab

/-- Rows pairwise distinct as values make `toList` duplicate-free. -/
theorem toList_nodup {k v : Obj} {R : Tab k v}
    (h : ∀ j j' : Fin R.n.toNat, j ≠ j' → (R.key.row j, R.val.row j) ≠ (R.key.row j', R.val.row j')) :
    R.toList.Nodup := by
  unfold Tab.toList; rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact h _ _ fun e => Nat.ne_of_lt hij (congrArg Fin.val e)

/-- **`pack` keeps the row count and every row**, in order (`ValsB.pack_row`). -/
theorem pack_toList {k v : Obj} {R R' : Tab k v} (h : R.pack = .ok R') (wR : R.WF) :
    R'.n = R.n ∧ R'.toList = R.toList := by
  simp only [Tab.pack, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨kk, hk, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨vv, hv, h⟩ := h
  cases h
  exact ⟨rfl, by simp only [Tab.toList, fun i => ValsB.pack_row _ hk wR.1 (fun _ _ => trivial) i trivial, fun i => ValsB.pack_row _ hv wR.2 (fun _ _ => trivial) i trivial]⟩

/-- **`R ∪ S`'s rows are distinct**: it is `canon` of the concatenation (`union_sorted`, `canon_distinct`). -/
theorem union_nodup {k v : Obj} {R S U : Tab k v} (h : R.union S = .ok U) (hR : R.WF) (hS : S.WF) :
    U.toList.Nodup := by
  obtain ⟨C, hC, hc⟩ := union_sorted h
  exact toList_nodup fun _ _ hjj => canon_distinct hc (concat_wf hC hR hS) hjj

/-- **A chain step that keeps the row count keeps the relation**: `X` inside `Y`, both duplicate-free and of one
    row count, so `Y` inside `X` (`nodup_length_eq_iff` on their rows). -/
theorem holds_of_n {k v : Obj} {X Y : Tab k v} (dX : X.toList.Nodup) (dY : Y.toList.Nodup)
    (hXY : ∀ a b, X.Holds a b → Y.Holds a b) (hn : X.n = Y.n) : ∀ a b, Y.Holds a b → X.Holds a b := by
  classical
  have e := (nodup_length_eq_iff dX dY fun p hp => (holds_iff_mem_toList Y p.1 p.2).1
    (hXY _ _ ((holds_iff_mem_toList X p.1 p.2).2 hp))).1 (by simp [Tab.toList, hn])
  exact fun a b hb => (holds_iff_mem_toList X a b).2 (e ((holds_iff_mem_toList Y a b).1 hb))

/-- **The round invariant of `Tab.fixOn`**: an `I` that every round keeps (`hI`: from `X`, `step X` then `pack`)
    holds of the answer's round, whose `pack`ed state is the answer with the row count of the state before it. -/
theorem fixOn_inv {σ : Type} {size : σ → USize} {pack : σ → Except String σ} {out : String}
    {step : σ → Except String σ} (I : σ → Prop)
    (hI : ∀ X Y Y', I X → step X = .ok Y → pack Y = .ok Y' → I Y') :
    ∀ n X T, I X → Tab.fixOn size pack out step n X = .ok T →
      ∃ X' Y, I X' ∧ step X' = .ok Y ∧ pack Y = .ok T ∧ size T = size X' := by
  intro n
  induction n with
  | zero => intro X T _ h; simp [Tab.fixOn] at h
  | succ n ih =>
    intro X T hX h
    simp only [Tab.fixOn, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨Y', hY', h⟩ := h
    rw [Except.bind_eq_ok'] at hY'; obtain ⟨Y, hY, hp⟩ := hY'
    split at h
    · rename_i e; cases h; exact ⟨X, Y, hX, hY, hp, beq_iff_eq.1 e⟩
    · exact ih Y' T (hI X Y Y' hX hY hp) h

end Tab

end Rel
