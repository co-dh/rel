module

public import Rel.Run.Canon
public import Rel.KernelSpec.KSeen
public import Rel.Run.Tree
public import Rel.Run.Order

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of `Vals.nub`, `Tab.canon`, `Tab.ran` and `Tab.dom` (`Rel/Run/Canon.lean`), from the five kernels' laws:
`asc_perm` (the sorted columns are the input's through a permutation), `kseen_ok` with `firsts_spec` (the first row of
each group, and every row's group), `raw_kgather` (a gathered word is the source's word at the index) and the closure
law `wordsFoR_closed` (a kernel's answer reads back as the words it wrote). `Arr.get_eq_of_raw` carries a word law to
the elements, and `ValsB.gather_row` to the rows. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- `Obj.optOf` undoes `Obj.optEl`: a band row read as `a + b` and back is the row. -/
theorem Obj.optOf_optEl {a b : Obj} {t : QAtomicType} (h : Obj.band a b = some t) (v : Option (El t)) :
    Obj.optOf h (Obj.optEl h v) = v := by
  obtain ⟨rfl, rfl⟩ := Obj.band_some h
  unfold Obj.optOf Obj.optEl; generalize Obj.band_some h = p; obtain ⟨p1, p2⟩ := p; cases v <;> rfl

/-- `Opt.get` at an atom type: `none` at a null, else `Arr.get`'s reading of the payload. -/
theorem Opt.get_ne {t : QAtomicType} {n : USize} (x : Opt t n) (i : Fin n.toNat) (h : t ≠ .general) :
    x.get i = if x.isNul i then none else
      some (((Enc.get t n x.enc i).bind fun a => Dep.Carrier.of? t a).getD default) := by
  cases t <;> first | exact absurd rfl h | rfl

/-- **Equal atoms of the words, equal elements**: two `Arr`s of one type in a column every kernel reads (`foR`, or `pos`
at `i64`) whose raw words `a` at `i` and `b` at `j` read as one atom (`atomOfBits`, given the `u1` bound every `Arr`
keeps) hold one element there. What lifts a kernel's word law to `Arr.get`, at every type, equal words being the
special case and `Arr.get_raw_foR` the `i64` reading. -/
theorem Arr.get_eq_of_raw {t : QAtomicType} {n m : USize} (x : Arr t n) (y : Arr t m) (hx : Kernel.Enc.Valid n x.enc)
    (hy : Kernel.Enc.Valid m y.enc) (i : Fin n.toNat) (j : Fin m.toNat)
    (h : ∀ (hg : t ≠ .general) a b, (Enc.raw .i64 n x.enc)[i.1]? = some a → (Enc.raw .i64 m y.enc)[j.1]? = some b →
      (t = .u1 → a < 2 ∧ b < 2) → Column.atomOfBits t a hg = Column.atomOfBits t b hg) : x.get i = y.get j := by
  have hg : t ≠ .general := by
    rintro rfl; have hw := x.wf
    cases hc : x.enc <;> (rw [hc] at hw hx; simp only [Enc.WF, Kernel.Enc.Valid] at hw hx) <;> exact absurd hw.1 (by decide)
  obtain ⟨a, ha, hua, ex⟩ := Arr.get_raw_atom x hg i
  obtain ⟨b, hb, hub, ey⟩ := Arr.get_raw_atom y hg j
  rw [ex, ey, h hg a b ha hb fun hu => ⟨hua hu, hub hu⟩]

/-- An `Opt` over the payload of a column with no null holds `some` of its element at every row: after `Opt.ofArr`, or
before `Opt.toArr`. -/
theorem Opt.get_of_enc {t : QAtomicType} {n : USize} {x : Arr t n} {y : Opt t n} (he : y.enc = x.enc)
    (i : Fin n.toNat) : y.get i = some (x.get i) := by
  have hn : y.isNul i = false := (Opt.isNul_eq_false _ i).2 (he ▸ foRNuls_plain x.wf x.plain i.2)
  by_cases hg : t = .general
  · subst hg
    simp only [Opt.get, hn, Bool.false_eq_true, if_false]
  · rw [Opt.get_ne _ i hg, hn, Arr.get_ne x i hg, he]; rfl

/-- `Opt.get_of_enc` at `Opt.ofArr`'s answer. -/
theorem Opt.get_ofArr {t : QAtomicType} {n : USize} {x : Arr t n} {y : Opt t n} {w : String}
    (h : Opt.ofArr x w = .ok y) (i : Fin n.toNat) : y.get i = some (x.get i) :=
  Opt.get_of_enc (Opt.ofEnc_enc h) i

/-- **`Arr.get_eq_of_raw` with nulls**: two `Opt`s whose rows `i`, `j` carry one null flag (`foRNuls`) and, off a null,
words that read as one atom hold one element there, `none` at a null. -/
theorem Opt.get_eq_of_raw {t : QAtomicType} {n m : USize} (x : Opt t n) (y : Opt t m) (i : Fin n.toNat)
    (j : Fin m.toNat) (hf : (foRNuls n x.enc)[i.1]? = (foRNuls m y.enc)[j.1]?)
    (h : (foRNuls n x.enc)[i.1]? = some 0 → ∀ (hg : t ≠ .general) a b, (Enc.raw .i64 n x.enc)[i.1]? = some a →
      (Enc.raw .i64 m y.enc)[j.1]? = some b → (t = .u1 → a < 2 ∧ b < 2) →
        Column.atomOfBits t a hg = Column.atomOfBits t b hg) : x.get i = y.get j := by
  have hg : t ≠ .general := by
    rintro rfl; have hw := x.wf
    cases hc : x.enc <;> rw [hc] at hw <;> simp [Enc.WF, QAtomicType.width] at hw
  rw [Opt.get_ne x i hg, Opt.get_ne y j hg]
  by_cases h0 : (foRNuls n x.enc)[i.1]? = some 0
  · rw [(Opt.isNul_eq_false x i).2 h0, (Opt.isNul_eq_false y j).2 (hf ▸ h0)]
    obtain ⟨a, ha, hua, ex⟩ := Enc.get_raw_atom x.wf hg i h0
    obtain ⟨b, hb, hub, ey⟩ := Enc.get_raw_atom y.wf hg j (hf ▸ h0)
    simp only [Bool.false_eq_true, if_false, ex, ey, h h0 hg a b ha hb fun hu => ⟨hua hu, hub hu⟩]
  · have h1 : x.isNul i = true := by
      cases hh : x.isNul i; · exact absurd ((Opt.isNul_eq_false x i).1 hh) h0
      rfl
    have h2 : y.isNul j = true := by
      cases hh : y.isNul j; · exact absurd (hf.trans ((Opt.isNul_eq_false y j).1 hh)) h0
      rfl
    simp only [h1, h2, if_true]

section
open Enc

/-- **`kscatter` under any `op`, on words**: the answer reads back as `scatterWords` of its arguments' words where `e`
holds no null; a null row's raw word is its block's top residual, not the word scattered there. -/
theorem kscatter_words {op : Op} {m n : USize} {ix e o : Enc} {fill : UInt64} (h : kscatter op m ix e n fill = .ok o)
    (hne : hasNul e = false) :
    (raw .i64 m ix).size = m.toNat ∧ (raw .i64 m e).size = m.toNat ∧
      scatterWords op (raw .i64 m ix) (raw .i64 m e) n.toNat fill = .ok (Enc.raw .i64 n o) := by
  unfold kscatter at h
  split at h; · cases h
  cases hi : foRWords "scatter: ix" m ix with
  | error s => simp [hi, bind, Except.bind] at h
  | ok is' =>
    cases he : foRWords "scatter: e" m e with
    | error s => simp [hi, he, bind, Except.bind] at h
    | ok es' =>
      obtain ⟨rfl, hisz⟩ := foRWords_raw _ _ _ _ hi
      obtain ⟨rfl, hesz⟩ := foRWords_raw _ _ _ _ he
      simp only [hi, he, hne, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
      cases hw : scatterWords op (raw .i64 m ix) (raw .i64 m e) n.toNat fill with
      | error s => exfalso; revert h; rw [hw]; split <;> (try split) <;> (try split) <;> simp_all
      | ok ws =>
        have h8 : USize.ofNat32 8 (by decide) = 8 := USize.toNat_inj.mp (by simp)
        have hs := scatterWords_size hw
        -- the `noNul` checks and the op's guard only fail; past them the answer is the words' encoding
        have ho : o = Coc.encode 8 (ws.foldl (init := .empty) fun acc w => Column.pushBits acc w 8) := by
          revert h; rw [hw, h8]; split <;> (try split) <;> (try split) <;> simp_all <;> exact Eq.symm
        obtain ⟨hxs, -, hxg⟩ := foldl_pushBits (fun v => v) 8 (by decide) ws.toList ByteArray.empty
        rw [Array.foldl_toList] at hxs hxg
        simp only [show ByteArray.empty.size = 0 from rfl, Nat.zero_add, Array.length_toList] at hxs hxg
        refine ⟨hisz, hesz, congrArg Except.ok ?_⟩
        have h88 : (8 : USize) = (8 : Nat).toUSize := rfl
        simp only [ho, Coc.encode]
        rw [h88, raw_encodeAt .i64 8 rfl (by decide) Column.lgEnc (by decide) _ n (by rw [hxs]; omega)]
        refine (Array.ext (by simp [hs]) fun i h1 _ => ?_).symm
        simp only [Array.getElem_map, Array.getElem_range]
        rw [Nat.mul_comm, hxg i (by simp at h1; omega), ofNat_toNat_mod64, Array.getElem_toList]

/-- **`colConst n w` is `n` words `w`.** -/
theorem colConst_raw {n : USize} {w : UInt64} {e : Enc} (h : colConst n w = .ok e) :
    raw .i64 n e = Array.replicate n.toNat w := by
  obtain ⟨-, -, hw⟩ := kscatter_words h rfl
  have h0 : (raw .i64 0 (.pos : Enc)).size = 0 := by simp [raw]
  unfold scatterWords at hw
  rw [h0] at hw
  exact (Except.ok.inj hw).symm

/-- **`colConst n w` read as booleans is `n` words `w % 2`** (`kscan`'s `seg`). -/
theorem colConst_u1 {n : USize} {w : UInt64} {e : Enc} (h : colConst n w = .ok e) :
    ∀ i < n.toNat, (raw .u1 n e)[i]?.getD 0 = UInt64.ofNat (w.toNat % 2) := by
  intro i hi
  obtain ⟨hfo, -⟩ := raw_scatter 0 .pos .pos n w e rfl h
  have he := colConst_raw h
  simp only [Coc.encode] at hfo
  generalize Coc.encodeAt _ _ _ _ _ = q at hfo; subst hfo
  have hu : raw .u1 n (.foR q.1 q.2 : Enc) = (Enc.raw .i64 n (.foR q.1 q.2 : Enc)).map fun w => UInt64.ofNat (w.toNat % 2) := by
    simp only [raw, QAtomicType.width, Array.map_map]
    refine Array.ext (by simp) fun j _ _ => ?_
    simp
  rw [hu, Array.getElem?_map, he, Array.getElem?_replicate, if_pos hi]; rfl
/-- **`colMap op n a b t s pre post` at any answer type `t`** is `wordsFoR` of its own words at a step `S` they fit
(`kscanStep`) and the least widths `wd` (`kscanFloor`); both arguments hold `n` words read at `s`, and word `i` of the
answer is `chain post` of `op` of `a`'s and `b`'s words `i` through `chain pre`, a boolean answer's cut to its bit. -/
theorem colMap_enc {op : Op} {t s : QAtomicType} {n : USize} {a b o : Enc} {pre post : List (Op × UInt64)}
    (h : colMap op n a b t s pre post = .ok o)
    (hs : kscanStream op [(n, a), (n, b)] pre post = false := by lockstep) (hn : op ≠ .null := by decide)
    (hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by nulfree) :
    (∃ S wd, StepFits (Enc.raw .i64 n o) .empty S t.unsigned ∧ o = wordsFoR (Enc.raw .i64 n o) .empty S t.unsigned t.forbidden wd) ∧ (raw s n a).size = n.toNat ∧ (raw s n b).size = n.toNat ∧ (Enc.raw .i64 n o).size = n.toNat ∧ ∀ i < n.toNat,
      ∃ x y v w, chain pre ((raw s n a)[i]?.getD 0) = .ok x ∧ chain pre ((raw s n b)[i]?.getD 0) = .ok y ∧
        op.eval x y = .ok v ∧ chain post v = .ok w ∧ (Enc.raw .i64 n o)[i]? = some (if t = .u1 then w % 2 else w) := by
  unfold colMap at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  unfold kscan at hr
  by_cases hd : kscanRefuses op n [(n, a), (n, b)] pre post = true
  · simp only [hd, ↓reduceIte] at hr; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure, segAll] at hr
  split at hr; · cases hr
  rename_i cs hc
  split at hr; · cases hr
  rename_i ca cs' ns
  obtain ⟨-, hns, ws', hcc, hcs⟩ := kscanCols_lock hs hF hc
  rw [if_neg hn] at hcs; simp only [List.take_zero, List.map_nil, List.length_nil, List.drop_zero, List.nil_append] at hcs
  cases hcs
  obtain ⟨hl, hP⟩ := mapM_chain (es := [a, b]) hcc
  rcases cs' with _ | ⟨cb, _ | ⟨_, _⟩⟩ <;> simp at hl
  obtain ⟨ha, -, hra⟩ := hP (a, ca) (by simp)
  obtain ⟨hb, -, hrb⟩ := hP (b, cb) (by simp)
  split at hr; · cases hr
  rename_i out₀ hf
  split at hr; · cases hr
  rename_i out hp
  split at hr; · cases hr
  rename_i w' ht
  split at hr; · cases hr
  rename_i nl hnl
  simp only [Except.ok.injEq] at hr
  subst hns
  have hfit := fun ws => kscanStep_fits (t := t) (seg := none) hc ws .empty
  simp only [ite_self] at hfit
  have ho : r.1 = wordsFoR (out.map fun v => if t = .u1 then v % 2 else v) .empty
      (kscanStep op t none [(n, a), (n, b)] pre post [ca, cb] (out.map fun v => if t = .u1 then v % 2 else v)) t.unsigned t.forbidden
      (kscanFloor op s n none [(n, a), (n, b)] pre post (false || t == .u1) (kscanStep op t none [(n, a), (n, b)] pre post [ca, cb]
        (out.map fun v => if t = .u1 then v % 2 else v))) := by
    rw [← hr]; simp
  rw [ho]; clear ho hr
  generalize kscanFloor op s n none [(n, a), (n, b)] pre post _ _ = wd
  obtain ⟨hos, hrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  obtain ⟨hps, hpr⟩ := chainAll_ok hp
  have hW : (out.map fun v => if t = .u1 then v % 2 else v).size = n.toNat := by simp [hps, hos]
  refine ⟨⟨kscanStep op t none [(n, a), (n, b)] pre post [ca, cb] (out.map fun v => if t = .u1 then v % 2 else v), wd,
    by rw [(wordsFoR_closed _ hW.symm _ t (hfit _) wd).2.1]; exact hfit _, by rw [(wordsFoR_closed _ hW.symm _ t (hfit _) wd).2.1]⟩,
    ha, hb, ?_, fun i hi => ?_⟩
  · rw [(wordsFoR_closed _ hW.symm _ t (hfit _) wd).2.1]; exact hW
  rw [(wordsFoR_closed _ hW.symm _ t (hfit _) wd).2.1]
  have hr := hrow i (by omega)
  rw [if_neg (fun hh => by simp [hi] at hh)] at hr
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind,
    Except.bind] at hr
  cases he : op.eval (ca[i]?.getD 0) (cb[i]?.getD 0) with
  | error e => rw [he] at hr; cases hr
  | ok v =>
    rw [he] at hr; simp only [pure, Except.pure, Except.ok.injEq] at hr
    have hq := hpr i (by omega)
    refine ⟨_, _, v, _, hra i hi, hrb i hi, he,
      by rw [hr]; simpa [Array.getElem?_eq_getElem (show i < out₀.size by omega)] using hq, ?_⟩
    simp [Array.getElem?_eq_getElem (show i < out.size by omega)]

/-- `colMap_enc` without the `Enc`: the arguments' sizes and the answer's words. -/
theorem colMap_chain {op : Op} {t s : QAtomicType} {n : USize} {a b o : Enc} {pre post : List (Op × UInt64)}
    (h : colMap op n a b t s pre post = .ok o)
    (hs : kscanStream op [(n, a), (n, b)] pre post = false := by lockstep) (hn : op ≠ .null := by decide)
    (hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by nulfree) :
    (raw s n a).size = n.toNat ∧ (raw s n b).size = n.toNat ∧ (Enc.raw .i64 n o).size = n.toNat ∧ ∀ i < n.toNat,
      ∃ x y v w, chain pre ((raw s n a)[i]?.getD 0) = .ok x ∧ chain pre ((raw s n b)[i]?.getD 0) = .ok y ∧
        op.eval x y = .ok v ∧ chain post v = .ok w ∧ (Enc.raw .i64 n o)[i]? = some (if t = .u1 then w % 2 else w) :=
  (colMap_enc h hs hn hF).2

/-- **`colMap op n a b t` at any answer type `t`**: word `i` is `op` of `a`'s and `b`'s words `i`, a boolean answer's
cut to its bit (`colMap_chain` at no chain; `colMap_raw` is the `i64` case with the argument sizes). -/
theorem colMap_get {op : Op} {t : QAtomicType} {n : USize} {a b o : Enc}
    (h : colMap op n a b t = .ok o) (hs : kscanStream op [(n, a), (n, b)] [] [] = false := by lockstep)
    (hn : op ≠ .null := by decide)
    (hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by nulfree) :
    (Enc.raw .i64 n o).size = n.toNat ∧ ∀ i < n.toNat, ∃ v,
      op.eval ((Enc.raw .i64 n a)[i]?.getD 0) ((Enc.raw .i64 n b)[i]?.getD 0) = .ok v ∧
      (Enc.raw .i64 n o)[i]? = some (if t = .u1 then v % 2 else v) := by
  obtain ⟨-, -, hso, hr⟩ := colMap_chain h hs hn hF
  refine ⟨hso, fun i hi => ?_⟩
  obtain ⟨x, y, v, w, hx, hy, hv, hw, ho⟩ := hr i hi
  cases hx; cases hy; cases hw
  exact ⟨v, hv, ho⟩


/-- An `i64` element is its raw word read as an `Int64`, at every encoding `Enc.WF` admits. -/
theorem Arr.get_i64 {n : USize} (x : Arr .i64 n) (i : Fin n.toNat) :
    x.get i = ((Enc.raw .i64 n x.enc)[i.1]?.getD 0).toInt64 := by
  have hw := x.wf
  rw [Arr.get_ne x i (by decide)]
  cases hc : x.enc <;> rw [hc] at hw <;>
    simp_all [Enc.WF, Enc.get, Enc.raw, QAtomicType.width, Column.atomOfBits, Dep.Carrier.of?,
      foRBits_starts]

/-- A word below `2^63` and below `m` clamps to itself. -/
theorem clampFin_word {w : UInt64} {m : Nat} (h : 0 < m) (hw : w.toNat < m) (hm : m ≤ 2 ^ 63) :
    clampFin w.toInt64 m h = ⟨w.toNat, hw⟩ := by
  have e : w.toInt64.toInt = (w.toNat : Int) := by
    rw [Int64.toInt, UInt64.toInt64, Int64.toBitVec]
    simp only [BitVec.toInt]
    have : w.toBitVec.toNat = w.toNat := rfl
    omega
  apply Fin.ext; simp only [clampFin, e]; omega

/-- A boolean element is `true` exactly where its word is `1`. -/
theorem Arr.get_u1 {n : USize} (x : Arr .u1 n) (i : Fin n.toNat) :
    ∃ a, (Enc.raw .i64 n x.enc)[i.1]? = some a ∧ a = (if x.get i then 1 else 0) := by
  obtain ⟨a, ha, hu, e⟩ := Arr.get_raw_atom x (by decide) i
  refine ⟨a, ha, ?_⟩
  have h2 : a.toNat < 2 := UInt64.lt_iff_toNat_lt.1 (hu rfl)
  rw [e]
  rcases (by omega : a.toNat = 0 ∨ a.toNat = 1) with h | h
  · obtain rfl : a = 0 := UInt64.toNat_inj.mp (by simpa using h)
    rfl
  · obtain rfl : a = 1 := UInt64.toNat_inj.mp (by simpa using h)
    rfl

/-- **The column form of the bridge**: element `j` of `Arr.gather m ix x` is element `ix[j]` of `x`, the index being
below `n`. -/
theorem Arr.gather_row {t : QAtomicType} {m n : USize} {ix : Enc} (x : Arr t n) {y : Arr t m}
    (h : Arr.gather m ix x = .ok y) (j : Fin m.toNat) : ∃ i : Fin n.toNat,
      ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ y.get j = x.get i := by
  simp only [Arr.gather] at h
  split at h
  · rename_i o ho
    cases h
    have hv := kgather_valid ho
    obtain ⟨his, hes, hlt, -⟩ := raw_kgather m ix n _ o ho
    have ho' := kgather_plain ho x.plain
    have hc := wordsFoR_closed ((Enc.raw .i64 m ix).map fun i => (Enc.raw .i64 n x.enc)[i.toNat]?.getD 0)
      (n := m) (by rw [Array.size_map, his])
    have hj : j.1 < (Enc.raw .i64 m ix).size := by rw [his]; exact j.2
    have hi := hlt j j.2
    refine ⟨⟨_, hi⟩, rfl, (Arr.get_eq_of_raw (t := t) x _ hv (by show Kernel.Enc.Valid m o; rw [ho']; exact hc.1)
      _ j fun _ a b ha hb _ => ?_).symm⟩
    suffices hr : (Enc.raw .i64 n x.enc)[(⟨_, hi⟩ : Fin n.toNat).1]? = (Enc.raw .i64 m o)[j.1]? by
      obtain rfl := Option.some.inj (ha.symm.trans (hr.trans hb)); rfl
    dsimp only
    rw [ho', hc.2.1, Array.getElem?_map]
    cases hw : (Enc.raw .i64 m ix)[j.1]? with
    | none => simp [Array.getElem?_eq_getElem hj] at hw
    | some w =>
      rw [hw] at hi
      simp only [Option.getD_some, Option.map_some] at hi ⊢
      simp only [Array.getElem?_eq_getElem (show w.toNat < _ by rw [hes]; exact hi), Option.getD_some]
  · cases h

/-- **`Arr.gather_row` with nulls**: row `j` of `Opt.gather m ix x` is row `ix[j]` of `x`, null flag included, since
`kgather` moves each row's flag (`foRNuls`) with its word (`raw_kgather`). -/
theorem Opt.gather_row {t : QAtomicType} {m n : USize} {ix : Enc} (x : Opt t n) {y : Opt t m}
    (h : Opt.gather m ix x = .ok y) (j : Fin m.toNat) : ∃ i : Fin n.toNat,
      ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ y.get j = x.get i := by
  simp only [Opt.gather] at h
  split at h
  · rename_i o ho
    cases h
    have hv := kgather_valid ho
    obtain ⟨his, hes, hlt, ho'⟩ := raw_kgather m ix n _ o ho
    generalize hws : (Enc.raw .i64 m ix).map (fun i => (Enc.raw .i64 n x.enc)[i.toNat]?.getD 0) = ws at ho'
    generalize hnul : (if hasNul x.enc then nulMap ((Enc.raw .i64 m ix).map fun i => (foRNuls n x.enc)[i.toNat]?.getD 0)
      else .empty) = nul at ho'
    have hwsz : ws.size = m.toNat := by rw [← hws, Array.size_map, his]
    have hj : j.1 < (Enc.raw .i64 m ix).size := by rw [his]; exact j.2
    have hjw : j.1 < ws.size := by rw [hwsz]; exact j.2
    have hi := hlt j j.2
    have hc := wordsFoR_nul (a := t) ws nul (n := m) hwsz.symm
    -- the flag of row `j` is source row `ix[j]`'s
    -- a row `nul` leaves unflagged reads an unflagged source row, so its word is not forbidden (`x.noMin`)
    have hne : Column.bitAt nul j = false → ws[j.1]'hjw ≠ t.forbidden.toUInt64 := by
      intro hb hc
      have h0s : (foRNuls n x.enc)[((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat]? = some 0 := by
        cases hN : hasNul x.enc
        · exact foRNuls_plain x.wf hN hi
        · rw [← hnul, if_pos hN, nulMap, bitAt_packOf _ _ j (by simpa [his] using j.2)] at hb
          simp only [Array.getElem?_map, Array.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at hb ⊢
          rw [Array.getElem?_eq_getElem hj, Option.getD_some] at hi
          have hs : (Enc.raw .i64 m ix)[j.1].toNat < (foRNuls n x.enc).size := by rw [foRNuls_size]; exact hi
          rw [Array.getElem?_eq_getElem hs] at hb ⊢
          simpa using hb
      have hs : ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat < (Enc.raw .i64 n x.enc).size := by rw [hes]; exact hi
      refine x.noMin _ hi h0s ?_
      rw [Array.getElem?_eq_getElem hs, ← hc]
      subst hws
      simp only [Array.getElem?_eq_getElem hj, Option.getD_some] at hs
      simp [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hs]
    have hm := fun hb => (Or.inl (hne hb) :
      ws[j.1]'hjw ≠ t.forbidden.toUInt64 ∨ ∀ k < ws.size, Column.bitAt nul k = false)
    have hf : (foRNuls m o)[j.1]? = (foRNuls n x.enc)[((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat]? := by
      rw [ho', foRNuls_wordsFoR t ws nul hwsz.symm j hjw hm]
      cases hN : hasNul x.enc
      · rw [foRNuls_plain x.wf hN hi]; simp [← hnul, hN, bitAt_empty]
      · rw [foRNuls_bit n x.enc hi]; simp only [← hnul, hN, if_true]
        unfold nulMap
        rw [bitAt_packOf _ _ j (by simpa [his] using j.2)]
        simp [Array.getElem?_eq_getElem hj]
    refine ⟨⟨_, hi⟩, rfl, Opt.get_eq_of_raw _ x j ⟨_, hi⟩ hf fun h0 _ a b ha hb _ => ?_⟩
    have h0' : (foRNuls m o)[j.1]? = some 0 := h0
    have ha' : (Enc.raw .i64 m o)[j.1]? = some a := ha
    have hbit : Column.bitAt nul j = false := by
      have h1 := foRNuls_wordsFoR t ws nul hwsz.symm j hjw hm
      rw [← ho', h0'] at h1
      cases hb' : Column.bitAt nul j <;> simp_all
    rw [ho', raw_wordsFoR_of_bit t ws nul hwsz j hjw hbit (hm hbit)] at ha'
    obtain rfl := Option.some.inj ha'
    subst hws
    simp only [Array.getElem?_eq_getElem hj, Option.getD_some] at hb
    simp only [Array.getElem_map, hb, Option.getD_some]
  · cases h

end

/-- `ValsB.view` of a `SumCols` at `o` cast to `Obj.band a b` (the `▸` that `ValsB.ofOpt` and `ValsB.ofGen` write): the
`SumV` that `view.go` builds at `o`. -/
theorem ValsB.view_go_cast {a b : Obj} {n : USize} : ∀ {o : Option QAtomicType} (e : Obj.band a b = o)
    (y : SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n o),
    ValsB.view.go (Obj.band a b) rfl
      (show SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n (Obj.band a b) from e ▸ y) =
        ValsB.view.go o e y
  | _, rfl, _ => rfl

@[simp] theorem ValsB.view_ofOpt {o : Bool} {a b : Obj} {n : USize} {t : QAtomicType} (h : Obj.band a b = some t)
    (x : Opt t n) : (ValsB.ofOpt (o := o) h x).view = .opt h x := ValsB.view_go_cast h x

@[simp] theorem ValsB.view_ofGen {o : Bool} {a b : Obj} {n : USize} (h : Obj.band a b = none) (tag : Arr .u1 n)
    (x : ValsB true a n) (y : ValsB true b n) : (ValsB.ofGen (o := o) h tag x y).view = .gen h tag x y :=
  ValsB.view_go_cast h _

/-- **The row form of the bridge at an atom column**: row `j` of `ColB.gather m ix x` is row `ix[j]` of `x`. -/
theorem ColB.gather_row {o : Bool} {t : QAtomicType} {m n : USize} {ix : Enc} (x : ColB o t n) {y : ColB o t m}
    (h : ColB.gather m ix x = .ok y) (j : Fin m.toNat) : ∃ i : Fin n.toNat,
      ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ ColB.get y j = ColB.get x i := by
  cases o
  · exact Arr.gather_row x h j
  · obtain ⟨i, e, r⟩ := Opt.gather_row x h j
    exact ⟨i, e, show (Opt.get y j).getD default = (Opt.get x i).getD default by rw [r]⟩

/-- **The row form of the bridge**: row `j` of `ValsB.gather m ix x` is row `ix[j]` of `x`, the index being below `n`. -/
theorem ValsB.gather_row {m : USize} {ix : Enc} : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) →
    {y : ValsB o A m} → ValsB.gather m ix x = .ok y → ∀ j : Fin m.toNat, ∃ i : Fin n.toNat,
      ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ ValsB.row y j = ValsB.row x i
  | _, .atom _, _, x, _, h, j => ColB.gather_row x h j
  | _, .prod a b, n, x, y, h, j => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i y1 h1
    split at h; · cases h
    rename_i y2 h2
    cases h
    obtain ⟨i1, e1, r1⟩ := ValsB.gather_row x.1 h1 j
    obtain ⟨i2, e2, r2⟩ := ValsB.gather_row x.2 h2 j
    obtain rfl : i1 = i2 := Fin.ext (e1.symm.trans e2)
    exact ⟨i1, e1, by simp only [ValsB.row, r1, r2]⟩
  | _, .arr _, _, ⟨c, lo, hi, f⟩, _, h, j | _, .set _, _, ⟨c, lo, hi, f⟩, _, h, j
  | _, .nonEmpty _, _, ⟨c, lo, hi, f⟩, _, h, j | _, .vec _ _, _, ⟨c, lo, hi, f⟩, _, h, j
  | _, .bag _, _, ⟨c, lo, hi, f⟩, _, h, j => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i lo' h1
    split at h; · cases h
    rename_i hi' h2
    cases h
    obtain ⟨i1, e1, r1⟩ := ColB.gather_row lo h1 j
    obtain ⟨i2, e2, r2⟩ := ColB.gather_row hi h2 j
    obtain rfl : i1 = i2 := Fin.ext (e1.symm.trans e2)
    exact ⟨i1, e1, by simp only [ValsB.row, sliceRows, r1, r2]⟩
  | _, .fix _, _, ⟨c, lo, hi, d, f⟩, _, h, j => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i lo' h1
    split at h; · cases h
    rename_i hi' h2
    cases h
    obtain ⟨i1, e1, r1⟩ := ColB.gather_row lo h1 j
    obtain ⟨i2, e2, r2⟩ := ColB.gather_row hi h2 j
    obtain rfl : i1 = i2 := Fin.ext (e1.symm.trans e2)
    exact ⟨i1, e1, by simp only [ValsB.row, sliceRows, r1, r2]⟩
  | _, .sum a b, _, s, _, h, j => by
    simp only [ValsB.gather] at h
    rcases hv : s.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> rw [hv] at h <;>
      simp only [bind, Except.bind, pure, Except.pure] at h
    · split at h; · cases h
      rename_i x' h1
      cases h
      obtain ⟨i, e, r⟩ := Opt.gather_row x h1 j
      exact ⟨i, e, by simp only [ValsB.row, hv, ValsB.view_ofOpt, sumRowOf, r]⟩
    · split at h; · cases h
      rename_i tag' h1
      split at h; · cases h
      rename_i x' h2
      split at h; · cases h
      rename_i y' h3
      cases h
      obtain ⟨i1, e1, r1⟩ := Arr.gather_row tag h1 j
      obtain ⟨i2, e2, r2⟩ := ValsB.gather_row x h2 j
      obtain ⟨i3, e3, r3⟩ := ValsB.gather_row y h3 j
      obtain rfl : i1 = i2 := Fin.ext (e1.symm.trans e2)
      obtain rfl : i1 = i3 := Fin.ext (e1.symm.trans e3)
      exact ⟨i1, e1, by simp only [ValsB.row, hv, ValsB.view_ofGen, sumRowOf, r1, r2, r3]⟩
  | _, .one, n, _, _, h, j => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p h1
    obtain ⟨i, e, -⟩ := Arr.gather_row (Arr.mk (t := .i64) (n := n) .pos trivial rfl) h1 j
    exact ⟨i, e, rfl⟩

/-- **A side whose every cell is a slice of its payload** (PLAN 8.5), over the rows `P` the side owns: at an `arr` side
each owned row's `[lo, hi)` has `0 ≤ lo ≤ hi ≤ m` and the payload is `WFOn` all its rows; an `Opt` leaf (`o = true`) is
no null on `P` and the filler (`Opt.filler`) off `P`, so two unowned rows read alike; a generic sum has tag `false` off `P`, and each summand owns the rows of `P` its tag names.
`readVals` checks the cells (`cellBadMask`) and each producer keeps it, so a reader may take `[lo, hi)` as it is, where
`ValsB.row` clamps it. A cell side's `lo` and `hi` are in the writers' layout (`Enc.Valid`): a kernel answers one
(`wordsFoR_closed`) and `Db.ownMap` maps no other, so a key read through `colMap` needs no `foRWords` check. -/
def ColB.OwnedOn : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → (Fin n.toNat → Prop) → Prop
  | false, _, _, _, _ => True
  | true, t, _, x, P => ∀ i, (P i → Opt.get x i ≠ none) ∧ (¬P i → Opt.get x i = Opt.filler t)

/-- A sum side's clause over the rows `P`, from the view of its columns (`wx`, `wy` the summands'): the band null off
`P`, or the tag `false` off `P` and each summand owning the rows of `P` its tag names. -/
def sumWFOf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} (wx : va n → (Fin n.toNat → Prop) → Prop)
    (wy : vb n → (Fin n.toNat → Prop) → Prop) (P : Fin n.toNat → Prop) : SV va vb n bd → Prop
  | .opt _ x => ∀ i, ¬P i → x.get i = none
  | .gen _ tag x y => (∀ i, ¬P i → tag.get i = false) ∧ wx x (fun i => P i ∧ tag.get i = false) ∧
      wy y (fun i => P i ∧ tag.get i = true)

mutual
/-- The rows `P` of `x` are the rows `ValsB.WFOn` says it owns. A `fix F` side is an `arr` side whose owned cells are
each one tree (`TreeOK`): `Obj.treeOf` reads every other slice as `Obj.dflt`, so equal rows are equal cells only there.
In each owned cell `d − d[lo]` is the preorder depth of the row (`depthBadAt` finds no node), so no reader
checks `d`. -/
def ValsB.WFOn : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → (Fin n.toNat → Prop) → Prop
  | _, .atom _, _, x, P => ColB.OwnedOn x P
  | _, .one, _, _, _ => True
  | _, .fix F, n, ⟨m, lo, hi, d, f⟩, P => ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P ∧
      (∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
        (ColB.get hi i).toInt ≤ (m.toNat : Int)) ∧ Lang.PF.WFOn f (fun _ => True) ∧
      (∀ i, P i → TreeOK F.Sh.2 (sliceRows lo hi i (Lang.PF.row f))) ∧
      (∀ i, P i →
        depthBadAt F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
          ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat]?.getD 0)
          (((ColB.rowsImpl hi)[i.1]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat)
          ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat [] = none) ∧
      Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)
  | _, .prod _ _, _, x, P => ValsB.WFOn x.1 P ∧ ValsB.WFOn x.2 P
  | _, .arr _, n, ⟨m, lo, hi, f⟩, P => ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P ∧
      (∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
        (ColB.get hi i).toInt ≤ (m.toNat : Int)) ∧ ValsB.WFOn f (fun _ => True) ∧
      Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)
  -- the `arr` clause and each owned cell's keys non-decreasing (decision Z): a bag is stored sorted, as a set is
  | _, .bag b, n, ⟨m, lo, hi, f⟩, P => ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P ∧
      (∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
        (ColB.get hi i).toInt ≤ (m.toNat : Int)) ∧ ValsB.WFOn f (fun _ => True) ∧
      (∀ i, P i → (sliceRows lo hi i (ValsB.row f)).Pairwise fun x y => b.key x ≤ b.key y) ∧
      Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)
  -- the `arr` clause and each owned cell ascending: `Obj.setRd` reads every other slice as the empty set
  | _, .set b, n, ⟨m, lo, hi, f⟩, P => ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P ∧
      (∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
        (ColB.get hi i).toInt ≤ (m.toNat : Int)) ∧ ValsB.WFOn f (fun _ => True) ∧
      (∀ i, P i → (sliceRows lo hi i (ValsB.row f)).Pairwise b.lt) ∧
      Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)
  | _, .vec k _, n, ⟨m, lo, hi, f⟩, P => ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P ∧
      (∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
        (ColB.get hi i).toInt ≤ (m.toNat : Int)) ∧ ValsB.WFOn f (fun _ => True) ∧
      (∀ i, P i → (sliceRows lo hi i (ValsB.row f)).length = k) ∧
      Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)
  | _, .nonEmpty _, n, ⟨m, lo, hi, f⟩, P => ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P ∧
      (∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
        (ColB.get hi i).toInt ≤ (m.toNat : Int)) ∧ ValsB.WFOn f (fun _ => True) ∧
      (∀ i, P i → sliceRows lo hi i (ValsB.row f) ≠ []) ∧
      Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)
  | _, .sum a b, _, s, P => sumWFOf (fun x P => ValsB.WFOn (o := true) (A := a) x P)
      (fun y P => ValsB.WFOn (o := true) (A := b) y P) P (ValsB.view s)
/-- `ValsB.WFOn` of the columns of `F`'s shape rows. -/
def Lang.PF.WFOn : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → (Fin n.toNat → Prop) → Prop
  | _, _, .one, _, _, _ => True
  | _, _, .const _, _, x, P => ValsB.WFOn x P
  | _, _, .X _, _, _, _ => True
  | _, _, .sum f g _, _, s, P => sumWFOf (fun x P => Lang.PF.WFOn (o := true) (F := f) x P)
      (fun y P => Lang.PF.WFOn (o := true) (F := g) y P) P (scView _ s)
  | _, _, .prod _ _ _, _, x, P => Lang.PF.WFOn x.1 P ∧ Lang.PF.WFOn x.2 P
end

/-- Every row owned. -/
def Vals.WF {A : Obj} {n : USize} (x : Vals A n) : Prop := ValsB.WFOn x fun _ => True

/-- Both sides of `R` `Vals.WF`. -/
def Tab.WF {k v : Obj} (R : Tab k v) : Prop := Vals.WF R.key ∧ Vals.WF R.val

/-- `ValsB.WFOn` depends on `P` only through its values. -/
theorem ColB.OwnedOn_congr {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) {P Q : Fin n.toNat → Prop}
    (h : ∀ i, P i ↔ Q i) : ColB.OwnedOn x P ↔ ColB.OwnedOn x Q := by
  cases o
  · exact Iff.rfl
  · exact forall_congr' fun i => by rw [h i]

/-- `sumWFOf` depends on `P` only through its values, where each summand's clause does. -/
theorem sumWFOf_congr {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hx : ∀ x {P Q : Fin n.toNat → Prop}, (∀ i, P i ↔ Q i) → (wx x P ↔ wx x Q))
    (hy : ∀ y {P Q : Fin n.toNat → Prop}, (∀ i, P i ↔ Q i) → (wy y P ↔ wy y Q)) {P Q : Fin n.toNat → Prop}
    (h : ∀ i, P i ↔ Q i) (v : SV va vb n bd) : sumWFOf wx wy P v ↔ sumWFOf wx wy Q v := by
  cases v with
  | opt hb x => exact forall_congr' fun i => by rw [h i]
  | gen hb tag x y =>
    exact and_congr (forall_congr' fun i => by rw [h i])
      (and_congr (hx x fun i => by rw [h i]) (hy y fun i => by rw [h i]))

mutual
/-- `ValsB.WFOn` depends on `P` only through its values. -/
theorem ValsB.WFOn_congr : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → {P Q : Fin n.toNat → Prop} →
    (∀ i, P i ↔ Q i) → (ValsB.WFOn x P ↔ ValsB.WFOn x Q)
  | _, .atom _, _, x, _, _, h => ColB.OwnedOn_congr x h
  | _, .one, _, _, _, _, _ => Iff.rfl
  | _, .fix _, _, ⟨m, lo, hi, d, f⟩, _, _, h => by
    simp only [ValsB.WFOn]
    exact and_congr (ColB.OwnedOn_congr lo h) (and_congr (ColB.OwnedOn_congr hi h)
      (and_congr (forall_congr' fun i => by rw [h i]) (and_congr Iff.rfl
        (and_congr (forall_congr' fun i => by rw [h i]) (and_congr (forall_congr' fun i => by rw [h i]) Iff.rfl)))))
  | _, .prod _ _, _, x, _, _, h => and_congr (ValsB.WFOn_congr x.1 h) (ValsB.WFOn_congr x.2 h)
  | _, .arr _, _, ⟨m, lo, hi, f⟩, _, _, h => by
    simp only [ValsB.WFOn]
    exact and_congr (ColB.OwnedOn_congr lo h) (and_congr (ColB.OwnedOn_congr hi h)
      (and_congr (forall_congr' fun i => by rw [h i]) Iff.rfl))
  | _, .set _, _, ⟨m, lo, hi, f⟩, _, _, h | _, .bag _, _, ⟨m, lo, hi, f⟩, _, _, h
  | _, .nonEmpty _, _, ⟨m, lo, hi, f⟩, _, _, h | _, .vec _ _, _, ⟨m, lo, hi, f⟩, _, _, h => by
    simp only [ValsB.WFOn]
    exact and_congr (ColB.OwnedOn_congr lo h) (and_congr (ColB.OwnedOn_congr hi h)
      (and_congr (forall_congr' fun i => by rw [h i]) (and_congr Iff.rfl (and_congr (forall_congr' fun i => by rw [h i]) Iff.rfl))))
  | _, .sum a b, _, s, _, _, h => by
    simp only [ValsB.WFOn]
    exact sumWFOf_congr (fun x _ _ h => ValsB.WFOn_congr x h) (fun y _ _ h => ValsB.WFOn_congr y h) h _
/-- `Lang.PF.WFOn` depends on `P` only through its values. -/
theorem Lang.PF.WFOn_congr : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    {P Q : Fin n.toNat → Prop} → (∀ i, P i ↔ Q i) → (Lang.PF.WFOn x P ↔ Lang.PF.WFOn x Q)
  | _, _, .one, _, _, _, _, _ => Iff.rfl
  | _, _, .const _, _, x, _, _, h => ValsB.WFOn_congr x h
  | _, _, .X _, _, _, _, _, _ => Iff.rfl
  | _, _, .sum f g _, _, s, _, _, h => by
    simp only [Lang.PF.WFOn]
    exact sumWFOf_congr (fun x _ _ h => Lang.PF.WFOn_congr x h) (fun y _ _ h => Lang.PF.WFOn_congr y h) h _
  | _, _, .prod _ _ _, _, x, _, _, h => and_congr (Lang.PF.WFOn_congr x.1 h) (Lang.PF.WFOn_congr x.2 h)
end

/-- A column `ColB.gather` answers is in the writers' layout (`kgather_closed`). -/
theorem ColB.valid_gathered {o : Bool} {t : QAtomicType} {m n : USize} {ix : Enc} {x : ColB o t n} {y : ColB o t m}
    (h : ColB.gather m ix x = .ok y) : Enc.Valid m (ColB.enc y) := by
  cases o
  · change Arr.gather m ix x = .ok y at h; unfold Arr.gather at h; split at h
    · rename_i hk; cases h; exact (kgather_closed hk).1
    · cases h
  · change Opt.gather m ix x = .ok y at h; unfold Opt.gather at h; split at h
    · rename_i hk; cases h; exact (kgather_closed hk).1
    · cases h

/-- **`ColB.gather` keeps `WFOn` at an atom column**, over the rows whose index lands in `P`. -/
theorem ColB.gather_wf {o : Bool} {t : QAtomicType} {m n : USize} {ix : Enc} {x : ColB o t n} {y : ColB o t m}
    (h : ColB.gather m ix x = .ok y) (P : Fin n.toNat → Prop) (hx : ColB.OwnedOn x P) :
    ColB.OwnedOn y fun j => ∃ i : Fin n.toNat, ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ P i := by
  cases o
  · trivial
  · intro j
    obtain ⟨i, e, r⟩ := Opt.gather_row x h j
    have hx' : ∀ i, (P i → Opt.get x i ≠ none) ∧ (¬P i → Opt.get x i = Opt.filler t) := hx
    rw [r]
    refine ⟨fun ⟨i', e', hp⟩ => ?_, fun hn => (hx' i).2 fun hp => hn ⟨i, e, hp⟩⟩
    obtain rfl : i' = i := Fin.ext (e'.symm.trans e)
    exact (hx' i').1 hp

/-- **`ValsB.gather` keeps `WFOn`**: a gathered row `j` is owned when the row `ix[j]` of `x` is. -/
theorem ValsB.gather_wf {m : USize} {ix : Enc} : {o : Bool} → {A : Obj} → {n : USize} → {x : ValsB o A n} →
    {y : ValsB o A m} → ValsB.gather m ix x = .ok y → ∀ P, ValsB.WFOn x P →
    ValsB.WFOn y fun j => ∃ i : Fin n.toNat, ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ P i
  | _, .atom _, _, _, _, h, P, hx => ColB.gather_wf h P hx
  | _, .one, _, _, _, _, _, _ => trivial
  | _, .prod _ _, _, x, y, h, P, hx => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i b hb; cases h
    exact ⟨ValsB.gather_wf ha P hx.1, ValsB.gather_wf hb P hx.2⟩
  | _, .arr _, _, ⟨c, lo, hi, f⟩, y, h, P, hx => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i L hL; split at h; · cases h
    rename_i H hH; cases h
    obtain ⟨hl, hh, hb, hf, -⟩ := hx
    refine ⟨ColB.gather_wf hL P hl, ColB.gather_wf hH P hh, fun j ⟨i, e, hp⟩ => ?_, hf, ColB.valid_gathered hL,
      ColB.valid_gathered hH⟩
    obtain ⟨i1, e1, r1⟩ := ColB.gather_row lo hL j
    obtain ⟨i2, e2, r2⟩ := ColB.gather_row hi hH j
    obtain rfl : i1 = i := Fin.ext (e1.symm.trans e)
    obtain rfl : i2 = i1 := Fin.ext (e2.symm.trans e1)
    rw [r1, r2]; exact hb _ hp
  | _, .set _, _, ⟨c, lo, hi, f⟩, y, h, P, hx | _, .bag _, _, ⟨c, lo, hi, f⟩, y, h, P, hx
  | _, .nonEmpty _, _, ⟨c, lo, hi, f⟩, y, h, P, hx | _, .vec _ _, _, ⟨c, lo, hi, f⟩, y, h, P, hx => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i L hL; split at h; · cases h
    rename_i H hH; cases h
    obtain ⟨hl, hh, hb, hf, ha, -⟩ := hx
    -- a gathered cell is its source row's cell, so its bounds and its members are that row's
    have hc : ∀ j : Fin m.toNat, ∀ i : Fin _, ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 →
        ColB.get L j = ColB.get lo i ∧ ColB.get H j = ColB.get hi i := fun j i e => by
      obtain ⟨i1, e1, r1⟩ := ColB.gather_row lo hL j
      obtain ⟨i2, e2, r2⟩ := ColB.gather_row hi hH j
      obtain rfl : i1 = i := Fin.ext (e1.symm.trans e)
      obtain rfl : i2 = i1 := Fin.ext (e2.symm.trans e1)
      exact ⟨r1, r2⟩
    refine ⟨ColB.gather_wf hL P hl, ColB.gather_wf hH P hh, fun j ⟨i, e, hp⟩ => ?_, hf, fun j ⟨i, e, hp⟩ => ?_,
      ColB.valid_gathered hL, ColB.valid_gathered hH⟩
    · rw [(hc j i e).1, (hc j i e).2]; exact hb _ hp
    · simp only [sliceRows, (hc j i e).1, (hc j i e).2]; exact ha _ hp
  | _, .fix _, _, ⟨c, lo, hi, d, f⟩, y, h, P, hx => by
    simp only [ValsB.gather, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i L hL; split at h; · cases h
    rename_i H hH; cases h
    obtain ⟨hl, hh, hb, hf, ht, hd, -⟩ := hx
    -- a gathered cell is its source row's cell, so its bounds and its tree are that row's
    have hc : ∀ j : Fin m.toNat, ∀ i : Fin _, ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 →
        ColB.get L j = ColB.get lo i ∧ ColB.get H j = ColB.get hi i := fun j i e => by
      obtain ⟨i1, e1, r1⟩ := ColB.gather_row lo hL j
      obtain ⟨i2, e2, r2⟩ := ColB.gather_row hi hH j
      obtain rfl : i1 = i := Fin.ext (e1.symm.trans e)
      obtain rfl : i2 = i1 := Fin.ext (e2.symm.trans e1)
      exact ⟨r1, r2⟩
    refine ⟨ColB.gather_wf hL P hl, ColB.gather_wf hH P hh, fun j ⟨i, e, hp⟩ => ?_, hf, fun j ⟨i, e, hp⟩ => ?_,
      fun j ⟨i, e, hp⟩ => ?_, ColB.valid_gathered hL, ColB.valid_gathered hH⟩
    · rw [(hc j i e).1, (hc j i e).2]; exact hb _ hp
    · have hs : sliceRows L H j (Lang.PF.row f) = sliceRows lo hi i (Lang.PF.row f) := by
        simp only [sliceRows, (hc j i e).1, (hc j i e).2]
      rw [hs]; exact ht _ hp
    · have e1 : (ColB.rowsImpl L)[j.1]?.getD 0 = (ColB.rowsImpl lo)[i.1]?.getD 0 := by
        simp only [ColB.rowsImpl_eq, Array.getElem?_ofFn, j.2, i.2, ↓reduceDIte, Option.getD_some, (hc j i e).1]
      have e2 : (ColB.rowsImpl H)[j.1]?.getD 0 = (ColB.rowsImpl hi)[i.1]?.getD 0 := by
        simp only [ColB.rowsImpl_eq, Array.getElem?_ofFn, j.2, i.2, ↓reduceDIte, Option.getD_some, (hc j i e).2]
      rw [e1, e2]; exact hd _ hp
  | _, .sum _ _, _, s, y, h, P, hx => by
    simp only [ValsB.gather] at h
    simp only [ValsB.WFOn] at hx
    rcases hv : s.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> rw [hv] at h hx <;> simp only [sumWFOf] at hx <;>
      simp only [bind, Except.bind, pure, Except.pure] at h
    · split at h; · cases h
      rename_i x' h1
      cases h; simp only [ValsB.WFOn, ValsB.view_ofOpt, sumWFOf]
      intro j hj
      obtain ⟨i, e, r⟩ := Opt.gather_row x h1 j
      rw [r]; exact hx i fun hp => hj ⟨i, e, hp⟩
    · split at h; · cases h
      rename_i tag' h1
      split at h; · cases h
      rename_i x' h2
      split at h; · cases h
      rename_i y' h3
      cases h
      simp only [ValsB.WFOn, ValsB.view_ofGen, sumWFOf]
      obtain ⟨ht, hx1, hy1⟩ := hx
      have key : ∀ (k : Bool) (j : Fin m.toNat), (∃ i : Fin _, ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧
          P i ∧ tag.get i = k) ↔ ((∃ i : Fin _, ((Enc.raw .i64 m ix)[j.1]?.getD 0).toNat = i.1 ∧ P i) ∧
          tag'.get j = k) := fun k j => by
        obtain ⟨i0, e0, r0⟩ := Arr.gather_row tag h1 j
        constructor
        · rintro ⟨i, e, hp, hk⟩
          obtain rfl : i = i0 := Fin.ext (e.symm.trans e0)
          exact ⟨⟨i, e, hp⟩, by rw [r0]; exact hk⟩
        · rintro ⟨⟨i, e, hp⟩, hk⟩
          obtain rfl : i = i0 := Fin.ext (e.symm.trans e0)
          exact ⟨i, e, hp, by rw [← r0]; exact hk⟩
      refine ⟨fun j hj => ?_, (ValsB.WFOn_congr x' (key false)).1 (ValsB.gather_wf h2 _ hx1),
        (ValsB.WFOn_congr y' (key true)).1 (ValsB.gather_wf h3 _ hy1)⟩
      obtain ⟨i, e, r⟩ := Arr.gather_row tag h1 j
      rw [r]; exact ht i fun hp => hj ⟨i, e, hp⟩

/-- **`ValsB.gather` keeps `Vals.WF`**: every index is in range (`gather_row`), so `gather_wf` at `P = True` owns all rows. -/
theorem Vals.gather_wf {m : USize} {ix : Enc} {o : Bool} {A : Obj} {n : USize} {x : ValsB o A n} {y : ValsB o A m}
    (h : ValsB.gather m ix x = .ok y) (hx : ValsB.WFOn x fun _ => True) : ValsB.WFOn y fun _ => True :=
  (ValsB.WFOn_congr _ fun j => ⟨fun _ => trivial,
    fun _ => (ValsB.gather_row _ h j).imp fun _ e => ⟨e.1, trivial⟩⟩).1 (ValsB.gather_wf h _ hx)

/-- What `sumColsOf` answers at a tag and two summands, unfolded: the tag's column, then each summand's columns. -/
theorem sumColsOf_gen {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    {cx : va n → Except String (List (AscKey × Enc))} {cy : vb n → Except String (List (AscKey × Enc))}
    {hb : bd = none} {tag : Arr .u1 n} {x : va n} {y : vb n} {es : List (AscKey × Enc)}
    (hes : sumColsOf cx cy (SV.gen hb tag x y) = .ok es) :
    ∃ xs ys, es = (.atom .u1, tag.enc) :: (xs ++ ys) ∧ cx x = .ok xs ∧ cy y = .ok ys := by
  simp only [sumColsOf, bind, Except.bind, pure, Except.pure] at hes
  split at hes; · cases hes
  rename_i xs hxs
  split at hes; · cases hes
  rename_i ys hys
  cases hes
  exact ⟨xs, ys, rfl, hxs, hys⟩

/-- What `ValsB.cols` answers at a `sum` side, unfolded: `sumColsOf_gen` at its view. -/
theorem ValsB.cols_sum {o : Bool} {a b : Obj} {n : USize} {s : ValsB o (.sum a b) n} {hb : Obj.band a b = none}
    {tag : Arr .u1 n} {x : ValsB true a n} {y : ValsB true b n} (hv : s.view = .gen hb tag x y)
    {es : List (AscKey × Enc)} (hes : ValsB.cols s = .ok es) :
    ∃ xs ys, es = (.atom .u1, tag.enc) :: (xs ++ ys) ∧ ValsB.cols x = .ok xs ∧ ValsB.cols y = .ok ys := by
  simp only [ValsB.cols, hv] at hes; exact sumColsOf_gen hes

/-- What `Vals.nubAsc` answers, unfolded: each kernel's answer named, in the order of the composition. -/
theorem Vals.nubAsc_ok {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nubAsc x = .ok r) :
    ∃ es vs p k g f ix y, ValsB.cols x = .ok es ∧ kasc n es = .ok (vs, p) ∧
      kseen n ((es.map (·.1)).zip vs) = .ok (k, g, f) ∧ kgather k.toUSize f n p = .ok ix ∧
      ValsB.gather k.toUSize ix x = .ok y ∧ r = ⟨k.toUSize, y⟩ := by
  simp only [Vals.nubAsc, bind, Except.bind] at h
  repeat (split at h; · cases h)
  rename_i _ _ es hes _ vp hvp _ kgf hkgf _ ix hix
  cases hg : ValsB.gather kgf.1.toUSize ix x with
  | error s => simp [hg, Functor.map, Except.map] at h
  | ok y =>
    simp only [hg, Functor.map, Except.map, Except.ok.injEq] at h
    exact ⟨es, vp.1, vp.2, kgf.1, kgf.2.1, kgf.2.2, ix, y, hes, hvp, hkgf, hix, hg, h.symm⟩

/-- **`Vals.nub` answers on fewer than `2^63` rows' input** (its guard). -/
theorem Vals.nub_n_lt {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r) :
    n.toNat < 2 ^ 63 := by
  simp only [Vals.nub, bind, Except.bind] at h
  split at h
  · cases h
  · omega

/-- **`Tab.canon` answers on fewer than `2^63` rows** (`Vals.nub_n_lt` of the pair side). -/
theorem Tab.canon_n_lt {k v : Obj} {W T : Tab k v} (h : W.canon = .ok T) : W.n.toNat < 2 ^ 63 := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (W.key, W.val) with
  | error e => simp [hn, Functor.map, Except.map] at h
  | ok y => exact Vals.nub_n_lt hn

/-- **`asc_perm`'s permutation is `kasc`'s grade** of the codes (`ascGrade`): both are what `p` reads back as. -/
theorem Verify.asc_perm_grade {n : USize} {es : List (AscKey × Enc)} {vs : List Enc} {p : Enc} {ps : List Nat}
    (ha : kasc n es = .ok (vs, p)) (hp : p = wordsFoR (ps.map Nat.toUInt64).toArray)
    (hperm : ps.Perm (List.range n.toNat)) : ps = ascGrade n.toNat (ascKeys n es) := by
  obtain ⟨cs, hc, -, -, -, -, -, -, -, hpk⟩ := kasc_ok ha
  rw [ascCol_keys hc] at hpk
  have hlen : ps.length = n.toNat := by simpa using hperm.length_eq
  have hperm' := (ascGrade_spec n.toNat (ascKeys n es)).1
  have hlen' : (ascGrade n.toNat (ascKeys n es)).length = n.toNat := by simpa using hperm'.length_eq
  have hn := n.toNat_lt_size
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hc64 : ∀ a, a < n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  have hrp : Enc.raw .i64 n p = (ps.map Nat.toUInt64).toArray := by
    rw [hp]; exact (wordsFoR_closed _ (by simp [hlen])).2.1
  have e : ((ascGrade n.toNat (ascKeys n es)).map Nat.toUInt64).toArray = (ps.map Nat.toUInt64).toArray := by
    rw [← hrp, hpk]; exact ((wordsFoR_closed _ (by simp [hlen'])).2.1).symm
  refine List.ext_getElem (by rw [hlen, hlen']) fun q h1 h2 => ?_
  have e2 := congrArg (fun a : Array UInt64 => a[q]?) e
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at e2
  rw [← hc64 _ (List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem h1))),
    ← hc64 _ (List.mem_range.1 (hperm'.mem_iff.1 (List.getElem_mem h2))), e2]

/-- **A sorted column agrees with its input row by row, nulls included**: `v`, `asc_perm`'s answer for the input
column `e` through the permutation `ps`, holds at row `q` input row `ps[q]`'s null flag and, off a null, its word; and
`v` holds a null exactly where `e` does (`hasNul_flags`, `e` being `Enc.WF`). Where `e` holds a null its non-null
rows avoid the forbidden word (`hM`), which the writer of a flagged block would turn into a null. -/
theorem asc_col_row {m : USize} {a t : QAtomicType} {e v : Enc} {ws : Array UInt64} {nul : ByteArray} {ps : List Nat}
    (hw : Enc.WF a m e) (hM : hasNul e = true → Enc.NoMin t m e) (hv : v = wordsFoR ws nul 1 t.unsigned t.forbidden) (hws : ws.size = m.toNat)
    (hwq : ∀ k (hk : k < ps.length), ws[k]? = (Enc.raw .i64 m e)[ps[k]]?)
    (h0 : hasNul e = false → nul = .empty)
    (h1 : hasNul e = true → ∃ nf : Array UInt64, nul = nulMap nf ∧ nf.size = m.toNat ∧
      ∀ k (hk : k < ps.length), nf[k]? = (foRNuls m e)[ps[k]]?)
    (hperm : ps.Perm (List.range m.toNat)) (q : Nat) (hq : q < ps.length) :
    (nulWords m v (Enc.raw .i64 m v))[q]? = (nulWords m e (Enc.raw .i64 m e))[ps[q]]? ∧
      hasNul v = hasNul e ∧ (foRNuls m v)[q]? = (foRNuls m e)[ps[q]]? := by
  subst hv
  have hlen : ps.length = m.toNat := by simpa using hperm.length_eq
  have hlt : ∀ k (hk : k < ps.length), ps[k] < m.toNat := fun k hk => List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hk))
  -- each written row avoids the forbidden word where `nul` leaves it unflagged, or `nul` flags no row
  have hm : ∀ k (hk : k < ps.length), Column.bitAt nul k = false →
      ws[k]'(by omega) ≠ t.forbidden.toUInt64 ∨ ∀ j < ws.size, Column.bitAt nul j = false := by
    intro k hk hb
    cases hN : hasNul e
    · exact .inr fun j _ => by rw [h0 hN]; exact bitAt_empty j
    · refine .inl fun hc => ?_
      obtain ⟨nf, rfl, hnf, hnk⟩ := h1 hN
      rw [nulMap, bitAt_packOf _ _ k (by omega), hnk k hk] at hb
      have hs : ps[k] < (foRNuls m e).size := by rw [foRNuls_size]; exact hlt k hk
      rw [Array.getElem?_eq_getElem hs] at hb
      refine hM hN _ (hlt k hk) (by rw [Array.getElem?_eq_getElem hs]; simpa using hb) ?_
      rw [← hwq k hk, Array.getElem?_eq_getElem (by omega), hc]
  -- the flags: `nul` is `e`'s flags through `ps`, or empty where `e` has none
  have hfv : ∀ k (hk : k < ps.length), (foRNuls m (wordsFoR ws nul 1 t.unsigned t.forbidden))[k]? = (foRNuls m e)[ps[k]]? := by
    intro k hk
    rw [foRNuls_wordsFoR t ws nul hws.symm k (by omega) (hm k hk)]
    rw [foRNuls_bit m e (hlt k hk)]
    cases hN : hasNul e
    · rw [h0 hN, bitAt_empty]
      have hz : (foRNuls m e)[ps[k]]?.getD 0 = 0 := by
        have hf := hasNul_flags hw; rw [hN] at hf
        cases hx : (foRNuls m e)[ps[k]]? with
        | none => rfl
        | some x =>
          simp only [Option.getD_some]
          refine Decidable.byContradiction fun hne => Bool.false_ne_true (hf.trans (Array.any_eq_true.2 ?_))
          obtain ⟨hlt', hx'⟩ := Array.getElem?_eq_some_iff.1 hx
          exact ⟨ps[k], hlt', by rw [hx']; simpa using hne⟩
      simp [hz]
    · obtain ⟨nf, rfl, hnf, hnk⟩ := h1 hN
      unfold nulMap; rw [bitAt_packOf _ _ k (by omega), hnk k hk]
  have hwv : Enc.WF .i64 m (wordsFoR ws nul 1 t.unsigned t.forbidden) := (wordsFoR_nul (a := t) ws nul hws.symm).2.2.2 rfl fun h => by cases h
  have hsz : (foRNuls m (wordsFoR ws nul 1 t.unsigned t.forbidden)).size = m.toNat := foRNuls_size m _
  have hse : (foRNuls m e).size = m.toNat := foRNuls_size m e
  -- `v` holds a null exactly where `e` does: its flags are `e`'s through the permutation `ps`
  have hH : hasNul (wordsFoR ws nul 1 t.unsigned t.forbidden) = hasNul e := by
    rw [hasNul_flags hwv, hasNul_flags hw, Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
    constructor
    · rintro ⟨k, hk, hf⟩
      have := hfv k (by omega)
      rw [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem (by rw [hse]; exact hlt k (by omega))] at this
      exact ⟨_, _, (Option.some.inj this) ▸ hf⟩
    · rintro ⟨i, hi, hf⟩
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (List.mem_range.2 (show i < m.toNat by omega)))
      have := hfv k hk
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by rw [hse]; exact hlt k hk)] at this
      refine ⟨k, by omega, ?_⟩
      rw [Option.some.inj this]; simp only [hki]; exact hf
  refine ⟨?_, hH, hfv q hq⟩
  unfold nulWords
  rw [hH]
  have hrq : (Enc.raw .i64 m e)[ps[q]]? = ws[q]? := (hwq q hq).symm
  have hrv : (Enc.raw .i64 m (wordsFoR ws nul 1 t.unsigned t.forbidden)).size = m.toNat := (wordsFoR_nul (a := t) ws nul hws.symm).2.1
  cases hN : hasNul e
  · obtain rfl := h0 hN
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [raw_wordsFoR_of_bit t ws _ hws q (by omega) (bitAt_empty q) (.inr fun j _ => bitAt_empty j), hrq,
      Array.getElem?_eq_getElem (by omega)]
  · simp only [↓reduceIte, Array.getElem?_mapIdx, hfv q hq, hrq, Array.getElem?_eq_getElem (show q < ws.size by omega),
      Array.getElem?_eq_getElem (show q < (Enc.raw .i64 m (wordsFoR ws nul 1 t.unsigned t.forbidden)).size by omega), Option.map_some]
    cases hf : (foRNuls m e)[ps[q]]?.getD 0 == 0
    · simp
    · -- a row whose flag is `0` is no null in `nul`, so it reads back its word
      have hnq : Column.bitAt nul q = false := by
        have h := (foRNuls_wordsFoR t ws nul hws.symm q (by omega) (hm q hq)).symm.trans (hfv q hq)
        cases hb : Column.bitAt nul q
        · rfl
        · rw [hb] at h; rw [← h] at hf; simp at hf
      have h := raw_wordsFoR_of_bit t ws nul hws q (by omega) hnq (hm q hq hnq)
      rw [Array.getElem?_eq_getElem (show q < (Enc.raw .i64 m (wordsFoR ws nul 1 t.unsigned t.forbidden)).size by omega)] at h
      simp [Option.some.inj h]

/-- `kasc`'s grade holds no null: it is `wordsFoR` of the permutation (`asc_perm`). -/
theorem kasc_plain {N : USize} {es : List (AscKey × Enc)} {vs : List Enc} {p : Enc} (h : kasc N es = .ok (vs, p)) :
    hasNul p = false := by
  obtain ⟨_, he, -⟩ := asc_perm _ _ _ _ h; rw [he]; exact hasNul_wordsFoR _

/-- `kseen`'s group and first-row columns hold no null: both are `wordsFoR` (`kseen_ok`). -/
theorem kseen_plain {n : USize} {es : List (AscKey × Enc)} {k : Nat} {g f : Enc} (h : kseen n es = .ok (k, g, f)) :
    hasNul g = false ∧ hasNul f = false := by
  obtain ⟨-, hg, hf⟩ := kseen_ok h; rw [hg, hf]; exact ⟨hasNul_wordsFoR _, hasNul_wordsFoR _⟩

/-- **`kasc`'s grade**: `p` reads as the stable grade `ps` of the codes (`Verify.asc_perm_grade`), and the `kseen` key
of sorted row `q` (over the sorted columns `vs`) is input row `ps[q]`'s: every key column is `Enc.WF` (so its
`hasNul` is its rows' flags) and, where it holds a null, `Enc.NoMin` (`asc_col_row`). -/
theorem kasc_grade {N : USize} {es : List (AscKey × Enc)} {vs : List Enc} {p : Enc}
    (ha : kasc N es = .ok (vs, p))
    (hwf : ∀ x ∈ es, ∃ t, Enc.WF t N x.2 ∧ (hasNul x.2 = true → Enc.NoMin x.1.type N x.2)) :
    ∃ cs, es.mapM (ascCol N) = .ok cs ∧
      Enc.raw .i64 N p = ((ascGrade N.toNat (ascKeys N es)).map Nat.toUInt64).toArray ∧
      ∀ q (hq : q < (ascGrade N.toNat (ascKeys N es)).length),
        seenKey N ((es.map (·.1)).zip vs) q = seenKey N es (ascGrade N.toNat (ascKeys N es))[q] := by
  obtain ⟨ps, hp, hperm, hvl, hcol⟩ := asc_perm N es vs p ha
  obtain ⟨cs, hc, -⟩ := kasc_ok ha
  have hpsg := asc_perm_grade ha hp hperm
  have hrp : Enc.raw .i64 N p = (ps.map Nat.toUInt64).toArray := by
    rw [hp]; exact (wordsFoR_closed _ (by simp [show ps.length = N.toNat by simpa using hperm.length_eq])).2.1
  refine ⟨cs, hc, hpsg ▸ hrp, fun q hq => ?_⟩
  revert hq; rw [← hpsg]; intro hq
  -- the sorted columns hold input row `ps[q]`'s words at row `q`, so every code does (`ascKeys_row`), `cells` keys' too
  simp only [seenKey]
  have hc : ∀ c (h : c < ((es.map (·.1)).zip vs).length) (h' : c < es.length),
      (nulWords N vs[c] (Enc.raw .i64 N vs[c]))[q]? = (nulWords N es[c].2 (Enc.raw .i64 N es[c].2))[ps[q]]? ∧
        hasNul vs[c] = hasNul es[c].2 ∧ (foRNuls N vs[c])[q]? = (foRNuls N es[c].2)[ps[q]]? := fun c h h' => by
    obtain ⟨ws, nul, hv, hws, hwq, h0, h1⟩ := hcol c es[c] (vs[c]'(by simp at h; omega)) (List.getElem?_eq_getElem h')
      (List.getElem?_eq_getElem _)
    obtain ⟨t, hw, hM⟩ := hwf es[c] (List.getElem_mem h')
    exact asc_col_row hw hM hv hws hwq h0 h1 hperm q hq
  refine ascKeys_row (List.map_fst_zip (by simp [hvl])) (fun c h h' => ?_) fun c h h' => ?_
  · simp only [List.getElem_zip]; exact (hc c h h').1
  · simp only [List.getElem_zip]; exact (hc c h h').2

/-- **Every key column of a side is a column**, `Enc.WF` at some type and the side's `n`: an atom's and a sum's
tag are their `Arr`'s, a `cells` key is `.pos`, a summand's are those of the side gathered from it, and a `1+atom t`
band is its own `Opt` column, which holds its nulls in band (`kasc` codes them first, `nulCodes`). -/
theorem ColB.enc_wf {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) : Enc.WF t n (ColB.enc x) := by
  cases o <;> exact x.wf

theorem ColB.enc_noMin {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) :
    hasNul (ColB.enc x) = true → Enc.NoMin t n (ColB.enc x) := by
  cases o
  · exact fun h => absurd (x.plain.symm.trans h) Bool.false_ne_true
  · exact fun _ => x.noMin

/-- What `cellsCols` answers, unfolded: the one `cells` key, or at a span side (`Vals.isSpan`, every row owned) the
two `colMap` columns `l`, `k`: `(lo, hi)` with every empty cell `(0, 0)` (`span_words`). -/
theorem cellsCols_ok {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c}
    {fs es : List (AscKey × Enc)} (h : cellsCols n c lo hi f fs = .ok es) :
    es = [(.cells n c (ColB.enc lo) (ColB.enc hi) fs, .pos)] ∨
      (o = false ∧ Vals.isSpan f = true ∧ ∃ e l k, colMap .lt n (ColB.enc lo) (ColB.enc hi) = .ok e ∧
        colMap .mul n (ColB.enc lo) e = .ok l ∧ colMap .mul n (ColB.enc hi) e = .ok k ∧
        es = [(.atom .i64, l), (.atom .i64, k)]) := by
  unfold cellsCols at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i e he
    split at h; · cases h
    rename_i l hl
    split at h; · cases h
    rename_i k hk
    cases h
    exact .inr ⟨hs.1, hs.2, e, l, k, he, hl, hk, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h; exact .inl h.symm

theorem ValsB.cols_wf : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → {es : List (AscKey × Enc)} →
    ValsB.cols x = .ok es → ∀ c ∈ es, ∃ t, Enc.WF t n c.2 ∧ (hasNul c.2 = true → Enc.NoMin c.1.type n c.2)
  | _, .atom t, _, x, _, h, c, hc => by
    simp only [ValsB.cols, Except.ok.injEq] at h; subst h
    rw [List.mem_singleton.1 hc]; exact ⟨t, ColB.enc_wf x, ColB.enc_noMin x⟩
  | _, .prod _ _, _, x, _, h, c, hc => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i h1
    split at h; · cases h
    rename_i h2
    cases h
    rcases List.mem_append.1 hc with hc | hc
    · exact ValsB.cols_wf _ h1 c hc
    · exact ValsB.cols_wf _ h2 c hc
  | _, .arr _, _, ⟨_, _, _, _⟩, _, h, c, hc | _, .set _, _, ⟨_, _, _, _⟩, _, h, c, hc | _, .bag _, _, ⟨_, _, _, _⟩, _, h, c, hc
  | _, .nonEmpty _, _, ⟨_, _, _, _⟩, _, h, c, hc | _, .vec _ _, _, ⟨_, _, _, _⟩, _, h, c, hc => by
    simp only [ValsB.cols, bind, Except.bind] at h
    split at h; · cases h
    rcases cellsCols_ok h with rfl | ⟨rfl, -, e, l, k, he, hl, hk, rfl⟩
    · rw [List.mem_singleton.1 hc]; exact ⟨.i64, trivial, fun h => by simp [hasNul] at h⟩
    have hkk := colMap_closed (by lockstep) hk
    have hll := colMap_closed (by lockstep) hl
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact ⟨.i64, hll.2.1, fun h => absurd (hll.2.2.symm.trans h) Bool.false_ne_true⟩
    · exact ⟨.i64, hkk.2.1, fun h => absurd (hkk.2.2.symm.trans h) Bool.false_ne_true⟩
  | _, .fix _, _, ⟨_, _, _, _, _⟩, _, h, c, hc => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    cases h; rw [List.mem_singleton.1 hc]; exact ⟨.i64, trivial, fun h => by simp [hasNul] at h⟩
  | _, .sum _ _, _, s, _, h, c, hc => by
    rcases hv : s.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩
    · simp only [ValsB.cols, hv, sumColsOf, Except.ok.injEq] at h; subst h
      rw [List.mem_singleton.1 hc]; exact ⟨_, x.wf, fun _ => x.noMin⟩
    obtain ⟨xs, ys, rfl, hxs, hys⟩ := ValsB.cols_sum hv h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨.u1, tag.wf, fun h => absurd (tag.plain.symm.trans h) Bool.false_ne_true⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact ValsB.cols_wf _ hxs c hc
    · exact ValsB.cols_wf _ hys c hc
  | _, .one, _, _, _, h, c, hc => by
    simp only [ValsB.cols, Except.ok.injEq] at h; subst h; cases hc

/-- **The sorted rows' key at `q` is input row `ps[q]`'s**, `ps` the permutation `asc_perm` reads `p` as: `kasc_grade`
on a side's columns (`ValsB.cols_wf`). -/
theorem Vals.sorted_key {A : Obj} {n : USize} {x : Vals A n} {es : List (AscKey × Enc)} (hes : ValsB.cols x = .ok es)
    {vs : List Enc} {p : Enc} (ha : kasc n es = .ok (vs, p)) {ps : List Nat}
    (hp : p = wordsFoR (ps.map Nat.toUInt64).toArray) (hperm : ps.Perm (List.range n.toNat)) :
    ∀ q (hq : q < ps.length), seenKey n ((es.map (·.1)).zip vs) q = seenKey n es ps[q] := by
  obtain ⟨-, -, -, hk⟩ := kasc_grade ha (ValsB.cols_wf x hes)
  rw [asc_perm_grade ha hp hperm]; exact hk

/-- A column `kasc` reads is one every kernel reads: `ascCol` answers only on `foRWords`' columns. -/
theorem Verify.ascCol_valid {m : USize} {c : AscKey × Enc} {xk : Array UInt64 × List (Array UInt64)}
    (h : ascCol m c = .ok xk) : Kernel.Enc.Valid m c.2 := by
  obtain ⟨a, e⟩ := c
  cases a with
  | atom t =>
    rw [ascCol] at h
    split at h; · cases h
    cases hw : ascWords m (t, e) with
    | error s => simp [hw, Functor.map, Except.map] at h
    | ok x => exact (foRWords_valid _ _ _).2 _ (ascWords_foR hw)
  | cells n c lo hi els =>
    rw [ascCol] at h
    cases hix : foRWords "asc: cells" m e with
    | error s => simp [hix, bind, Except.bind] at h
    | ok ix => exact (foRWords_valid _ _ _).2 _ hix

/-- **Equal order codes of one column, equal elements**: where `kasc` reads `x` (`ascCol` answers), `x` is a column
every kernel reads, and rows with equal codes (`seenKey`) hold one atom (`ascOrd_atom`), so one element. -/
theorem Arr.eq_of_codes {t : QAtomicType} {n : USize} (x : Arr t n) {cs}
    (hc : [(.atom t, x.enc)].mapM (ascCol n) = .ok cs) : Kernel.Enc.Valid n x.enc ∧ ∀ i i' : Fin n.toNat,
      seenKey n [(.atom t, x.enc)] i = seenKey n [(.atom t, x.enc)] i' → x.get i = x.get i' := by
  obtain ⟨hlen, hf⟩ := mapM_ok hc
  have hac := hf 0 _ (cs[0]'(by simp at hlen; omega)) rfl (List.getElem?_eq_getElem _)
  obtain ⟨f, hof⟩ := (ascCol_ok hac).2.2.2 t rfl
  have hv := ascCol_valid hac
  refine ⟨hv, fun i i' hk => ?_⟩
  simp only [seenKey, ascKeys, ascKey, nulCodes, nulWords, Arr.plain, Bool.false_eq_true, if_false, List.nil_append, List.append_nil, List.map_cons, List.map_nil, hof, Option.getD_some, List.cons.injEq, and_true,
    Array.getElem?_map] at hk
  exact Arr.get_eq_of_raw x x hv hv i i' fun hg a b ha hb hu =>
    (ascOrd_atom hof hg hu).1 (by simpa only [ha, hb, Option.map_some, Option.getD_some] using hk)

/-- **`Arr.eq_of_codes` with nulls**: rows of an `Opt` with equal order codes (`nulCodes`: the null column, then the
word codes with `0` at a null) carry one null flag and, off a null, one atom, so one element. -/
theorem Opt.eq_of_codes {t : QAtomicType} {n : USize} (x : Opt t n) {cs}
    (hc : [(.atom t, x.enc)].mapM (ascCol n) = .ok cs) : Kernel.Enc.Valid n x.enc ∧ ∀ i i' : Fin n.toNat,
      seenKey n [(.atom t, x.enc)] i = seenKey n [(.atom t, x.enc)] i' → x.get i = x.get i' := by
  obtain ⟨hlen, hf⟩ := mapM_ok hc
  have hac := hf 0 _ (cs[0]'(by simp at hlen; omega)) rfl (List.getElem?_eq_getElem _)
  obtain ⟨hraw, hsz, -, hat⟩ := ascCol_ok hac
  obtain ⟨f, hof⟩ := hat t rfl
  have hv := ascCol_valid hac
  dsimp only at hof hv hraw
  have hs : (Enc.raw .i64 n x.enc).size = n.toNat := by rw [← hraw]; exact hsz
  refine ⟨hv, fun i i' hk => ?_⟩
  have hbit : ∀ q : Fin n.toNat, ∃ u, (foRNuls n x.enc)[q.1]? = some u ∧ (u = 0 ∨ u = 1) := fun q => by
    rw [foRNuls_bit n x.enc q.2]; split <;> simp
  obtain ⟨u, hu, hu2⟩ := hbit i
  obtain ⟨u', hu', hu2'⟩ := hbit i'
  have hw := Array.getElem?_eq_getElem (show i.1 < _ by rw [hs]; exact i.2)
  have hw' := Array.getElem?_eq_getElem (show i'.1 < _ by rw [hs]; exact i'.2)
  simp only [seenKey, ascKeys, ascKey, nulCodes, nulWords, hof, Option.getD_some, List.append_nil] at hk
  cases hN : hasNul x.enc
  · have h0 := foRNuls_plain x.wf hN i.2
    have h0' := foRNuls_plain x.wf hN i'.2
    simp only [hN, Bool.false_eq_true, if_false, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq,
      and_true, Array.getElem?_map, hw, hw', Option.map_some, Option.getD_some] at hk
    exact Opt.get_eq_of_raw x x i i' (h0.trans h0'.symm) fun _ hg a b ha hb hh => by
      rw [hw] at ha; rw [hw'] at hb; cases ha; cases hb; exact (ascOrd_atom hof hg hh).1 hk
  · simp only [hN, if_true, List.singleton_append, List.map_cons, List.map_nil, List.cons.injEq, and_true,
      Array.getElem?_map, Array.getElem?_mapIdx, hu, hu', hw, hw', Option.map_some, Option.getD_some] at hk
    have huu : u = u' := by
      rcases hu2 with rfl | rfl <;> rcases hu2' with rfl | rfl <;> first | rfl | exact absurd hk.1 (by decide)
    subst huu
    refine Opt.get_eq_of_raw x x i i' (hu.trans hu'.symm) fun h0 hg a b ha hb hh => ?_
    rw [hu] at h0; cases h0
    rw [hw] at ha; rw [hw'] at hb; cases ha; cases hb
    exact (ascOrd_atom hof hg hh).1 (by simpa using hk.2)

/-- **A duplicate-free list inside another is as long as it exactly when it holds all of it**: an element of `l₂`
missing from `l₁` leaves `l₁` inside `l₂` less that element (`nodup_length_le`). -/
theorem nodup_length_eq_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α} (d₁ : l₁.Nodup) (d₂ : l₂.Nodup)
    (h : l₁ ⊆ l₂) : l₁.length = l₂.length ↔ l₂ ⊆ l₁ :=
  ⟨fun e y hy => Classical.byContradiction fun hn => by
      have := List.Nodup.length_le_of_subset d₁ fun x hx => (List.mem_erase_of_ne (a := x) (b := y) fun e' => hn (by rw [← e']; exact hx)).2 (h hx)
      rw [List.length_erase_of_mem hy] at this
      have := List.length_pos_of_mem hy; omega,
   fun h' => Nat.le_antisymm (List.Nodup.length_le_of_subset d₁ h) (List.Nodup.length_le_of_subset d₂ h')⟩

/-- **Two lists ascending by a strict order `lt` with the same elements are equal**: their heads are each other's
least element. -/
theorem pairwise_eq_of_mem {α : Type} {lt : α → α → Prop} (hirr : ∀ x, ¬lt x x)
    (hasym : ∀ x y, lt x y → ¬lt y x) : ∀ {l l' : List α}, l.Pairwise lt → l'.Pairwise lt →
      (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hm => absurd ((hm y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, hm => absurd ((hm x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: xs, y :: ys, h, h', hm => by
    rw [List.pairwise_cons] at h h'
    have exy : x = y := by
      rcases List.mem_cons.1 ((hm x).1 (List.mem_cons_self ..)) with e | hx; · exact e
      rcases List.mem_cons.1 ((hm y).2 (List.mem_cons_self ..)) with e | hy; · exact e.symm
      exact absurd (h.1 y hy) (hasym _ _ (h'.1 x hx))
    subst exy
    refine congrArg _ (pairwise_eq_of_mem hirr hasym h.2 h'.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · rcases List.mem_cons.1 ((hm z).1 (List.mem_cons_of_mem _ hz)) with e | e
      · subst e; exact absurd (h.1 _ hz) (hirr _)
      · exact e
    · rcases List.mem_cons.1 ((hm z).2 (List.mem_cons_of_mem _ hz)) with e | e
      · subst e; exact absurd (h'.1 _ hz) (hirr _)
      · exact e

/-- The positions below `m` that pass `P`, ascending. -/
theorem exists_range_filter (m : Nat) (P : (j : Nat) → j < m → Prop) :
    ∃ L : List Nat, L.Pairwise (· < ·) ∧ ∀ j, j ∈ L ↔ ∃ hj : j < m, P j hj := by
  classical
  refine ⟨(List.range m).filter fun j => decide (∃ hj : j < m, P j hj), (pairwise_range m).filter _, fun j => ?_⟩
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- A `flatMap` of blocks of one length is equal exactly where each block is. -/
theorem flatMap_eq_iff {α β : Type} {k : Nat} {F G : α → List β} (hF : ∀ a, (F a).length = k)
    (hG : ∀ a, (G a).length = k) : ∀ l : List α, l.flatMap F = l.flatMap G ↔ ∀ a ∈ l, F a = G a
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h; obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hF, hG])
      exact ⟨h1, (flatMap_eq_iff hF hG l).1 h2⟩
    · rintro ⟨h1, h2⟩; rw [h1, (flatMap_eq_iff hF hG l).2 h2]

/-- The positions below `c` in the window `[a, b)` are `range'` from the window's start clamped to `[0, c]`. -/
theorem filter_range_window (a b : Int) : ∀ c : Nat,
    (List.range c).filter (fun k : Nat => decide (a ≤ (k : Int) ∧ (k : Int) < b)) =
      List.range' (min (max a 0).toNat c) ((min b (c : Int)).toNat - min (max a 0).toNat c)
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.filter_append, filter_range_window a b c]
    by_cases h : a ≤ (c : Int) ∧ (c : Int) < b
    · rw [List.filter_cons, List.filter_nil, if_pos (decide_eq_true h)]
      have e1 : min (max a 0).toNat (c + 1) = min (max a 0).toNat c := by omega
      have e2 : (min b ((c + 1 : Nat) : Int)).toNat - min (max a 0).toNat c =
          ((min b (c : Int)).toNat - min (max a 0).toNat c) + 1 := by omega
      rw [e1, e2, List.range'_concat]
      congr 2; omega
    · rw [List.filter_cons, List.filter_nil, if_neg fun e => h (of_decide_eq_true e), List.append_nil]
      by_cases h0 : (min b (c : Int)).toNat - min (max a 0).toNat c = 0
      · rw [h0, show (min b ((c + 1 : Nat) : Int)).toNat - min (max a 0).toNat (c + 1) = 0 by omega]; rfl
      · congr 1 <;> omega

/-- `filterMap` of an `if` is a `filter` then a `map`. -/
theorem filterMap_ite {α β : Type} (p : α → Bool) (g : α → β) : ∀ l : List α,
    l.filterMap (fun x => if p x then some (g x) else none) = (l.filter p).map g
  | [] => rfl
  | x :: l => by by_cases h : p x <;> simp [h, filterMap_ite p g l]

/-- Two runs of `g` from `s` and `s'` are equal exactly where they have one length and agree position by position. -/
theorem map_range'_eq_iff {β : Type} (g : Nat → β) (s l s' l' : Nat) :
    (List.range' s l).map g = (List.range' s' l').map g ↔ l = l' ∧ ∀ k < l, g (s + k) = g (s' + k) := by
  constructor
  · intro h
    have hl : l = l' := by simpa using congrArg List.length h
    subst hl
    refine ⟨rfl, fun k hk => ?_⟩
    have := congrArg (·[k]?) h
    simpa [List.getElem?_map, List.getElem?_range', hk] using this
  · rintro ⟨rfl, h⟩
    exact List.ext_getElem (by simp) fun k h1 _ => by simp at h1; simp [h k h1]

/-- `cellFns`' codes at two words, for any start `s` and length `len ≤ c`: equal exactly where the lengths are and the
payload codes `ks` agree element by element. -/
theorem cellBlocks_eq_iff (c : Nat) (s len : UInt64 → Nat) (ks : List (Array UInt64))
    (r r' : UInt64) (hr : len r ≤ c) (hr' : len r' ≤ c) :
    (List.range c).flatMap (fun j => (if j < len r then 1 else 0) ::
        ks.map (fun x => if j < len r then x[s r + j]?.getD 0 else 0)) =
      (List.range c).flatMap (fun j => (if j < len r' then 1 else 0) ::
        ks.map (fun x => if j < len r' then x[s r' + j]?.getD 0 else 0)) ↔
      len r = len r' ∧ ∀ k < len r, ks.map (·[s r + k]?.getD 0) = ks.map (·[s r' + k]?.getD 0) := by
  rw [flatMap_eq_iff (k := ks.length + 1) (by simp) (by simp)]
  simp only [List.mem_range, List.cons.injEq]
  constructor
  · intro h
    have hl : len r = len r' := by
      have h1 := fun j (hj : j < c) => (h j hj).1
      rcases Nat.lt_trichotomy (len r) (len r') with hlt | heq | hlt
      · have := h1 (len r) (by have := hr'; omega); simp [hlt] at this
      · exact heq
      · have := h1 (len r') (by have := hr; omega); simp [hlt] at this
    refine ⟨hl, fun k hk => ?_⟩
    have := (h k (by have := hr; omega)).2
    simpa [hk, show k < len r' by omega] using this
  · rintro ⟨hl, h⟩ j hj
    by_cases hk : j < len r
    · simpa [hk, show j < len r' by omega] using h j hk
    · simp [hk, show ¬ j < len r' by omega]

/-- **Equal codes of two cells** (`cellFns`): the cells the words `r` and `r'` name have one length and equal payload
codes `ks` element by element. -/
theorem cellFns_eq_iff (c : Nat) (lo hi : Array UInt64) (ks : List (Array UInt64)) (r r' : UInt64)
    (hr : cellLen lo hi r ≤ c) (hr' : cellLen lo hi r' ≤ c) :
    (cellFns c lo hi ks).map (· r) = (cellFns c lo hi ks).map (· r') ↔
      cellLen lo hi r = cellLen lo hi r' ∧ ∀ k < cellLen lo hi r,
        ks.map (·[cellStart lo r + k]?.getD 0) = ks.map (·[cellStart lo r' + k]?.getD 0) := by
  simp only [cellFns, List.map_flatMap, List.map_cons, List.map_map, Function.comp_def]
  exact cellBlocks_eq_iff c (cellStart lo) (cellLen lo hi) ks r r' hr hr'

/-- `Opt.get` at an `i64` column off a null: the raw word read as an `Int64` (`Arr.get_i64` at a column with nulls). -/
theorem Opt.get_i64 {n : USize} (x : Opt .i64 n) (i : Fin n.toNat) (h : x.isNul i = false) :
    x.get i = some ((Enc.raw .i64 n x.enc)[i.1]?.getD 0).toInt64 := by
  have hw := x.wf
  rw [Opt.get_ne x i (by decide), h]
  simp only [Bool.false_eq_true, if_false]
  congr 1
  clear h
  cases hc : x.enc <;> rw [hc] at hw <;>
    simp_all [Enc.WF, Enc.get, Enc.raw, QAtomicType.width, Column.atomOfBits, Dep.Carrier.of?, foRBits_starts]

/-- No row of the atom column `x` is flagged null (`foRNuls`). -/
def ColB.Flat {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) : Prop :=
  ∀ i : Fin n.toNat, (foRNuls n (ColB.enc x))[i.1]? = some 0

/-- **An `i64` column's row `i`, `ColB.get`, where it is not flagged null**: its raw word read as an `Int64`. -/
theorem ColB.get_i64 {o : Bool} {n : USize} (x : ColB o .i64 n) {i : Fin n.toNat}
    (hn : (foRNuls n (ColB.enc x))[i.1]? = some 0) :
    ColB.get x i = ((Enc.raw .i64 n (ColB.enc x))[i.1]?.getD 0).toInt64 := by
  cases o
  · exact Arr.get_i64 x i
  · have h := Opt.get_i64 x i ((Opt.isNul_eq_false x i).2 hn)
    simp only [ColB.get, h, Option.getD_some]
    try rfl

/-- An `Arr` has no null row (`hasNul = false`), so every lemma about a `ColB.Flat` column holds of it. -/
theorem Arr.flat {t : QAtomicType} {n : USize} (x : Arr t n) : ColB.Flat (o := false) x :=
  fun i => foRNuls_plain x.2.1 x.2.2 i.2

/-- A row the column `x` owns (`ColB.OwnedOn`) is not flagged null. -/
theorem ColB.flag_of_owned {o : Bool} {n : USize} {P : Fin n.toNat → Prop} (x : ColB o .i64 n)
    (hx : ColB.OwnedOn x P) (i : Fin n.toNat) (hp : P i) : (foRNuls n (ColB.enc x))[i.1]? = some 0 := by
  cases o
  · exact Arr.flat x i
  · refine Classical.byContradiction fun hf => (hx i).1 hp ?_
    have hN : x.isNul i = true := by
      cases h : x.isNul i
      · exact absurd ((Opt.isNul_eq_false x i).1 h) hf
      · rfl
    rw [Opt.get_ne x i (by decide), hN, if_pos rfl]

/-- A row an `Opt` `i64` column does not own (`ColB.OwnedOn`) is flagged null: its filler is the null. -/
theorem ColB.flag_of_unowned {n : USize} {P : Fin n.toNat → Prop} (x : ColB true .i64 n)
    (hx : ColB.OwnedOn x P) (i : Fin n.toNat) (hp : ¬P i) : (foRNuls n (ColB.enc x))[i.1]? ≠ some 0 := fun hf => by
  have h := Opt.get_i64 x i ((Opt.isNul_eq_false x i).2 hf)
  rw [(hx i).2 hp] at h
  cases h

/-- `nulWords` at a row not flagged null is the word there. -/
theorem nulWords_get {m : USize} {e : Enc} {c : Array UInt64} {i : Nat} (h : (foRNuls m e)[i]? = some 0) :
    (nulWords m e c)[i]? = c[i]? := by
  unfold nulWords; split
  · simp only [Array.getElem?_mapIdx, h, Option.getD_some]; cases c[i]? <;> rfl
  · rfl

/-- `nulWords` at a row flagged null is `0`. -/
theorem nulWords_nul {t : QAtomicType} {m : USize} {e : Enc} (hw : Enc.WF t m e) (c : Array UInt64) {i : Nat}
    (hi : i < m.toNat) (h : (foRNuls m e)[i]? ≠ some 0) : (nulWords m e c)[i]?.getD 0 = 0 := by
  unfold nulWords; split
  · have hlt : i < (foRNuls m e).size := by rw [foRNuls_size]; exact hi
    have h0 : (foRNuls m e)[i]? = some (foRNuls m e)[i] := Array.getElem?_eq_getElem hlt
    have hne : (foRNuls m e)[i] ≠ 0 := fun h' => h (by rw [h0, h'])
    simp only [Array.getElem?_mapIdx, h0, Option.getD_some]
    cases c[i]? <;> simp [hne]
  · rename_i hN; exact absurd (foRNuls_plain hw (Bool.eq_false_iff.2 hN) hi) h

/-- A `cells` key over the rows `.pos`, at row `q`: `cellFns` over `lo` and `hi` with each row null in either zeroed,
`ascCol`'s reading. -/
theorem seenKey_cells {n c : USize} {lo hi : Enc} {fs : List (AscKey × Enc)} (q : Fin n.toNat) :
    seenKey n [(AscKey.cells n c lo hi fs, .pos)] q = (cellFns c.toNat (nulWords n lo (Enc.raw .i64 n lo))
      (nulWords n lo (nulWords n hi (Enc.raw .i64 n hi))) (ascKeys c fs)).map (· q.1.toUInt64) := by
  have hp : ∀ x, nulWords n .pos x = x := fun x => by simp [nulWords, hasNul]
  simp [seenKey, ascKeys, ascKey, hp, List.map_map, Function.comp_def, Enc.raw, q.2]

/-- `cellFns` at the word `r` reads only cell `r`'s start and length. -/
theorem cellFns_congr (c : Nat) {lo hi lo' hi' : Array UInt64} (ks : List (Array UInt64)) {r : UInt64}
    (hs : cellStart lo r = cellStart lo' r) (hl : cellLen lo hi r = cellLen lo' hi' r) :
    (cellFns c lo hi ks).map (· r) = (cellFns c lo' hi' ks).map (· r) := by
  simp only [cellFns, List.map_flatMap, List.map_cons, List.map_map, Function.comp_def, hs, hl]

/-- A `cells` key at a row null in neither `lo` nor `hi`: `cellFns` over their raw words. -/
theorem seenKey_cells_raw {n c : USize} {lo hi : Enc} {fs : List (AscKey × Enc)} (q : Fin n.toNat)
    (hl : (foRNuls n lo)[q.1]? = some 0) (hh : (foRNuls n hi)[q.1]? = some 0) :
    seenKey n [(AscKey.cells n c lo hi fs, .pos)] q =
      (cellFns c.toNat (Enc.raw .i64 n lo) (Enc.raw .i64 n hi) (ascKeys c fs)).map (· q.1.toUInt64) := by
  have hu : (q.1.toUInt64).toNat = q.1 := by
    have := q.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  rw [seenKey_cells]
  apply cellFns_congr <;> simp only [cellStart, cellLen, hu, nulWords_get hl, nulWords_get hh]

/-- A row of an `Opt` read as its element, where it is not null. -/
theorem Opt.get_eq_of_getD {t : QAtomicType} {n : USize} (x : Opt t n) (i i' : Fin n.toNat) (hi : x.get i ≠ none)
    (hi' : x.get i' ≠ none) (h : (x.get i).getD default = (x.get i').getD default) : x.get i = x.get i' := by
  cases h1 : x.get i with
  | none => exact absurd h1 hi
  | some a =>
    cases h2 : x.get i' with
    | none => exact absurd h2 hi'
    | some b => rw [h1, h2] at h; exact congrArg some h

/-- **An owned cell lies in its payload**: `cellStart` and `cellLen` read `0 ≤ lo ≤ hi ≤ c` as they are. -/
theorem cell_le_of {o : Bool} {n c : USize} {lo hi : ColB o .i64 n} {i : Fin n.toNat}
    (hlo : (foRNuls n (ColB.enc lo))[i.1]? = some 0) (hhi : (foRNuls n (ColB.enc hi))[i.1]? = some 0)
    (hc : 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int)) :
    cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64 +
      cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64 ≤ c.toNat := by
  have hu : (i.1.toUInt64).toNat = i.1 := by
    have := i.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [cellLen, cellStart, hu, ← ColB.get_i64 lo hlo, ← ColB.get_i64 hi hhi]; omega

/-- **A cell of a `WF` side lies in its payload**: `cell_le_of` at an `arr` side. -/
theorem ValsB.cell_le {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c} {P : Fin n.toNat → Prop}
    {i : Fin n.toNat} (hlo : (foRNuls n (ColB.enc lo))[i.1]? = some 0) (hhi : (foRNuls n (ColB.enc hi))[i.1]? = some 0)
    (hw : ValsB.WFOn (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ P) (hp : P i) :
    cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64 +
      cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64 ≤ c.toNat :=
  cell_le_of hlo hhi (hw.2.2.1 i hp)

/-- **A cell is its payload rows**: the rows `r` from `cellStart` for `cellLen` rows (`cellFns`' reading of `lo` and
`hi` at the row's own word); `sliceRows`' clamp to `[0, c)` is the identity on a cell inside its payload, so `d` is
never read. -/
theorem sliceRows_cell {α : Type} {o : Bool} {n c : USize} {lo hi : ColB o .i64 n} (r : Fin c.toNat → α) (d : α)
    (i : Fin n.toNat) (hlo : (foRNuls n (ColB.enc lo))[i.1]? = some 0) (hhi : (foRNuls n (ColB.enc hi))[i.1]? = some 0)
    (hc : 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int)) :
    sliceRows lo hi i r =
      (List.range' (cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64)
        (cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64)).map
        fun k => if h : k < c.toNat then r ⟨k, h⟩ else d := by
  have hu : (i.1.toUInt64).toNat = i.1 := by
    have := i.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  have hfr : (List.finRange c.toNat).map Fin.val = List.range c.toNat := List.ext_getElem (by simp) (by simp)
  obtain ⟨h1, h2, h3⟩ := hc
  have hs : cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64 = min (max (ColB.get lo i).toInt 0).toNat c.toNat := by
    simp only [cellStart, hu, ← ColB.get_i64 lo hlo]; omega
  have hl : cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64 =
      (min (ColB.get hi i).toInt (c.toNat : Int)).toNat - min (max (ColB.get lo i).toInt 0).toNat c.toNat := by
    simp only [cellLen, cellStart, hu, ← ColB.get_i64 lo hlo, ← ColB.get_i64 hi hhi]; omega
  rw [hs, hl]
  simp only [sliceRows]
  rw [← filter_range_window, ← filterMap_ite, ← hfr, List.filterMap_map]
  exact congrArg (fun F => List.filterMap F _) (funext fun j => by simp [j.2])

/-- **An `arr` side's row is its cell**: `sliceRows_cell` at the payload's rows. -/
theorem ValsB.row_arr {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c} (i : Fin n.toNat)
    (hlo : (foRNuls n (ColB.enc lo))[i.1]? = some 0) (hhi : (foRNuls n (ColB.enc hi))[i.1]? = some 0)
    (hc : 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int)) :
    ValsB.row (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ i =
      (List.range' (cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64)
        (cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64)).map
        fun k => if h : k < c.toNat then ValsB.row f ⟨k, h⟩ else B.dflt :=
  sliceRows_cell (ValsB.row f) B.dflt i hlo hhi hc

/-- **A cell whose `lo` is its `hi` reads empty**, wherever it lies: no payload row is in `[lo, lo)`. -/
theorem Vals.row_empty {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c} (i : Fin n.toNat)
    (h : ColB.get lo i = ColB.get hi i) : ValsB.row (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ i = [] := by
  simp only [ValsB.row, sliceRows, h]
  exact List.filterMap_eq_nil_iff.2 fun j _ => if_neg fun ⟨h1, h2⟩ => by omega

theorem Verify.ascCodes_mapM : ∀ {m : USize} {es : List (AscKey × Enc)} {ks},
    ascCodes m es = .ok ks → ∃ cs, es.mapM (ascCol m) = .ok cs
  | _, [], _, _ => ⟨[], rfl⟩
  | m, e :: es, ks, h => by
    rw [ascCodes] at h; simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i c hc
    split at h; · cases h
    rename_i ks' hks
    obtain ⟨cs, hcs⟩ := ascCodes_mapM hks
    exact ⟨c :: cs, by simp [List.mapM_cons, hc, hcs, bind, Except.bind, pure, Except.pure]⟩

/-- A `cells` column `kasc` reads has a payload it reads: `ascCol` answers only where `ascCodes` does. -/
theorem Verify.ascCodes_of_cells {m n c : USize} {lo hi e : Enc} {els : List (AscKey × Enc)} {xk}
    (h : ascCol m (.cells n c lo hi els, e) = .ok xk) : ∃ ks, ascCodes c els = .ok ks := by
  rw [ascCol] at h
  cases hks : ascCodes c els with
  | ok ks => exact ⟨ks, rfl⟩
  | error s =>
    -- every step before `ascCodes` only fails or passes, and past them `ascCodes`' error is the answer
    exfalso; revert h; simp only [bind, Except.bind]
    repeat' (split <;> try simp_all)

/-- **A `cells` key over owned cells inside their payload**: `kasc` reads the payload's columns `fs`, and two owned rows
have equal codes exactly where their cells have one length and equal payload codes element by element
(`cellFns_eq_iff`); the key of an `arr` side and of a `fix F` side. -/
theorem cells_codes {o : Bool} {n c : USize} {lo hi : ColB o .i64 n} {fs : List (AscKey × Enc)}
    {P : Fin n.toNat → Prop} {cs} (hl : ColB.OwnedOn lo P) (hh : ColB.OwnedOn hi P)
    (hb : ∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int))
    (hc : [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)].mapM (ascCol n) = .ok cs) :
    (∀ i, P i → (foRNuls n (ColB.enc lo))[i.1]? = some 0 ∧ (foRNuls n (ColB.enc hi))[i.1]? = some 0) ∧
      (∃ cs', fs.mapM (ascCol c) = .ok cs') ∧
      ∀ i i' : Fin n.toNat, P i → P i' →
      (seenKey n [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)] i =
          seenKey n [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)] i' ↔
        cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64 =
          cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i'.1.toUInt64 ∧
        ∀ k < cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64,
          seenKey c fs (cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64 + k) =
            seenKey c fs (cellStart (Enc.raw .i64 n (ColB.enc lo)) i'.1.toUInt64 + k)) := by
  obtain ⟨hlen, hf⟩ := mapM_ok hc
  have hac := hf 0 _ (cs[0]'(by simp at hlen; omega)) rfl (List.getElem?_eq_getElem _)
  obtain ⟨ks, hks⟩ := ascCodes_of_cells hac
  have hfl := fun i hp => And.intro (ColB.flag_of_owned lo hl i hp) (ColB.flag_of_owned hi hh i hp)
  refine ⟨hfl, ascCodes_mapM hks, fun i i' hp hp' => ?_⟩
  have h1 := cell_le_of (hfl i hp).1 (hfl i hp).2 (hb i hp)
  have h2 := cell_le_of (hfl i' hp').1 (hfl i' hp').2 (hb i' hp')
  rw [seenKey_cells_raw i (hfl i hp).1 (hfl i hp).2, seenKey_cells_raw i' (hfl i' hp').1 (hfl i' hp').2,
    cellFns_eq_iff _ _ _ _ _ _ (by omega) (by omega)]
  rfl

/-- A `pos`-encoded array holds the positions: row `c` is `c`. -/
theorem Arr.get_of_isPos {n : USize} {P : Arr .i64 n} (h : (Arr.enc P).isPos = true) (c : Fin n.toNat) :
    P.get c = c.1.toUInt64.toInt64 := by
  rw [Arr.get_i64]
  obtain ⟨e, he⟩ := P; cases e <;> simp [Arr.enc, Enc.isPos] at h
  show ((Enc.raw .i64 n (.pos : Enc))[c.1]?.getD 0).toInt64 = _
  simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, c.2, if_true, Option.map_some, Option.getD_some]

/-- A cell over a `pos` payload holds its positions `lo … hi-1` (`sliceRows_cell`). -/
theorem sliceRows_pos {o : Bool} {n c : USize} {lo hi : ColB o .i64 n} {f : Arr .i64 c} (hf : (Arr.enc f).isPos = true)
    {i : Fin n.toNat} (hlo : (foRNuls n (ColB.enc lo))[i.1]? = some 0) (hhi : (foRNuls n (ColB.enc hi))[i.1]? = some 0)
    (hb : 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int)) :
    sliceRows lo hi i (ValsB.row (o := false) (A := .atom .i64) f) =
      (List.range' (ColB.get lo i).toInt.toNat ((ColB.get hi i).toInt.toNat - (ColB.get lo i).toInt.toNat)).map
        fun x => (x.toUInt64.toInt64 : Int64) := by
  have hle := cell_le_of hlo hhi hb
  rw [sliceRows_cell _ default i hlo hhi hb, ColB.get_i64 lo hlo, ColB.get_i64 hi hhi]
  have hu : i.1.toUInt64.toNat = i.1 := by
    have := i.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  simp only [cellLen, cellStart, hu] at hle ⊢
  refine List.map_congr_left fun x hx => ?_
  rw [List.mem_range'_1] at hx
  rw [dif_pos (by omega), Vals.row_atom, Arr.get_of_isPos hf]

/-- **The span key** (owner decision Z): cell `[A, B)` of a span side holds `A … B-1`, and its key `(A, B)`, every
empty cell taken as `(0, 0)`, is equal exactly where the contents are. -/
theorem Tab.spanKey_iff {A B A' B' : Nat} :
    ((if A < B then A else 0) = (if A' < B' then A' else 0) ∧ (if A < B then B else 0) = (if A' < B' then B' else 0)) ↔
      B - A = B' - A' ∧ ∀ j < B - A, A + j = A' + j := by
  split_ifs
  · exact ⟨fun ⟨_, _⟩ => ⟨by omega, fun _ _ => by omega⟩, fun ⟨_, h2⟩ => by have := h2 0 (by omega); omega⟩
  · exact ⟨fun ⟨_, _⟩ => (by omega : False).elim, fun ⟨_, _⟩ => (by omega : False).elim⟩
  · exact ⟨fun ⟨_, _⟩ => (by omega : False).elim, fun ⟨_, _⟩ => (by omega : False).elim⟩
  · exact ⟨fun _ => ⟨by omega, fun _ _ => by omega⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The words of `cellsCols`' span key at row `q`: `(lo, hi)` where `lo < hi`, else `(0, 0)`. -/
theorem span_words {n : USize} {lo hi : ColB false .i64 n} {e l k : Enc}
    (he : colMap .lt n (ColB.enc lo) (ColB.enc hi) = .ok e) (hl : colMap .mul n (ColB.enc lo) e = .ok l)
    (hk : colMap .mul n (ColB.enc hi) e = .ok k) {q : Nat} (hq : q < n.toNat) :
    (Enc.raw .i64 n l)[q]?.getD 0 = (if ((Enc.raw .i64 n (ColB.enc lo))[q]?.getD 0).toInt64 <
        ((Enc.raw .i64 n (ColB.enc hi))[q]?.getD 0).toInt64 then (Enc.raw .i64 n (ColB.enc lo))[q]?.getD 0 else 0) ∧
      (Enc.raw .i64 n k)[q]?.getD 0 = (if ((Enc.raw .i64 n (ColB.enc lo))[q]?.getD 0).toInt64 <
        ((Enc.raw .i64 n (ColB.enc hi))[q]?.getD 0).toInt64 then (Enc.raw .i64 n (ColB.enc hi))[q]?.getD 0 else 0) := by
  obtain ⟨ve, hev, hes⟩ := (colMap_get he).2 q hq
  obtain ⟨vl, hlv, hls⟩ := (colMap_get hl).2 q hq
  obtain ⟨vk, hkv, hks⟩ := (colMap_get hk).2 q hq
  simp only [Op.eval, Except.ok.injEq, reduceCtorEq, ↓reduceIte] at hev hlv hkv hes hls hks
  rw [hls, hks, Option.getD_some, Option.getD_some, ← hlv, ← hkv, hes, Option.getD_some, ← hev]
  by_cases h : ((Enc.raw .i64 n (ColB.enc lo))[q]?.getD 0).toInt64 < ((Enc.raw .i64 n (ColB.enc hi))[q]?.getD 0).toInt64 <;>
    simp [h, Op.w, Op.i]

/-- The order code of an `i64` word, `ascOrd .i64`. -/
theorem ascOrd_i64 : (ascOrd .i64).getD id = ordCode 8 false true := rfl

/-- `kseen`'s key of row `q` of a span side's two key columns: their order codes. -/
theorem seenKey_span {n : USize} {l k : Enc} (hl : (Enc.raw .i64 n l).size = n.toNat) (hk : (Enc.raw .i64 n k).size = n.toNat)
    (hl0 : hasNul l = false) (hk0 : hasNul k = false) {q : Nat} (hq : q < n.toNat) :
    seenKey n [(.atom .i64, l), (.atom .i64, k)] q =
      [ordCode 8 false true ((Enc.raw .i64 n l)[q]?.getD 0), ordCode 8 false true ((Enc.raw .i64 n k)[q]?.getD 0)] := by
  simp [seenKey, ascKeys, ascKey, nulCodes, nulWords, hl0, hk0, ascOrd_i64, Array.getElem?_eq_getElem, hl, hk, hq]

/-- `kseen`'s key of payload row `p` of a span side: the order code of `p`. -/
theorem seenKey_pos {c : USize} {p : Nat} (hp : p < c.toNat) :
    seenKey c [(.atom .i64, .pos)] p = [ordCode 8 false true p.toUInt64] := by
  simp [seenKey, ascKeys, ascKey, nulCodes, nulWords, hasNul, ascOrd_i64, Enc.raw, hp]

/-- `ordCode` at `i64` is one to one. -/
theorem ordCode_i64_inj {x y : UInt64} : ordCode 8 false true x = ordCode 8 false true y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := ordCode_inj (by decide) (by decide) h
  have hx := x.toNat_lt; have hy := y.toNat_lt
  exact UInt64.toNat_inj.1 (by rw [Nat.mod_eq_of_lt (by simpa using hx), Nat.mod_eq_of_lt (by simpa using hy)] at this; exact this)

/-- A non-negative `Int64` word is its `Nat` value, below `2^63`. -/
theorem toInt64_nonneg {x : UInt64} (h : 0 ≤ x.toInt64.toInt) : x.toNat < 2 ^ 63 ∧ x.toInt64.toInt = x.toNat := by
  have hx := toInt_toInt64 x
  have := x.toNat_lt
  split at hx
  · exact ⟨by assumption, hx⟩
  · omega

/-- **The span key's codes, cell by cell** (`Tab.spanKey_iff` on words): two owned cells inside a span payload of `c ≤ 2^63`
rows have equal key codes exactly where they have one length and equal payload codes element by element. -/
theorem span_eq_iff {a b a' b' : UInt64} {c : Nat} (hc : c ≤ 2 ^ 63)
    (h : 0 ≤ a.toInt64.toInt ∧ a.toInt64.toInt ≤ b.toInt64.toInt ∧ b.toInt64.toInt ≤ c)
    (h' : 0 ≤ a'.toInt64.toInt ∧ a'.toInt64.toInt ≤ b'.toInt64.toInt ∧ b'.toInt64.toInt ≤ c) :
    [ordCode 8 false true (if a.toInt64 < b.toInt64 then a else 0),
        ordCode 8 false true (if a.toInt64 < b.toInt64 then b else 0)] =
      [ordCode 8 false true (if a'.toInt64 < b'.toInt64 then a' else 0),
        ordCode 8 false true (if a'.toInt64 < b'.toInt64 then b' else 0)] ↔
      b.toInt64.toInt.toNat - a.toInt64.toInt.toNat = b'.toInt64.toInt.toNat - a'.toInt64.toInt.toNat ∧
        ∀ j < b.toInt64.toInt.toNat - a.toInt64.toInt.toNat,
          [ordCode 8 false true (a.toInt64.toInt.toNat + j).toUInt64] =
            [ordCode 8 false true (a'.toInt64.toInt.toNat + j).toUInt64] := by
  obtain ⟨ha, ha'⟩ := toInt64_nonneg h.1
  obtain ⟨hb, hb'⟩ := toInt64_nonneg (by omega : 0 ≤ b.toInt64.toInt)
  obtain ⟨hA, hA'⟩ := toInt64_nonneg h'.1
  obtain ⟨hB, hB'⟩ := toInt64_nonneg (by omega : 0 ≤ b'.toInt64.toInt)
  simp only [List.cons.injEq, and_true, ordCode_i64_inj]
  simp only [Int64.lt_iff_toInt_lt, ha', hb', hA', hB', Int.toNat_natCast, Int.ofNat_lt] at h h' ⊢
  simp only [← UInt64.toNat_inj, apply_ite UInt64.toNat, UInt64.toNat_zero]
  rw [Tab.spanKey_iff]
  refine and_congr_right fun hl => forall₂_congr fun j hj => ?_
  simp only [UInt64.toNat_ofNat', Nat.toUInt64_eq] 
  constructor
  · intro e; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact e
  · intro e; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *; exact e

/-- What `ValsB.cols` answers at an `arr` side, unfolded: one `cells` key over the payload's columns `fs`, which `kasc`
reads; two rows have equal codes exactly where their cells have one length and equal payload codes element by
element (`cellFns_eq_iff`); at a span side, the same of its two `(lo, hi)` columns (`Tab.spanKey_iff`). -/
theorem ValsB.cols_arr {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c}
    {P : Fin n.toNat → Prop} {es : List (AscKey × Enc)} {cs}
    (hw : ValsB.WFOn (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ P)
    (hes : ValsB.cols (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ = .ok es) (hc : es.mapM (ascCol n) = .ok cs) :
    (∀ i, P i → (foRNuls n (ColB.enc lo))[i.1]? = some 0 ∧ (foRNuls n (ColB.enc hi))[i.1]? = some 0) ∧
      ∃ fs, ValsB.cols f = .ok fs ∧ (∃ cs', fs.mapM (ascCol c) = .ok cs') ∧
      ∀ i i' : Fin n.toNat, P i → P i' →
      (seenKey n es i = seenKey n es i' ↔
        cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64 =
          cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i'.1.toUInt64 ∧
        ∀ k < cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) i.1.toUInt64,
          seenKey c fs (cellStart (Enc.raw .i64 n (ColB.enc lo)) i.1.toUInt64 + k) =
            seenKey c fs (cellStart (Enc.raw .i64 n (ColB.enc lo)) i'.1.toUInt64 + k)) := by
  simp only [ValsB.cols, bind, Except.bind] at hes
  split at hes; · cases hes
  rename_i fs hfs
  rcases cellsCols_ok hes with rfl | ⟨rfl, hs, e, l, k, he, hl, hk, rfl⟩
  · obtain ⟨hfl, hfs', hk⟩ := cells_codes hw.1 hw.2.1 hw.2.2.1 hc
    exact ⟨hfl, fs, hfs, hfs', hk⟩
  have hfl := fun i hp => And.intro (ColB.flag_of_owned lo hw.1 i hp) (ColB.flag_of_owned hi hw.2.1 i hp)
  have hl2 := (colMap_get hl).1
  have hk2 := (colMap_get hk).1
  have hl0 := (colMap_closed (by lockstep) hl).2.2
  have hk0 := (colMap_closed (by lockstep) hk).2.2
  cases B with
  | atom t =>
    cases t
    all_goals try (simp only [Vals.isSpan, Bool.false_eq_true] at hs; done)
    simp only [Vals.isSpan, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hpos : ColB.enc (o := false) f = .pos := by
      revert hs; show (Arr.enc f).isPos = true ∧ _ → Arr.enc f = .pos
      cases Arr.enc f <;> simp [Enc.isPos]
    refine ⟨hfl, [(.atom .i64, .pos)], by rw [← hpos]; rfl, ⟨[(Enc.raw .i64 c .pos, nulCodes c .pos ((Enc.raw .i64 c .pos).map (ordCode 8 false true)))], by
      have ha : ascOrd .i64 = some (ordCode 8 false true) := rfl
      have h63 : c.toNat ≤ 9223372036854775808 := hs.2
      simp [List.mapM_cons, ascCol, ha, ascWords, h63, (foRWords_valid "asc" c .pos).1 trivial]⟩,
      fun i i' hp hp' => ?_⟩
    have hu : ∀ i : Fin n.toNat, (i.1.toUInt64).toNat = i.1 := fun i => by
      have := i.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
    have hb := hw.2.2.1 i hp; have hb' := hw.2.2.1 i' hp'
    rw [ColB.get_i64 lo (hfl i hp).1, ColB.get_i64 hi (hfl i hp).2] at hb
    rw [ColB.get_i64 lo (hfl i' hp').1, ColB.get_i64 hi (hfl i' hp').2] at hb'
    have h1 := cell_le_of (hfl i hp).1 (hfl i hp).2 (hw.2.2.1 i hp)
    have h2 := cell_le_of (hfl i' hp').1 (hfl i' hp').2 (hw.2.2.1 i' hp')
    simp only [cellLen, cellStart, hu] at h1 h2 ⊢
    rw [seenKey_span hl2 hk2 hl0 hk0 i.2, seenKey_span hl2 hk2 hl0 hk0 i'.2,
      (span_words he hl hk i.2).1, (span_words he hl hk i.2).2, (span_words he hl hk i'.2).1,
      (span_words he hl hk i'.2).2, span_eq_iff hs.2 hb hb']
    refine and_congr_right fun hlen => forall₂_congr fun j hj => ?_
    rw [seenKey_pos (by omega), seenKey_pos (by omega)]
  | _ => simp only [Vals.isSpan, Bool.false_eq_true] at hs

/-- **Equal codes, equal sum rows**, from the view of a sum side's columns: the band's `Opt` (`Opt.eq_of_codes`), or the
tag (`Arr.eq_of_codes`) and the summand it names (`hx`, `hy`), which owns both rows. -/
theorem sumRow_of_codes {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
    (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    {ra : va n → Fin n.toNat → α} {rb : vb n → Fin n.toNat → β}
    {cx : va n → Except String (List (AscKey × Enc))} {cy : vb n → Except String (List (AscKey × Enc))}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hx : ∀ x P, wx x P → ∀ {es}, cx x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, P i → P i' → seenKey n es i = seenKey n es i' → ra x i = ra x i')
    (hy : ∀ y P, wy y P → ∀ {es}, cy y = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, P i → P i' → seenKey n es i = seenKey n es i' → rb y i = rb y i')
    (v : SV va vb n bd) (P : Fin n.toNat → Prop) (hw : sumWFOf wx wy P v) {es : List (AscKey × Enc)}
    (hes : sumColsOf cx cy v = .ok es) {cs} (hc : es.mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat) (hp : P i)
    (hp' : P i') (hk : seenKey n es i = seenKey n es i') : sumRowOf optEl ra rb i v = sumRowOf optEl ra rb i' v := by
  cases v with
  | opt hb x =>
    simp only [sumColsOf, Except.ok.injEq] at hes; subst hes
    simp only [sumRowOf, (Opt.eq_of_codes x hc).2 i i' hk]
  | gen hb tag x y =>
    simp only [sumWFOf] at hw
    obtain ⟨xs, ys, rfl, hxs, hys⟩ := sumColsOf_gen hes
    obtain ⟨c0, c12, hc0, hc12, -⟩ := mapM_append_ok (l1 := [(.atom .u1, tag.enc)]) (l2 := xs ++ ys) hc
    obtain ⟨c1, c2, hc1, hc2, -⟩ := mapM_append_ok hc12
    obtain ⟨hvt, heq⟩ := Arr.eq_of_codes tag hc0
    have hs : ∀ (e1 e2 : List (AscKey × Enc)) q, seenKey n (e1 ++ e2) q = seenKey n e1 q ++ seenKey n e2 q :=
      fun _ _ q => by simp [seenKey, ascKeys_append]
    rw [show (AscKey.atom .u1, tag.enc) :: (xs ++ ys) = [(AscKey.atom .u1, tag.enc)] ++ (xs ++ ys) from rfl,
      hs, hs, hs, hs] at hk
    obtain ⟨k0, k12⟩ := List.append_inj hk (by simp [seenKey, ascKeys])
    obtain ⟨k1, k2⟩ := List.append_inj k12 (by simp [seenKey])
    have ht := heq i i' k0
    simp only [sumRowOf, ht]
    cases htt : tag.get i'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx x _ hw.2.1 hxs hc1 i i' ⟨hp, ht.trans htt⟩ ⟨hp', htt⟩ k1]
    · simp only [↓reduceIte]
      rw [hy y _ hw.2.2 hys hc2 i i' ⟨hp, ht.trans htt⟩ ⟨hp', htt⟩ k2]

/-- The `arr` case of `ValsB.row_of_codes`, given it at the payload (`ih`): a `set b` side has the `arr b` columns and
reads each cell through `Obj.setRd`, so its case is this one too. -/
theorem ValsB.row_of_codes_arr {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c}
    {P : Fin n.toNat → Prop} (hw : ValsB.WFOn (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ P) {es : List (AscKey × Enc)}
    (hes : ValsB.cols (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ = .ok es) {cs} (hc : es.mapM (ascCol n) = .ok cs)
    (ih : ∀ {fs : List (AscKey × Enc)}, ValsB.cols f = .ok fs → ∀ {cs'}, fs.mapM (ascCol c) = .ok cs' →
      ∀ k k' : Fin c.toNat, seenKey c fs k = seenKey c fs k' → ValsB.row f k = ValsB.row f k')
    (i i' : Fin n.toNat) (hp : P i) (hp' : P i') (hk : seenKey n es i = seenKey n es i') :
    ValsB.row (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ i = ValsB.row (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ i' := by
  obtain ⟨hfl, fs, hfs, ⟨cs', hcs'⟩, hkey⟩ := ValsB.cols_arr hw hes hc
  obtain ⟨hl, hk⟩ := (hkey i i' hp hp').1 hk
  have b := hw.2.2.1
  rw [ValsB.row_arr i (hfl i hp).1 (hfl i hp).2 (b i hp), ValsB.row_arr i' (hfl i' hp').1 (hfl i' hp').2 (b i' hp'),
    map_range'_eq_iff]
  refine ⟨hl, fun k hkl => ?_⟩
  have b1 := hkl; have b2 := hl ▸ hkl
  have c1 := ValsB.cell_le (hfl i hp).1 (hfl i hp).2 hw hp
  have c2 := ValsB.cell_le (hfl i' hp').1 (hfl i' hp').2 hw hp'
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact ih hfs hcs' _ _ (hk k hkl)

mutual
/-- **Equal order codes, equal rows**, over any side whose columns `kasc` reads (`ascCol` answers on each): the codes
of row `i` and row `i'` agree in every column (`seenKey`), so their atoms do (`ascOrd_atom`), so their elements do
(`Arr.get_eq_of_raw`). -/
theorem ValsB.row_of_codes : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → (P : Fin n.toNat → Prop) →
    ValsB.WFOn x P → {es : List (AscKey × Enc)} → ValsB.cols x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, P i → P i' → seenKey n es i = seenKey n es i' → ValsB.row x i = ValsB.row x i'
  | o, .atom t, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp', hk => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes
    cases o
    · exact (Arr.eq_of_codes x hc).2 i i' hk
    · exact congrArg (·.getD default) ((Opt.eq_of_codes x hc).2 i i' hk)
  | _, .prod _ _, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp', hk => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs] at hk
    obtain ⟨k1, k2⟩ := List.append_inj hk (by simp [seenKey])
    show (ValsB.row x.1 i, ValsB.row x.2 i) = (ValsB.row x.1 i', ValsB.row x.2 i')
    rw [ValsB.row_of_codes x.1 P hw.1 h1 hc1 i i' hp hp' k1, ValsB.row_of_codes x.2 P hw.2 h2 hc2 i i' hp hp' k2]
  | _, .bag b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hk =>
    congrArg Multiset.ofList (ValsB.row_of_codes_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.row_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' hk)
  | _, .arr _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hk =>
    ValsB.row_of_codes_arr hw hes hc (fun {_} hfs {_} hcs' k k' => ValsB.row_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' k k'
      trivial trivial) i i' hp hp' hk
  | _, .set b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hk =>
    congrArg b.setRd (ValsB.row_of_codes_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.row_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' hk)
  | _, .vec k b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hk =>
    congrArg (Obj.vecRd k b) (ValsB.row_of_codes_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.row_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' hk)
  | _, .nonEmpty b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hk =>
    congrArg b.nonEmptyRd (ValsB.row_of_codes_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.row_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' hk)
  | _, .sum _ _, n, s, P, hw, es, hes, cs, hc, i, i', hp, hp', hk => by
    simp only [ValsB.row]; simp only [ValsB.WFOn] at hw; simp only [ValsB.cols] at hes
    exact sumRow_of_codes Obj.optEl (fun x P hw _ hes _ hc i i' hp hp' hk => ValsB.row_of_codes x P hw hes hc i i' hp hp' hk)
      (fun y P hw _ hes _ hc i i' hp hp' hk => ValsB.row_of_codes y P hw hes hc i i' hp hp' hk) _ P hw hes hc i i' hp hp' hk
  | _, .one, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, .fix F, n, ⟨c, lo, hi, d, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hk => by
    obtain ⟨hl, hh, b, hwf, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i fs hfs
    cases hes
    obtain ⟨hfl, ⟨cs', hcs'⟩, hkey⟩ := cells_codes hl hh b hc
    obtain ⟨hlen, hk⟩ := (hkey i i' hp hp').1 hk
    show Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f)) = Obj.treeOf F (sliceRows lo hi i' (Lang.PF.row f))
    refine congrArg (Obj.treeOf F) ?_
    rw [sliceRows_cell (Lang.PF.row f) F.shDflt i (hfl i hp).1 (hfl i hp).2 (b i hp),
      sliceRows_cell (Lang.PF.row f) F.shDflt i' (hfl i' hp').1 (hfl i' hp').2 (b i' hp'), map_range'_eq_iff]
    refine ⟨hlen, fun k hkl => ?_⟩
    have b1 := hkl; have b2 := hlen ▸ hkl
    have c1 := cell_le_of (hfl i hp).1 (hfl i hp).2 (b i hp)
    have c2 := cell_le_of (hfl i' hp').1 (hfl i' hp').2 (b i' hp')
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact Lang.PF.row_of_codes f (fun _ => True) hwf hfs hcs' _ _ trivial trivial (hk k hkl)
/-- **Equal order codes, equal shape rows**: `ValsB.row_of_codes` over the columns of `F`'s shape rows. -/
theorem Lang.PF.row_of_codes : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    (P : Fin n.toNat → Prop) → Lang.PF.WFOn x P → {es : List (AscKey × Enc)} → Lang.PF.cols x = .ok es →
    ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, P i → P i' → seenKey n es i = seenKey n es i' → Lang.PF.row x i = Lang.PF.row x i'
  | _, _, .one, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .X _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .const _, _, x, P, hw, _, hes, _, hc, i, i', hp, hp', hk => ValsB.row_of_codes x P hw hes hc i i' hp hp' hk
  | _, _, .prod _ _ _, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp', hk => by
    simp only [Lang.PF.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs] at hk
    obtain ⟨k1, k2⟩ := List.append_inj hk (by simp [seenKey])
    show (Lang.PF.row x.1 i, Lang.PF.row x.2 i) = (Lang.PF.row x.1 i', Lang.PF.row x.2 i')
    rw [Lang.PF.row_of_codes x.1 P hw.1 h1 hc1 i i' hp hp' k1, Lang.PF.row_of_codes x.2 P hw.2 h2 hc2 i i' hp hp' k2]
  | _, _, .sum f g _, n, s, P, hw, es, hes, cs, hc, i, i', hp, hp', hk => by
    simp only [Lang.PF.row]; simp only [Lang.PF.WFOn] at hw; simp only [Lang.PF.cols] at hes
    exact sumRow_of_codes (Lang.PF.optEl f g)
      (fun x P hw _ hes _ hc i i' hp hp' hk => Lang.PF.row_of_codes x P hw hes hc i i' hp hp' hk)
      (fun y P hw _ hes _ hc i i' hp hp' hk => Lang.PF.row_of_codes y P hw hes hc i i' hp hp' hk) _ P hw hes hc i i' hp hp' hk
end

/-- **`Arr.get_eq_of_raw`'s converse**: where two `Arr`s of one type in a column every kernel reads hold one element
at `i` and `j`, their raw words `a`, `b` there read as one atom; and a `u1` word is below `2`, the bound every `Arr`
keeps. -/
theorem Arr.atom_of_get_eq {t : QAtomicType} {n m : USize} (x : Arr t n) (y : Arr t m)
    (hx : Kernel.Enc.Valid n x.enc) (hy : Kernel.Enc.Valid m y.enc) (i : Fin n.toNat) (j : Fin m.toNat)
    (hg : t ≠ .general) {a b : UInt64} (ha : (Enc.raw .i64 n x.enc)[i.1]? = some a)
    (hb : (Enc.raw .i64 m y.enc)[j.1]? = some b) :
    (t = .u1 → a < 2 ∧ b < 2) ∧ (x.get i = y.get j → Column.atomOfBits t a hg = Column.atomOfBits t b hg) := by
  -- an element is `Carrier.of?` of its word's atom (`Arr.get_raw_atom`, any encoding), which keeps the atom
  obtain ⟨a', ha', hua, ex⟩ := Arr.get_raw_atom x hg i
  obtain ⟨b', hb', hub, ey⟩ := Arr.get_raw_atom y hg j
  obtain rfl := Option.some.inj (ha.symm.trans ha'); obtain rfl := Option.some.inj (hb.symm.trans hb')
  refine ⟨fun hu => ⟨hua hu, hub hu⟩, fun h => ?_⟩
  rw [ex, ey] at h
  cases t <;> first | exact absurd rfl hg | simp_all [Column.atomOfBits, Dep.Carrier.of?, UInt64.toNat_inj]

/-- **Equal elements of one column, equal order codes**, `Arr.eq_of_codes`' converse: equal elements are equal atoms
(`Arr.atom_of_get_eq`), which have equal codes (`ascOrd_atom`). -/
theorem Arr.codes_of_eq {t : QAtomicType} {n : USize} (x : Arr t n) {cs}
    (hc : [(.atom t, x.enc)].mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat) (hr : x.get i = x.get i') :
    seenKey n [(.atom t, x.enc)] i = seenKey n [(.atom t, x.enc)] i' := by
    obtain ⟨hlen, hf⟩ := mapM_ok hc
    have hac := hf 0 _ (cs[0]'(by simp at hlen; omega)) rfl (List.getElem?_eq_getElem _)
    obtain ⟨hraw, hsz, -, hat⟩ := ascCol_ok hac
    obtain ⟨f, hof⟩ := hat t rfl
    have hv := ascCol_valid hac
    dsimp only at hof hv
    have hs : (Enc.raw .i64 n (Arr.enc (t := t) x)).size = n.toNat := by rw [← hraw]; exact hsz
    have hg : t ≠ .general := by rintro rfl; simp [ascOrd, ascLayout, orderKind] at hof
    have hi := Array.getElem?_eq_getElem (show i.1 < _ by rw [hs]; exact i.2)
    have hi' := Array.getElem?_eq_getElem (show i'.1 < _ by rw [hs]; exact i'.2)
    obtain ⟨hu, he⟩ := Arr.atom_of_get_eq x x hv hv i i' hg hi hi'
    simp only [seenKey, ascKeys, ascKey, nulCodes, nulWords, Arr.plain, Bool.false_eq_true, if_false, List.nil_append, List.append_nil, List.map_cons, List.map_nil, hof, Option.getD_some, Array.getElem?_map, hi, hi',
      Option.map_some]
    exact congrArg (· :: []) ((ascOrd_atom hof hg hu).2 (he hr))

/-- **Equal elements of an `Opt`, equal order codes**, `Opt.eq_of_codes`' converse: equal elements are both null
(one flag, code `0`) or both one atom (`ascOrd_atom`), and `nulCodes_row` reads no more. -/
theorem Opt.codes_of_eq {t : QAtomicType} {n : USize} (x : Opt t n) {cs}
    (hc : [(.atom t, x.enc)].mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat) (hr : x.get i = x.get i') :
    seenKey n [(.atom t, x.enc)] i = seenKey n [(.atom t, x.enc)] i' := by
  obtain ⟨hlen, hf⟩ := mapM_ok hc
  have hac := hf 0 _ (cs[0]'(by simp at hlen; omega)) rfl (List.getElem?_eq_getElem _)
  obtain ⟨hraw, hsz, -, hat⟩ := ascCol_ok hac
  obtain ⟨f, hof⟩ := hat t rfl
  have hv := ascCol_valid hac
  dsimp only at hof hv hraw
  have hs : (Enc.raw .i64 n x.enc).size = n.toNat := by rw [← hraw]; exact hsz
  have hg : t ≠ .general := by rintro rfl; simp [ascOrd, ascLayout, orderKind] at hof
  have hw := Array.getElem?_eq_getElem (show i.1 < _ by rw [hs]; exact i.2)
  have hw' := Array.getElem?_eq_getElem (show i'.1 < _ by rw [hs]; exact i'.2)
  have hbit : ∀ q : Fin n.toNat, x.isNul q = true → (foRNuls n x.enc)[q.1]? = some 1 := fun q h => by
    have h1 := foRNuls_bit n x.enc q.2
    have h2 : (foRNuls n x.enc)[q.1]? ≠ some 0 := fun e => absurd ((Opt.isNul_eq_false x q).2 e) (by simp [h])
    rw [h1] at h2 ⊢; split at h2 <;> simp_all
  rw [Opt.get_ne x i hg, Opt.get_ne x i' hg] at hr
  -- equal elements: one flag, and off a null one atom
  have key : (foRNuls n x.enc)[i.1]? = (foRNuls n x.enc)[i'.1]? ∧
      ((foRNuls n x.enc)[i.1]? = some 0 → f (Enc.raw .i64 n x.enc)[i.1] = f (Enc.raw .i64 n x.enc)[i'.1]) := by
    cases h1 : x.isNul i <;> cases h2 : x.isNul i' <;> simp only [h1, h2, Bool.false_eq_true, if_false, if_true,
      reduceCtorEq] at hr
    · have e1 := (Opt.isNul_eq_false x i).1 h1
      have e2 := (Opt.isNul_eq_false x i').1 h2
      refine ⟨e1.trans e2.symm, fun _ => ?_⟩
      obtain ⟨a, ha, hua, ex⟩ := Enc.get_raw_atom x.wf hg i e1
      obtain ⟨b, hb, hub, ey⟩ := Enc.get_raw_atom x.wf hg i' e2
      rw [hw] at ha; rw [hw'] at hb; cases ha; cases hb
      rw [Option.some.injEq, ex, ey] at hr
      refine (ascOrd_atom hof hg fun hu => ⟨hua hu, hub hu⟩).2 ?_
      cases t <;> first | exact absurd rfl hg | simp_all [Column.atomOfBits, Dep.Carrier.of?, UInt64.toNat_inj]
    · exact ⟨(hbit i h1).trans (hbit i' h2).symm, fun e => by rw [hbit i h1] at e; cases e⟩
  simp only [seenKey, ascKeys, ascKey, hof, Option.getD_some, List.append_nil]
  rw [← Array.map_id (Array.map f (Enc.raw .i64 n x.enc))]
  refine nulCodes_row rfl key.1 ?_
  unfold nulWords; split
  · simp only [Array.getElem?_mapIdx, Array.getElem?_map, hw, hw', Option.map_some, ← key.1]
    cases hq : (foRNuls n x.enc)[i.1]?.getD 0 == 0 <;> simp only [if_true, Bool.false_eq_true, if_false]
    have hz : (foRNuls n x.enc)[i.1]?.getD 0 = 0 := by simpa using hq
    rw [key.2 (by rw [foRNuls_bit n x.enc i.2, hz]; rfl)]
  · rename_i hN
    simp only [Array.getElem?_map, hw, hw', Option.map_some,
      key.2 (foRNuls_plain x.wf (Bool.eq_false_iff.2 hN) i.2)]

/-- **A `cells` key reads two unowned rows alike**: at an unowned row `lo` is null, so `nulWords` zeroes its end, the
empty cell. -/
theorem cells_codes_unowned {n c : USize} {lo hi : ColB true .i64 n} {fs : List (AscKey × Enc)}
    {P : Fin n.toNat → Prop} (hl : ColB.OwnedOn lo P) (i i' : Fin n.toNat) (hp : ¬P i) (hp' : ¬P i') :
    seenKey n [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)] i =
      seenKey n [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)] i' := by
  have z : ∀ q : Fin n.toNat, ¬P q → cellLen (nulWords n (ColB.enc lo) (Enc.raw .i64 n (ColB.enc lo)))
      (nulWords n (ColB.enc lo) (nulWords n (ColB.enc hi) (Enc.raw .i64 n (ColB.enc hi)))) q.1.toUInt64 = 0 :=
    fun q hq => by
      have hu : (q.1.toUInt64).toNat = q.1 := by
        have := q.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
      simp [cellLen, hu, nulWords_nul (ColB.enc_wf lo) _ q.2 (ColB.flag_of_unowned lo hl q hq)]
  rw [seenKey_cells, seenKey_cells, cellFns_eq_iff _ _ _ _ _ _ (by rw [z i hp]; omega) (by rw [z i' hp']; omega),
    z i hp, z i' hp']
  exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- **Two rows a sum summand does not own have equal codes**, from the view of its columns: the band's in-band null, or
the tag `false` and each summand's own unowned rows (`hx`, `hy`). -/
theorem sumCodes_of_unowned {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    {cx : va n → Except String (List (AscKey × Enc))} {cy : vb n → Except String (List (AscKey × Enc))}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hx : ∀ x P, wx x P → ∀ {es}, cx x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i')
    (hy : ∀ y P, wy y P → ∀ {es}, cy y = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i')
    (v : SV va vb n bd) (P : Fin n.toNat → Prop) (hw : sumWFOf wx wy P v) {es : List (AscKey × Enc)}
    (hes : sumColsOf cx cy v = .ok es) {cs} (hc : es.mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat) (hp : ¬P i)
    (hp' : ¬P i') : seenKey n es i = seenKey n es i' := by
  cases v with
  | opt hb x =>
    simp only [sumColsOf, Except.ok.injEq] at hes; subst hes
    simp only [sumWFOf] at hw
    exact Opt.codes_of_eq x hc i i' (by rw [hw i hp, hw i' hp'])
  | gen hb tag x y =>
    simp only [sumWFOf] at hw
    obtain ⟨xs, ys, rfl, hxs, hys⟩ := sumColsOf_gen hes
    obtain ⟨c0, c12, hc0, hc12, -⟩ := mapM_append_ok (l1 := [(.atom .u1, tag.enc)]) (l2 := xs ++ ys) hc
    obtain ⟨c1, c2, hc1, hc2, -⟩ := mapM_append_ok hc12
    have hs : ∀ (e1 e2 : List (AscKey × Enc)) q, seenKey n (e1 ++ e2) q = seenKey n e1 q ++ seenKey n e2 q :=
      fun _ _ q => by simp [seenKey, ascKeys_append]
    have t1 := hw.1 i hp
    have t2 := hw.1 i' hp'
    rw [show (AscKey.atom .u1, tag.enc) :: (xs ++ ys) = [(AscKey.atom .u1, tag.enc)] ++ (xs ++ ys) from rfl,
      hs, hs, hs, hs, Arr.codes_of_eq tag hc0 i i' (t1.trans t2.symm),
      hx x _ hw.2.1 hxs hc1 i i' (fun h => hp h.1) (fun h => hp' h.1),
      hy y _ hw.2.2 hys hc2 i i' (fun h => hp h.1) (fun h => hp' h.1)]

/-- **Two rows a summand does not own have equal order codes**: each leaf there is the in-band null, and an `arr`
or `fix F` summand's cell there is empty, its `lo` null (`ascCol` reads a null `lo` or `hi` as the empty cell). -/
theorem ValsB.codes_of_unowned : {A : Obj} → {n : USize} → (x : ValsB true A n) → (P : Fin n.toNat → Prop) →
    ValsB.WFOn x P → {es : List (AscKey × Enc)} → ValsB.cols x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i'
  | .atom t, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes
    have hx : ∀ i, (P i → Opt.get x i ≠ none) ∧ (¬P i → Opt.get x i = Opt.filler t) := hw
    exact Opt.codes_of_eq x hc i i' (by rw [(hx i).2 hp, (hx i').2 hp'])
  | .prod _ _, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs, ValsB.codes_of_unowned x.1 P hw.1 h1 hc1 i i' hp hp', ValsB.codes_of_unowned x.2 P hw.2 h2 hc2 i i' hp hp']
  | .arr _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    obtain ⟨-, fs, hfs, -⟩ := ValsB.cols_arr hw hes hc
    obtain rfl : es = [(.cells n c lo.enc hi.enc fs, .pos)] := by
      simp only [ValsB.cols, hfs, bind, Except.bind, pure, Except.pure] at hes; exact (Except.ok.inj hes).symm
    exact cells_codes_unowned hw.1 i i' hp hp'
  | .fix _, n, ⟨c, lo, hi, _, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp'
  | .set _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp'
  | .bag _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp'
  | .nonEmpty _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp'
  | .vec _ _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    cases hes
    exact cells_codes_unowned hw.1 i i' hp hp'
  | .sum _ _, n, s, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    simp only [ValsB.WFOn] at hw; simp only [ValsB.cols] at hes
    exact sumCodes_of_unowned (fun x P hw _ hes _ hc i i' hp hp' => ValsB.codes_of_unowned x P hw hes hc i i' hp hp')
      (fun y P hw _ hes _ hc i i' hp hp' => ValsB.codes_of_unowned y P hw hes hc i i' hp hp') _ P hw hes hc i i' hp hp'
  | .one, n, _, _, _, es, hes, _, _, _, _, _, _ => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys]

/-- **Two rows the columns of `F`'s shape rows do not own have equal order codes**: `ValsB.codes_of_unowned` over
`Lang.PF.Cols`. -/
theorem Lang.PF.codes_of_unowned : {b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols true F n) →
    (P : Fin n.toNat → Prop) → Lang.PF.WFOn x P → {es : List (AscKey × Enc)} → Lang.PF.cols x = .ok es →
    ∀ {cs}, es.mapM (ascCol n) = .ok cs → ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i'
  | _, .one, n, _, _, _, es, hes, _, _, _, _, _, _ => by
    simp only [Lang.PF.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys]
  | _, .X _, n, _, _, _, es, hes, _, _, _, _, _, _ => by
    simp only [Lang.PF.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys]
  | _, .const _, _, x, P, hw, _, hes, _, hc, i, i', hp, hp' => ValsB.codes_of_unowned x P hw hes hc i i' hp hp'
  | _, .prod _ _ _, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    simp only [Lang.PF.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs, Lang.PF.codes_of_unowned x.1 P hw.1 h1 hc1 i i' hp hp',
      Lang.PF.codes_of_unowned x.2 P hw.2 h2 hc2 i i' hp hp']
  | _, .sum _ _ _, n, s, P, hw, es, hes, cs, hc, i, i', hp, hp' => by
    simp only [Lang.PF.WFOn] at hw; simp only [Lang.PF.cols] at hes
    exact sumCodes_of_unowned (fun x P hw _ hes _ hc i i' hp hp' => Lang.PF.codes_of_unowned x P hw hes hc i i' hp hp')
      (fun y P hw _ hes _ hc i i' hp hp' => Lang.PF.codes_of_unowned y P hw hes hc i i' hp hp') _ P hw hes hc i i' hp hp'

/-- `Lang.PF.optEl` reads two band rows alike only where they are one: the null `inl ()`, a value its `inr`. -/
theorem Lang.PF.optEl_inj {a b : Bool} (f : Lang.PF Obj a) (g : Lang.PF Obj b) {t : QAtomicType}
    (h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) = some t) {v v' : Option (El t)}
    (e : Lang.PF.optEl f g h v = Lang.PF.optEl f g h v') : v = v' := by
  -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it
  have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
    fun _ p => by cases p; rfl
  revert e
  unfold Lang.PF.optEl
  obtain ⟨hf, hg⟩ := Obj.band_some h
  cases g with
  | const A =>
    simp only [Lang.PF.app] at hg; subst hg
    cases f with
    | one => cases v <;> cases v' <;> simp [k]
    | X => cases v <;> cases v' <;> simp [k]
    | const B =>
      simp only [Lang.PF.app] at hf; subst hf
      cases v <;> cases v' <;> simp [k]
    | sum _ _ _ => exact nomatch hf
    | prod _ _ _ => exact nomatch hf
  | one => exact nomatch hg
  | X => exact nomatch hg
  | sum _ _ _ => exact nomatch hg
  | prod _ _ _ => exact nomatch hg

/-- **Equal sum rows, equal codes**, from the view of a sum side's columns: the band's `Opt` (`optEl` one to one,
`hinj`), or the tag and, in the summand both rows sit in, its codes (`hx`, `hy`), in the other its unowned rows'
(`hux`, `huy`). -/
theorem sumCodes_of_row {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
    (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    (hinj : ∀ {t : QAtomicType} (h : bd = some t) (v v' : Option (El t)), optEl h v = optEl h v' → v = v')
    {ra : va n → Fin n.toNat → α} {rb : vb n → Fin n.toNat → β}
    {cx : va n → Except String (List (AscKey × Enc))} {cy : vb n → Except String (List (AscKey × Enc))}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hx : ∀ x P, wx x P → ∀ {es}, cx x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, P i → P i' → ra x i = ra x i' → seenKey n es i = seenKey n es i')
    (hy : ∀ y P, wy y P → ∀ {es}, cy y = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, P i → P i' → rb y i = rb y i' → seenKey n es i = seenKey n es i')
    (hux : ∀ x P, wx x P → ∀ {es}, cx x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i')
    (huy : ∀ y P, wy y P → ∀ {es}, cy y = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i')
    (v : SV va vb n bd) (P : Fin n.toNat → Prop) (hw : sumWFOf wx wy P v) {es : List (AscKey × Enc)}
    (hes : sumColsOf cx cy v = .ok es) {cs} (hc : es.mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat) (hp : P i)
    (hp' : P i') (hr : sumRowOf optEl ra rb i v = sumRowOf optEl ra rb i' v) : seenKey n es i = seenKey n es i' := by
  cases v with
  | opt hb x =>
    simp only [sumColsOf, Except.ok.injEq] at hes; subst hes
    simp only [sumRowOf] at hr
    exact Opt.codes_of_eq x hc i i' (hinj hb _ _ hr)
  | gen hb tag x y =>
    simp only [sumWFOf] at hw
    obtain ⟨xs, ys, rfl, hxs, hys⟩ := sumColsOf_gen hes
    obtain ⟨c0, c12, hc0, hc12, -⟩ := mapM_append_ok (l1 := [(.atom .u1, tag.enc)]) (l2 := xs ++ ys) hc
    obtain ⟨c1, c2, hc1, hc2, -⟩ := mapM_append_ok hc12
    have hs : ∀ (e1 e2 : List (AscKey × Enc)) q, seenKey n (e1 ++ e2) q = seenKey n e1 q ++ seenKey n e2 q :=
      fun _ _ q => by simp [seenKey, ascKeys_append]
    simp only [sumRowOf] at hr
    -- equal rows sit in one summand; in the other both rows are unowned
    have ht : tag.get i = tag.get i' := by revert hr; cases tag.get i <;> cases tag.get i' <;> simp
    have k1 : seenKey n xs i = seenKey n xs i' := by
      cases htt : tag.get i'
      · exact hx x _ hw.2.1 hxs hc1 i i' ⟨hp, ht.trans htt⟩ ⟨hp', htt⟩ (by simpa [ht, htt] using hr)
      · exact hux x _ hw.2.1 hxs hc1 i i' (fun h => by simp [ht.trans htt] at h) (fun h => by simp [htt] at h)
    have k2 : seenKey n ys i = seenKey n ys i' := by
      cases htt : tag.get i'
      · exact huy y _ hw.2.2 hys hc2 i i' (fun h => by simp [ht.trans htt] at h) (fun h => by simp [htt] at h)
      · exact hy y _ hw.2.2 hys hc2 i i' ⟨hp, ht.trans htt⟩ ⟨hp', htt⟩ (by simpa [ht, htt] using hr)
    rw [show (AscKey.atom .u1, tag.enc) :: (xs ++ ys) = [(AscKey.atom .u1, tag.enc)] ++ (xs ++ ys) from rfl,
      hs, hs, hs, hs, Arr.codes_of_eq tag hc0 i i' ht, k1, k2]

/-- The `arr` case of `ValsB.codes_of_row`, given it at the payload (`ih`), shared with `.set` as
`ValsB.row_of_codes_arr` is. -/
theorem ValsB.codes_of_row_arr {o : Bool} {B : Obj} {n c : USize} {lo hi : ColB o .i64 n} {f : Vals B c}
    {P : Fin n.toNat → Prop} (hw : ValsB.WFOn (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ P) {es : List (AscKey × Enc)}
    (hes : ValsB.cols (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ = .ok es) {cs} (hc : es.mapM (ascCol n) = .ok cs)
    (ih : ∀ {fs : List (AscKey × Enc)}, ValsB.cols f = .ok fs → ∀ {cs'}, fs.mapM (ascCol c) = .ok cs' →
      ∀ k k' : Fin c.toNat, ValsB.row f k = ValsB.row f k' → seenKey c fs k = seenKey c fs k')
    (i i' : Fin n.toNat) (hp : P i) (hp' : P i')
    (hr : ValsB.row (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ i = ValsB.row (o := o) (A := .arr B) ⟨c, lo, hi, f⟩ i') :
    seenKey n es i = seenKey n es i' := by
  obtain ⟨hfl, fs, hfs, ⟨cs', hcs'⟩, hkey⟩ := ValsB.cols_arr hw hes hc
  have b := hw.2.2.1
  rw [ValsB.row_arr i (hfl i hp).1 (hfl i hp).2 (b i hp), ValsB.row_arr i' (hfl i' hp').1 (hfl i' hp').2 (b i' hp'),
    map_range'_eq_iff] at hr
  refine (hkey i i' hp hp').2 ⟨hr.1, fun k hkl => ?_⟩
  have b1 := hkl; have b2 := hr.1 ▸ hkl
  have c1 := ValsB.cell_le (hfl i hp).1 (hfl i hp).2 hw hp
  have c2 := ValsB.cell_le (hfl i' hp').1 (hfl i' hp').2 hw hp'
  have e := hr.2 k hkl
  rw [dif_pos (by omega), dif_pos (by omega)] at e
  exact ih hfs hcs' _ _ e

mutual
/-- **Equal rows, equal order codes**, `ValsB.row_of_codes`' converse, over the rows `P` owns. -/
theorem ValsB.codes_of_row : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → (P : Fin n.toNat → Prop) →
    ValsB.WFOn x P → {es : List (AscKey × Enc)} → ValsB.cols x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, P i → P i' → ValsB.row x i = ValsB.row x i' → seenKey n es i = seenKey n es i'
  | o, .atom t, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes
    cases o
    · exact Arr.codes_of_eq x hc i i' hr
    · have hx : ∀ i, (P i → Opt.get x i ≠ none) ∧ (¬P i → Opt.get x i = Opt.filler t) := hw
      exact Opt.codes_of_eq x hc i i' (Opt.get_eq_of_getD x i i' ((hx i).1 hp) ((hx i').1 hp') hr)
  | _, .prod _ _, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    obtain ⟨r1, r2⟩ := Prod.mk.inj (show (ValsB.row x.1 i, ValsB.row x.2 i) = (ValsB.row x.1 i', ValsB.row x.2 i') from hr)
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs, ValsB.codes_of_row x.1 P hw.1 h1 hc1 i i' hp hp' r1, ValsB.codes_of_row x.2 P hw.2 h2 hc2 i i' hp hp' r2]
  | _, .bag b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    -- two owned cells are non-decreasing by key, an injective one, so equal bags are equal cells
    exact ValsB.codes_of_row_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.codes_of_row f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp'
      ((Multiset.coe_eq_coe.1 hr).eq_of_pairwise (fun x y _ _ h1 h2 => Obj.key_inj b x y (le_antisymm h1 h2))
        (hw.2.2.2.2.1 i hp) (hw.2.2.2.2.1 i' hp'))
  | _, .arr _, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hr =>
    ValsB.codes_of_row_arr hw hes hc (fun {_} hfs {_} hcs' k k' => ValsB.codes_of_row f (fun _ => True) hw.2.2.2.1 hfs hcs' k k'
      trivial trivial) i i' hp hp' hr
  | _, .set b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    -- two owned cells ascend, so each is the ascending list of its set (`Obj.elems`): equal rows are equal cells
    have e := congrArg Obj.elems (show b.setRd (sliceRows lo hi i (ValsB.row f)) =
      b.setRd (sliceRows lo hi i' (ValsB.row f)) from hr)
    rw [Obj.setRd_of_pairwise (hw.2.2.2.2.1 i hp), Obj.setRd_of_pairwise (hw.2.2.2.2.1 i' hp'), Obj.elems_setOf,
      Obj.elems_setOf] at e
    exact ValsB.codes_of_row_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.codes_of_row f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' e
  | _, .vec k b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    have e := congrArg Subtype.val (show Obj.vecRd k b (sliceRows lo hi i (ValsB.row f)) =
      Obj.vecRd k b (sliceRows lo hi i' (ValsB.row f)) from hr)
    simp only [Obj.vecRd, dif_pos (hw.2.2.2.2.1 i hp), dif_pos (hw.2.2.2.2.1 i' hp')] at e
    exact ValsB.codes_of_row_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.codes_of_row f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' e
  | _, .nonEmpty b, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    have e := congrArg Subtype.val (show b.nonEmptyRd (sliceRows lo hi i (ValsB.row f)) =
      b.nonEmptyRd (sliceRows lo hi i' (ValsB.row f)) from hr)
    simp only [Obj.nonEmptyRd, dif_pos (hw.2.2.2.2.1 i hp), dif_pos (hw.2.2.2.2.1 i' hp')] at e
    exact ValsB.codes_of_row_arr (B := b) ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩ hes hc
      (fun {_} hfs {_} hcs' k k' => ValsB.codes_of_row f (fun _ => True) hw.2.2.2.1 hfs hcs' k k' trivial trivial) i i' hp hp' e
  | _, .sum _ _, n, s, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    simp only [ValsB.row] at hr; simp only [ValsB.WFOn] at hw; simp only [ValsB.cols] at hes
    exact sumCodes_of_row Obj.optEl
      (fun h v v' e => by simpa only [Obj.optOf_optEl] using congrArg (Obj.optOf h) e)
      (fun x P hw _ hes _ hc i i' hp hp' hr => ValsB.codes_of_row x P hw hes hc i i' hp hp' hr)
      (fun y P hw _ hes _ hc i i' hp hp' hr => ValsB.codes_of_row y P hw hes hc i i' hp hp' hr)
      (fun x P hw _ hes _ hc i i' hp hp' => ValsB.codes_of_unowned x P hw hes hc i i' hp hp')
      (fun y P hw _ hes _ hc i i' hp hp' => ValsB.codes_of_unowned y P hw hes hc i i' hp hp') _ P hw hes hc i i' hp hp' hr
  | _, .one, n, _, _, _, es, hes, _, _, _, _, _, _, _ => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys]
  | _, .fix F, n, ⟨c, lo, hi, d, f⟩, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    obtain ⟨hl, hh, b, hwf, ht, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i fs hfs
    cases hes
    obtain ⟨hfl, ⟨cs', hcs'⟩, hkey⟩ := cells_codes hl hh b hc
    -- two owned cells are trees (`TreeOK`), which `Obj.treeOf` reads as they are: equal rows are equal cells
    have hr' : sliceRows lo hi i (Lang.PF.row f) = sliceRows lo hi i' (Lang.PF.row f) := by
      have e := congrArg Subtype.val
        (show Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f)) = Obj.treeOf F (sliceRows lo hi i' (Lang.PF.row f)) from hr)
      simp only [Obj.treeOf, dif_pos (ht i hp), dif_pos (ht i' hp')] at e
      exact e
    rw [sliceRows_cell (Lang.PF.row f) F.shDflt i (hfl i hp).1 (hfl i hp).2 (b i hp),
      sliceRows_cell (Lang.PF.row f) F.shDflt i' (hfl i' hp').1 (hfl i' hp').2 (b i' hp'), map_range'_eq_iff] at hr'
    refine (hkey i i' hp hp').2 ⟨hr'.1, fun k hkl => ?_⟩
    have b1 := hkl; have b2 := hr'.1 ▸ hkl
    have c1 := cell_le_of (hfl i hp).1 (hfl i hp).2 (b i hp)
    have c2 := cell_le_of (hfl i' hp').1 (hfl i' hp').2 (b i' hp')
    have e := hr'.2 k hkl
    rw [dif_pos (by omega), dif_pos (by omega)] at e
    exact Lang.PF.codes_of_row f (fun _ => True) hwf hfs hcs' _ _ trivial trivial e
/-- **Equal shape rows, equal order codes**: `ValsB.codes_of_row` over the columns of `F`'s shape rows. -/
theorem Lang.PF.codes_of_row : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    (P : Fin n.toNat → Prop) → Lang.PF.WFOn x P → {es : List (AscKey × Enc)} → Lang.PF.cols x = .ok es →
    ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, P i → P i' → Lang.PF.row x i = Lang.PF.row x i' → seenKey n es i = seenKey n es i'
  | _, _, .one, n, _, _, _, es, hes, _, _, _, _, _, _, _ => by
    simp only [Lang.PF.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys]
  | _, _, .X _, n, _, _, _, es, hes, _, _, _, _, _, _, _ => by
    simp only [Lang.PF.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys]
  | _, _, .const _, _, x, P, hw, _, hes, _, hc, i, i', hp, hp', hr => ValsB.codes_of_row x P hw hes hc i i' hp hp' hr
  | _, _, .prod _ _ _, n, x, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    simp only [Lang.PF.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    obtain ⟨r1, r2⟩ := Prod.mk.inj
      (show (Lang.PF.row x.1 i, Lang.PF.row x.2 i) = (Lang.PF.row x.1 i', Lang.PF.row x.2 i') from hr)
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs, Lang.PF.codes_of_row x.1 P hw.1 h1 hc1 i i' hp hp' r1,
      Lang.PF.codes_of_row x.2 P hw.2 h2 hc2 i i' hp hp' r2]
  | _, _, .sum f g _, n, s, P, hw, es, hes, cs, hc, i, i', hp, hp', hr => by
    simp only [Lang.PF.row] at hr; simp only [Lang.PF.WFOn] at hw; simp only [Lang.PF.cols] at hes
    exact sumCodes_of_row (Lang.PF.optEl f g) (fun h _ _ e => Lang.PF.optEl_inj f g h e)
      (fun x P hw _ hes _ hc i i' hp hp' hr => Lang.PF.codes_of_row x P hw hes hc i i' hp hp' hr)
      (fun y P hw _ hes _ hc i i' hp hp' hr => Lang.PF.codes_of_row y P hw hes hc i i' hp hp' hr)
      (fun x P hw _ hes _ hc i i' hp hp' => Lang.PF.codes_of_unowned x P hw hes hc i i' hp hp')
      (fun y P hw _ hes _ hc i i' hp hp' => Lang.PF.codes_of_unowned y P hw hes hc i i' hp hp') _ P hw hes hc i i' hp hp' hr
end

/-- **`kgather` of `kseen`'s first rows through `kasc`'s permutation `p`** (`Vals.nub`'s and `Vals.code`'s
representatives): word `j` is input row `ps[F[j]]`, `ps` the grade of the codes, `F` the first rows (`firstsOf`) of
`K`, the sorted rows' keys. -/
theorem Vals.firsts_rep {A : Obj} {n : USize} {x : Vals A n} {es : List (AscKey × Enc)} {vs : List Enc}
    {p g f ix : Enc} {k : Nat} (hes : ValsB.cols x = .ok es) (ha : kasc n es = .ok (vs, p))
    (hs : kseen n ((es.map (·.1)).zip vs) = .ok (k, g, f)) (hix : kgather k.toUSize f n p = .ok ix) :
    ∃ (ps : List Nat) (K : Nat → List UInt64), ps = ascGrade n.toNat (ascKeys n es) ∧
      (∀ q (hq : q < ps.length), K q = seenKey n es ps[q]) ∧ k = (firstsOf K n.toNat).length ∧
      k.toUSize.toNat = k ∧
      ∀ j < k, ((firstsOf K n.toNat)[j]?.bind (ps[·]?)) = some ((Enc.raw .i64 k.toUSize ix)[j]?.getD 0).toNat := by
  obtain ⟨ps, hp, hperm, -, -⟩ := asc_perm n es vs p ha
  obtain ⟨hk, -, hf⟩ := kseen_ok hs
  have hlen : ps.length = n.toNat := by simpa using hperm.length_eq
  have hn := n.toNat_lt_size
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hc64 : ∀ a, a < n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  have hrp : Enc.raw .i64 n p = (ps.map Nat.toUInt64).toArray := by
    rw [hp]; exact (wordsFoR_closed _ (by simp [hlen])).2.1
  have hpsg := asc_perm_grade ha hp hperm
  have hkey := Vals.sorted_key hes ha hp hperm
  generalize seenKey n ((es.map (·.1)).zip vs) = K at hk hf hkey
  have hkn : k ≤ n.toNat := by rw [hk]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  refine ⟨ps, K, hpsg, hkey, hk, hkU, fun j hj => ?_⟩
  have hgl : j < (firstsOf K n.toNat).length := by omega
  -- `ix[j]` is `ps[firsts[j]]`
  obtain ⟨his, hps, -, hix'⟩ := raw_kgather _ _ _ _ _ hix
  have hrf : Enc.raw .i64 k.toUSize f = ((firstsOf K n.toNat).map Nat.toUInt64).toArray := by
    rw [hf]; exact (wordsFoR_closed _ (by rw [hkU, hk]; simp)).2.1
  have hri : Enc.raw .i64 k.toUSize ix = (((firstsOf K n.toNat).map Nat.toUInt64).toArray.map fun w =>
      ((ps.map Nat.toUInt64).toArray)[w.toNat]?.getD 0) := by
    rw [kgather_plain hix (by rw [hp]; exact hasNul_wordsFoR _), (wordsFoR_closed _ (by rw [Array.size_map, his])).2.1,
      hrf, hrp]
  have hq' : (firstsOf K n.toNat)[j] < n.toNat := firsts_lt K n.toNat (List.getElem_mem hgl)
  have hfG : (firstsOf K n.toNat)[j] < ps.length := by omega
  rw [List.getElem?_eq_getElem hgl, Option.bind_some, List.getElem?_eq_getElem hfG, hri]
  simp only [Array.getElem?_map, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hgl,
    Option.map_some, Option.getD_some, hc64 _ hq', List.getElem?_eq_getElem hfG]
  exact congrArg some (hc64 _ (List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hfG)))).symm

/-- **Rows in `lexLe` order grade to the identity**: `ascGrade_spec` puts `i` before `j` only when `i ≤ j`, since
`j < i` makes `j` `lexLe` `i` by the chain of adjacent rows, and a sorted permutation of `range m` is `range m`. -/
theorem Verify.ascGrade_id {m : Nat} {ks : List (Array UInt64)} (hs : ∀ i, i + 1 < m → lexLe ks i (i + 1) = true) :
    ascGrade m ks = List.range m := by
  have up : ∀ d j, j + d < m → lexLe ks j (j + d) = true := by
    intro d; induction d with
    | zero => intro j _; exact lexLe_of_keys _ rfl
    | succ d ih => intro j hj; exact lexLe_trans _ _ _ _ (ih j (by omega)) (hs (j + d) (by omega))
  obtain ⟨hperm, hsort⟩ := ascGrade_spec m ks
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (hsort.imp_of_mem fun {a b} ha _ h => Nat.le_of_not_lt fun hba => ?_) ((pairwise_range m).imp Nat.le_of_lt) hperm
  have ha' := List.mem_range.1 (hperm.mem_iff.1 ha)
  have e := up (a - b) b (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hba)] at e
  exact absurd (h.2 e) (by omega)

/-- What `Vals.nub` answers, on either branch: `x`'s columns `es`, every one read by `ascCol` (`cs`), and `x` gathered
at `ix`, whose word `j` is input row `ps[F[j]]` (`Vals.firsts_rep`'s form). On the guard branch `ps` is the identity
(`Verify.ascGrade_id`) and `ix` is `kseen`'s firsts; else `Vals.nubAsc_ok` and `Vals.firsts_rep`. -/
theorem Vals.nub_ok {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r) :
    ∃ es cs k ix y, ValsB.cols x = .ok es ∧ es.mapM (ascCol n) = .ok cs ∧ ValsB.gather k.toUSize ix x = .ok y ∧
      r = ⟨k.toUSize, y⟩ ∧ ∃ (ps : List Nat) (K : Nat → List UInt64), ps = ascGrade n.toNat (ascKeys n es) ∧
        (∀ q (hq : q < ps.length), K q = seenKey n es ps[q]) ∧ k = (firstsOf K n.toNat).length ∧
        k.toUSize.toNat = k ∧
        ∀ j < k, ((firstsOf K n.toNat)[j]?.bind (ps[·]?)) = some ((Enc.raw .i64 k.toUSize ix)[j]?.getD 0).toNat := by
  simp only [Vals.nub, bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  rename_i es hes
  cases hks : kseen n es with
  | error e =>
    simp only [hks] at h
    obtain ⟨es', vs, p, k, g, f, ix, y, hes', ha, hs, hix, hy, rfl⟩ := Vals.nubAsc_ok h
    obtain rfl : es = es' := Except.ok.inj (hes.symm.trans hes')
    obtain ⟨cs, hc, -⟩ := kasc_ok ha
    exact ⟨es, cs, k, ix, y, hes, hc, hy, rfl, Vals.firsts_rep hes ha hs hix⟩
  | ok t =>
    obtain ⟨k, g, f⟩ := t
    simp only [hks] at h
    cases hg : ValsB.gather k.toUSize f x with
    | error s => simp [hg, Functor.map, Except.map] at h
    | ok y =>
      simp only [hg, Functor.map, Except.map, Except.ok.injEq] at h
      have hid := Verify.ascGrade_id (kseen_sorted hks)
      obtain ⟨hk, -, hf⟩ := kseen_ok hks
      have hn := n.toNat_lt_size
      have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
      have hc64 : ∀ a, a < n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
      have hkn : k ≤ n.toNat := by rw [hk]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
      -- `kseen` read every column with `ascCol` before comparing rows
      obtain ⟨cs, hc⟩ : ∃ cs, es.mapM (ascCol n) = .ok cs := by
        refine mapM_ok_of fun c hc => ?_
        unfold kseen at hks; simp only [bind, Except.bind] at hks
        split at hks; · cases hks
        rename_i kss heq
        obtain ⟨hlen, hfk⟩ := mapM_ok heq
        rw [List.length_zipIdx] at hlen
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have he := hfk i (es[i], i) (kss[i]'(by omega)) (by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem hi])
          (List.getElem?_eq_getElem _)
        cases hce : ascCol n es[i] with
        | error s => simp [hce, Functor.map, Except.map, Except.mapError] at he
        | ok b => exact ⟨b, rfl⟩
      refine ⟨es, cs, k, f, y, hes, hc, hg, h.symm, List.range n.toNat, seenKey n es, hid.symm,
        fun q hq => by rw [List.getElem_range], hk, hkU, fun j hj => ?_⟩
      have hgl : j < (firstsOf (seenKey n es) n.toNat).length := by omega
      have hq' := firsts_lt (seenKey n es) n.toNat (List.getElem_mem hgl)
      have hrf : Enc.raw .i64 k.toUSize f = ((firstsOf (seenKey n es) n.toNat).map Nat.toUInt64).toArray := by
        rw [hf]; exact (wordsFoR_closed _ (by rw [hkU, hk]; simp)).2.1
      rw [hrf]
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hgl, Option.map_some,
        Option.getD_some, Option.bind_some, hc64 _ hq']
      exact List.getElem?_range hq'

/-- **Where the rows are in `kasc` order already, `Vals.nubAsc` gathers at `kseen`'s firsts**: the grade is the identity
(`Verify.ascGrade_id`), so `kseen` over the sorted columns finds the same first rows and `kgather` through the grade
reads them back unchanged. -/
theorem Vals.kgather_firsts {A : Obj} {n : USize} {x : Vals A n} {es : List (AscKey × Enc)} {vs : List Enc}
    {p g f iu g' f' : Enc} {k k' : Nat} (hes : ValsB.cols x = .ok es) (ha : kasc n es = .ok (vs, p))
    (hs : kseen n ((es.map (·.1)).zip vs) = .ok (k, g, f)) (hix : kgather k.toUSize f n p = .ok iu)
    (hks : kseen n es = .ok (k', g', f')) : k' = k ∧ f' = iu := by
  obtain ⟨ps, K, hps, hkey, hk, hkU, hsel⟩ := Vals.firsts_rep hes ha hs hix
  have hid := Verify.ascGrade_id (kseen_sorted hks)
  obtain ⟨-, -, hrp, -⟩ := kasc_grade ha (ValsB.cols_wf x hes)
  rw [hid] at hps hrp; subst hps
  obtain ⟨hk', -, hf'⟩ := kseen_ok hks
  obtain ⟨hkz, -, hf⟩ := kseen_ok hs
  have hn := n.toNat_lt_size
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hc64 : ∀ a, a < n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  have e : ∀ q < n.toNat, K q = seenKey n es q := fun q hq =>
    (hkey q (by simpa using hq)).trans (by rw [List.getElem_range])
  have hKF : firstsOf K n.toNat = firstsOf (seenKey n es) n.toNat := by
    unfold firstsOf
    refine List.filter_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h j hj => by rw [← e j (by have := List.mem_range.1 hj; omega), ← e i hi]; exact h j hj,
      fun h j hj => by rw [e j (by have := List.mem_range.1 hj; omega), e i hi]; exact h j hj⟩
  -- `kgather` reads `kseen`'s firsts through the identity grade: word `j` is first row `j` (`Vals.firsts_rep`)
  have hiu := kgather_plain hix (kasc_plain ha)
  generalize hW : (Enc.raw .i64 k.toUSize f).map (fun i => (Enc.raw .i64 n p)[i.toNat]?.getD 0) = W at hiu
  have hWs : W.size = k := by
    rw [← hW, Array.size_map, hf, (wordsFoR_closed _ (by rw [hkU, hkz]; simp)).2.1]; simp [hkz]
  have hrW : Enc.raw .i64 k.toUSize iu = W := by rw [hiu]; exact (wordsFoR_closed W (by rw [hkU, hWs])).2.1
  have hFk : (firstsOf (seenKey n es) n.toNat).length = k := by rw [hk, hKF]
  have hWF : W = ((firstsOf (seenKey n es) n.toNat).map Nat.toUInt64).toArray := by
    refine Array.ext (by simp [hWs, hFk]) fun j h1 _ => ?_
    have hj : j < (firstsOf (seenKey n es) n.toNat).length := by omega
    have hlt := firsts_lt (seenKey n es) n.toNat (List.getElem_mem hj)
    have e := hsel j (by omega)
    rw [hrW, hKF, List.getElem?_eq_getElem hj, Option.bind_some, List.getElem?_range hlt, Array.getElem?_eq_getElem h1,
      Option.getD_some] at e
    simp only [List.getElem_toArray, List.getElem_map]
    exact UInt64.toNat_inj.1 (by rw [hc64 _ hlt]; exact (Option.some.inj e).symm)
  exact ⟨by rw [hk', hFk], by rw [hf', hiu, hWF]⟩

/-- **Every row of `Vals.nub x` is a row of `x`.** -/
theorem Vals.nub_sub {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r) :
    ∀ j : Fin r.1.toNat, ∃ i : Fin n.toNat, ValsB.row r.2 j = ValsB.row x i := by
  obtain ⟨_, _, _, _, y, _, _, hy, rfl, _⟩ := Vals.nub_ok h
  exact fun j => (ValsB.gather_row x hy j).imp fun _ h => h.2

/-- **Every row of `x` has a row of `Vals.nub x` equal to it in the kernels' order codes** (`seenKey` over the side's
columns `es`): the first input row of its run among the sorted rows. Where equal codes mean equal rows, the two sides
hold the same rows (`Vals.nub_rows`). -/
theorem Vals.nub_cover {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    {es : List (AscKey × Enc)} (hes : ValsB.cols x = .ok es) (i : Fin n.toNat) :
    ∃ j : Fin r.1.toNat, ∃ i' : Fin n.toNat, ValsB.row r.2 j = ValsB.row x i' ∧ seenKey n es i' = seenKey n es i := by
  obtain ⟨es', -, k, ix, y, hes', -, hy, rfl, ps, K, hps, hkey, hk, hkU, hsel⟩ := Vals.nub_ok h
  have hee : es = es' := Except.ok.inj (hes.symm.trans hes'); subst hee
  obtain ⟨hperm, -⟩ := ascGrade_spec n.toNat (ascKeys n es)
  rw [← hps] at hperm
  have hlen : ps.length = n.toNat := by simpa using hperm.length_eq
  obtain ⟨q, hq, hqi⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 i.2))
  obtain ⟨hgl, -, hgk, -⟩ := (firsts_spec K n.toNat).2.2.2.2.2 q (by omega)
  have hq' : (firstsOf K n.toNat)[Verify.groupOf K n.toNat q] < n.toNat := firsts_lt K n.toNat (List.getElem_mem hgl)
  obtain ⟨i', e1, r1⟩ := ValsB.gather_row x hy ⟨Verify.groupOf K n.toNat q, by rw [hkU, hk]; exact hgl⟩
  refine ⟨_, i', r1, ?_⟩
  have hfG : (firstsOf K n.toNat)[Verify.groupOf K n.toNat q] < ps.length := by omega
  have e := hsel _ (by omega : Verify.groupOf K n.toNat q < k)
  rw [List.getElem?_eq_getElem hgl, Option.bind_some, List.getElem?_eq_getElem hfG] at e
  have hi' : i'.1 = ps[(firstsOf K n.toNat)[Verify.groupOf K n.toNat q]] := by
    rw [← e1]; exact (Option.some.inj e).symm
  rw [hi', ← hkey _ hfG, hgk, hkey q hq, hqi]

/-- **Rows of `x` are equal iff their order codes are** where `Vals.nub x` answers: `kasc` read every column
(`ValsB.row_of_codes`, `ValsB.codes_of_row`). -/
theorem Vals.seenKey_iff_row {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m}
    (h : Vals.nub x = .ok r) (hw : Vals.WF x) {es} (hes : ValsB.cols x = .ok es) (i i' : Fin n.toNat) :
    seenKey n es i = seenKey n es i' ↔ x.row i = x.row i' := by
  obtain ⟨es', cs, -, -, -, hes', hc, -⟩ := Vals.nub_ok h
  obtain rfl : es = es' := Except.ok.inj (hes.symm.trans hes')
  exact ⟨fun hk => ValsB.row_of_codes x _ hw hes hc i i' trivial trivial hk,
    fun hr => ValsB.codes_of_row x _ hw hes hc i i' trivial trivial hr⟩

/-- **`Vals.nub x` holds exactly `x`'s rows**: `Vals.nub_sub` one way, `Vals.nub_cover` with `Vals.seenKey_iff_row`
the other. -/
theorem Vals.nub_rows {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    (hw : Vals.WF x) (a : A.El) : (∃ j, ValsB.row r.2 j = a) ↔ ∃ i, ValsB.row x i = a := by
  obtain ⟨es, -, -, -, -, hes, -⟩ := Vals.nub_ok h
  constructor
  · rintro ⟨j, rfl⟩; obtain ⟨i, hi⟩ := Vals.nub_sub h j; exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩; obtain ⟨j, i', h1, h2⟩ := Vals.nub_cover h hes i
    exact ⟨j, h1.trans ((Vals.seenKey_iff_row h hw hes i' i).1 h2)⟩

/-- **Which input row each row of `Vals.nub x` is**: `kasc`'s permutation `ps` (its grade by the codes `ascKeys`),
`K` the sorted rows' keys (`K q` the key of input row `ps[q]`), and row `j` of the answer input row `ps[F[j]]`, `F` the
first rows of `K` (`firstsOf`, `k` of them). -/
theorem Vals.nub_sel {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    {es : List (AscKey × Enc)} (hes : ValsB.cols x = .ok es) :
    ∃ (ps : List Nat) (K : Nat → List UInt64), ps = ascGrade n.toNat (ascKeys n es) ∧
      (∀ q (hq : q < ps.length), K q = seenKey n es ps[q]) ∧ r.1.toNat = (firstsOf K n.toNat).length ∧
      ∀ j : Fin r.1.toNat, ∃ i : Fin n.toNat, ValsB.row r.2 j = ValsB.row x i ∧
        ((firstsOf K n.toNat)[j.1]?.bind (ps[·]?)) = some i.1 := by
  obtain ⟨es', -, k, ix, y, hes', -, hy, rfl, ps, K, hpsg, hkey, hk, hkU, hsel⟩ := Vals.nub_ok h
  have hee : es = es' := Except.ok.inj (hes.symm.trans hes'); subst hee
  refine ⟨ps, K, hpsg, hkey, by rw [hkU, hk], fun j => ?_⟩
  obtain ⟨i', e1, r1⟩ := ValsB.gather_row x hy j
  exact ⟨i', r1, by rw [hsel j.1 (by have h2 : j.1 < k.toUSize.toNat := j.2; omega), e1]⟩

/-- **The groups' first rows ascend, with unequal codes**: with `ps` the grade of the codes (`ascGrade`) and `K q` the
code of input row `ps[q]`, groups `G < G'` have first input rows `i`, `i'` (`ps` at `firstsOf K`) ascending in
`lexLe`, no two with one code (`firsts_spec`). -/
theorem Verify.firsts_sorted {n : USize} {es : List (AscKey × Enc)} {K : Nat → List UInt64}
    (hkey : ∀ q (hq : q < (ascGrade n.toNat (ascKeys n es)).length),
      K q = seenKey n es (ascGrade n.toNat (ascKeys n es))[q])
    {G G' i i' : Nat} (hGG : G < G')
    (e : (firstsOf K n.toNat)[G]?.bind ((ascGrade n.toNat (ascKeys n es))[·]?) = some i)
    (e' : (firstsOf K n.toNat)[G']?.bind ((ascGrade n.toNat (ascKeys n es))[·]?) = some i') :
    lexLe (ascKeys n es) i i' = true ∧ seenKey n es i ≠ seenKey n es i' := by
  obtain ⟨hperm, hsort⟩ := ascGrade_spec n.toNat (ascKeys n es)
  generalize ascGrade n.toNat (ascKeys n es) = ps at hperm hsort hkey e e'
  have hlen : ps.length = n.toNat := by simpa using hperm.length_eq
  have fs := firsts_spec K n.toNat
  have pick : ∀ {G i}, (firstsOf K n.toNat)[G]?.bind (ps[·]?) = some i →
      ∃ hG : G < (firstsOf K n.toNat).length, ∃ hf : (firstsOf K n.toNat)[G] < ps.length, ps[(firstsOf K n.toNat)[G]] = i := by
    intro G i e
    cases h : (firstsOf K n.toNat)[G]? with
    | none => rw [h] at e; cases e
    | some f =>
      rw [h] at e
      obtain ⟨hG, rfl⟩ := List.getElem?_eq_some_iff.1 h
      obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.1 e
      exact ⟨hG, hf, rfl⟩
  obtain ⟨hj, hf, rfl⟩ := pick e
  obtain ⟨hj', hf', rfl⟩ := pick e'
  have hlt : (firstsOf K n.toNat)[G] < (firstsOf K n.toNat)[G'] := List.pairwise_iff_getElem.1 fs.1 _ _ hj hj' hGG
  refine ⟨(List.pairwise_iff_getElem.1 hsort _ _ hf hf' hlt).1, fun hk => ?_⟩
  replace hk : K (firstsOf K n.toNat)[G] = K (firstsOf K n.toNat)[G'] := by rw [hkey _ hf, hkey _ hf']; exact hk
  have g := (fs.2.2.1 _ (by omega) _ (by omega)).2 hk
  rw [fs.2.2.2.1 _ hj, fs.2.2.2.1 _ hj'] at g; omega

/-- **`Vals.nub x` is sorted and has no two rows with one key**: its rows are input rows `sel j`, ascending in `kasc`'s
order of their codes (`lexLe` over `ascKeys`), no two with equal codes (`seenKey`). -/
theorem Vals.nub_sorted {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    {es : List (AscKey × Enc)} (hes : ValsB.cols x = .ok es) :
    ∃ sel : Fin r.1.toNat → Fin n.toNat, (∀ j, ValsB.row r.2 j = ValsB.row x (sel j)) ∧
      ∀ j j' : Fin r.1.toNat, j.1 < j'.1 → lexLe (ascKeys n es) (sel j) (sel j') = true ∧
        seenKey n es (sel j) ≠ seenKey n es (sel j') := by
  obtain ⟨ps, K, hps, hkey, -, hsel⟩ := Vals.nub_sel h hes
  obtain ⟨sel, hs⟩ := Classical.axiomOfChoice hsel
  subst hps
  exact ⟨sel, fun j => (hs j).1, fun j j' hjj => Verify.firsts_sorted hkey hjj (hs j).2 (hs j').2⟩

/-- **`Vals.nub x` picks the FIRST input row of each run of equal codes**: row `j` is input row `sel j` and no input row
`i` with the same code lies below it. `ascGrade_spec` is stable (`lexLe` both ways ⟹ ascending index), and
`firstsOf` is the first sorted position of its code (`firsts_spec`). -/
theorem Vals.nub_first {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    {es : List (AscKey × Enc)} (hes : ValsB.cols x = .ok es) :
    ∃ sel : Fin r.1.toNat → Fin n.toNat, (∀ j, ValsB.row r.2 j = ValsB.row x (sel j)) ∧
      ∀ (j : Fin r.1.toNat) (i : Fin n.toNat), seenKey n es i = seenKey n es (sel j) → (sel j).1 ≤ i.1 := by
  obtain ⟨ps, K, hps, hkey, -, hsel⟩ := Vals.nub_sel h hes
  obtain ⟨sel, hs⟩ := Classical.axiomOfChoice hsel
  refine ⟨sel, fun j => (hs j).1, fun j i hi => ?_⟩
  obtain ⟨hperm, hsort⟩ := ascGrade_spec n.toNat (ascKeys n es)
  rw [← hps] at hperm hsort
  have fs := firsts_spec K n.toNat
  obtain ⟨hG, hF, hFe⟩ : ∃ hG : j.1 < (firstsOf K n.toNat).length, ∃ hf : (firstsOf K n.toNat)[j.1] < ps.length,
      ps[(firstsOf K n.toNat)[j.1]] = (sel j).1 := by
    have e := (hs j).2
    cases h : (firstsOf K n.toNat)[j.1]? with
    | none => rw [h] at e; cases e
    | some f =>
      rw [h] at e
      obtain ⟨hG, rfl⟩ := List.getElem?_eq_some_iff.1 h
      obtain ⟨hf, he⟩ := List.getElem?_eq_some_iff.1 e
      exact ⟨hG, hf, he⟩
  obtain ⟨q, hq, hqi⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 i.2))
  have hKq : K q = K (firstsOf K n.toNat)[j.1] := by
    rw [hkey q hq, hkey _ hF, hqi, hFe]; exact hi
  have hFq : (firstsOf K n.toNat)[j.1] ≤ q := by
    refine Nat.le_of_not_lt fun hlt => ?_
    exact ((fs.2.1 _).1 (List.getElem_mem hG)).2 q hlt hKq
  rcases Nat.lt_or_eq_of_le hFq with hlt | heq
  · have hl := (List.pairwise_iff_getElem.1 hsort _ _ hF hq hlt).2
    have hle := hl (lexLe_of_keys _ (by simpa only [Verify.seenKey] using
      (by rw [← hkey q hq, ← hkey _ hF]; exact hKq : seenKey n es ps[q] = seenKey n es ps[(firstsOf K n.toNat)[j.1]])))
    omega
  · have : ps[(firstsOf K n.toNat)[j.1]] = ps[q] := by simp only [heq]
    omega

/-- **The rows of `Vals.nub x` are pairwise distinct**: two of them are input rows with unequal codes
(`Vals.nub_sorted`), so unequal rows (`Vals.seenKey_iff_row`). -/
theorem Vals.nub_distinct {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    (hw : Vals.WF x) {j j' : Fin r.1.toNat} (hjj : j ≠ j') : ValsB.row r.2 j ≠ ValsB.row r.2 j' := by
  obtain ⟨es, -, -, -, -, hes, -⟩ := Vals.nub_ok h
  obtain ⟨sel, hs, hlt⟩ := Vals.nub_sorted h hes
  intro e
  rw [hs, hs] at e
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with l | l
  · exact (hlt j j' l).2 ((Vals.seenKey_iff_row h hw hes _ _).2 e)
  · exact (hlt j' j l).2 ((Vals.seenKey_iff_row h hw hes _ _).2 e.symm)

namespace Tab
variable {k v : Obj}

/-- **`R.canon` denotes `R`**. -/
theorem canon_holds {R S : Tab k v} (h : R.canon = .ok S) (hw : R.WF) (a : k.El) (b : v.El) : S.Holds a b ↔ R.Holds a b := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (R.key, R.val) with
  | error s => simp [hn, Functor.map, Except.map] at h
  | ok r =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have := Vals.nub_rows hn hw (a, b)
    simp only [Tab.Holds, ValsB.row, Prod.mk.injEq] at this ⊢
    exact this

/-- **`R.canon` picks the FIRST input row of each run of equal codes**: `Vals.nub_first` of its pair side. -/
theorem canon_first {R U : Tab k v} (h : R.canon = .ok U) {es : List (AscKey × Enc)}
    (hes : ValsB.cols (A := .prod k v) (R.key, R.val) = .ok es) :
    ∃ sel : Fin U.n.toNat → Fin R.n.toNat,
      (∀ j, (U.key.row j, U.val.row j) = (R.key.row (sel j), R.val.row (sel j))) ∧
      ∀ (j : Fin U.n.toNat) (i : Fin R.n.toNat), seenKey R.n es i = seenKey R.n es (sel j) → (sel j).1 ≤ i.1 := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (R.key, R.val) with
  | error s => simp [hn, Functor.map, Except.map] at h
  | ok r =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact Vals.nub_first hn hes

/-- **`R.ran` denotes `𝟙 ∩ R° ≫ R°°`** (`CRel.rep_ran`'s statement, pointwise). -/
theorem ran_holds {R : Tab k v} {S : Tab v v} (h : R.ran = .ok S) (hw : Vals.WF R.val) (a b : v.El) : S.Holds a b ↔ a = b ∧ ∃ x, R.Holds x a := by
  unfold Tab.ran at h
  cases hn : Vals.nub R.val with
  | error s => simp [hn, Functor.map, Except.map] at h
  | ok r =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have := Vals.nub_rows hn hw a
    simp only [Tab.Holds]
    constructor
    · rintro ⟨j, rfl, rfl⟩; obtain ⟨i, hi⟩ := this.1 ⟨j, rfl⟩; exact ⟨rfl, ValsB.row R.key i, i, rfl, hi⟩
    · rintro ⟨rfl, x, i, -, hi⟩; obtain ⟨j, hj⟩ := this.2 ⟨i, hi⟩; exact ⟨j, hj, hj⟩

/-- **`R.dom` denotes `𝟙 ∩ R ≫ R°`** (`CRel.rep_dom`'s statement, pointwise). -/
theorem dom_holds {R : Tab k v} {S : Tab k k} (h : R.dom = .ok S) (hw : Vals.WF R.key) (a b : k.El) : S.Holds a b ↔ a = b ∧ ∃ y, R.Holds a y := by
  unfold Tab.dom at h
  cases hn : Vals.nub R.key with
  | error s => simp [hn, Functor.map, Except.map] at h
  | ok r =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have := Vals.nub_rows hn hw a
    simp only [Tab.Holds]
    constructor
    · rintro ⟨j, rfl, rfl⟩; obtain ⟨i, hi⟩ := this.1 ⟨j, rfl⟩; exact ⟨rfl, ValsB.row R.val i, i, hi, rfl⟩
    · rintro ⟨rfl, y, i, hi, -⟩; obtain ⟨j, hj⟩ := this.2 ⟨i, hi⟩; exact ⟨j, hj, hj⟩

end Tab

/-! ## Checks on `foR` tables -/




end Rel
