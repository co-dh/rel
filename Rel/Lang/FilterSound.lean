module

public import Rel.Lang.JoinSound





public import Rel.Lang.CataOfDen




-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `filterBy(p, x)` fused (`Tm.filterGen`) means its definition `dom(x) asc(pull(x, p)) x`: `p` run row-aligned keeps
a row exactly where `p` relates its value (`Tm.filt?_spec`), and with the keys the positions (`Tab.keysArePos_pos`)
the kept rows numbered `0 … k-1` are that definition (`Tab.filterPos_spec`). -/

namespace Rel.Lang

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- A selection (`Tm.sel?`) keeps every row owned and reads row `i` as its meaning reads row `i`. -/
theorem Tm.sel?_spec {A B : Obj} (t : Tm A B) {f : (n : USize) → Vals A n → Vals B n} (h : t.sel? = some f)
    {n : USize} (x : Vals A n) :
    (Vals.WF x → Vals.WF (f n x)) ∧ ∀ (ρ : Val) i b, t.den ρ (x.row i) b ↔ (f n x).row i = b := by
  induction t generalizing n with
  | id => obtain rfl := Option.some.inj h; exact ⟨fun hx => hx, fun _ _ _ => Iff.rfl⟩
  | pi R k hA hB =>
    obtain rfl := Option.some.inj h; subst hA
    refine ⟨fun hx => ?_, fun ρ i b => ?_⟩
    · have e := Schema.proj_nat (V := fun X => {y : Vals X n // Vals.WF y}) (W := (Vals · n))
        (fV := fun y => ⟨y.1.1, y.2.1⟩) (sV := fun y => ⟨y.1.2, y.2.2⟩) (fW := (·.1)) (sW := (·.2)) (fun y => y.1)
        (fun _ => rfl) (fun _ => rfl) R k hB ⟨x, hx⟩
      simp only [Schema.projVals, cast_eq]; rw [← e]; exact Subtype.property _
    · have e := Schema.proj_nat (V := (Vals · n)) (W := Obj.El) (fV := (·.1)) (sV := (·.2)) (fW := Prod.fst)
        (sW := Prod.snd) (fun y => y.row i) (fun _ => rfl) (fun _ => rfl) R k hB x
      simp only [Tm.den, Schema.projVals, cast_eq]; rw [e]; exact eq_comm
  | outl => obtain rfl := Option.some.inj h; exact ⟨fun hx => hx.1, fun _ _ _ => eq_comm⟩
  | outr => obtain rfl := Option.some.inj h; exact ⟨fun hx => hx.2, fun _ _ _ => eq_comm⟩
  | comp R S ihR ihS =>
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    have eR := ihR h₁ x; have eS := ihS h₂ (f₁ n x)
    refine ⟨fun hx => eS.1 (eR.1 hx), fun ρ i c => ⟨fun ⟨b, hb, hc⟩ => ?_, fun e => ⟨_, (eR.2 ρ i _).2 rfl, (eS.2 ρ i c).2 e⟩⟩⟩
    obtain rfl := (eR.2 ρ i b).1 hb; exact (eS.2 ρ i c).1 hc
  | pair R S ihR ihS =>
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    have eR := ihR h₁ x; have eS := ihS h₂ x
    refine ⟨fun hx => ⟨eR.1 hx, eS.1 hx⟩, fun ρ i ⟨b, c⟩ => ?_⟩
    refine (and_congr (eR.2 ρ i b) (eS.2 ρ i c)).trans ?_
    show _ ↔ ((f₁ n x).row i, (g n x).row i) = (b, c)
    rw [Prod.mk.injEq]
  | _ => cases h


/-- `dom(T) = 𝟙 ∩ T T°` read pointwise: `a` to itself where `T` relates it. -/
theorem dom_apply {X Y : Type} (T : _root_.Rel X Y) (a b : X) : (𝟙 _ ⊓ T ≫ T°) a b ↔ a = b ∧ ∃ c, T a c :=
  ⟨fun ⟨e, c, h, _⟩ => ⟨e, c, h⟩, fun ⟨e, c, h⟩ => ⟨e, c, h, e ▸ h⟩⟩

/-- **`maskAnd` keeps a row exactly where both masks do**, every word `0`/`1` (`colMap .and`, `colMap_raw`). -/
theorem maskAnd_spec {n : USize} {a b o : Option Enc}
    (ha : ∀ m, a = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2)
    (hb : ∀ m, b = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2) (h : maskAnd n a b = .ok o) :
    (∀ m, o = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2) ∧ ∀ i < n.toNat,
      ((o.elim True fun m => (Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) ↔
        (a.elim True fun m => (Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) ∧ b.elim True fun m => (Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) := by
  cases a with
  | none => cases h; exact ⟨hb, fun _ _ => by simp⟩
  | some a => cases b with
    | none => cases h; exact ⟨ha, fun _ _ => by simp⟩
    | some b =>
      cases he : colMap .and n a b with
      | error => simp [maskAnd, he, Functor.map, Except.map] at h
      | ok e =>
        simp only [maskAnd, he, Functor.map, Except.map, Except.ok.injEq] at h; subst h
        obtain ⟨-, -, -, hr⟩ := colMap_raw he
        have key : ∀ x y : UInt64, x < 2 → y < 2 → x &&& y < 2 ∧ (x &&& y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0) := by
          intro x y; bv_decide
        have hw : ∀ i < n.toNat, (Enc.raw .i64 n e)[i]?.getD 0 =
            (Enc.raw .i64 n a)[i]?.getD 0 &&& (Enc.raw .i64 n b)[i]?.getD 0 := fun i hi => by
          have := hr i hi; simp only [Op.eval, Except.ok.injEq] at this; exact this.symm
        refine ⟨fun m hm i hi => ?_, fun i hi => ?_⟩
        · cases hm; rw [hw i hi]; exact (key _ _ (ha _ rfl i hi) (hb _ rfl i hi)).1
        · simp only [Option.elim]; rw [hw i hi]; exact (key _ _ (ha _ rfl i hi) (hb _ rfl i hi)).2

/-- The positions `s` keeps of `n` rows: every row, or `sel`'s words. -/
def Surv.list (n : USize) : Surv → List Nat
  | none => List.range n.toNat
  | some (k, p) => (Enc.raw .i64 k p).toList.map UInt64.toNat

/-- `s` keeps positions of `n` rows, ascending, `Surv.len n s` of them, in a column holding no null. -/
def Surv.OK (n : USize) (s : Surv) : Prop :=
  (Surv.list n s).Pairwise (· < ·) ∧ (∀ i ∈ Surv.list n s, i < n.toNat) ∧
    (Surv.list n s).length = (Surv.len n s).toNat ∧ ∀ k p, s = some (k, p) → hasNul p = false

/-- Every row is a set of survivors. -/
theorem Surv.ok_none (n : USize) : Surv.OK n none :=
  ⟨List.pairwise_lt_range, fun _ h => List.mem_range.1 h, List.length_range, fun _ _ h => nomatch h⟩

/-- A list ascending holds each element at one index. -/
theorem idx_unique {L : List Nat} (hP : L.Pairwise (· < ·)) {j j' i : Nat} (h : L[j]? = some i)
    (h' : L[j']? = some i) : j = j' := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.1 h'
  have hP' := List.pairwise_iff_getElem.1 hP
  rcases Nat.lt_trichotomy j j' with c | c | c
  · exact absurd e (Nat.ne_of_gt (hP' _ _ hj hj' c))
  · exact c
  · exact absurd e (Nat.ne_of_lt (hP' _ _ hj' hj c))

/-- **`kgather` of positions**: the positions `p` (no null) read at the indices `q` are `p`'s list at `q`'s. -/
theorem kgather_list {k k' : USize} {q p o : Enc} (h : kgather k q k' p = .ok o) (hN : hasNul p = false) :
    (Enc.raw .i64 k o).toList.map UInt64.toNat = ((Enc.raw .i64 k q).toList.map UInt64.toNat).map
      fun j => ((Enc.raw .i64 k' p).toList.map UInt64.toNat)[j]?.getD 0 := by
  obtain ⟨his, hes, -, hoe⟩ := Verify.raw_kgather k q k' p o h
  have hos : (Enc.raw .i64 k o).size = k.toNat := by
    rw [hoe, (Verify.wordsFoR_nul _ _ (by rw [Array.size_map, his])).2.1]
  have hw := kgather_word h hN
  apply List.ext_getElem (by simp [hos, his])
  intro j h1 _
  have hj : j < k.toNat := by simpa [hos] using h1
  obtain ⟨hlt, e⟩ := hw j hj
  have hjq : j < (Enc.raw .i64 k q).size := by omega
  simp only [Array.getElem?_eq_getElem (show j < (Enc.raw .i64 k o).size by omega), Array.getElem?_eq_getElem hjq,
    Option.getD_some] at e hlt
  have hx : (Enc.raw .i64 k q)[j].toNat < (Enc.raw .i64 k' p).size := by omega
  simp only [Array.getElem?_eq_getElem hx, Option.getD_some] at e
  simp [e, hx]

/-- **`Surv.narrow` keeps the survivors its mask keeps**: survivor `j` (row `(Surv.list n s)[j]`) stays exactly where
its word is `1` (`whereCol_spec`), composed with `s`'s positions (`kgather_list`); still ascending. -/
theorem Surv.narrow_spec {n : USize} {s s' : Surv} {mo : Option Enc} (hs : Surv.OK n s)
    (h01 : ∀ m, mo = some m → ∀ j < (Surv.len n s).toNat, (Enc.raw .i64 (Surv.len n s) m)[j]?.getD 0 < 2)
    (h : Surv.narrow n s mo = .ok s') : Surv.OK n s' ∧ ∀ i, i ∈ Surv.list n s' ↔
      ∃ j : Nat, (Surv.list n s)[j]? = some i ∧ mo.elim True fun m => (Enc.raw .i64 (Surv.len n s) m)[j]?.getD 0 ≠ 0 := by
  cases mo with
  | none =>
    simp only [Surv.narrow, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hs, fun i => by simp [List.mem_iff_getElem?]⟩
  | some b =>
    simp only [Surv.narrow] at h
    obtain ⟨⟨k, q⟩, hw, h⟩ := GenK.bind_ok h
    have hL := whereCol_spec hw (h01 b rfl)
    have hsz := whereCol_size hw
    have hq0 := (whereCol_closed hw).2
    obtain ⟨hP, hlt, hlen, hN⟩ := hs
    -- `F`: the survivors' indices kept, ascending
    have hF : ((List.range (Surv.len n s).toNat).filter fun j => (Enc.raw .i64 (Surv.len n s) b)[j]?.getD 0 ≠ 0).Pairwise
        (· < ·) := List.pairwise_lt_range.filter _
    -- the kept positions: `F` read through `s`'s list
    have key : ∀ L' : List Nat, L' = ((List.range (Surv.len n s).toNat).filter fun j =>
          (Enc.raw .i64 (Surv.len n s) b)[j]?.getD 0 ≠ 0).map (fun j => (Surv.list n s)[j]?.getD 0) →
        L'.Pairwise (· < ·) ∧ (∀ i ∈ L', i < n.toNat) ∧ ∀ i, i ∈ L' ↔
          ∃ j : Nat, (Surv.list n s)[j]? = some i ∧ (Enc.raw .i64 (Surv.len n s) b)[j]?.getD 0 ≠ 0 := by
      rintro L' rfl
      have hP' := List.pairwise_iff_getElem.1 hP
      refine ⟨List.pairwise_map.2 (hF.imp_of_mem fun ha hb hab => ?_), fun i hi => ?_, fun i => ?_⟩
      · have ha' := List.mem_range.1 (List.mem_filter.1 ha).1; have hb' := List.mem_range.1 (List.mem_filter.1 hb).1
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        exact hP' _ _ _ _ hab
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have hj' := List.mem_range.1 (List.mem_filter.1 hj).1
        rw [List.getElem?_eq_getElem (by omega)]; exact hlt _ (List.getElem_mem _)
      · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨j, ⟨hj, hb⟩, rfl⟩
          exact ⟨j, by rw [List.getElem?_eq_getElem (by omega)]; rfl, hb⟩
        · rintro ⟨j, hj, hb⟩
          obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
          exact ⟨j, ⟨by omega, hb⟩, by rw [List.getElem?_eq_getElem hj']; rfl⟩
    cases s with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have hl : Surv.list n (some (k, q)) = ((List.range (Surv.len n none).toNat).filter fun j =>
          (Enc.raw .i64 (Surv.len n none) b)[j]?.getD 0 ≠ 0).map (fun j => (Surv.list n none)[j]?.getD 0) := by
        simp only [Surv.list]; rw [hL]
        conv_lhs => rw [← List.map_id ((List.range _).filter _)]
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.1 (List.mem_filter.1 hj).1
        simp [Surv.len] at this ⊢; simp [List.getElem?_range, this]
      obtain ⟨k1, k2, k3⟩ := key _ hl
      exact ⟨⟨k1, k2, by simp [Surv.list, Surv.len, hsz], fun _ _ e => by cases e; exact hq0⟩, k3⟩
    | some kp =>
      obtain ⟨k', p⟩ := kp
      obtain ⟨o, ho, h⟩ := GenK.bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have hpN := hN k' p rfl
      have hl : Surv.list n (some (k, o)) = ((List.range (Surv.len n (some (k', p))).toNat).filter fun j =>
          (Enc.raw .i64 (Surv.len n (some (k', p))) b)[j]?.getD 0 ≠ 0).map
            (fun j => (Surv.list n (some (k', p)))[j]?.getD 0) := by
        simp only [Surv.list]; rw [kgather_list ho hpN]; simp only [Surv.len] at hL ⊢; rw [hL]
      obtain ⟨k1, k2, k3⟩ := key _ hl
      have hos : (Enc.raw .i64 k o).size = k.toNat := by
        obtain ⟨his, -, -, hoe⟩ := Verify.raw_kgather k q k' p o ho
        rw [hoe, (Verify.wordsFoR_nul _ _ (by rw [Array.size_map, his])).2.1]
      exact ⟨⟨k1, k2, by simp [Surv.list, Surv.len, hos], fun _ _ e => by cases e; exact Verify.kgather_noNul ho hpN⟩, k3⟩

/-- **`f` runs `R` on the survivors `s`**: its mask words are `0`/`1`, and `R` relates row `i`, survivor `j`, to `b`
    exactly where the mask keeps survivor `j` (`none` keeps every one) and `b` is the answer's row `i`. -/
def FiltFn.Spec {A B : Obj} (f : FiltFn A B) (R : _root_.Rel A.El B.El) : Prop :=
  ∀ {n : USize} (x : Vals A n) (s : Surv) {y : Vals B n} {mo : Option Enc}, f n x s = .ok (y, mo) →
    (Surv.list n s).length = (Surv.len n s).toNat →
    (∀ m, mo = some m → ∀ j < (Surv.len n s).toNat, (Enc.raw .i64 (Surv.len n s) m)[j]?.getD 0 < 2) ∧
    ∀ (j : Nat) (i : Fin n.toNat), (Surv.list n s)[j]? = some i.1 →
      ∀ b, (R (x.row i) b ↔ (mo.elim True fun m => (Enc.raw .i64 (Surv.len n s) m)[j]?.getD 0 ≠ 0) ∧ y.row i = b)

/-- **`Tm.filt?` runs `t` on the survivors** (`FiltFn.Spec` at `⟦t⟧`), where `ρ` reads the table's entries as their
    bodies and each call's filter `fm` runs its key's relation (`Defs.filt_spec`). -/
theorem Tm.filt?_spec {D : Defs} {hw : Defs.wf D = true} {fm : Calls fun A B => Option (FiltFn A B)} (ρ : Val)
    (hl : Callee.Tab ρ.δ D) (hfm : ∀ c os A B g, fm c os A B = some g → FiltFn.Spec g (ρ.δ c os [] A B)) {A B : Obj}
    (t : Tm A B) : ∀ {f : FiltFn A B}, t.filt? D hw fm = some f → f.Spec (t.den ρ) := by
  induction t using Tm.filt?.induct
  case case1 R S ihR ihS =>
    intro f h n x s y mo hf hs
    rw [Tm.filt?] at h
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    obtain ⟨⟨y₁, m₁⟩, hf₁, hf⟩ := GenK.bind_ok hf
    obtain ⟨⟨z, m₂⟩, hg, hf⟩ := GenK.bind_ok hf
    obtain ⟨mo', hma, hf⟩ := GenK.bind_ok hf
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨hR0, hR⟩ := ihR h₁ x s hf₁ hs
    obtain ⟨hS0, hS⟩ := ihS h₂ y₁ s hg hs
    obtain ⟨h0, hm⟩ := maskAnd_spec hR0 hS0 hma
    refine ⟨h0, fun j i hj c => ?_⟩
    rw [hm j (hs ▸ (List.getElem?_eq_some_iff.1 hj).1)]
    constructor
    · rintro ⟨b, hb, hc⟩
      obtain ⟨b1, rfl⟩ := (hR j i hj b).1 hb
      obtain ⟨b2, rfl⟩ := (hS j i hj c).1 hc
      exact ⟨⟨b1, b2⟩, rfl⟩
    · rintro ⟨⟨b1, b2⟩, rfl⟩
      exact ⟨_, (hR j i hj _).2 ⟨b1, rfl⟩, (hS j i hj _).2 ⟨b2, rfl⟩⟩
  case case2 r S ihS =>
    intro f h n x s y mo hf hsl
    rw [Tm.filt?] at h
    unfold Tm.domFilt at h
    split at h
    swap; · cases h
    rename_i hc
    obtain ⟨hB, hC, hs, ho⟩ := hc
    subst hB hC
    have hden : ∀ ρ a b, ((Tm.prim r).arg S).den ρ a b ↔ a = b ∧ ∃ c, S.den ρ a c := fun ρ a b => by
      simp only [Tm.den, Tm.argDen]; rw [Prim.den_of_sym hs ho, Prim.den_domRow]; exact dom_apply _ a b
    dsimp only at h
    split at h
    · rename_i hA; subst hA; dsimp only at h; split at h
      · rename_i lt R w _
        obtain rfl := Option.some.inj h
        obtain ⟨c, hc, hf₁⟩ := GenK.bind_ok hf
        clear hf
        cases w
        rename_i a T b u r' hS hT hu hr ha hb hn hcl
        have hTd : ∀ (p q : Int64), T.den ρ p q ↔ p < q := fun p q => by
          rw [hT.den hl]; simp only [Tm.den, Tm.argDen]
          rw [Prim.den_of_sym hr.1 hr.2, Prim.den_cmpRelRow, hu.den hl]
          simp [ltDen_iff, Tm.den, ltAt]
        have hc0 := Arr.read_sound _ _ hc
        have hR : ∀ w', (∃ e, rep R w' e) ↔ w' = c := fun w' => by
          constructor
          · rintro ⟨e, j, hj, -⟩; rw [← hj, hc0]; exact congrArg R.key.get (Fin.ext (by omega))
          · rintro rfl; exact ⟨R.val.row ⟨0, by omega⟩, ⟨0, by omega⟩, hc0.symm, rfl⟩
        have hSd : ∀ (v : Int64), (∃ e, S.den ρ v e) ↔ if lt then c < v else v < c := fun v => by
          have hac : (∃ e, S.den ρ v e) ↔ a.den ρ v c := by
            simp only [hS.den hl, Tm.den, hb.den hl]
            constructor
            · rintro ⟨e, w', h1, h2⟩; exact (hR w').1 ⟨e, h2⟩ ▸ h1
            · intro h; obtain ⟨e, he⟩ := (hR c).2 rfl; exact ⟨e, c, h, he⟩
          rw [hac]
          rcases ha with ⟨rfl, a', h1, h2⟩ | ⟨rfl, h1⟩
          · simp only [h1.den hl, Tm.den, h2.den hl, if_true]; exact hTd c v
          · simp only [h1.den hl, Bool.false_eq_true, if_false]; exact hTd v c
        -- the mask of a column `v` of `K` rows: word `j` is the test of `v`'s row `j`
        have hcol : ∀ {K : USize} (v : Arr .i64 K) {m : Enc}, colMap .first K v.enc v.enc .i64 .i64 []
            [(if lt then .lt else .gt, c.toUInt64)] = .ok m → ∀ j (hj : j < K.toNat),
            ((Enc.raw .i64 K m)[j]?.getD 0 ≠ 0 ↔ if lt then c < v.get ⟨j, hj⟩ else v.get ⟨j, hj⟩ < c) ∧
              (Enc.raw .i64 K m)[j]?.getD 0 < 2 := fun v m hm j hj => by
          obtain ⟨-, hmw⟩ := colMap_post hm
          have e := hmw j hj
          rw [Arr.get_i64]
          cases lt <;> simp only [Op.eval, Except.ok.injEq, Bool.false_eq_true, if_false, if_true] at e <;> rw [← e] <;>
            simp only [Op.w, Op.i, Int64.toInt64_toUInt64] <;> split <;> simp_all
        -- survivor `j` at row `i`: its word is the test of `x`'s row `i`
        have hbit : ∃ m, mo = some m ∧ y = x ∧
            (∀ j < (Surv.len n s).toNat, (Enc.raw .i64 (Surv.len n s) m)[j]?.getD 0 < 2) ∧
            ∀ (j : Nat) (i : Fin n.toNat), (Surv.list n s)[j]? = some i.1 →
              ((Enc.raw .i64 (Surv.len n s) m)[j]?.getD 0 ≠ 0 ↔ if lt then c < x.row i else x.row i < c) := by
          cases s with
          | none =>
            obtain ⟨m, hm, hf₁⟩ := GenK.bind_ok hf₁
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf₁; obtain ⟨rfl, rfl⟩ := hf₁
            refine ⟨m, rfl, rfl, fun j hj => (hcol x hm j hj).2, fun j i hj => ?_⟩
            obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.1 hj
            simp only [Surv.list, List.getElem_range] at e; subst e
            exact (hcol x hm _ i.2).1
          | some kp =>
            obtain ⟨k, p⟩ := kp
            obtain ⟨v, hv, hf₁⟩ := GenK.bind_ok hf₁
            obtain ⟨m, hm, hf₁⟩ := GenK.bind_ok hf₁
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf₁; obtain ⟨rfl, rfl⟩ := hf₁
            refine ⟨m, rfl, rfl, fun j hj => (hcol v hm j hj).2, fun j i hj => ?_⟩
            obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.1 hj
            have hsz : (Enc.raw .i64 k p).size = k.toNat := by simpa [Surv.len, Surv.list] using hsl
            have hjp : j < (Enc.raw .i64 k p).size := by simpa [Surv.list] using hj'
            have hjk : j < k.toNat := hsz ▸ hjp
            obtain ⟨i', hi', hrow⟩ := Arr.gather_row x hv ⟨j, hjk⟩
            have : i' = i := Fin.ext (by rw [← hi', ← e]; simp [Surv.list, Array.getElem?_eq_getElem hjp])
            subst this
            simp only [Surv.len]
            rw [(hcol v hm j hjk).1, hrow]; rfl
        obtain ⟨m, rfl, rfl, h01, hb⟩ := hbit
        refine ⟨fun m' hm' j hj => ?_, fun j i hj b' => ?_⟩
        · cases hm'; exact h01 j hj
        · rw [hden, hSd]; simp only [Option.elim]; rw [hb j i hj]
          exact ⟨fun ⟨e, h⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨e, h⟩⟩
      · rename_i hcl
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨⟨z, m⟩, hz, hf⟩ := GenK.bind_ok hf
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨h0, hS⟩ := ihS hg x s hz hsl
        exact ⟨h0, fun j i hj b => by simp only [hden, hS j i hj]; simp [and_comm, eq_comm]⟩
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨⟨z, m⟩, hz, hf⟩ := GenK.bind_ok hf
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨h0, hS⟩ := ihS hg x s hz hsl
      exact ⟨h0, fun j i hj b => by simp only [hden, hS j i hj]; simp [and_comm, eq_comm]⟩
  case case3 =>
    intro f h
    rw [Tm.filt?] at h
    exact hfm _ _ _ _ _ h
  case case4 t h1 h2 h3 =>
    intro f h n x s y mo hf _
    rw [Tm.filt?.eq_4 D hw fm _ _ t h1 h2 h3] at h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    exact ⟨fun _ h => (nomatch h), fun _ i _ b => by simp [(Tm.sel?_spec t hg x).2 ρ i b]⟩

/-- **`Defs.filt` is sound**: where `δ` reads each entry of `D` as its body, a key's filter runs the key's relation
    (`Tm.filt?_spec` on the entry's body, its calls by the entries after it). -/
theorem Defs.filt_spec {δ : Callee} {D : Defs} (hw : Defs.wf D = true) (hD : Callee.Tab δ D) :
    ∀ c os A B g, Defs.filt D hw c os A B = some g → FiltFn.Spec g (δ c os [] A B) := by
  have := Defs.read_ind (D := D) (z := fun _ _ => none)
    (f := fun e fm => if e.ks = [] ∧ e.t.fv = [] then e.t.filt? D hw fm else none)
    (fun c os A B v => ∀ g, v = some g → FiltFn.Spec g (δ c os [] A B)) (fun _ _ _ _ _ h => by cases h)
    (fun ⟨c, os, ks, A, B, t⟩ he m hm g hg => by
      dsimp only at hg; split at hg
      · rename_i h; obtain ⟨rfl, -⟩ := h
        rw [hD _ he []]
        exact Tm.filt?_spec ⟨(Val.args [] []).v, δ⟩ hD hm t hg
      · cases hg)
  exact this

/-- **`Tm.keep?` keeps exactly the rows its conjuncts relate**: from the survivors `s`, the answer's survivors are those
of `s` that `t` relates, each to its row of the answer; each factor's mask narrows (`Surv.narrow_spec`), and a
composition threads the survivors. -/
theorem Tm.keep?_spec {D : Defs} {hw : Defs.wf D = true} {fm : Calls fun A B => Option (FiltFn A B)} (ρ : Val)
    (hl : Callee.Tab ρ.δ D) (hfm : ∀ c os A B g, fm c os A B = some g → FiltFn.Spec g (ρ.δ c os [] A B)) {A B : Obj}
    (t : Tm A B) :
    ∀ {f : (n : USize) → Vals A n → Surv → Except String (Vals B n × Surv)}, t.keep? D hw fm = some f →
    ∀ {n : USize} (x : Vals A n) (s : Surv) {y : Vals B n} {s' : Surv}, f n x s = .ok (y, s') → Surv.OK n s →
      Surv.OK n s' ∧ (∀ i ∈ Surv.list n s', i ∈ Surv.list n s) ∧
        ∀ (i : Fin n.toNat), i.1 ∈ Surv.list n s → ∀ b, (t.den ρ (x.row i) b ↔ i.1 ∈ Surv.list n s' ∧ y.row i = b) := by
  induction t using Tm.keep?.induct
  case case1 R S ihR ihS =>
    intro f h n x s y s' hf hs
    rw [Tm.keep?] at h
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    obtain ⟨⟨y₁, s₁⟩, hf₁, hf⟩ := GenK.bind_ok hf
    obtain ⟨ok₁, sub₁, hR⟩ := ihR h₁ x s hf₁ hs
    obtain ⟨ok₂, sub₂, hS⟩ := ihS h₂ y₁ s₁ hf ok₁
    refine ⟨ok₂, fun i hi => sub₁ i (sub₂ i hi), fun i hi c => ⟨fun ⟨b, hb, hc⟩ => ?_, fun ⟨hi2, e⟩ => ?_⟩⟩
    · obtain ⟨hi1, rfl⟩ := (hR i hi b).1 hb
      exact (hS i hi1 c).1 hc
    · have hi1 := sub₂ _ hi2
      exact ⟨_, (hR i hi _).2 ⟨hi1, rfl⟩, (hS i hi1 c).2 ⟨hi2, e⟩⟩
  case case2 t ht =>
    intro f h n x s y s' hf hs
    rw [Tm.keep?.eq_2 D hw fm _ _ t ht] at h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨⟨y', mo⟩, hgo, hf⟩ := GenK.bind_ok hf
    obtain ⟨s'', hn, hf⟩ := GenK.bind_ok hf
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨h01, hm⟩ := Tm.filt?_spec ρ hl hfm t hg x s hgo hs.2.2.1
    obtain ⟨ok', hmem⟩ := Surv.narrow_spec hs h01 hn
    refine ⟨ok', fun i hi => ?_, fun i hi b => ?_⟩
    · obtain ⟨j, hj, -⟩ := (hmem i).1 hi; exact List.mem_of_getElem? hj
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
      rw [hm j i hj b, hmem]
      constructor
      · rintro ⟨hb, e⟩; exact ⟨⟨j, hj, hb⟩, e⟩
      · rintro ⟨⟨j', hj', hb⟩, e⟩
        obtain rfl : j' = j := idx_unique hs.1 hj' hj
        exact ⟨hb, e⟩


/-- **`filterPos` is `filterBy`'s definition** `dom(X) asc(pull(X, P)) X`, `X = rep x`, where `m` keeps row `i` exactly
where `P` relates `x`'s value there: the keys are the positions (`keysArePos_pos`), the kept rows the ascending list `L`
(`whereCol_spec`, or every row), and `asc` numbers `L` in its order, the one ascending list of its elements
(`lt_sorted_unique`), so row `c` of the answer is row `L[c]` of `x` (`ValsB.gather_row`) at key `c` (`Arr.pos_get`). -/
theorem Tab.filterPos_spec {B : Obj} {m : (n : USize) → Vals B n → Surv → Except String (Vals B n × Surv)}
    {x T : Tab .long B} (P : _root_.Rel B.El B.El)
    (hm : ∀ y s', m x.n x.val none = .ok (y, s') → Surv.OK x.n s' ∧
      ∀ i, i ∈ Surv.list x.n s' ↔ ∃ h : i < x.n.toNat, ∃ c, P (x.val.row ⟨i, h⟩) c)
    (h : Tab.filterPos m x = .ok (some T)) :
    rep T = ((𝟙 _ ⊓ rep x ≫ (rep x)°) ≫ ascDen .long fun j => ∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) ≫ rep x := by
  unfold Tab.filterPos at h
  by_cases hn : 2 ^ 63 ≤ x.n.toNat
  · rw [if_pos hn] at h; cases h
  rw [if_neg hn] at h
  obtain ⟨kb, hk, h⟩ := GenK.bind_ok h
  cases kb
  · simp [pure, Except.pure] at h
  obtain ⟨⟨y, mo⟩, hym, h⟩ := GenK.bind_ok h
  obtain ⟨hok, hmP⟩ := hm y mo hym
  have hn' : x.n.toNat < 2 ^ 63 := by omega
  have toI : ∀ i < x.n.toNat, (Int64.ofNat i).toInt = i := fun i hi => Int64.toInt_ofNat_of_lt (by omega)
  have ofI : ∀ i j, i < x.n.toNat → j < x.n.toNat → (Int64.ofNat i = Int64.ofNat j → i = j) := fun i j hi hj e => by
    have := congrArg Int64.toInt e; rw [toI i hi, toI j hj] at this; exact_mod_cast this
  have hX : ∀ j v, rep x j v ↔ ∃ i : Fin x.n.toNat, Int64.ofNat i.1 = j ∧ x.val.row i = v := fun j v => by
    have hkey : ∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1 := fun i =>
      Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos hk hn' i, toI i.1 i.2])
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, (hkey i).symm.trans h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, (hkey i).trans h1, h2⟩⟩
  -- the definition at `j`, `v`: `j = c`, `v` the value at row `L[c]`, for any ascending `L` of the rows `P` keeps
  have core : ∀ L : List Nat, L.Pairwise (· < ·) → (∀ i, i ∈ L ↔ ∃ h : i < x.n.toNat, ∃ c, P (x.val.row ⟨i, h⟩) c) →
      ∀ j v, (((𝟙 _ ⊓ rep x ≫ (rep x)°) ≫ ascDen .long fun j => ∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) ≫
        rep x) j v ↔ ∃ c, ∃ hc : c < L.length, ∃ i : Fin x.n.toNat, L[c] = i.1 ∧ Int64.ofNat c = j ∧ x.val.row i = v := by
    intro L hs hL j v
    have hLn : ∀ c (hc : c < L.length), L[c] < x.n.toNat := fun c hc => ((hL _).1 (List.getElem_mem hc)).1
    have hlen : L.length ≤ x.n.toNat := by
      rw [← List.toFinset_card_of_nodup (hs.imp ne_of_lt)]
      simpa using Finset.card_le_card (s := L.toFinset) (t := Finset.range x.n.toNat)
        fun a ha => Finset.mem_range.2 ((hL a).1 (List.mem_toFinset.1 ha)).1
    have hp : ∀ j, (∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) ↔ ∃ i ∈ L, Int64.ofNat i = j := fun j => by
      simp only [dom_apply]
      constructor
      · rintro ⟨_, -, d, w, hw, hP⟩
        obtain ⟨i, rfl, rfl⟩ := (hX _ _).1 hw
        exact ⟨i, (hL i).2 ⟨i.2, d, hP⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hi', d, hP⟩ := (hL i).1 hi
        exact ⟨_, rfl, d, _, (hX _ _).2 ⟨⟨i, hi'⟩, rfl, rfl⟩, hP⟩
    have hsorted : (L.map Int64.ofNat).Pairwise (Obj.lt .long) := by
      refine List.pairwise_map.2 (hs.imp_of_mem fun ha hb hab => ?_)
      have ha' := (hL _).1 ha; have hb' := (hL _).1 hb
      rw [Obj.lt_atom .i64, Int64.lt_iff_toInt_lt, toI _ ha'.1, toI _ hb'.1]; exact_mod_cast hab
    have hasc : ∀ j j', ascDen .long (fun j => ∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) j j' ↔
        ∃ k, ∃ hk : k < L.length, j = Int64.ofNat k ∧ j' = Int64.ofNat L[k] := fun j j' => by
      unfold ascDen
      simp only [hp]
      constructor
      · rintro ⟨ys, hys, hm, k, hk, rfl⟩
        obtain rfl := lt_sorted_unique hys hsorted fun b => (hm b).trans List.mem_map.symm
        obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.1 hk
        rw [List.length_map] at hk'
        exact ⟨k, hk', rfl, by rw [← e, List.getElem_map]⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        exact ⟨L.map Int64.ofNat, hsorted, fun b => List.mem_map, k, by simp [hk], rfl⟩
    constructor
    · rintro ⟨j', ⟨j'', hD, ha⟩, hx⟩
      obtain ⟨rfl, -⟩ := (dom_apply _ _ _).1 hD
      obtain ⟨k, hk, rfl, rfl⟩ := (hasc _ _).1 ha
      obtain ⟨i, hi, rfl⟩ := (hX _ _).1 hx
      exact ⟨k, hk, i, (ofI _ _ i.2 (hLn k hk) hi).symm, rfl, rfl⟩
    · rintro ⟨k, hk, i, hi, rfl, rfl⟩
      have hkn : k < x.n.toNat := by omega
      exact ⟨Int64.ofNat L[k], ⟨Int64.ofNat k, (dom_apply _ _ _).2 ⟨rfl, x.val.row ⟨k, hkn⟩,
        (hX _ _).2 ⟨⟨k, hkn⟩, rfl, rfl⟩⟩, (hasc _ _).2 ⟨k, hk, rfl, rfl⟩⟩, (hX _ _).2 ⟨i, by rw [hi], rfl⟩⟩
  cases mo with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    funext j v; apply propext
    rw [core (List.range x.n.toNat) List.pairwise_lt_range hmP, hX]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨i, by simp, i, by simp, h1, h2⟩
    · rintro ⟨c, hc, i, hci, h1, h2⟩
      simp only [List.getElem_range] at hci; subst hci; exact ⟨i, h1, h2⟩
  | some ks =>
    obtain ⟨k, sel⟩ := ks
    dsimp only at h
    obtain ⟨Pk, hP, h⟩ := GenK.bind_ok h
    obtain ⟨v, hv, h⟩ := GenK.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    have hsz : (Enc.raw .i64 k sel).size = k.toNat := by simpa [Surv.list, Surv.len] using hok.2.2.1
    have hLc : ∀ c (hc : c < k.toNat), ((Enc.raw .i64 k sel).toList.map UInt64.toNat)[c]'(by simp [hsz, hc]) =
        ((Enc.raw .i64 k sel)[c]?.getD 0).toNat := fun c hc => by
      simp [Array.getElem?_eq_getElem (show c < (Enc.raw .i64 k sel).size by omega)]
    funext j w; apply propext
    rw [core ((Enc.raw .i64 k sel).toList.map UInt64.toNat) hok.1 hmP]
    constructor
    · rintro ⟨c, rfl, rfl⟩
      obtain ⟨i, hi, hrow⟩ := ValsB.gather_row x.val hv c
      exact ⟨c, by simp [hsz], i, by rw [hLc c c.2, hi], by rw [Vals.row_atom, Arr.pos_get hP c, UInt64.toInt64_ofNat'], hrow.symm⟩
    · rintro ⟨c, hc, i, hci, rfl, rfl⟩
      have hck : c < k.toNat := by simpa [hsz] using hc
      obtain ⟨i', hi', hrow⟩ := ValsB.gather_row x.val hv ⟨c, hck⟩
      have : i' = i := Fin.ext (by rw [← hi', ← hci, hLc c hck])
      subst this
      exact ⟨⟨c, hck⟩, by rw [Vals.row_atom, Arr.pos_get hP _, UInt64.toInt64_ofNat'], hrow⟩

/-- **`filterPos` keeps `Tab.WF`**: the kept rows are `x`'s values gathered (`Vals.gather_wf`) beside the positions. -/
theorem Tab.filterPos_wf {B : Obj} {m : (n : USize) → Vals B n → Surv → Except String (Vals B n × Surv)}
    {x T : Tab .long B} (h : Tab.filterPos m x = .ok (some T)) (wx : x.WF) : T.WF := by
  unfold Tab.filterPos at h
  by_cases hn : 2 ^ 63 ≤ x.n.toNat
  · rw [if_pos hn] at h; cases h
  rw [if_neg hn] at h
  obtain ⟨kb, -, h⟩ := GenK.bind_ok h
  cases kb
  · simp [pure, Except.pure] at h
  obtain ⟨⟨y, mo⟩, -, h⟩ := GenK.bind_ok h
  cases mo with
  | none => simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h; exact wx
  | some ks =>
    dsimp only at h
    obtain ⟨Pk, -, h⟩ := GenK.bind_ok h
    obtain ⟨v, hv, h⟩ := GenK.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨trivial, Vals.gather_wf hv wx.2⟩

/-- **`filterBy`'s body means its definition** `dom(X) asc(pull(X, P)) X` with `X`, `P` bound at `kx`, `kp`: each
    row by its symbol (`Prim.den_of_sym`), each variable read back where it was bound (`kp ≠ kx`). -/
theorem Tm.FilterBody.den {D : Defs} {B : Obj} {kp kx : Nat} {b : Tm .long B} (hb : Tm.FilterBody D kp kx b)
    (P : _root_.Rel B.El B.El) (X : _root_.Rel Obj.long.El B.El) (δ : Callee) (hl : Callee.Tab δ D) :
    b.den ⟨(Val.args [kp, kx] [⟨B, B, P⟩, ⟨.long, B, X⟩]).v, δ⟩ =
      ((𝟙 _ ⊓ X ≫ X°) ≫ ascDen .long fun j => ∃ c, (𝟙 _ ⊓ (X ≫ P) ≫ (X ≫ P)°) j c) ≫ X := by
  obtain ⟨hne, hd, ha, hp⟩ := hb
  have hx : Val.args [kp, kx] [⟨B, B, P⟩, ⟨.long, B, X⟩] kx .long B = X := by
    simp [Val.args, Val.bind, Ne.symm hne]
  have hP : Val.args [kp, kx] [⟨B, B, P⟩, ⟨.long, B, X⟩] kp B B = P := by simp [Val.args, Val.bind]
  simp only [Tm.den, Tm.argDen, hx, hP]
  rw [Prim.den_of_sym hd.1 hd.2, Prim.den_domRow, Prim.den_of_sym hp.1 hp.2, Prim.den_pullRow,
    ha.argDen _ hl fun _ _ h => h.1]

/-- **`Tm.filterGen` yields `Wf` codes**: `GenK.filterBy` answers a `filterPos` table of `xc`'s `WF` one
    (`Tab.filterPos_wf`), else `other xc`. -/
theorem Tm.filterGen_wf {D : Defs} {hw : Defs.wf D = true} {fm : Calls fun A B => Option (FiltFn A B)}
    {A B C E : Obj} {f : Tm A B} {xc : Rel C E} {other : Rel C E → Rel A B} (hxw : xc.Wf)
    (ho : (other xc).Wf) : (Tm.filterGen D hw fm f xc other).Wf := by
  unfold Tm.filterGen
  split
  · split
    swap; · exact ho
    split
    · rename_i h
      obtain ⟨hA, hC, hBD, h1, h2⟩ := h
      subst hA hC hBD h1 h2
      dsimp only
      split
      · intro K _
        dsimp only
        split
        · rename_i x hx
          split
          · rename_i T hT
            exact Tab.filterPos_wf hT (hxw.runE Known.wf_empty hx)
          · exact ho
        · exact ho
      · exact ho
    · exact ho
  · exact ho

/-- **`Tm.filterGen` represents `f x`**: where it fuses, `X = ⟦x⟧` is `xc`'s table (`GenK.reps_iff` in the empty
    context), `p`'s conjuncts keep the rows `⟦p⟧` relates (`Tm.keep?_spec`), and the kept rows are the body's meaning
    (`Tab.filterPos_spec`, `Tm.FilterBody.den`); elsewhere it is `other xc`. -/
theorem Tm.filterGen_reps {D : Defs} {hw : Defs.wf D = true} {fm : Calls fun A B => Option (FiltFn A B)}
    {A B C E : Obj} {f : Tm A B} {x : Tm C E} {xc : Rel C E} {other : Rel C E → Rel A B}
    (ρ : Val) (hl : Callee.Tab ρ.δ D) (hfm : ∀ c os A B g, fm c os A B = some g → FiltFn.Spec g (ρ.δ c os [] A B))
    (hx : ∀ K, K.WF → xc.Reps K (x.den ρ)) (hxw : xc.Wf)
    (ho : ∀ K, K.WF → (other xc).Reps K (f.argDen ρ [⟨C, E, x.den ρ⟩])) :
    ∀ K, K.WF → (Tm.filterGen D hw fm f xc other).Reps K (f.argDen ρ [⟨C, E, x.den ρ⟩]) := by
  unfold Tm.filterGen
  split
  · split
    swap; · exact ho
    rename_i hf
    split
    · rename_i h
      obtain ⟨hA, hC, hBD, h1, h2⟩ := h
      subst hA hC hBD h1 h2
      dsimp only
      split
      · rename_i hb m _ hm
        intro K hK
        show Rel.Reps K (match xc.runE {} with | .ok x => _ | .error _ => _) _
        split
        · rename_i X hX
          split
          · rename_i T hT
            have hXd : rep X = x.den ρ :=
              (GenK.agrees_empty ((GenK.reps_iff _ _ _).1 (hx {} Known.wf_empty) X hX)).symm
            intro a b _ _ _
            simp only [Tm.argDen]
            rw [hl _ (Defs.find?_mem hf), hb.down.den _ _ _ hl, ← hXd, Tab.filterPos_spec _ (fun y s' hy => ?_) hT]
            obtain ⟨hok, -, hS⟩ := Tm.keep?_spec ρ hl hfm _ hm X.val none hy (Surv.ok_none _)
            refine ⟨hok, fun i => ⟨fun hi => ?_, fun ⟨hin, c, hc⟩ => ((hS ⟨i, hin⟩ (List.mem_range.2 hin) c).1 hc).1⟩⟩
            have hin := hok.2.1 i hi
            exact ⟨hin, _, (hS ⟨i, hin⟩ (List.mem_range.2 hin) _).2 ⟨hi, rfl⟩⟩
          · exact ho K hK
        · exact ho K hK
      · exact ho
    · exact ho
  · exact ho

end Rel.Lang

