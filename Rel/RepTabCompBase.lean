module

public import Rel.Run.Comp
public import Rel.Run.SetOps
public import Rel.RepCols
public import Rel.RepCanon
public import Rel.RepSetOps
public import Rel.RepSeen

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of `Tab.conv` and `Tab.comp` (`Rel/Run/Comp.lean`), from the five kernels' laws and `Tab.canon_holds`. -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc


/-- A predicate closed under betweenness, least at `a` wherever it holds, and only below `N`, holds exactly on
`[a, a + c)`, `c` the count of its rows below `N`: a group of sorted rows is one run from its first row. -/
theorem interval_count {P : Nat → Bool} {a N : Nat} (hcl : ∀ x y z, x ≤ y → y ≤ z → P x → P z → P y)
    (hlo : ∀ q, P q → a ≤ q) (hN : ∀ q, P q → q < N) (ha : ∀ q, P q → P a) :
    ∀ q, P q ↔ a ≤ q ∧ q < a + (List.range N).countP P := by
  have key : ∀ M, (∀ q < M, (P q ↔ a ≤ q ∧ q < a + (List.range M).countP P)) ∧
      ((List.range M).countP P = 0 ∨ a + (List.range M).countP P ≤ M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.range_succ, List.countP_append]
      generalize (List.range M).countP P = c at h1 h2
      by_cases hM : P M
      · have hc' : a + c = M := by
          rcases Nat.eq_zero_or_pos c with h0 | hpos
          · subst h0
            have := hlo M hM
            have hpa := ha M hM
            rcases Nat.lt_or_ge a M with hlt | hge
            · have := (h1 a hlt).1 hpa; omega
            · omega
          · rcases h2 with h2 | h2; · omega
            have hlast : P (a + c - 1) := (h1 (a + c - 1) (by omega)).2 ⟨by omega, by omega⟩
            rcases Nat.lt_or_ge (a + c) M with hlt | hge
            · have := (h1 (a + c) hlt).1 (hcl _ (a + c) M (by omega) (by omega) hlast hM); omega
            · omega
        simp only [List.countP_singleton, hM, if_true]
        refine ⟨fun q hq => ?_, Or.inr (by omega)⟩
        by_cases hqM : q = M
        · subst hqM; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => hM⟩
        · rw [h1 q (by omega)]; omega
      · simp only [List.countP_singleton, hM, Bool.false_eq_true, if_false, Nat.add_zero]
        refine ⟨fun q hq => ?_, by omega⟩
        by_cases hqM : q = M
        · subst hqM; simp only [hM, Bool.false_eq_true, false_iff]; omega
        · exact h1 q (by omega)
  intro q
  by_cases hq : q < N
  · exact (key N).1 q hq
  · have h := (key N).2
    exact ⟨fun h1 => absurd (hN q h1) hq, fun h3 => by omega⟩

/-- Splitting a count by a second predicate. -/
theorem countP_split (p q : Nat → Bool) : ∀ l : List Nat,
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x)
  | [] => rfl
  | x :: l => by
    simp only [List.countP_cons, countP_split p q l]
    cases p x <;> cases q x <;> simp <;> omega

/-- **Counting by groups**: where every row's group `gr` is below `K`, the `K` groups' counts of rows with `P` sum
to the count of all rows with `P`. -/
theorem sum_countP_groups (gr : Nat → Nat) (P : Nat → Bool) (l : List Nat) :
    ∀ K, ((List.range K).map fun G => l.countP fun q => gr q == G && P q).sum =
      l.countP fun q => decide (gr q < K) && P q
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append_nat, sum_countP_groups gr P l K,
      countP_split (fun q => decide (gr q < K + 1) && P q) (fun q => gr q == K) l]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.add_comm]
    congr 1 <;> apply List.countP_congr <;> intro x _ <;> by_cases h : gr x = K <;>
      simp [h] <;> omega

/-- Folding `.add` over `0`/`1` words counts the ones. -/
theorem foldl_add_count (P : Nat → Bool) : ∀ (l : List Nat) (a : UInt64),
    (l.map fun q => if P q then (1 : UInt64) else 0).foldl (· + ·) a = a + (l.countP P).toUInt64
  | [], a => by simp
  | q :: l, a => by
    simp only [List.map_cons, List.foldl_cons, foldl_add_count P l, List.countP_cons]
    cases P q <;> simp [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm]

/-- Folding signed `max` over words below `2^63`: the answer is the start or an element, at least each. -/
theorem foldl_max_spec : ∀ (l : List UInt64) (a : UInt64), (∀ x ∈ l, x.toNat < 2 ^ 63) → a.toNat < 2 ^ 63 →
    let r := l.foldl (fun a x => if a.toInt64 < x.toInt64 then x else a) a
    a.toNat ≤ r.toNat ∧ (∀ x ∈ l, x.toNat ≤ r.toNat) ∧ (r = a ∨ r ∈ l)
  | [], a, _, _ => by simp
  | x :: l, a, hl, ha => by
    have hx := hl x (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    have hlt : a.toInt64 < x.toInt64 ↔ a.toNat < x.toNat := by
      rw [Int64.lt_iff_toInt_lt, toInt64_toInt ha, toInt64_toInt hx]; omega
    have ha' : (if a.toInt64 < x.toInt64 then x else a).toNat < 2 ^ 63 := by split <;> assumption
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ha'
    have hge : a.toNat ≤ (if a.toInt64 < x.toInt64 then x else a).toNat ∧
        x.toNat ≤ (if a.toInt64 < x.toInt64 then x else a).toNat := by
      split <;> rename_i h <;> rw [hlt] at h <;> omega
    refine ⟨Nat.le_trans hge.1 h1, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_trans hge.2 h1
      · exact h2 y hy
    · rcases h3 with e | e
      · rw [e]; split
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ e)

theorem toInt64_toInt_nat {x : Nat} (h : x < 2 ^ 63) : x.toUInt64.toInt64.toInt = x := by
  rw [toInt64_toInt (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]

/-- The words of `Nat`s below `2^63` under the signed integer ops `comp` runs: `lt`, `max`, `div`, `mod` are `Nat`'s. -/
theorem eval_lt_nat {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    Op.eval .lt x.toUInt64 y.toUInt64 = .ok (if x < y then 1 else 0) := by
  have e : x.toUInt64.toInt64 < y.toUInt64.toInt64 ↔ x < y := by
    rw [Int64.lt_iff_toInt_lt, toInt64_toInt_nat hx, toInt64_toInt_nat hy]; omega
  show Except.ok (if decide (x.toUInt64.toInt64 < y.toUInt64.toInt64) = true then 1 else 0) = _
  simp only [decide_eq_true_eq, e]

/-- `min` of two words below `2^63`, signed as `Op.eval` reads them. -/
theorem eval_min_nat {a x : UInt64} (ha : a.toNat < 2 ^ 63) (hx : x.toNat < 2 ^ 63) :
    Op.eval .min a x = .ok (if x.toNat < a.toNat then x else a) := by
  show Except.ok (if x.toInt64 < a.toInt64 then x else a) = _
  simp only [Int64.lt_iff_toInt_lt, toInt64_toInt ha, toInt64_toInt hx]
  simp

theorem eval_max {a x : UInt64} (ha : a.toNat < 2 ^ 63) (hx : x.toNat < 2 ^ 63) :
    Op.eval .max a x = .ok (if a.toNat < x.toNat then x else a) := by
  show Except.ok (if a.toInt64 < x.toInt64 then x else a) = _
  simp only [Int64.lt_iff_toInt_lt, toInt64_toInt ha, toInt64_toInt hx]
  simp

theorem eval_div_nat {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (h0 : 0 < y) :
    Op.eval .div x.toUInt64 y.toUInt64 = .ok (x / y).toUInt64 := by
  have hne : (y.toUInt64 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e; have := congrArg UInt64.toNat e; rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this; simp at this; omega
  show (if (y.toUInt64 == 0) = true then Except.error "Op.div: integer division by 0"
    else Except.ok (Int64.ofInt (Int.fdiv x.toUInt64.toInt64.toInt y.toUInt64.toInt64.toInt)).toUInt64) = _
  rw [hne, toInt64_toInt (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega),
    toInt64_toInt (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    ← Int.ofNat_fdiv]
  exact congrArg Except.ok (UInt64.eq_of_toBitVec_eq rfl)

theorem eval_mod_nat {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (h0 : 0 < y) :
    Op.eval .mod x.toUInt64 y.toUInt64 = .ok (x % y).toUInt64 := by
  have hne : (y.toUInt64 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e; have := congrArg UInt64.toNat e; rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this; simp at this; omega
  show (if (y.toUInt64 == 0) = true then Except.error "Op.mod: integer remainder by 0"
    else Except.ok (Int64.ofInt (Int.fmod x.toUInt64.toInt64.toInt y.toUInt64.toInt64.toInt)).toUInt64) = _
  rw [hne, toInt64_toInt (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega),
    toInt64_toInt (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    ← Int.ofNat_fmod]
  exact congrArg Except.ok (UInt64.eq_of_toBitVec_eq rfl)

/-- `eval_div_nat` with the divisor as the constant: `rdiv`'s answer is `div`'s wherever the divisor is not 0. -/
theorem eval_rdiv_nat {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (h0 : 0 < y) :
    Op.eval .rdiv y.toUInt64 x.toUInt64 = .ok (x / y).toUInt64 := by
  have e := eval_div_nat hx hy h0
  simp only [Op.eval] at e ⊢
  split at e <;> simp_all

/-- `eval_mod_nat` with the divisor as the constant (`eval_rdiv_nat`). -/
theorem eval_rmod_nat {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (h0 : 0 < y) :
    Op.eval .rmod y.toUInt64 x.toUInt64 = .ok (x % y).toUInt64 := by
  have e := eval_mod_nat hx hy h0
  simp only [Op.eval] at e ⊢
  split at e <;> simp_all

/-- **`.add` folded by group over `0`/`1` words** (`scatterWords_fold`'s form, which `kscatter .add` and
`Tab.groupFold .add` answer) is each group's count of rows with `P`. -/
theorem fold_add_count {N K : USize} {g e o : Enc} (hgs : (raw .i64 N g).size = N.toNat)
    (hc : ∀ j < K.toNat, (raw .i64 K o)[j]?.getD 0 = (((List.range (raw .i64 N g).size).filter fun k =>
      ((raw .i64 N g)[k]?.getD 0).toNat = j).map ((raw .i64 N e)[·]?.getD 0)).foldl (· + ·) 0) (gr : Nat → Nat)
    (P : Nat → Bool) (hg : ∀ q < N.toNat, (raw .i64 N g)[q]?.getD 0 = (gr q).toUInt64)
    (hgr : ∀ q < N.toNat, gr q < 2 ^ 64) (he : ∀ q < N.toNat, (raw .i64 N e)[q]?.getD 0 = if P q then 1 else 0) :
    ∀ G < K.toNat, (raw .i64 K o)[G]?.getD 0 = ((List.range N.toNat).countP fun q => gr q == G && P q).toUInt64 := by
  intro G hG
  rw [hc G hG, hgs]
  have hf : (List.range N.toNat).filter (fun k => ((raw .i64 N g)[k]?.getD 0).toNat = G) =
      (List.range N.toNat).filter (fun q => gr q == G) := List.filter_congr fun q hq => by
    rw [hg q (List.mem_range.1 hq), UInt64.toNat_ofNat_of_lt' (hgr q (List.mem_range.1 hq))]; by_cases e : gr q = G <;> simp [e]
  rw [hf, List.map_congr_left (g := fun q => if P q then (1 : UInt64) else 0)
    (fun q hq => he q (List.mem_range.1 (List.mem_filter.1 hq).1)), foldl_add_count, List.countP_filter]
  simp [Bool.and_comm]

/-- **`kscatter (.add)` of `0`/`1` words by group** is each group's count of rows with `P` (`fold_add_count`). -/
theorem scatter_add_count {N K : USize} {g e o : Enc} (h : kscatter .add N g e K 0 = .ok o) (hne : hasNul e = false) (gr : Nat → Nat)
    (P : Nat → Bool) (hg : ∀ q < N.toNat, (raw .i64 N g)[q]?.getD 0 = (gr q).toUInt64)
    (hgr : ∀ q < N.toNat, gr q < 2 ^ 64) (he : ∀ q < N.toNat, (raw .i64 N e)[q]?.getD 0 = if P q then 1 else 0) :
    ∀ G < K.toNat, (raw .i64 K o)[G]?.getD 0 = ((List.range N.toNat).countP fun q => gr q == G && P q).toUInt64 :=
  fold_add_count (kscatter_words h hne).1 (scatterWords_fold (f := (· + ·)) (fun _ _ => rfl) (kscatter_words h hne).2.2).2
    gr P hg hgr he

/-- Word `t` of the index column `.pos` is `t`. -/
theorem raw_pos_word {n : USize} {t : Nat} (ht : t < n.toNat) : (raw .i64 n (.pos : Enc))[t]?.getD 0 = t.toUInt64 := by
  simp only [raw, Array.getElem?_map, Array.getElem?_range, ht, if_true, Option.map_some, Option.getD_some]


/-- **A group of stably sorted rows** (`kasc ≫ kseen`): sorted row `q` is input row `ps[q]`, its key `Kk q` that row's
codes. Group `G` is the run of `cnt` sorted rows from its first row `F[G]`, and, the sort being stable, its rows from
input rows below `n` are the first `cR` of them. -/
theorem sorted_groups {N n : Nat} {ps : List Nat} {ks : List (Array UInt64)} {Kk : Nat → List UInt64}
    (hlen : ps.length = N) (hsort : ps.Pairwise fun i j => lexLe ks i j = true ∧ (lexLe ks j i = true → i < j))
    (hkey : ∀ q (hq : q < ps.length), Kk q = ks.map (·[ps[q]]?.getD 0)) {G : Nat}
    (hG : G < (firstsOf Kk N).length) :
    (∀ q, (q < N ∧ Verify.groupOf Kk N q = G) ↔ (firstsOf Kk N)[G] ≤ q ∧
      q < (firstsOf Kk N)[G] + (List.range N).countP (fun q => Verify.groupOf Kk N q == G && true)) ∧
    (∀ q, (q < N ∧ Verify.groupOf Kk N q = G ∧ ps[q]?.getD 0 < n) ↔ (firstsOf Kk N)[G] ≤ q ∧
      q < (firstsOf Kk N)[G] + (List.range N).countP (fun q => Verify.groupOf Kk N q == G && decide (ps[q]?.getD 0 < n))) := by
  have fs := firsts_spec Kk N
  have hF : (firstsOf Kk N)[G] < N := firsts_lt Kk N (List.getElem_mem hG)
  have hgF : Verify.groupOf Kk N (firstsOf Kk N)[G] = G := fs.2.2.2.1 G hG
  have hlo : ∀ q < N, Verify.groupOf Kk N q = G → (firstsOf Kk N)[G] ≤ q := fun q hq e => by
    obtain ⟨_, h1, -⟩ := fs.2.2.2.2.2 q hq; simp only [e] at h1; exact h1
  have hps : ∀ q (hq : q < N), ps[q]?.getD 0 = ps[q]'(by omega) := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  -- equal keys keep the input order; a key's rows are one run
  have stab : ∀ a b, a < b → b < N → Kk a = Kk b → ps[a]?.getD 0 < ps[b]?.getD 0 := fun a b hab hb e => by
    rw [hps a (by omega), hps b hb]
    rw [hkey a (by omega), hkey b (by omega)] at e
    exact (List.pairwise_iff_getElem.1 hsort a b (by omega) (by omega) hab).2 (lexLe_of_keys ks e.symm)
  have contig : ∀ a b c, a ≤ b → b ≤ c → c < N → Kk a = Kk c → Kk b = Kk a := fun a b c hab hbc hc e => by
    rcases Nat.lt_or_eq_of_le hab with hab | rfl
    · rcases Nat.lt_or_eq_of_le hbc with hbc | rfl
      · have l1 := (List.pairwise_iff_getElem.1 hsort a b (by omega) (by omega) hab).1
        have l2 := (List.pairwise_iff_getElem.1 hsort b c (by omega) (by omega) hbc).1
        rw [hkey a (by omega), hkey c (by omega)] at e
        rw [lexLe_congr rfl e.symm] at l2
        rw [hkey a (by omega), hkey b (by omega)]
        exact (keys_of_lexLe ks l1 l2).symm
      · exact e.symm
    · rfl
  have grp : ∀ x y z, x ≤ y → y ≤ z → z < N → Verify.groupOf Kk N x = G → Verify.groupOf Kk N z = G →
      Verify.groupOf Kk N y = G := fun x y z hxy hyz hz ex ez => by
    have e := (fs.2.2.1 x (by omega) z hz).1 (ex.trans ez.symm)
    rw [← ex]; exact (fs.2.2.1 y (by omega) x (by omega)).2 (contig x y z hxy hyz hz e)
  refine ⟨fun q => ?_, fun q => ?_⟩
  · have := interval_count (P := fun q => decide (q < N) && (Verify.groupOf Kk N q == G)) (a := (firstsOf Kk N)[G]) (N := N)
      (fun x y z hxy hyz hx hz => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx hz ⊢
        exact ⟨by omega, grp x y z hxy hyz hz.1 hx.2 hz.2⟩)
      (fun q hq => by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq; exact hlo q hq.1 hq.2)
      (fun q hq => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1)
      (fun _ _ => by simp [hF, hgF]) q
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [this, List.countP_congr (q := fun q => Verify.groupOf Kk N q == G && true) fun x hx => by
      simp [List.mem_range.1 hx]]
  · have := interval_count (P := fun q => decide (q < N) && (Verify.groupOf Kk N q == G) && decide (ps[q]?.getD 0 < n))
      (a := (firstsOf Kk N)[G]) (N := N)
      (fun x y z hxy hyz hx hz => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx hz ⊢
        have gy := grp x y z hxy hyz hz.1.1 hx.1.2 hz.1.2
        refine ⟨⟨by omega, gy⟩, ?_⟩
        rcases Nat.lt_or_eq_of_le hyz with h | rfl
        · have := stab y z h hz.1.1 ((fs.2.2.1 y (by omega) z hz.1.1).1 (gy.trans hz.1.2.symm)); omega
        · exact hz.2)
      (fun q hq => by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq; exact hlo q hq.1.1 hq.1.2)
      (fun q hq => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1)
      (fun q hq => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq ⊢
        refine ⟨⟨hF, hgF⟩, ?_⟩
        rcases Nat.lt_or_eq_of_le (hlo q hq.1.1 hq.1.2) with h | e
        · have := stab _ q h hq.1.1 ((fs.2.2.1 _ hF q hq.1.1).1 (hgF.trans hq.1.2.symm)); omega
        · rw [e]; exact hq.2) q
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [← and_assoc, this, List.countP_congr
      (q := fun q => Verify.groupOf Kk N q == G && decide (ps[q]?.getD 0 < n)) fun x hx => by simp [List.mem_range.1 hx]]

/-- **`kscatter (.last)` at distinct indices** writes word `q` of `e` at index `π q`: no later row writes there. -/
theorem scatter_last_at {N K : USize} {ix e o : Enc} {fill : UInt64} (h : kscatter .last N ix e K fill = .ok o) (hne : hasNul e = false) (π : Nat → Nat)
    (hix : ∀ q < N.toNat, (raw .i64 N ix)[q]?.getD 0 = (π q).toUInt64) (hπ : ∀ q < N.toNat, π q < K.toNat)
    (hinj : ∀ q < N.toNat, ∀ q' < N.toNat, π q = π q' → q = q') :
    ∀ q < N.toNat, (raw .i64 K o)[π q]?.getD 0 = (raw .i64 N e)[q]?.getD 0 := by
  obtain ⟨hs, -, hw⟩ := kscatter_words h hne
  have hK := K.toNat_lt_size
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hat : ∀ q < N.toNat, ((raw .i64 N ix)[q]?.getD 0).toNat = π q := fun q hq => by
    rw [hix q hq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hπ q hq; omega)]
  intro q hq
  have := ((scatterWords_spec _ _ _ _).2 _ hw).2.2 q (by omega) fun q' h1 h2 e => by
    have e' : ((raw .i64 N ix)[q']?.getD 0).toNat = ((raw .i64 N ix)[q]?.getD 0).toNat := e
    rw [hat q' (by omega), hat q hq] at e'; have := hinj _ (by omega) _ hq e'; omega
  have h' : (raw .i64 K o)[π q]? = some ((raw .i64 N e)[q]?.getD 0) := by rw [← hat q hq]; exact this
  rw [h']; rfl

/-- **GROUP over the rows of `x`** (`ValsB.cols`, `kasc`, `kseen` over the sorted columns): sorted row `q` is input
row `π q`, `π` a permutation of the rows; sorted row `q` is in group `gr q`, whose first sorted row is `fs G`; two
sorted rows share a group exactly when their input rows are equal. -/
theorem group_rows {A : Obj} {N : USize} {x : Vals A N} {es : List (AscKey × Enc)} {vs : List Enc} {p g f : Enc}
    {k : Nat} (hw : Vals.WF x) (hes : ValsB.cols x = .ok es) (hasc : kasc N es = .ok (vs, p))
    (hseen : kseen N ((es.map (·.1)).zip vs) = .ok (k, g, f)) :
    ∃ π gr fs : Nat → Nat, k ≤ N.toNat ∧
      (∀ q < N.toNat, (raw .i64 N p)[q]?.getD 0 = (π q).toUInt64 ∧ π q < N.toNat) ∧
      (∀ q < N.toNat, ∀ q' < N.toNat, π q = π q' → q = q') ∧
      (∀ i < N.toNat, ∃ q < N.toNat, π q = i) ∧
      (∀ P : Nat → Bool, (List.range N.toNat).countP (fun q => P (π q)) = (List.range N.toNat).countP P) ∧
      (∀ q < N.toNat, (raw .i64 N g)[q]?.getD 0 = (gr q).toUInt64 ∧ gr q < k) ∧
      (∀ G < k, (raw .i64 k.toUSize f)[G]?.getD 0 = (fs G).toUInt64 ∧ fs G < N.toNat ∧ gr (fs G) = G) ∧
      ∀ q < N.toNat, ∀ q' < N.toNat, gr q = gr q' ↔
        ∀ (h : π q < N.toNat) (h' : π q' < N.toNat), x.row ⟨π q, h⟩ = x.row ⟨π q', h'⟩ := by
  obtain ⟨cs, hcs, hp, hkq⟩ := kasc_grade hasc (ValsB.cols_wf _ hes)
  obtain ⟨hperm, -⟩ := ascGrade_spec N.toNat (ascKeys N es)
  obtain ⟨hk, hg, hf⟩ := kseen_ok hseen
  generalize ascGrade N.toNat (ascKeys N es) = ps at hp hkq hperm
  generalize seenKey N ((es.map (·.1)).zip vs) = Kk at hk hg hf hkq
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hNU := N.toNat_lt_size
  have hlen : ps.length = N.toNat := by simpa using hperm.length_eq
  have hpsN : ∀ q < N.toNat, ps[q]?.getD 0 < N.toNat := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem _))
  have hkN : k ≤ N.toNat := by rw [hk]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hK : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  have hpsN' : ∀ q (hq : q < ps.length), ps[q] < N.toNat := fun q _ => List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem _))
  have hnd := hperm.nodup_iff.2 List.nodup_range
  obtain ⟨-, -, hgg, hfg, -⟩ := firsts_spec Kk N.toNat
  refine ⟨fun q => ps[q]?.getD 0, Verify.groupOf Kk N.toNat, fun G => (firstsOf Kk N.toNat)[G]?.getD 0, hkN,
    fun q hq => ⟨by rw [hp]; simp [List.getElem?_eq_getElem (show q < ps.length by omega)], hpsN q hq⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq q' hq' e
    simp only [List.getElem?_eq_getElem (show q < ps.length by omega),
      List.getElem?_eq_getElem (show q' < ps.length by omega), Option.getD_some] at e
    rcases Nat.lt_trichotomy q q' with hl | hl | hl
    · exact absurd e (List.pairwise_iff_getElem.1 hnd _ _ _ _ hl)
    · exact hl
    · exact absurd e.symm (List.pairwise_iff_getElem.1 hnd _ _ _ _ hl)
  · intro i hi
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 hi))
    exact ⟨q, by omega, by simp [List.getElem?_eq_getElem hq, e]⟩
  · intro P
    have hmap : (List.range N.toNat).map (fun q => ps[q]?.getD 0) = ps :=
      List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]
    rw [show (fun q => P (ps[q]?.getD 0)) = P ∘ (fun q => ps[q]?.getD 0) from rfl, ← List.countP_map, hmap,
      hperm.countP_eq]
  · intro q hq
    exact ⟨by rw [hg, (wordsFoR_closed _ (by simp)).2.1]; simp [hq],
      by have := groupOf_lt (g := Kk) (m := N.toNat) hq; omega⟩
  · intro G hG
    have hG' : G < (firstsOf Kk N.toNat).length := by omega
    refine ⟨by rw [hf, (wordsFoR_closed _ (by rw [hK, hk]; simp)).2.1]; simp [List.getElem?_eq_getElem hG'], ?_, ?_⟩
    · simp only [List.getElem?_eq_getElem hG', Option.getD_some]; exact firsts_lt Kk N.toNat (List.getElem_mem _)
    · simp only [List.getElem?_eq_getElem hG', Option.getD_some]; exact hfg G hG'
  · intro q hq q' hq'
    simp only [List.getElem?_eq_getElem (show q < ps.length by omega),
      List.getElem?_eq_getElem (show q' < ps.length by omega), Option.getD_some]
    rw [hgg q hq q' hq', hkq q (by omega), hkq q' (by omega)]
    exact ⟨fun e h h' => ValsB.row_of_codes x _ hw hes hcs ⟨ps[q], h⟩ ⟨ps[q'], h'⟩ trivial trivial e,
      fun e => ValsB.codes_of_row x _ hw hes hcs ⟨_, hpsN' q (by omega)⟩ ⟨_, hpsN' q' (by omega)⟩ trivial trivial
        (e (hpsN' q (by omega)) (hpsN' q' (by omega)))⟩

/-- `n` of the first `M` rows lie below `n ≤ M`. -/
theorem countP_range_lt (n : Nat) : ∀ M, (List.range M).countP (fun q => decide (q < n)) = min M n
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_lt n M]
    by_cases h : M < n <;> simp [h] <;> omega

/-- Summing products whose right factors are at most `m`. -/
theorem sum_mul_le (a b : Nat → Nat) (m : Nat) (hb : ∀ G, b G ≤ m) :
    ∀ k, ((List.range k).map fun G => a G * b G).sum ≤ m * ((List.range k).map a).sum
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append_nat, List.sum_append_nat, Nat.mul_add]
    have := sum_mul_le a b m hb k
    have := Nat.mul_le_mul_left (a k) (hb k)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.mul_comm m (a k)]; omega

theorem sum_range_succ' (f : Nat → Nat) (j : Nat) :
    ((List.range (j + 1)).map f).sum = ((List.range j).map f).sum + f j := by
  rw [List.range_succ, List.map_append, List.sum_append_nat]; simp

theorem sum_range_mono (f : Nat → Nat) {i : Nat} : ∀ {j}, i ≤ j →
    ((List.range i).map f).sum ≤ ((List.range j).map f).sum
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | j + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [sum_range_succ']; have := sum_range_mono f (i := i) (j := j) (by omega); omega
    · exact Nat.le_refl _

/-- A row below the total of `k` widths lies in one group's run of widths. -/
theorem exists_group (f : Nat → Nat) : ∀ k t, t < ((List.range k).map f).sum →
    ∃ G < k, ((List.range G).map f).sum ≤ t ∧ t < ((List.range G).map f).sum + f G
  | 0, t, h => by simp at h
  | k + 1, t, h => by
    rw [sum_range_succ'] at h
    by_cases ht : t < ((List.range k).map f).sum
    · obtain ⟨G, hG, h1, h2⟩ := exists_group f k t ht; exact ⟨G, by omega, h1, h2⟩
    · exact ⟨k, by omega, by omega, h⟩

/-- **`kgather` on words**: row `j` of the answer is word `ix[j]` of `e`, and `ix[j]` is below `n`. -/
theorem kgather_word {m n : USize} {ix e o : Enc} (h : kgather m ix n e = .ok o) (hne : hasNul e = false) :
    ∀ j < m.toNat, ((raw .i64 m ix)[j]?.getD 0).toNat < n.toNat ∧
      (raw .i64 m o)[j]?.getD 0 = (raw .i64 n e)[((raw .i64 m ix)[j]?.getD 0).toNat]?.getD 0 := by
  obtain ⟨his, -, hlt, ho⟩ := raw_kgather m ix n e o h
  intro j hj
  refine ⟨hlt j hj, ?_⟩
  rw [kgather_plain h hne, (wordsFoR_closed _ (by rw [Array.size_map, his])).2.1]
  simp [Array.getElem?_eq_getElem (show j < (raw .i64 m ix).size by omega)]

/-- **The group of each output row** (EXPAND): `kscatter (.max)` of the group ids `0 … K-1` at their offsets `oN`,
filled forward by `colPrefix (.max)`: row `t` holds at least every group whose offset is at most `t`, and is `0` or
one of them. -/
theorem expand_groups {K M : USize} {o sc pm : Enc} (hsc : kscatter .max K o .pos M 0 = .ok sc)
    (hpm : colPrefix .max M sc = .ok pm) (oN : Nat → Nat)
    (ho : ∀ G < K.toNat, (raw .i64 K o)[G]?.getD 0 = (oN G).toUInt64) (hoN : ∀ G < K.toNat, oN G < 2 ^ 64)
    (hK : K.toNat < 2 ^ 63) :
    ∀ t < M.toNat, ((raw .i64 M pm)[t]?.getD 0).toNat < 2 ^ 63 ∧
      (∀ G < K.toNat, oN G ≤ t → G ≤ ((raw .i64 M pm)[t]?.getD 0).toNat) ∧
      (((raw .i64 M pm)[t]?.getD 0).toNat = 0 ∨
        ∃ G < K.toNat, oN G ≤ t ∧ ((raw .i64 M pm)[t]?.getD 0).toNat = G) := by
  obtain ⟨hgs, -, hw⟩ := kscatter_words hsc rfl
  obtain ⟨-, hcell⟩ := scatterWords_fold (f := fun a x => if a.toInt64 < x.toInt64 then x else a)
    (fun _ _ => rfl) hw
  obtain ⟨-, -, hpre⟩ := colPrefix_raw hpm (hF := Or.inr (Verify.kscatter_plain hsc rfl))
  -- each cell holds the largest group whose offset is exactly that cell
  have cell : ∀ x < M.toNat, ((raw .i64 M sc)[x]?.getD 0).toNat < 2 ^ 63 ∧
      (∀ G < K.toNat, oN G = x → G ≤ ((raw .i64 M sc)[x]?.getD 0).toNat) ∧
      (((raw .i64 M sc)[x]?.getD 0).toNat = 0 ∨
        ∃ G < K.toNat, oN G = x ∧ ((raw .i64 M sc)[x]?.getD 0).toNat = G) := by
    intro x hx
    rw [hcell x hx]
    have hmem : ∀ y ∈ (((List.range (raw .i64 K o).size).filter fun k => ((raw .i64 K o)[k]?.getD 0).toNat = x).map
        ((raw .i64 K (.pos : Enc))[·]?.getD 0)), ∃ G < K.toNat, oN G = x ∧ y = G.toUInt64 := by
      intro y hy
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hG1, hG2⟩ := List.mem_filter.1 hG
      have hGK : G < K.toNat := by rw [List.mem_range, hgs] at hG1; exact hG1
      rw [ho G hGK, UInt64.toNat_ofNat_of_lt' (hoN G hGK)] at hG2
      exact ⟨G, hGK, of_decide_eq_true hG2, raw_pos_word hGK⟩
    obtain ⟨-, h2, h3⟩ := foldl_max_spec _ 0 (fun y hy => by
      obtain ⟨G, hG, -, rfl⟩ := hmem y hy; rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega) (by decide)
    refine ⟨?_, fun G hG hGx => ?_, ?_⟩
    · rcases h3 with e | e
      · rw [e]; decide
      · obtain ⟨G, hG, -, e'⟩ := hmem _ e; rw [e', UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
    · have := h2 G.toUInt64 (List.mem_map.2 ⟨G, List.mem_filter.2 ⟨List.mem_range.2 (by rw [hgs]; exact hG),
        by rw [ho G hG, UInt64.toNat_ofNat_of_lt' (hoN G hG)]; simp [hGx]⟩, raw_pos_word hG⟩)
      rwa [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this
    · rcases h3 with e | e
      · exact Or.inl (by rw [e]; rfl)
      · obtain ⟨G, hG, hGx, e'⟩ := hmem _ e
        exact Or.inr ⟨G, hG, hGx, by rw [e', UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]⟩
  -- one step of the running max from the previous row's value `pv`
  have step : ∀ t < M.toNat, ∀ pv : UInt64, pv.toNat < 2 ^ 63 → (∀ G < K.toNat, oN G < t → G ≤ pv.toNat) →
      (pv.toNat = 0 ∨ ∃ G < K.toNat, oN G < t ∧ pv.toNat = G) →
      Op.eval .max pv ((raw .i64 M sc)[t]?.getD 0) = .ok ((raw .i64 M pm)[t]?.getD 0) →
      ((raw .i64 M pm)[t]?.getD 0).toNat < 2 ^ 63 ∧
      (∀ G < K.toNat, oN G ≤ t → G ≤ ((raw .i64 M pm)[t]?.getD 0).toNat) ∧
      (((raw .i64 M pm)[t]?.getD 0).toNat = 0 ∨
        ∃ G < K.toNat, oN G ≤ t ∧ ((raw .i64 M pm)[t]?.getD 0).toNat = G) := by
    intro t ht pv h1 h2 h3 e
    obtain ⟨c1, c2, c3⟩ := cell t ht
    rw [eval_max h1 c1, Except.ok.injEq] at e
    generalize (raw .i64 M pm)[t]?.getD 0 = r at e ⊢
    generalize (raw .i64 M sc)[t]?.getD 0 = c at e c1 c2 c3
    subst e
    split
    · rename_i hlt
      refine ⟨c1, fun G hG hGt => ?_, ?_⟩
      · rcases Nat.lt_or_ge (oN G) t with h | h
        · have := h2 G hG h; omega
        · exact c2 G hG (by omega)
      · rcases c3 with e | ⟨G, hG, hGx, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨G, hG, by omega, e⟩
    · rename_i hlt
      refine ⟨h1, fun G hG hGt => ?_, ?_⟩
      · rcases Nat.lt_or_ge (oN G) t with h | h
        · exact h2 G hG h
        · have := c2 G hG (by omega); omega
      · rcases h3 with e | ⟨G, hG, hGx, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨G, hG, by omega, e⟩
  intro t ht
  induction t with
  | zero =>
    have e := hpre 0 ht
    simp only at e
    exact step 0 ht 0 (by decide) (fun _ _ h => absurd h (Nat.not_lt_zero _)) (Or.inl rfl) e
  | succ t ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have e := hpre (t + 1) ht
    rw [if_neg (by omega), Nat.add_sub_cancel] at e
    refine step (t + 1) ht _ i1 (fun G hG h => i2 G hG (by omega)) ?_ e
    rcases i3 with e3 | ⟨G, hG, hGx, e3⟩
    · exact Or.inl e3
    · exact Or.inr ⟨G, hG, by omega, e3⟩


/-- **EXPAND's offsets hold no null**: `u` is a `colMap .sub` (`colMap_closed`). -/
theorem expand_plain {K T : USize} {w G u : Enc} (h : expand K w = .ok (T, G, u)) : hasNul u = false := by
  unfold expand at h; split at h; · cases h
  split at h; · cases h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨u', hu, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h; exact (colMap_closed (by lockstep) hu).2.2

/-- **EXPAND places each group's run**: where word `g` of the `K` widths is `wN g`, below
`2^63` in total, there are `T = Σ wN` rows, and row `t` of group `g`'s run `[Σ_{<g} wN, Σ_{≤g} wN)` has group `g`
and offset `t - Σ_{<g} wN`. -/
theorem expand_spec {K T : USize} {w G u : Enc} (h : expand K w = .ok (T, G, u)) (wN : Nat → Nat)
    (hw : ∀ g < K.toNat, (raw .i64 K w)[g]?.getD 0 = (wN g).toUInt64)
    (hs : ((List.range K.toNat).map wN).sum < 2 ^ 63) (hK : K.toNat < 2 ^ 63) :
    T.toNat = ((List.range K.toNat).map wN).sum ∧ ∀ g < K.toNat, ∀ t, ((List.range g).map wN).sum ≤ t →
      t < ((List.range g).map wN).sum + wN g → (raw .i64 T G)[t]?.getD 0 = g.toUInt64 ∧
        (raw .i64 T u)[t]?.getD 0 = (t - ((List.range g).map wN).sum).toUInt64 := by
  unfold expand at h
  split at h; · cases h
  rename_i P Tn hP
  split at h; · cases h
  rename_i hTU
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sc, hsc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨pm, hpm, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Gc, hGc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨og, hog, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨u', hu, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hPw := colPrefix_add_sum (colPrefixN_prefix hP) wN hw
  have hSwm : ∀ g g', g < g' → ((List.range g).map wN).sum + wN g ≤ ((List.range g').map wN).sum :=
    fun g g' hg => by rw [← sum_range_succ']; exact sum_range_mono wN hg
  have hSwk : ∀ g ≤ K.toNat, ((List.range g).map wN).sum ≤ ((List.range K.toNat).map wN).sum :=
    fun g hg => sum_range_mono wN hg
  have hTn : Tn = ((List.range K.toNat).map wN).sum := colPrefixN_eq hP (hx := hs)
    (hl := fun hk0 => by rw [hPw (K.toNat - 1) (by omega), Nat.sub_add_cancel hk0])
    (h0 := fun hk0 => by rw [hk0]; rfl)
  have how : ∀ g < K.toNat, (raw .i64 K o)[g]?.getD 0 = ((List.range g).map wN).sum.toUInt64 := fun g hg => by
    have e := (colMap_raw ho).2.2.2 g hg
    rw [hPw g hg, hw g hg, sum_range_succ'] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, ← UInt64.ofNat_sub (by omega), Nat.add_sub_cancel]
  have hTT : Tn.toUSize.toNat = Tn := USize.toNat_ofNat_of_lt' (by omega)
  have hT1 : (Tn.toUSize + 1).toNat = Tn + 1 := by
    rw [USize.toNat_add, hTT]; simp only [USize.toNat_one]
    exact Nat.mod_eq_of_lt (by have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)
  refine ⟨by rw [hTT, hTn], fun g hg t h1 h2 => ?_⟩
  have := hSwm g K.toNat hg
  have htT : t < Tn.toUSize.toNat := by omega
  have hGw : (raw .i64 Tn.toUSize Gc)[t]?.getD 0 = g.toUInt64 := by
    obtain ⟨-, e⟩ := kgather_word hGc ((colPrefix_closed hpm (hF := Or.inr (Verify.kscatter_plain hsc rfl))).2.2) t htT
    rw [raw_pos_word htT, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at e
    rw [e]
    obtain ⟨-, lo, alt⟩ := expand_groups hsc hpm (fun g => ((List.range g).map wN).sum) how
      (fun g hg => by have := hSwk g (by omega); omega) hK t (by omega)
    have lo' := lo g hg h1
    have hx : ((raw .i64 (Tn.toUSize + 1) pm)[t]?.getD 0).toNat = g := by
      rcases alt with e0 | ⟨G', hG', h3, e3⟩
      · omega
      · rcases Nat.lt_or_ge g G' with hl | hl
        · have := hSwm g G' hl; omega
        · omega
    rw [← hx]; simp
  refine ⟨hGw, ?_⟩
  have e := (colMap_raw hu).2.2.2 t htT
  rw [raw_pos_word htT, (kgather_word hog ((colMap_closed (by lockstep) ho).2.2) t htT).2, hGw, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), how g hg] at e
  simp only [Op.eval, Except.ok.injEq] at e
  rw [← e]; exact (UInt64.ofNat_sub h1).symm

/-- **The facts about `compGroups`' columns** that `compOne_canon` and `compCuts_none` both read: the sorted rows `ps`
and their groups `Kk`, per group the counts `cRN` (`R` rows), `cntN` (all rows), `wN = cRN · (cntN - cRN)` as the words of
`cR`, `cS`, `w`, and `Σ wN ≤ R.n · S.n` (`sum_mul_le`). -/
theorem Tab.compGroups_facts {A B C : Obj} {R : Tab A B} {S : Tab B C} {N : USize} {p g f : Enc} {K : USize}
    {cR cS w : Enc} (hx : compGroups R S = .ok (N, p, g, f, K, cR, cS, w)) (hR : R.WF) (hS : S.WF) :
    ∃ (k : Nat) (z : Vals B N) (es : List (AscKey × Enc)) (vs : List Enc) (ps : List Nat) (Kk : Nat → List UInt64) (cRN cntN wN : Nat → Nat), K = k.toUSize ∧ ValsB.concat N R.val S.key = .ok z ∧ ValsB.cols z = .ok es ∧
      N.toNat = R.n.toNat + S.n.toNat ∧ Vals.WF z ∧ (∃ cs, es.mapM (ascCol N) = .ok cs) ∧
      (∀ q (hq : q < ps.length), Kk q = seenKey N es ps[q]) ∧ hasNul p = false ∧ ps.Perm (List.range N.toNat) ∧
      ps.Pairwise (fun i j => lexLe (ascKeys N es) i j = true ∧ (lexLe (ascKeys N es) j i = true → i < j)) ∧
      k = (firstsOf Kk N.toNat).length ∧ f = wordsFoR ((firstsOf Kk N.toNat).map Nat.toUInt64).toArray ∧ ps.length = N.toNat ∧
      (∀ q < N.toNat, ps[q]?.getD 0 < N.toNat) ∧ k ≤ N.toNat ∧ k.toUSize.toNat = k ∧
      (∀ q < N.toNat, (raw .i64 N p)[q]?.getD 0 = (ps[q]?.getD 0).toUInt64) ∧
      (∀ G < k, (raw .i64 k.toUSize f)[G]?.getD 0 = ((firstsOf Kk N.toNat)[G]?.getD 0).toUInt64) ∧
      (∀ q < N.toNat, Verify.groupOf Kk N.toNat q < k) ∧ R.n.toUInt64 = R.n.toNat.toUInt64 ∧
      cRN = (fun G => (List.range N.toNat).countP
        fun q => Verify.groupOf Kk N.toNat q == G && decide (ps[q]?.getD 0 < R.n.toNat)) ∧
      cntN = (fun G => (List.range N.toNat).countP fun q => Verify.groupOf Kk N.toNat q == G && true) ∧
      wN = (fun G => cRN G * (cntN G - cRN G)) ∧
      (∀ G < k, (raw .i64 k.toUSize cR)[G]?.getD 0 = (cRN G).toUInt64) ∧ (∀ G, cRN G ≤ cntN G) ∧
      (∀ G, cntN G - cRN G ≤ S.n.toNat) ∧ hasNul cR = false ∧ hasNul cS = false ∧
      (∀ G < k, (raw .i64 k.toUSize cS)[G]?.getD 0 = (cntN G - cRN G).toUInt64) ∧
      (∀ G < k, (raw .i64 k.toUSize w)[G]?.getD 0 = (wN G).toUInt64) ∧
      ((List.range k).map wN).sum ≤ R.n.toNat * S.n.toNat ∧
      (∀ q < N.toNat, (raw .i64 N g)[q]?.getD 0 = (Verify.groupOf Kk N.toNat q).toUInt64) ∧
      (List.range N.toNat).countP (fun q => decide (ps[q]?.getD 0 < R.n.toNat)) = R.n.toNat ∧
      R.n.toNat * S.n.toNat + R.n.toNat + S.n.toNat < 2 ^ 63 := by
  dsimp only [Tab.compGroups] at hx
  split at hx; · cases hx
  rename_i hnm
  simp only [bind] at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨N, hcat, hx⟩ := hx; try dsimp only at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨z, hz, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨es, hes, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨⟨vs, p⟩, hasc, hx⟩ := hx; try dsimp only at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨⟨k, g, f⟩, hseen, hx⟩ := hx; try dsimp only at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨lt, hlt, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨cR, hcR, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨c1, hc1, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨cnt, hcnt, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨cS, hcS, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨w, hw, hx⟩ := hx
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
  have hNn := catRows_ok hcat
  have hzw := Vals.concat_wf hNn hz hR.2 hS.1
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
  have hnU : R.n.toUInt64 = R.n.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp <;> omega)
  have hltw : ∀ q < N.toNat, (raw .i64 N lt)[q]?.getD 0 =
      if decide (ps[q]?.getD 0 < R.n.toNat) then 1 else 0 := fun q hq => by
    have e := (colMap_post hlt).2 q hq
    -- `gt` with the constant on its left is `lt` with it on its right, by `Op.eval`
    change Op.lt.eval ((raw .i64 N p)[q]?.getD 0) R.n.toUInt64 = _ at e
    rw [hpw q hq, hnU,
      eval_lt_nat (by have := hpsN q hq; omega) (by omega), Except.ok.injEq] at e
    rw [← e]; simp
  obtain ⟨cRN, hcRN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range N.toNat).countP
      fun q => Verify.groupOf Kk N.toNat q == G && decide (ps[q]?.getD 0 < R.n.toNat) := ⟨_, rfl⟩
  obtain ⟨cntN, hcntN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range N.toNat).countP
      fun q => Verify.groupOf Kk N.toNat q == G && true := ⟨_, rfl⟩
  have hcRw : ∀ G < k, (raw .i64 k.toUSize cR)[G]?.getD 0 = (cRN G).toUInt64 := fun G hG => by
    rw [scatter_add_count hcR ((colMap_closed (by lockstep) hlt).2.2) (Verify.groupOf Kk N.toNat) (fun q => decide (ps[q]?.getD 0 < R.n.toNat)) hgw
      (fun q hq => by have := hgr q hq; omega) hltw G (by omega), hcRN]
  have hcntw : ∀ G < k, (raw .i64 k.toUSize cnt)[G]?.getD 0 = (cntN G).toUInt64 := fun G hG => by
    rw [scatter_add_count hcnt (kscatter_plain hc1 rfl) (Verify.groupOf Kk N.toNat) (fun _ => true) hgw
      (fun q hq => by have := hgr q hq; omega) (fun q hq => by rw [colConst_raw hc1]; simp [hq]) G (by omega), hcntN]
  have hle : ∀ G, cRN G ≤ cntN G := fun G => by
    rw [hcRN, hcntN]; exact List.countP_mono_left fun x _ hx => by simp at hx ⊢; exact hx.1
  have hmap : (List.range N.toNat).map (fun q => ps[q]?.getD 0) = ps :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]
  have hcntR : (List.range N.toNat).countP (fun q => decide (ps[q]?.getD 0 < R.n.toNat)) = R.n.toNat := by
    have := List.countP_map (p := fun x => decide (x < R.n.toNat)) (f := fun q => ps[q]?.getD 0)
      (l := List.range N.toNat)
    rw [hmap, hperm.countP_eq, countP_range_lt] at this
    rw [show (fun q => decide (ps[q]?.getD 0 < R.n.toNat)) =
      (fun x => decide (x < R.n.toNat)) ∘ (fun q => ps[q]?.getD 0) from rfl, ← this]; omega
  have hsumR : ((List.range k).map cRN).sum = R.n.toNat := by
    have := sum_countP_groups (Verify.groupOf Kk N.toNat) (fun q => decide (ps[q]?.getD 0 < R.n.toNat))
      (List.range N.toNat) k
    rw [hcRN, this]
    exact (List.countP_congr fun q hq => by simp [hgr q (List.mem_range.1 hq)]).trans hcntR
  have hbm : ∀ G, cntN G - cRN G ≤ S.n.toNat := fun G => by
    have h1 := countP_split (fun q => Verify.groupOf Kk N.toNat q == G && true)
      (fun q => decide (ps[q]?.getD 0 < R.n.toNat)) (List.range N.toNat)
    have h2 := countP_split (fun _ => true) (fun q => decide (ps[q]?.getD 0 < R.n.toNat)) (List.range N.toNat)
    have h3 : (List.range N.toNat).countP (fun q => (Verify.groupOf Kk N.toNat q == G && true) &&
        !decide (ps[q]?.getD 0 < R.n.toNat)) ≤
        (List.range N.toNat).countP (fun q => true && !decide (ps[q]?.getD 0 < R.n.toNat)) :=
      List.countP_mono_left fun x _ hx => by simp at hx ⊢; exact hx.2
    have h4 : (List.range N.toNat).countP (fun q => (Verify.groupOf Kk N.toNat q == G && true) &&
        decide (ps[q]?.getD 0 < R.n.toNat)) = cRN G := by
      rw [hcRN]; exact List.countP_congr fun x _ => by simp
    have h5 : (List.range N.toNat).countP (fun q => true && decide (ps[q]?.getD 0 < R.n.toNat)) = R.n.toNat := by
      exact (List.countP_congr fun x _ => by simp).trans hcntR
    have h6 : (List.range N.toNat).countP (fun _ => true) = N.toNat := by simp
    have h7 : cntN G = (List.range N.toNat).countP (fun q => Verify.groupOf Kk N.toNat q == G && true) := by
      rw [hcntN]
    omega
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, F = fun G => cRN G * (cntN G - cRN G) := ⟨_, rfl⟩
  have hSk : ((List.range k).map wN).sum ≤ R.n.toNat * S.n.toNat := by
    have := sum_mul_le cRN (fun G => cntN G - cRN G) S.n.toNat hbm k
    rw [hsumR, Nat.mul_comm S.n.toNat] at this; rw [hwN]; exact this
  have hcSw : ∀ G < k, (raw .i64 k.toUSize cS)[G]?.getD 0 = (cntN G - cRN G).toUInt64 := fun G hG => by
    have e := (colMap_raw hcS).2.2.2 G (by omega)
    rw [hcntw G hG, hcRw G hG] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e]; exact (UInt64.ofNat_sub (hle G)).symm
  have hww : ∀ G < k, (raw .i64 k.toUSize w)[G]?.getD 0 = (wN G).toUInt64 := fun G hG => by
    have e := (colMap_raw hw).2.2.2 G (by omega)
    rw [hcRw G hG, hcSw G hG] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, hwN]; exact (UInt64.ofNat_mul _ _).symm
  exact ⟨k, z, es, vs, ps, Kk, cRN, cntN, wN, rfl, hz, hes, hNn, hzw, ⟨cs, hcs⟩, hkq, hpN, hperm, hsort, hk, hf, hlen, hpsN,
    hkN, hK, hpw, hfw, hgr, hnU, hcRN, hcntN, hwN, hcRw, hle, hbm, (kscatter_plain hcR ((colMap_closed (by lockstep) hlt).2.2)),
    (colMap_closed (by lockstep) hcS).2.2, hcSw, hww, hSk, hgw, hcntR, by omega⟩

/-- Widths `c ≤ m` where `P` holds and `0` elsewhere sum to at most `m` per row where `P` holds. -/
theorem sum_ite_le (P : Nat → Prop) [DecidablePred P] (c : Nat → Nat) (m : Nat) (hc : ∀ q, c q ≤ m) :
    ∀ k, ((List.range k).map fun q => if P q then c q else 0).sum ≤ m * (List.range k).countP (fun q => decide (P q))
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ', List.range_succ, List.countP_append, Nat.mul_add]
    have := sum_ite_le P c m hc k
    have := hc k
    by_cases h : P k <;> simp [h] <;> omega

/-- **`compExpand` over the `R` rows a mask selects is `canon` of a table denoting `R` restricted to `M`, then `S`**:
where its `L` rows are distinct sorted rows `rq q` (their words of `g` and `p`), every sorted `R` row `i` with `M i` among
them, and word `q` of `mk` is `1` exactly when row `q` is an `R` row `i` with `M i`, `T` is `canon` of a table holding
`a c` exactly when such a row pairs `a` with a `b` that `S` pairs with `c`. `compOne_canon` is all sorted rows and `M`
true, block `j` of `compBlocks` its range of `R` rows in key order and `M i` = row `i` in that range. -/
theorem Tab.compExpand_canon {A B C : Obj} {R : Tab A B} {S : Tab B C} {T : Tab A C} {N : USize} {p g f : Enc}
    {K : USize} {cR cS w : Enc} {L : USize} {gL pL mk : Enc} (hx : compGroups R S = .ok (N, p, g, f, K, cR, cS, w))
    (M : Nat → Prop) [DecidablePred M] (hmn : hasNul mk = false) (hpn : hasNul pL = false)
    (rq : Nat → Nat) (hrq : ∀ q < L.toNat, rq q < N.toNat ∧ (raw .i64 L gL)[q]?.getD 0 = (raw .i64 N g)[rq q]?.getD 0 ∧
      (raw .i64 L pL)[q]?.getD 0 = (raw .i64 N p)[rq q]?.getD 0)
    (hinj : ∀ q < L.toNat, ∀ q' < L.toNat, rq q = rq q' → q = q')
    (hcov : ∀ r < N.toNat, ((raw .i64 N p)[r]?.getD 0).toNat < R.n.toNat → M ((raw .i64 N p)[r]?.getD 0).toNat →
      ∃ q < L.toNat, rq q = r)
    (hmk : ∀ q < L.toNat, (raw .i64 L mk)[q]?.getD 0 =
      if ((raw .i64 L pL)[q]?.getD 0).toNat < R.n.toNat ∧ M ((raw .i64 L pL)[q]?.getD 0).toNat then 1 else 0)
    (h : compExpand R S L gL pL mk (N, p, g, f, K, cR, cS, w) = .ok T) (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔
      ∃ b, (∃ i : Fin R.n.toNat, M i.1 ∧ R.key.row i = a ∧ R.val.row i = b) ∧ S.Holds b c := by
  obtain ⟨k, z, es, vs, ps, Kk, cRN, cntN, wN, rfl, hz, hes, hNn, hzw, ⟨cs, hcs⟩, hkq, hpN, hperm, hsort, hk, hf, hlen, hpsN,
    hkN, hK, hpw, hfw, hgr, hnU, hcRN, hcntN, hwN, hcRw, hle, hbm, hnulR, hnulS, hcSw, hww, hSk, hgw, hcntR, hn63⟩ :=
    Tab.compGroups_facts hx hR hS
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hNU := N.toNat_lt_size
  have hLU := L.toNat_lt_size
  dsimp only [Tab.compExpand] at h; simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c0, hc0, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨W, hW, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T', Q, u⟩, hex, h⟩ := h; try dsimp only at h
  obtain ⟨Tn, rfl, hTT⟩ : ∃ Tn : Nat, T' = Tn.toUSize ∧ Tn.toUSize.toNat = Tn := ⟨T'.toNat, by simp, by simp⟩
  rw [Except.bind_eq_ok'] at h; obtain ⟨fc, hfc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨s0, hs0, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨iR, hiR, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sq, hsq, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a1, ha1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨pq, hpq, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨iS, hiS, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨X, hX, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  refine ⟨_, h, ⟨Vals.gather_wf hX hR.1, Vals.gather_wf hY hS.2⟩, fun a c => ?_⟩
  ------------------------------------------------------------------ each sorted row's group, width and `S` start
  obtain ⟨Gq, hGq⟩ : ∃ F : Nat → Nat, ∀ q, F q = Verify.groupOf Kk N.toNat q := ⟨_, fun _ => rfl⟩
  obtain ⟨bN, hbN⟩ : ∃ F : Nat → Nat, ∀ G, F G = cntN G - cRN G := ⟨_, fun _ => rfl⟩
  obtain ⟨Fs, hFs⟩ : ∃ F : Nat → Nat, ∀ G, F G = (firstsOf Kk N.toNat)[G]?.getD 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨wq, hwq⟩ : ∃ F : Nat → Nat, ∀ q,
      F q = if ps[rq q]?.getD 0 < R.n.toNat ∧ M (ps[rq q]?.getD 0) then bN (Gq (rq q)) else 0 := ⟨_, fun _ => rfl⟩
  have hgq : ∀ q < N.toNat, Gq q < k := fun q hq => by rw [hGq]; exact hgr q hq
  have hpq' : ∀ q < N.toNat, ((raw .i64 N p)[q]?.getD 0).toNat = ps[q]?.getD 0 := fun q hq => by
    rw [hpw q hq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN q hq; omega)]
  have hnf : hasNul f = false := by rw [hf]; exact hasNul_wordsFoR _
  have hn0 : hasNul c0 = false := by rw [kgather_plain hc0 hnulS]; exact hasNul_wordsFoR _
  have hnfc : hasNul fc = false := (colMap_closed (by lockstep) hfc).2.2
  have hns0 : hasNul s0 = false := by rw [kgather_plain hs0 hnfc]; exact hasNul_wordsFoR _
  have hpL : ∀ q < L.toNat, ((raw .i64 L pL)[q]?.getD 0).toNat = ps[rq q]?.getD 0 := fun q hq => by
    rw [(hrq q hq).2.2]; exact hpq' _ (hrq q hq).1
  -- word `q` of a column `kgather`ed through `gL` from `k` words `fN G` is `fN` of sorted row `rq q`'s group
  have hgath : ∀ {e o : Enc} (fN : Nat → Nat), kgather L gL k.toUSize e = .ok o → hasNul e = false →
      (∀ G < k, (raw .i64 k.toUSize e)[G]?.getD 0 = (fN G).toUInt64) →
      ∀ q < L.toNat, (raw .i64 L o)[q]?.getD 0 = (fN (Gq (rq q))).toUInt64 := by
    intro e o fN hg hne he q hq
    obtain ⟨hr, hgx, -⟩ := hrq q hq
    have := hgr (rq q) hr; have := hgq (rq q) hr
    rw [(kgather_word hg hne q hq).2, hgx, hgw (rq q) hr, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      ← hGq, he _ this]
  have wc0 := hgath bN hc0 hnulS fun G hG => by rw [hbN]; exact hcSw G hG
  have wW : ∀ q < L.toNat, (raw .i64 L W)[q]?.getD 0 = (wq q).toUInt64 := fun q hq => by
    have e := (colMap_raw hW).2.2.2 q hq
    rw [hmk q hq, wc0 q hq, hpL q hq] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, hwq]; split <;> simp
  have wfc : ∀ G < k, (raw .i64 k.toUSize fc)[G]?.getD 0 = (Fs G + cRN G).toUInt64 := fun G hG => by
    have e := (colMap_raw hfc).2.2.2 G (by omega)
    rw [hfw G hG, hcRw G hG] at e; simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, hFs]; exact (UInt64.ofNat_add _ _).symm
  have ws0 := hgath (fun G => Fs G + cRN G) hs0 hnfc wfc
  ------------------------------------------------------------------ the output rows (EXPAND)
  have hsum : ((List.range L.toNat).map wq).sum ≤ R.n.toNat * S.n.toNat := by
    have h1 := sum_ite_le (fun q => ps[rq q]?.getD 0 < R.n.toNat ∧ M (ps[rq q]?.getD 0)) (fun q => bN (Gq (rq q)))
      S.n.toNat (fun q => by rw [hbN]; exact hbm _) L.toNat
    -- the selected rows are distinct sorted rows of `R` rows (`rq` injective), so at most `R.n` of them
    have h2 : (List.range L.toNat).countP (fun q => decide (ps[rq q]?.getD 0 < R.n.toNat ∧ M (ps[rq q]?.getD 0))) ≤
        R.n.toNat := by
      rw [List.countP_eq_length_filter, ← List.length_map (f := rq)]
      refine Nat.le_trans ?_ (Nat.le_of_eq hcntR)
      rw [List.countP_eq_length_filter]
      exact List.Nodup.length_le_of_subset (List.pairwise_map.2 ((List.nodup_range.filter _).imp_of_mem
        fun ha hb hne e => hne (hinj _ (List.mem_range.1 (List.mem_filter.1 ha).1) _
          (List.mem_range.1 (List.mem_filter.1 hb).1) e))) fun r hr => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        obtain ⟨hq, hs⟩ := List.mem_filter.1 hq
        simp only [decide_eq_true_eq] at hs
        exact List.mem_filter.2 ⟨List.mem_range.2 (hrq q (List.mem_range.1 hq)).1, by simpa using hs.1⟩
    rw [show wq = fun q => if ps[rq q]?.getD 0 < R.n.toNat ∧ M (ps[rq q]?.getD 0) then bN (Gq (rq q)) else 0 from
      funext hwq]
    exact Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)) (Nat.le_of_eq (Nat.mul_comm _ _))
  -- `L` distinct sorted rows, so `L ≤ N`
  have hLN : L.toNat ≤ N.toNat := by
    have := List.Nodup.length_le_of_subset (l₂ := List.range N.toNat) (List.pairwise_map.2 (List.nodup_range.imp_of_mem
      fun ha hb hne e => hne (hinj _ (List.mem_range.1 ha) _ (List.mem_range.1 hb) e))) fun r hr => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr; exact List.mem_range.2 (hrq q (List.mem_range.1 hq)).1
    simpa using this
  obtain ⟨hTn0, hex'⟩ := expand_spec hex wq wW (by omega) (by omega)
  obtain ⟨Sw, hSw⟩ : ∃ F : Nat → Nat, ∀ q, F q = ((List.range q).map wq).sum := ⟨_, fun _ => rfl⟩
  have hTn : Tn = Sw L.toNat := by rw [hSw]; exact hTT.symm.trans hTn0
  have hTk : Sw L.toNat ≤ R.n.toNat * S.n.toNat := by rw [hSw]; exact hsum
  have hSwm : ∀ q q', q < q' → Sw q + wq q ≤ Sw q' := fun q q' hq => by
    rw [hSw, hSw, ← sum_range_succ']; exact sum_range_mono wq hq
  have hQu : ∀ t q, q < L.toNat → Sw q ≤ t → t < Sw q + wq q → (raw .i64 Tn.toUSize Q)[t]?.getD 0 = q.toUInt64 ∧
      (raw .i64 Tn.toUSize u)[t]?.getD 0 = (t - Sw q).toUInt64 :=
    fun t q hq h1 h2 => by rw [hSw] at h1 h2 ⊢; exact hex' q hq t h1 h2
  have hps : ∀ q (hq : q < N.toNat), ps[q]?.getD 0 = ps[q]'(by omega) := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have sg : ∀ G < k, (∀ q, (q < N.toNat ∧ Verify.groupOf Kk N.toNat q = G) ↔ Fs G ≤ q ∧ q < Fs G + cntN G) ∧
      (∀ q, (q < N.toNat ∧ Verify.groupOf Kk N.toNat q = G ∧ ps[q]?.getD 0 < R.n.toNat) ↔
        Fs G ≤ q ∧ q < Fs G + cRN G) := by
    intro G hG
    have hG' : G < (firstsOf Kk N.toNat).length := by omega
    have := sorted_groups (n := R.n.toNat) hlen hsort (fun q hq => by rw [hkq q hq]; simp [seenKey]) hG'
    rw [hFs, List.getElem?_eq_getElem hG', Option.getD_some, hcntN, hcRN]; exact this
  ------------------------------------------------------------------ output row `t` of row `q`: its input rows
  have hrw : ∀ t q, q < L.toNat → Sw q ≤ t → t < Sw q + wq q →
      (raw .i64 Tn.toUSize iR)[t]?.getD 0 = (ps[rq q]?.getD 0).toUInt64 ∧
      (raw .i64 Tn.toUSize iS)[t]?.getD 0 =
        (ps[Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q)]?.getD 0 - R.n.toNat).toUInt64 ∧
      (ps[rq q]?.getD 0 < R.n.toNat ∧ M (ps[rq q]?.getD 0)) ∧
      (Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q) < N.toNat ∧
        Verify.groupOf Kk N.toNat (Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q)) = Gq (rq q) ∧
        R.n.toNat ≤ ps[Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q)]?.getD 0) := by
    intro t q hq h1 h2
    obtain ⟨hr, -, hpx⟩ := hrq q hq
    have hkq' := hSwm q L.toNat hq
    have hPq : ps[rq q]?.getD 0 < R.n.toNat ∧ M (ps[rq q]?.getD 0) := by
      refine Decidable.byContradiction fun hc => ?_; rw [hwq, if_neg hc] at h2; omega
    have hwb : wq q = bN (Gq (rq q)) := by rw [hwq, if_pos hPq]
    have hG := hgq (rq q) hr
    obtain ⟨sgA, sgR⟩ := sg (Gq (rq q)) hG
    have hbG := hbN (Gq (rq q))
    have hle' := hle (Gq (rq q))
    have hcN : Fs (Gq (rq q)) + cntN (Gq (rq q)) ≤ N.toNat := by
      have := (sgA (Fs (Gq (rq q)) + cntN (Gq (rq q)) - 1)).2 ⟨by omega, by omega⟩; omega
    have htT : t < Tn.toUSize.toNat := by omega
    obtain ⟨wQ, wu⟩ := hQu t q hq h1 h2
    have wiR := (kgather_word hiR hpn t htT).2
    rw [wQ, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), hpx, hpw (rq q) hr] at wiR
    have wsq := (kgather_word hsq hns0 t htT).2
    rw [wQ, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), ws0 q hq] at wsq
    have wa1 : (raw .i64 Tn.toUSize a1)[t]?.getD 0 = (Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q)).toUInt64 := by
      have e := (colMap_raw ha1).2.2.2 t htT
      rw [wsq, wu] at e; simp only [Op.eval, Except.ok.injEq] at e
      rw [← e]; exact (UInt64.ofNat_add _ _).symm
    have wpq := (kgather_word hpq hpN t htT).2
    rw [wa1, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), hpw _ (by omega)] at wpq
    have qSg := (sgA (Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q))).2 ⟨by omega, by omega⟩
    have hnps : R.n.toNat ≤ ps[Fs (Gq (rq q)) + cRN (Gq (rq q)) + (t - Sw q)]?.getD 0 :=
      Nat.le_of_not_lt fun hc => by have := (sgR _).1 ⟨qSg.1, qSg.2, hc⟩; omega
    refine ⟨wiR, ?_, hPq, qSg.1, qSg.2, hnps⟩
    have e := (colMap_post hiS).2 t htT
    rw [wpq, hnU] at e
    simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, neg_add_word]; exact (UInt64.ofNat_sub hnps).symm
  ------------------------------------------------------------------ the rows of `U` are the pairs of `M`'s `R` rows `≫ S`
  have fs := firsts_spec Kk N.toNat
  have zR : ∀ i (hi : i < R.n.toNat), z.row ⟨i, by omega⟩ = R.val.row ⟨i, hi⟩ := fun i hi => by
    rw [ValsB.concat_row hNn R.val S.key hz hR.2 hS.1 _ (by split <;> trivial), dif_pos hi]
  have zS : ∀ j (hj : j < S.n.toNat), z.row ⟨R.n.toNat + j, by omega⟩ = S.key.row ⟨j, hj⟩ := fun j hj => by
    rw [ValsB.concat_row hNn R.val S.key hz hR.2 hS.1 _ (by split <;> trivial), dif_neg (by simp)]; simp only [Nat.add_sub_cancel_left]
  unfold Tab.Holds
  constructor
  · rintro ⟨t, ha, hc⟩
    have htT : t.1 < Tn := Nat.lt_of_lt_of_eq t.2 hTT
    obtain ⟨q0, hq0, h1, h2⟩ := exists_group wq L.toNat t.1 (by rw [← hSw, ← hTn]; exact htT)
    rw [← hSw] at h1 h2
    obtain ⟨wR, wS, ⟨qR, hM⟩, qS⟩ := hrw t.1 q0 hq0 h1 h2
    have hq := (hrq q0 hq0).1
    generalize rq q0 = q at hq wR wS qR hM qS
    have hG : Verify.groupOf Kk N.toNat q = Gq q := (hGq q).symm
    generalize Fs (Gq q) + cRN (Gq q) + (t.1 - Sw q0) = a2 at wS qS
    obtain ⟨i, hi, hXi⟩ := ValsB.gather_row R.key hX t
    obtain ⟨j, hj, hYj⟩ := ValsB.gather_row S.val hY t
    rw [wR, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN q hq; omega)] at hi
    rw [wS, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN a2 qS.1; omega)] at hj
    have eK : Kk q = Kk a2 := (fs.2.2.1 q hq a2 qS.1).1 (hG.trans qS.2.1.symm)
    rw [hkq q (by omega), hkq a2 (by omega), ← hps q hq, ← hps a2 qS.1] at eK
    have ez := ValsB.row_of_codes z _ hzw hes hcs ⟨_, hpsN q hq⟩ ⟨_, hpsN a2 qS.1⟩ trivial trivial eK
    obtain ⟨i, hi'⟩ := i; obtain ⟨j, hj'⟩ := j
    simp only at hi hj; subst hi hj
    have e2 := zS _ hj'; simp only [Nat.add_sub_cancel' qS.2.2] at e2
    refine ⟨R.val.row ⟨_, hi'⟩, ⟨⟨_, hi'⟩, hM, hXi.symm.trans ha, rfl⟩, ⟨⟨_, hj'⟩, ?_, hYj.symm.trans hc⟩⟩
    rw [← e2, ← zR _ hi']; exact ez.symm
  · rintro ⟨b, ⟨i, hMi, hia, hib⟩, ⟨j, hjb, hjc⟩⟩
    have ecode := ValsB.codes_of_row z _ hzw hes hcs ⟨i.1, by omega⟩ ⟨R.n.toNat + j.1, by omega⟩ trivial trivial
      (by rw [zR i.1 i.2, zS j.1 j.2]; exact hib.trans hjb.symm)
    obtain ⟨qi, hqi, ei⟩ := List.mem_iff_getElem.1 (hperm.mem_iff.2 (List.mem_range.2 (show i.1 < N.toNat by omega)))
    obtain ⟨qj, hqj, ej⟩ :=
      List.mem_iff_getElem.1 (hperm.mem_iff.2 (List.mem_range.2 (show R.n.toNat + j.1 < N.toNat by omega)))
    have eK : Kk qi = Kk qj := by rw [hkq qi hqi, hkq qj hqj, ei, ej]; exact ecode
    have gj : Verify.groupOf Kk N.toNat qj = Verify.groupOf Kk N.toNat qi :=
      (fs.2.2.1 qj (by omega) qi (by omega)).2 eK.symm
    have hG := hgq qi (by omega)
    rw [hGq] at hG
    generalize hGe : Verify.groupOf Kk N.toNat qi = G at hG gj
    obtain ⟨sgA, sgR⟩ := sg G hG
    have hAj := (sgA qj).1 ⟨by omega, gj⟩
    have hSj : Fs G + cRN G ≤ qj := Nat.le_of_not_lt fun hc => by
      have := ((sgR qj).2 ⟨hAj.1, hc⟩).2.2; rw [hps qj (by omega), ej] at this; omega
    have hpi : ps[qi]?.getD 0 = i.1 := by rw [hps qi (by omega), ei]
    obtain ⟨q0, hq0, hr0⟩ := hcov qi (by omega) (by rw [hpq' qi (by omega), hpi]; exact i.2)
      (by rw [hpq' qi (by omega), hpi]; exact hMi)
    have hwi : wq q0 = bN G := by rw [hwq, hr0, if_pos (by rw [hpi]; exact ⟨i.2, hMi⟩), hGq, hGe]
    have hbG := hbN G
    obtain ⟨t, ht⟩ : ∃ t, t = Sw q0 + (qj - Fs G - cRN G) := ⟨_, rfl⟩
    have h1 : Sw q0 ≤ t := by omega
    have h2 : t < Sw q0 + wq q0 := by omega
    have hkG := hSwm q0 L.toNat hq0
    obtain ⟨wR, wS, -, -⟩ := hrw t q0 hq0 h1 h2
    rw [hr0, hpi] at wR
    rw [hr0, show Gq qi = G by rw [hGq, hGe], show Fs G + cRN G + (t - Sw q0) = qj by omega, hps qj (by omega), ej,
      Nat.add_sub_cancel_left] at wS
    have htT : t < Tn.toUSize.toNat := by omega
    obtain ⟨i', hi', hXi⟩ := ValsB.gather_row R.key hX ⟨t, htT⟩
    obtain ⟨j', hj', hYj⟩ := ValsB.gather_row S.val hY ⟨t, htT⟩
    rw [wR, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hi'
    rw [wS, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj'
    refine ⟨⟨t, htT⟩, ?_, ?_⟩
    · rw [hXi, ← hia]; exact congrArg _ (Fin.ext hi'.symm)
    · rw [hYj, ← hjc]; exact congrArg _ (Fin.ext hj'.symm)

/-- **`compMask` marks the `R` rows**: word `q` is `1` exactly when sorted row `q` is a row of `R` (`eval_lt_nat`). -/
theorem Tab.compMask_word {A B C : Obj} {R : Tab A B} {S : Tab B C} {N : USize} {p g f : Enc} {K : USize}
    {cR cS w mk : Enc} (hx : compGroups R S = .ok (N, p, g, f, K, cR, cS, w)) (hR : R.WF) (hS : S.WF)
    (h : compMask R.n (N, p, g, f, K, cR, cS, w) = .ok mk) : hasNul mk = false ∧ ∀ q < N.toNat,
      (raw .i64 N mk)[q]?.getD 0 = if ((raw .i64 N p)[q]?.getD 0).toNat < R.n.toNat ∧ True then 1 else 0 := by
  obtain ⟨k, -, -, -, ps, -, -, -, -, -, -, -, hNn, -, -, -, -, -, -, -, -, -, hpsN, -, -, hpw, -, -, hnU, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hn63⟩ := Tab.compGroups_facts hx hR hS
  simp only [compMask] at h
  refine ⟨(colMap_closed (by lockstep) h).2.2, fun q hq => ?_⟩
  have e := (colMap_post h).2 q hq
  -- `gt` with the constant on its left is `lt` with it on its right, by `Op.eval`
  change Op.lt.eval ((raw .i64 N p)[q]?.getD 0) R.n.toUInt64 = _ at e
  have hpq : ((raw .i64 N p)[q]?.getD 0).toNat = ps[q]?.getD 0 := by
    rw [hpw q hq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN q hq; omega)]
  rw [hpw q hq, hnU, eval_lt_nat (by have := hpsN q hq; omega) (by omega), Except.ok.injEq] at e
  rw [← e, hpq]; simp

/-- **`R.compOne S` is `canon` of a table denoting `R ≫ S`**: `compExpand_canon` with every `R` row selected. -/
theorem Tab.compOne_canon {A B C : Obj}
    {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : R.compOne S = .ok T) (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  rw [Tab.compOne] at h; simp only [bind] at h; rw [Except.bind_eq_ok'] at h
  obtain ⟨⟨N, p, g, f, K, cR, cS, w⟩, hx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨mk, hmk, h⟩ := h
  obtain ⟨hmn, hmw⟩ := Tab.compMask_word hx hR hS hmk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpN, -⟩ := Tab.compGroups_facts hx hR hS
  obtain ⟨U, hU, hUw, hH⟩ := Tab.compExpand_canon hx (fun _ => True) hmn hpN id (fun q hq => ⟨hq, rfl, rfl⟩)
    (fun _ _ _ _ e => e) (fun r hr _ _ => ⟨r, hr, rfl⟩) hmw h hR hS
  refine ⟨U, hU, hUw, fun a c => (hH a c).trans ?_⟩
  simp only [true_and, Tab.Holds]

namespace Tab
variable {A B C : Obj}

/-- **`compExpand` keeps `Tab.WF`**: `R.key` and `S.val` gathered at each output row, `canon`. -/
theorem compExpand_wf {R : Tab A B} {S : Tab B C} {L : USize} {gL pL mk : Enc}
    {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} {t : Tab A C} (h : compExpand R S L gL pL mk x = .ok t)
    (hR : R.WF) (hS : S.WF) : t.WF := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  simp only [Tab.compExpand, bind, Except.bind] at h
  okSplit
  exact canon_wf h ⟨Vals.gather_wf ‹_› hR.1, Vals.gather_wf ‹_› hS.2⟩

theorem compOne_wf {R : Tab A B} {S : Tab B C} {t : Tab A C} (h : compOne R S = .ok t) (hR : R.WF) (hS : S.WF) :
    t.WF := by
  simp only [Tab.compOne, bind, Except.bind] at h
  okSplit
  exact compExpand_wf h hR hS

end Tab

end Rel
