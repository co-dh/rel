module
public import Mathlib.Data.List.Lex
public import Mathlib.Order.WithBot
public import Mathlib.Data.List.Sublists
public import Rel.Lang.PartyDen
public import Rel.Lang.Laws.AopA6_6b_SortConcrete
public import Rel.Lang.Laws.NextGreater
public import Rel.Lang.Laws.GreedyFold
public import Rel.Lang.Laws.AopA7_7_TakeWhile
public meta import Rel.Lang.PartyDen public meta import Rel.Lang.Laws.NextGreater
@[expose] public section

/-! # Remove duplicate letters (LeetCode 316) on plain lists

The pointwise residue of `Rel/Programs/RemoveDupLetters.lean`: the monotone stack from the left keeps, after each prefix `p` with the letters `L`
still to come, the least candidate of `p`: a subsequence with no repeat holding every letter of `p` not in `L`,
least in the lexicographic order of `key`, where a proper prefix comes after (`Least`). At the end `L` is empty. -/

namespace Rel.Prog.RemoveDup
variable {α : Type} [LinearOrder α]

/-- the key of a list: its letters, then a top, so a proper prefix comes after -/
def key (z : List α) : List (WithTop α) := z.map (↑) ++ [⊤]
/-- `z` before `w`: lexicographic, a proper prefix after -/
def Lt (z w : List α) : Prop := List.Lex (· < ·) (key z) (key w)
/-- `z` a candidate at the prefix `p` with the letters `L` still to come -/
def Cand (p : List α) (L : α → Prop) (z : List α) : Prop := z.Sublist p ∧ z.Nodup ∧ ∀ a ∈ p, ¬ L a → a ∈ z
/-- `st` the least candidate -/
def Least (p : List α) (L : α → Prop) (st : List α) : Prop := Cand p L st ∧ ∀ z, Cand p L z → st = z ∨ Lt st z

theorem before_trans {x y z : List α} (h1 : Lt x y) (h2 : Lt y z) : Lt x z :=
  (_root_.lt_trans (α := List (WithTop α)) h1 h2 :)
theorem before_irrefl (x : List α) : ¬ Lt x x := _root_.lt_irrefl (α := List (WithTop α)) (key x)
theorem before_asymm {x y : List α} (h1 : Lt x y) (h2 : Lt y x) : False := before_irrefl _ (before_trans h1 h2)

theorem lt_ext (z : List α) (a : α) (z' : List α) : Lt (z ++ a :: z') z := by
  unfold Lt key
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact List.Lex.append_left _ (List.Lex.rel (WithTop.coe_lt_top a)) _

theorem lt_diff (u : List α) {a b : α} (h : a < b) (x y : List α) : Lt (u ++ a :: x) (u ++ b :: y) := by
  unfold Lt key
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact List.Lex.append_left _ (List.Lex.rel (WithTop.coe_lt_coe.2 h)) _

theorem shape : ∀ (x y : List α), x = y ∨ (∃ b y', y = x ++ b :: y') ∨ (∃ a x', x = y ++ a :: x') ∨
    ∃ u a b x' y', a ≠ b ∧ x = u ++ a :: x' ∧ y = u ++ b :: y'
  | [], [] => .inl rfl
  | [], b :: y => .inr (.inl ⟨b, y, rfl⟩)
  | a :: x, [] => .inr (.inr (.inl ⟨a, x, rfl⟩))
  | a :: x, b :: y => by
    by_cases hab : a = b
    · subst hab
      rcases shape x y with rfl | ⟨b', y', rfl⟩ | ⟨a', x', rfl⟩ | ⟨u, a', b', x', y', h, rfl, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨b', y', rfl⟩)
      · exact .inr (.inr (.inl ⟨a', x', rfl⟩))
      · exact .inr (.inr (.inr ⟨a :: u, a', b', x', y', h, rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨[], a, b, x, y, hab, rfl, rfl⟩))

omit [LinearOrder α] in
theorem split_sub {p z : List α} {c : α} (h : z.Sublist (p ++ [c])) : z.Sublist p ∨ ∃ z0, z = z0 ++ [c] ∧ z0.Sublist p := by
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h
  rcases List.sublist_singleton.1 h2 with rfl | rfl
  · exact .inl (by simpa using h1)
  · exact .inr ⟨l1, rfl, h1⟩

omit [LinearOrder α] in
theorem cand_keep {p z : List α} {R : α → Prop} {c : α} (hz : z.Sublist p) (h : Cand (p ++ [c]) R z) :
    Cand p (fun t => t = c ∨ R t) z :=
  ⟨hz, h.2.1, fun a ha hL => h.2.2 a (List.mem_append_left _ ha) fun h' => hL (.inr h')⟩

omit [LinearOrder α] in
theorem cand_drop {p z0 : List α} {R : α → Prop} {c : α} (hz : z0.Sublist p) (h : Cand (p ++ [c]) R (z0 ++ [c])) :
    Cand p (fun t => t = c ∨ R t) z0 := by
  refine ⟨hz, h.2.1.sublist (List.sublist_append_left _ _), fun a ha hL => ?_⟩
  have h1 := h.2.2 a (List.mem_append_left _ ha) fun h' => hL (.inr h')
  rcases List.mem_append.1 h1 with h2 | h2
  · exact h2
  · exact absurd (.inl (List.mem_singleton.1 h2)) hL

theorem least_mem {p st : List α} {R : α → Prop} {c : α} (h : Least p (fun t => t = c ∨ R t) st) (hc : c ∈ st) :
    Least (p ++ [c]) R st := by
  obtain ⟨⟨hs, hn, hreq⟩, hmin⟩ := h
  refine ⟨⟨hs.trans (List.sublist_append_left _ _), hn, fun a ha hL => ?_⟩, fun z hz => ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · by_cases hac : a = c
      · exact hac ▸ hc
      · exact hreq a ha fun h' => h'.elim hac hL
    · exact (List.mem_singleton.1 ha) ▸ hc
  rcases split_sub hz.1 with hz1 | ⟨z0, rfl, hz0⟩
  · exact hmin z (cand_keep hz1 hz)
  have hd := cand_drop hz0 hz
  have hcz : c ∉ z0 := by
    have := hz.2.1
    rw [List.nodup_append] at this
    exact fun h' => this.2.2 c h' c (List.mem_singleton_self c) rfl
  have h1 := hmin z0 hd
  rcases shape st z0 with rfl | ⟨b, y', rfl⟩ | ⟨b, x', rfl⟩ | ⟨u, a, b, x', y', hab, rfl, rfl⟩
  · exact absurd hc hcz
  · rcases h1 with h1 | h1
    · exact absurd h1 (by simp)
    · exact (before_asymm h1 (lt_ext _ _ _)).elim
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · exact .inr (by simpa using lt_diff z0 hbc x' [])
    · rcases x' with _ | ⟨a, x''⟩
      · exact .inl rfl
      · exact .inr (by simpa using lt_ext (z0 ++ [b]) a x'')
    · exfalso
      have hcx : c ∈ x' := by
        rcases List.mem_append.1 hc with h' | h'
        · exact absurd h' hcz
        · rcases List.mem_cons.1 h' with h'' | h''
          · exact absurd h'' (ne_of_gt hbc).symm
          · exact h''
      have hw : Cand p (fun t => t = c ∨ R t) (z0 ++ [c]) :=
        ⟨(List.Sublist.append (List.Sublist.refl z0) (List.singleton_sublist.2 (List.mem_cons_of_mem _ hcx))).trans hs,
          hz.2.1, fun a ha hL => List.mem_append_left _ (hd.2.2 a ha hL)⟩
      rcases hmin _ hw with h2 | h2
      · simp at h2
        exact absurd h2.1 (ne_of_gt hbc)
      · exact before_asymm h2 (by simpa using lt_diff z0 hbc [] x')
  · rcases lt_or_gt_of_ne hab with hab | hab
    · exact .inr (by simpa using lt_diff u hab x' (y' ++ [c]))
    · rcases h1 with h1 | h1
      · simp at h1; exact absurd h1.1 (ne_of_gt hab)
      · exact (before_asymm h1 (lt_diff u hab y' x')).elim

theorem least_pop {p m q : List α} {R : α → Prop} {c : α} (h : Least p (fun t => t = c ∨ R t) (m ++ q)) (hc : c ∉ m ++ q)
    (hq : ∀ t ∈ q, c < t ∧ R t) (hm : ∀ m0 e, m = m0 ++ [e] → ¬ (c < e ∧ R e)) :
    Least (p ++ [c]) R (m ++ [c]) := by
  obtain ⟨⟨hs, hn, hreq⟩, hmin⟩ := h
  have hmp : m.Sublist p := (List.sublist_append_left m q).trans hs
  have hcm : c ∉ m := fun h' => hc (List.mem_append_left _ h')
  have hlt : Lt (m ++ [c]) (m ++ q) := by
    rcases q with _ | ⟨t, q'⟩
    · simpa using lt_ext m c []
    · exact lt_diff m (hq t (List.mem_cons_self ..)).1 [] q'
  refine ⟨⟨hmp.append (List.Sublist.refl [c]), ?_, fun a ha hL => ?_⟩, fun z hz => ?_⟩
  · rw [List.nodup_append]
    refine ⟨hn.sublist (List.sublist_append_left _ _), by simp, fun a ha b hb hab => hcm ?_⟩
    rw [List.mem_singleton.1 hb] at hab
    exact hab ▸ ha
  · rcases List.mem_append.1 ha with ha | ha
    · by_cases hac : a = c
      · subst hac
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have h1 := hreq a ha fun h' => h'.elim hac hL
        rcases List.mem_append.1 h1 with h2 | h2
        · exact List.mem_append_left _ h2
        · exact absurd (hq a h2).2 hL
    · exact List.mem_append_right _ ha
  rcases split_sub hz.1 with hz1 | ⟨z0, rfl, hz0⟩
  · rcases hmin z (cand_keep hz1 hz) with h1 | h1
    · exact .inr (h1 ▸ hlt)
    · exact .inr (before_trans hlt h1)
  have hd := cand_drop hz0 hz
  have hcz : c ∉ z0 := by
    have := hz.2.1
    rw [List.nodup_append] at this
    exact fun h' => this.2.2 c h' c (List.mem_singleton_self c) rfl
  have hnot : Lt z0 (m ++ q) → False := fun h2 => by
    rcases hmin z0 hd with e | h3
    · rw [e] at h2
      exact before_irrefl _ h2
    · exact before_asymm h3 h2
  rcases shape m z0 with rfl | ⟨b, y', rfl⟩ | ⟨b, x', rfl⟩ | ⟨u, a, b, x', y', hab, rfl, rfl⟩
  · exact .inl rfl
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · exfalso
      rcases q with _ | ⟨t, q'⟩
      · exact hnot (by simpa using lt_ext m b y')
      · exact hnot (lt_diff m (hbc.trans (hq t (List.mem_cons_self ..)).1) y' q')
    · exact absurd (by simp) hcz
    · exact .inr (by simpa using lt_diff m hbc [] (y' ++ [c]))
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · exact .inr (by simpa using lt_diff z0 hbc (x' ++ [c]) [])
    · exact absurd (by simp) hc
    · exfalso
      obtain ⟨L0, e, hLe⟩ : ∃ L0 e, b :: x' = L0 ++ [e] := by
        rcases List.eq_nil_or_concat (b :: x') with h | ⟨L0, e, h⟩
        · simp at h
        · exact ⟨L0, e, by simpa using h⟩
      have he : e ∈ b :: x' := by rw [hLe]; simp
      have hm' := hm (z0 ++ L0) e (by rw [List.append_assoc, ← hLe])
      have hest : e ∈ z0 ++ b :: x' ++ q := List.mem_append_left _ (List.mem_append_right _ he)
      have hsub : (z0 ++ [e]).Sublist (z0 ++ b :: x' ++ q) := by
        rw [List.append_assoc]
        exact List.Sublist.append (List.Sublist.refl z0) (List.singleton_sublist.2 (List.mem_append_left q he))
      by_cases her : R e
      · have hec : e < c := lt_of_le_of_ne (not_lt.1 fun h' => hm' ⟨h', her⟩) fun h' => hc (h' ▸ hest)
        have hw : Cand p (fun t => t = c ∨ R t) (z0 ++ [e]) :=
          ⟨hsub.trans hs, hn.sublist hsub, fun a ha hL => List.mem_append_left _ (hd.2.2 a ha hL)⟩
        rcases hmin _ hw with h2 | h2
        · have hbe : b = e := by simp at h2; exact h2.1
          exact _root_.lt_asymm hec (hbe ▸ hbc)
        · exact before_asymm h2 (by simpa using lt_diff z0 (hec.trans hbc) [] (x' ++ q))
      · have h3 := hz.2.2 e (List.mem_append_left _ (hs.subset hest)) her
        rcases List.mem_append.1 h3 with h4 | h4
        · have := hn
          rw [List.append_assoc, List.nodup_append] at this
          exact this.2.2 e h4 e (List.mem_append_left _ he) rfl
        · exact hc (List.mem_singleton.1 h4 ▸ hest)
  · rcases lt_or_gt_of_ne hab with hab | hab
    · exact .inr (by simpa using lt_diff u hab (x' ++ [c]) (y' ++ [c]))
    · exact (hnot (by simpa using lt_diff u hab y' (x' ++ q))).elim

/-- the least candidate is unique -/
theorem least_unique {p : List α} {L : α → Prop} {a b : List α} (ha : Least p L a) (hb : Least p L b) : a = b := by
  rcases ha.2 b hb.1 with h | h
  · exact h
  rcases hb.2 a ha.1 with h' | h'
  · exact h'.symm
  · exact (before_asymm h h').elim


open Classical in
/-- the stack without its top run of letters above `c` still to come -/
noncomputable def pop (st : List α) (c : α) (R : α → Prop) : List α :=
  (st.reverse.dropWhile fun t => decide (c < t ∧ R t)).reverse
open Classical in
/-- one letter `c` with the letters `R` still to come: skip it when on the stack, else pop and push it -/
noncomputable def stepF (st : List α) (c : α) (R : α → Prop) : List α := if c ∈ st then st else pop st c R ++ [c]

omit [LinearOrder α] in
theorem dropWhile_head (P : α → Bool) : ∀ (l : List α) e D, l.dropWhile P = e :: D → P e = false
  | [], e, D, h => by simp at h
  | x :: l, e, D, h => by
    by_cases hx : P x = true
    · simp [hx] at h
      exact dropWhile_head P l e D h
    · simp [hx] at h
      exact h.1 ▸ (by simpa using hx)

omit [LinearOrder α] in
theorem takeWhile_mem (P : α → Bool) : ∀ (l : List α) x, x ∈ l.takeWhile P → P x = true
  | [], x, h => by simp at h
  | y :: l, x, h => by
    by_cases hy : P y = true
    · simp only [List.takeWhile_cons, hy, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact takeWhile_mem P l x h
    · simp [hy] at h

omit [LinearOrder α] in
theorem dropWhile_app (P : α → Bool) : ∀ (a b : List α), (∀ t ∈ a, P t = true) →
    (∀ e b', b = e :: b' → P e = false) → (a ++ b).dropWhile P = b
  | [], [], _, _ => rfl
  | [], e :: b', _, hb => List.dropWhile_cons_of_neg (by simp [hb e b' rfl])
  | t :: a, b, ha, hb => by
    rw [List.cons_append, List.dropWhile_cons_of_pos (ha t (List.mem_cons_self ..))]
    exact dropWhile_app P a b (fun t ht => ha t (List.mem_cons_of_mem _ ht)) hb

open Classical in
theorem pop_split (st : List α) (c : α) (R : α → Prop) : ∃ q, st = pop st c R ++ q ∧ (∀ t ∈ q, c < t ∧ R t) ∧
    ∀ m0 e, pop st c R = m0 ++ [e] → ¬ (c < e ∧ R e) := by
  refine ⟨(st.reverse.takeWhile fun t => decide (c < t ∧ R t)).reverse, ?_, ?_, ?_⟩
  · unfold pop
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro t ht
    simpa using takeWhile_mem _ _ t (List.mem_reverse.1 ht)
  · intro m0 e h
    unfold pop at h
    have h2 : st.reverse.dropWhile (fun t => decide (c < t ∧ R t)) = e :: m0.reverse := by
      have := congrArg List.reverse h
      simpa using this
    simpa using dropWhile_head _ _ _ _ h2

open Classical in
/-- the split of `pop` is the only one: a top run above `c` still to come, under a letter that is not -/
theorem pop_unique {st m q : List α} {c : α} {R : α → Prop} (hst : st = m ++ q) (hq : ∀ t ∈ q, c < t ∧ R t)
    (hm : ∀ m0 e, m = m0 ++ [e] → ¬ (c < e ∧ R e)) : m = pop st c R := by
  unfold pop
  rw [hst, List.reverse_append, dropWhile_app _ _ _ (fun t ht => by simpa using hq t (List.mem_reverse.1 ht))
    (fun e b' h => by simpa using hm b'.reverse e (by simpa using congrArg List.reverse h)), List.reverse_reverse]

theorem least_step {p st : List α} {R : α → Prop} {c : α} (h : Least p (fun t => t = c ∨ R t) st) :
    Least (p ++ [c]) R (stepF st c R) := by
  by_cases hc : c ∈ st
  · rw [stepF, if_pos hc]
    exact least_mem h hc
  · rw [stepF, if_neg hc]
    obtain ⟨q, hst, hq, hm⟩ := pop_split st c R
    rw [hst] at h
    exact least_pop h (hst ▸ hc) hq hm

/-- the step's output is a candidate of the stack and the letter -/
theorem step_cand {p st : List α} {R : α → Prop} {c : α} (h : Least p (fun t => t = c ∨ R t) st) :
    Cand (st ++ [c]) R (stepF st c R) := by
  have hn := (least_step h).1.2.1
  by_cases hc : c ∈ st
  · rw [stepF, if_pos hc]
    refine And.intro (List.sublist_append_left _ _) (And.intro h.1.2.1 fun a ha _ => ?_)
    rcases List.mem_append.1 ha with ha | ha
    · exact ha
    · exact List.mem_singleton.1 ha ▸ hc
  · rw [stepF, if_neg hc] at hn ⊢
    obtain ⟨q, hst, hq, -⟩ := pop_split st c R
    refine And.intro ?_ (And.intro hn fun a ha hR => ?_)
    · conv => rhs; rw [hst]
      exact (List.sublist_append_left _ q).append (List.Sublist.refl [c])
    rcases List.mem_append.1 ha with ha | ha
    · rw [hst] at ha
      rcases List.mem_append.1 ha with ha | ha
      · exact List.mem_append_left _ ha
      · exact absurd (hq a ha).2 hR
    · exact List.mem_append_right _ ha

/-- a least candidate of `P` that is a candidate of `Q`, whose candidates are `P`'s, is `Q`'s least -/
theorem least_sub {P Q st : List α} {L : α → Prop} (h : Least P L st) (hQ : Cand Q L st)
    (hs : ∀ z, Cand Q L z → Cand P L z) : Least Q L st :=
  And.intro hQ fun z hz => h.2 z (hs z hz)

/-- a least candidate is its own least candidate -/
theorem least_self {p u : List α} {L : α → Prop} (h : Least p L u) : Least u L u :=
  least_sub h (And.intro (List.Sublist.refl u) (And.intro h.1.2.1 fun a ha _ => ha))
    fun z hz => And.intro (hz.1.trans h.1.1) (And.intro hz.2.1 fun a ha hL => hz.2.2 a (h.1.2.2 a ha hL) hL)


theorem lex_cons_iff {β : Type} {r : β → β → Prop} {a b : β} {l l' : List β} :
    List.Lex r (a :: l) (b :: l') ↔ r a b ∨ a = b ∧ List.Lex r l l' := by
  constructor
  · intro h
    cases h with
    | cons h => exact .inr ⟨rfl, h⟩
    | rel h => exact .inl h
  · rintro (h | ⟨rfl, h⟩)
    · exact .rel h
    · exact .cons h

/-- on lists of one length the order of `key` is the lexicographic one -/
theorem lex_key : ∀ z w : List α, z.length = w.length → (List.Lex (· < ·) z w ↔ Lt z w)
  | [], [], _ => by simp [Lt, key, lex_cons_iff]
  | x :: z, y :: w, h => by
    simp only [Lt, key, List.map_cons, List.cons_append, lex_cons_iff, WithTop.coe_lt_coe, WithTop.coe_eq_coe]
    rw [lex_key z w (by simpa using h)]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

omit [LinearOrder α] in
/-- the candidates at the end all have the letters of `p`, once each -/
theorem cand_len {p z w : List α} (hz : Cand p (· ∈ ([] : List α)) z) (hw : Cand p (· ∈ ([] : List α)) w) :
    z.length = w.length :=
  ((List.perm_ext_iff_of_nodup hz.2.1 hw.2.1).2 fun a =>
    ⟨fun h => hw.2.2 a (hz.1.subset h) (by simp), fun h => hz.2.2 a (hw.1.subset h) (by simp)⟩).length_eq

/-! ## The den bridge: the rows of `Rel/Programs/RemoveDupLetters.lean` read as `Cand` and `Least` -/

open Rel Rel.Prelude Rel.Lang
open Rel.Programs.companyParty (subseqIff setifyIff ranNilIff)

/-- `pairwise(Q)` is the coreflexive of the lists `Q`-related from each element to each later one -/
theorem pairwiseIff {B : Obj} (Q : B ⟶ B) (xs ys : B.L.El) :
    (pairwise Q : B.L ⟶ B.L) xs ys ↔ xs = ys ∧ xs.Pairwise Q := by
  refine foldDen_pairwise _ _ _ ranNilIff (fun u x w => ?_) xs ys
  simp only [ok, cor, dom, snocIff, Relation.Comp, Core.Rel.rdiv_apply, flip, Pi.inf_apply, inf_Prop_eq,
    Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, «∋», memDen]
  aesop

/-- `setify setify°` relates the lists with the same letters -/
theorem setifyEq {B : Obj} (xs ys : B.L.El) :
    (setify ≫ setify° : B.L ⟶ B.L) xs ys ↔ ∀ a, a ∈ xs ↔ a ∈ ys := by
  simp only [Relation.Comp, flip, setifyIff, lamDen_iff]
  constructor
  · rintro ⟨s, ⟨-, h1⟩, -, h2⟩ a
    exact (h1 a).symm.trans (h2 a)
  · intro h
    obtain ⟨l, hl⟩ := Rel.Lang.lamDen_total (memDen (A := B)) xs xs (fun b hb => hb) (fun b c _ _ e => Obj.key_inj B b c e)
    obtain ⟨hp, hm⟩ := (lamDen_iff _ _ _).1 hl
    exact ⟨B.setOf l hp, by rw [Obj.elems_setOf]; exact ⟨hp, hm⟩,
      by rw [Obj.elems_setOf]; exact ⟨hp, fun b => (hm b).trans (h b)⟩⟩

/-- the candidate row: a subsequence with every letter, no two equal -/
theorem candIff (xs ys : Obj.long.L.El) :
    ((subseq ⊓ setify ≫ setify°) ≫ pairwise ((· < ·) ⊔ (· > ·)) : Obj.long.L ⟶ Obj.long.L) xs ys ↔
      Cand xs (· ∈ ([] : List Int64)) ys := by
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, subseqIff, pairwiseIff, Cand]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, rfl, h3⟩
    exact And.intro h1 (And.intro (h3.imp fun {a b} (h : a < b ∨ b < a) => h.elim ne_of_lt fun h => (ne_of_lt h).symm)
      fun a ha _ => ((setifyEq _ _).1 h2 a).1 ha)
  · rintro ⟨h1, h2, h3⟩
    exact Exists.intro ys (And.intro (And.intro h1 ((setifyEq xs ys).2 fun a =>
      ⟨fun ha => h3 a ha (by simp), fun ha => h1.subset ha⟩)) (And.intro rfl (h2.imp fun h => (lt_or_gt_of_ne h : _))))

/-! ## The rows of `Rel/Programs/RemoveDupLetters.lean`, spelled out: this module cannot import the program -/

set_option quotPrecheck false in
local notation "candR" => ((subseq ⊓ setify ≫ setify°) ≫ pairwise ((· < ·) ⊔ (· > ·)) : Obj.long.L ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "beforeR" => ((cat° ≫ ((𝟙 : Obj.long.L ⟶ Obj.long.L) × (cons° ≫ π₁ ≫ (· < ·) ≫ ⟨𝟙, ⊤⟩ ≫ cons)) ≫ cat ⊔
  cat° ≫ ((𝟙 : Obj.long.L ⟶ Obj.long.L) × dom (cons°)) ≫ π₁) : Obj.long.L ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "laterR" => ((tails ≫ snoc° ≫ π₁ ≫ L (cons° ≫ ((𝟙 : Obj.long ⟶ Obj.long) × setify))) :
  Obj.long.L ⟶ (Obj.long × Obj.long.P).L)
set_option quotPrecheck false in
local notation "guardR" => (ran (laterR ≫ «prefix») : (Obj.long × Obj.long.P).L ⟶ (Obj.long × Obj.long.P).L)
set_option quotPrecheck false in
local notation "GstepR" => ((⟨⟨π₁, π₂ ≫ π₁⟩ ≫ snoc, π₂ ≫ π₂⟩ ≫ ⟨𝟙, π₁ ≫ subseq ≫ pairwise ((· < ·) ⊔ (· > ·))⟩ ≫
  ((π₂ ≫ «∋» ⊔ π₁ ≫ π₂ ≫ elems ≫ «∋») / (π₁ ≫ π₁ ≫ «∋») ⊓ 𝟙) ≫ π₂) : Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "aboveR" => ((π₁ ≫ (· < ·) ⊓ π₂ ≫ elems ≫ «∋») : Obj.long × Obj.long.P ⟶ Obj.long)
set_option quotPrecheck false in
local notation "popR" => ((⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((aboveR / «∋»)°)) ≫
  (𝟙 - dom (π₁ ≫ π₁ ≫ last ⊓ π₂ ≫ aboveR)) ≫ π₁ ≫ π₁) : Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "stepR" => ((dom (π₁ ≫ «∋» ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ «∋» ⊓ π₂ ≫ π₁)) ≫ ⟨popR, π₂ ≫ π₁⟩ ≫ snoc) :
  Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "onStR" => (dom (π₁ ≫ «∋» ⊓ π₂ ≫ π₁) :
  Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L × (Obj.long × Obj.long.P))
set_option quotPrecheck false in
local notation "topsR" => ((⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((aboveR / «∋»)°)) ≫ ⟨π₁ ≫ π₁, π₂ ≫ π₁⟩) :
  Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L × Obj.long)
set_option quotPrecheck false in
local notation "HR" => ((onStR ≫ π₁ ⊔ (𝟙 - onStR) ≫ topsR ≫ snoc) : Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "keepR" => ((⟨𝟙, π₁ ≫ subseq ≫ pairwise ((· < ·) ⊔ (· > ·))⟩ ≫
  ((π₂ ≫ «∋» ⊔ π₁ ≫ π₂ ≫ π₂ ≫ elems ≫ «∋» ⊔ π₁ ≫ π₂ ≫ π₁) / (π₁ ≫ π₁ ≫ «∋») ⊓ 𝟙) ≫ π₂) :
  Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L)
set_option quotPrecheck false in
local notation "invR" => (dom (Λ keepR ≫ est beforeR ⊓ π₁) :
  Obj.long.L × (Obj.long × Obj.long.P) ⟶ Obj.long.L × (Obj.long × Obj.long.P))


/-- the step of the candidate fold: the duplicate-free subsequences of `z ⧺ [c]` keeping each letter not in `R` -/
theorem GstepIff (z : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (w : Obj.long.L.El) :
    GstepR (z, (c, R)) w ↔ Cand (z ++ [c]) (· ∈ Obj.elems R) w := by
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply, sup_Prop_eq, Core.Rel.rdiv_apply, pair,
    Core.Rel.rpair, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, snocIff, subseqIff, pairwiseIff, «∋»,
    Rel.Lang.memDen, Cand]
  simp [Prog.elems, Rel.Lang.listMem, Rel.Lang.elemsDen, Core.Rel.graph]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr ?_ (forall_congr' fun a => imp_congr_right fun _ => ?_)
  · exact Iff.intro (fun h => h.imp fun {a b} (h : a < b ∨ b < a) => h.elim ne_of_lt fun h => (ne_of_lt h).symm)
      (fun h => h.imp fun h => (lt_or_gt_of_ne h : _))
  · exact or_iff_not_imp_right

theorem catIff {C : Obj} (p : (C.L × C.L).El) (zs : C.L.El) : (cat : C.L × C.L ⟶ C.L) p zs ↔ zs = p.1 ++ p.2 :=
  catRP_iff p.1 p.2 zs

/-- `before` read pointwise: `Lt`, the lexicographic order with a proper prefix after -/
theorem beforeIff (z w : Obj.long.L.El) : beforeR z w ↔ Lt z w := by
  simp only [Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, catIff, Prog.prod, Core.Rel.rprodMap, Core.BiRelator.prod,
    Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair, dom, Pi.inf_apply, inf_Prop_eq,
    cons, Pi.top_apply]
  simp
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · rcases h with ⟨u, a, ⟨x, rfl⟩, b, hab, y, rfl⟩ | ⟨a, x, rfl⟩
    · exact lt_diff u hab x y
    · exact lt_ext w a x
  · rcases shape z w with rfl | ⟨b, y, rfl⟩ | ⟨a, x, rfl⟩ | ⟨u, a, b, x, y, hab, rfl, rfl⟩
    · exact (before_irrefl _ h).elim
    · exact (before_asymm h (lt_ext z b y)).elim
    · exact Or.inr (Exists.intro a (Exists.intro x rfl))
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl (Exists.intro u (Exists.intro a (And.intro (Exists.intro x rfl)
          (Exists.intro b (And.intro hlt (Exists.intro y rfl))))))
      · exact (before_asymm h (lt_diff u hgt y x)).elim


/-- `tails` read pointwise: the suffixes, longest first -/
theorem tailsIff {B : Obj} : ∀ (s : B.L.El) (t : B.L.L.El), (tails : B.L ⟶ B.L.L) s t ↔ t = s.tails
  | [], t => by
    simp only [tails, foldR]
    rw [Rel.Lang.foldrDen_empty]
    simp only [Λ_elems, ran, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, nilIff]
    simp only [exists_eq_left, exists_eq_left', and_self, Rel.Lang.lamDen_id_iff (A := B.L)]
    simp
  | x :: s, t => by
    have ih := tailsIff s
    simp only [tails, foldR] at ih ⊢
    rw [Rel.Lang.foldrDen_cons]
    simp only [ih]
    simp only [Relation.Comp, pair, Core.Rel.rpair, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, cons, «at»]
    cases s <;> simp

theorem tails_ne {β : Type} (s : List β) : s.tails ≠ [] := by cases s <;> simp [List.tails]

/-- each letter with the set of the letters after it -/
def LaterL : List Int64 → List (Int64 × Obj.long.P.El) → Prop
  | [], l => l = []
  | c :: r, l => ∃ R l', l = (c, R) :: l' ∧ (setify : Obj.long.L ⟶ Obj.long.P) r R ∧ LaterL r l'

/-- `later` read pointwise -/
theorem laterIff (s : Obj.long.L.El) (l : (Obj.long × Obj.long.P).L.El) : laterR s l ↔ LaterL s l := by
  simp only [Relation.Comp, flip, tailsIff, snocIff, Prog.π₁, Core.Rel.π₁, Core.Rel.graph,
    Rel.Programs.companyParty.LIff, exists_eq_left]
  have key : ∀ (s : List Int64) l, Rel.Lang.mapDen (cons° ≫ ((𝟙 : Obj.long ⟶ Obj.long) × setify)) s.tails.dropLast l ↔
      LaterL s l := by
    intro s
    induction s with
    | nil => intro l; simp only [LaterL, List.tails, List.dropLast_singleton]; exact Rel.Lang.mapDen_nil_iff _ l
    | cons c r ih =>
      intro l
      rw [List.tails_cons, List.dropLast_cons_of_ne_nil (tails_ne r), Rel.Lang.mapDen_cons_iff]
      simp only [LaterL, ih]
      simp [Relation.Comp, flip, cons, Core.Rel.graph, Prog.prod, Core.BiRelator.prod, Core.Rel.rprodMap]
  rw [← key]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨p, h, hm⟩ := h
    have : p.1 = s.tails.dropLast := by rw [h]; simp
    exact this ▸ hm
  · exact Exists.intro (s.tails.dropLast, s.tails.getLast (tails_ne s))
      (And.intro (List.dropLast_append_getLast (tails_ne s)).symm h)

theorem setifyMem {r : Obj.long.L.El} {R : Obj.long.P.El} (h : (setify : Obj.long.L ⟶ Obj.long.P) r R) (t : Int64) :
    t ∈ Obj.elems R ↔ t ∈ r :=
  ((Rel.Lang.lamDen_iff _ _ _).1 ((Rel.Programs.companyParty.setifyIff r R).1 h)).2 t

theorem setifyTotal (r : Obj.long.L.El) : ∃ R, (setify : Obj.long.L ⟶ Obj.long.P) r R := by
  obtain ⟨l, hl⟩ := Rel.Lang.lamDen_total (memDen (A := Obj.long)) r r (fun b hb => hb) (fun b c _ _ e => Obj.key_inj Obj.long b c e)
  obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hl
  exact Exists.intro (Obj.long.setOf l hp) ((Rel.Programs.companyParty.setifyIff _ _).2 (by rw [Obj.elems_setOf]; exact hl))

theorem laterL_map : ∀ {s : List Int64} {l : List (Int64 × Obj.long.P.El)}, LaterL s l → l.map Prod.fst = s
  | [], l, h => by simp only [LaterL] at h; simp [h]
  | c :: r, l, h => by
    obtain ⟨R, l', rfl, -, h'⟩ := h
    simp [laterL_map h']

theorem laterL_split : ∀ {s : List Int64} {l : List (Int64 × Obj.long.P.El)}, LaterL s l → ∀ ys c R zs,
    l = ys ++ (c, R) :: zs → (setify : Obj.long.L ⟶ Obj.long.P) (zs.map Prod.fst) R
  | [], l, h, ys, c, R, zs, e => by simp only [LaterL] at h; subst h; simp at e
  | a :: r, l, h, ys, c, R, zs, e => by
    obtain ⟨R', l', rfl, hs, h'⟩ := h
    cases ys with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      rw [laterL_map h']; exact hs
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact laterL_split h' ys c R zs e.2

/-- a candidate after one more letter is a candidate before it, followed by the step -/
theorem cand_snoc {β : Type} [LinearOrder β] (p : List β) (c : β) (L : β → Prop) (w : List β) :
    Cand (p ++ [c]) L w ↔ ∃ u, Cand p (fun t => t = c ∨ L t) u ∧ Cand (u ++ [c]) L w := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨w1, w2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h.1
    rcases List.sublist_singleton.1 h2 with rfl | rfl
    · rw [List.append_nil] at h ⊢
      refine Exists.intro w1 (And.intro (cand_keep h1 h) (And.intro (List.sublist_append_left _ _)
        (And.intro h.2.1 fun a ha hL => ?_)))
      rcases List.mem_append.1 ha with ha | ha
      · exact ha
      · exact h.2.2 a (List.mem_append_right _ ha) hL
    · exact Exists.intro w1 (And.intro (cand_drop h1 h) (And.intro (List.Sublist.refl _)
        (And.intro h.2.1 fun a ha _ => ha)))
  · obtain ⟨u, hu, hw⟩ := h
    refine And.intro (hw.1.trans (hu.1.append (List.Sublist.refl _))) (And.intro hw.2.1 fun a ha hL => ?_)
    by_cases hac : a = c
    · exact hw.2.2 a (hac ▸ List.mem_append_right _ (List.mem_singleton_self _)) hL
    rcases List.mem_append.1 ha with ha | ha
    · exact hw.2.2 a (List.mem_append_left _ (hu.2.2 a ha fun h => h.elim hac hL)) hL
    · exact absurd (List.mem_singleton.1 ha) hac

theorem foldCand (ys : (Obj.long × Obj.long.P).L.El) : ∀ (zs : (Obj.long × Obj.long.P).L.El),
    (∃ s, LaterL s (ys ++ zs)) → ∀ z, (⦇nil, GstepR⦈ : _ ⟶ Obj.long.L) ys z ↔
      Cand (ys.map Prod.fst) (· ∈ zs.map Prod.fst) z := by
  induction ys using List.reverseRecOn with
  | nil =>
    intro zs _ z
    simp only [foldL]
    rw [Rel.Lang.foldDen_empty]
    simp [ran, Relation.Comp, flip, nilIff, Cand]
    rintro rfl
    exact List.nodup_nil
  | append_singleton ys y ih =>
    intro zs hs w
    obtain ⟨c, R⟩ := y
    obtain ⟨s, hs⟩ := hs
    have hR := laterL_split hs ys c R zs (List.append_assoc _ _ _)
    have ih' := ih ((c, R) :: zs) (Exists.intro s (by simpa using hs))
    simp only [foldL] at ih' ⊢
    rw [Rel.Lang.foldDen_snoc]
    simp only [ih', List.map_append, List.map_cons, List.map_nil, List.mem_cons]
    rw [cand_snoc]
    have hL : (fun t => t ∈ Obj.elems R) = (· ∈ zs.map Prod.fst) := funext fun t => propext (setifyMem hR t)
    exact exists_congr fun u => and_congr Iff.rfl ((GstepIff u c R w).trans (by rw [hL]))

theorem laterL_total : ∀ s : List Int64, ∃ l, LaterL s l
  | [] => Exists.intro [] rfl
  | c :: r => by
    obtain ⟨R, hR⟩ := setifyTotal r
    obtain ⟨l, hl⟩ := laterL_total r
    exact Exists.intro ((c, R) :: l) (Exists.intro R (Exists.intro l (And.intro rfl (And.intro hR hl))))

theorem setify_unique {r : Obj.long.L.El} {R R' : Obj.long.P.El} (h : (setify : Obj.long.L ⟶ Obj.long.P) r R)
    (h' : (setify : Obj.long.L ⟶ Obj.long.P) r R') : R = R' :=
  Obj.elems_inj (Rel.Lang.lamDen_unique _ ((Rel.Programs.companyParty.setifyIff r R).1 h)
    ((Rel.Programs.companyParty.setifyIff r R').1 h'))

theorem laterL_unique : ∀ {s : List Int64} {l l' : List (Int64 × Obj.long.P.El)}, LaterL s l → LaterL s l' → l = l'
  | [], l, l', h, h' => by simp only [LaterL] at h h'; rw [h, h']
  | c :: r, l, l', h, h' => by
    obtain ⟨R, l1, rfl, hR, h1⟩ := h
    obtain ⟨R', l2, rfl, hR', h2⟩ := h'
    rw [setify_unique hR hR', laterL_unique h1 h2]


theorem guardIff (p : (Obj.long × Obj.long.P).L.El) : guardR p p ↔ ∃ s q, LaterL s (p ++ q) := by
  have hl : ∀ s l, laterR s l ↔ LaterL s l := laterIff
  generalize laterR = L' at hl ⊢
  simp only [ran, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, «prefix», Prog.π₁, Core.Rel.π₁, Core.Rel.graph, catIff, hl]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨-, s, ⟨l, hl, q, e, rfl⟩, -⟩ := h
    exact Exists.intro s (Exists.intro q.2 (e ▸ hl))
  · obtain ⟨s, q, h⟩ := h
    exact And.intro trivial (Exists.intro s (And.intro (Exists.intro _ (And.intro h (Exists.intro (p, q) (And.intro rfl rfl))))
      (Exists.intro _ (And.intro h (Exists.intro (p, q) (And.intro rfl rfl))))))


/-- the stack invariant on a step's input `(st, (c, R))`: `st` is its own least candidate with `c` and `R` to come -/
def Inv (p : (Obj.long.L × (Obj.long × Obj.long.P)).El) : Prop :=
  Least p.1 (fun t => t = p.2.1 ∨ t ∈ Obj.elems p.2.2) p.1

/-- on the candidates, all of one length, `<` is `before` -/
@[rel law] theorem candSwap : candR° ≫ candR ⊓ (· < ·) = candR° ≫ candR ⊓ beforeR := by
  funext z w
  simp only [Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
  refine propext (and_congr_right fun h => ?_)
  obtain ⟨s, hz, hw⟩ := h
  have hl := cand_len ((candIff s z).1 hz) ((candIff s w).1 hw)
  rw [beforeIff, ← lex_key z w hl]
  exact List.lt_iff_lex_lt (l := (z : List Int64)) (l' := w)
/-- the candidates as a left fold over the letters with their later sets -/
@[rel law] theorem candFold : candR = laterR ≫ ⦇nil, GstepR⦈ := by
  funext s w
  refine propext ((candIff s w).trans (Iff.intro (fun h => ?_) (fun h => ?_)))
  · obtain ⟨l, hl⟩ := laterL_total s
    refine Exists.intro l (And.intro ((laterIff s l).2 hl) ((foldCand l [] (Exists.intro s (by simpa using hl)) w).2 ?_))
    simpa [laterL_map hl] using h
  · obtain ⟨l, h1, h2⟩ := h
    have hl := (laterIff s l).1 h1
    have := (foldCand l [] (Exists.intro s (by simpa using hl)) w).1 h2
    simpa [laterL_map hl] using this
@[rel law] theorem laterSimple : laterR° ≫ laterR ≤ 𝟙 := by
  rintro l l' ⟨s, h1, h2⟩
  exact laterL_unique ((laterIff s l).1 h1) ((laterIff s l').1 h2)
@[rel law] theorem laterEntire : dom laterR = 𝟙 := by
  funext s s'
  simp only [dom, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
  refine propext (and_iff_left_of_imp fun e => ?_)
  obtain ⟨l, hl⟩ := laterL_total s
  exact Exists.intro l (And.intro ((laterIff s l).2 hl) (e ▸ (laterIff s l).2 hl))
@[rel law] theorem guardLe : guardR ≤ 𝟙 := by
  exact inf_le_left
@[rel law] theorem guardInit : ∀ xs x, guardR (xs ++ [x]) (xs ++ [x]) → guardR xs xs := by
  intro xs x h
  obtain ⟨s, q, h⟩ := (guardIff _).1 h
  exact (guardIff xs).2 (Exists.intro s (Exists.intro ([x] ++ q) (by simpa using h)))
@[rel law] theorem beforeTotal : ∀ b c : Obj.long.L.El, List.Nodup b → List.Nodup c → beforeR b c ∨ beforeR c b ∨ b = c := by
  intro b c _ _
  refine (?_ : Lt b c ∨ Lt c b ∨ b = c).imp (beforeIff b c).2 (Or.imp_left (beforeIff c b).2)
  rcases shape b c with rfl | ⟨a, y, rfl⟩ | ⟨a, x, rfl⟩ | ⟨u, a, a', x, y, hab, rfl, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (lt_ext b a y))
  · exact Or.inl (lt_ext c a x)
  · exact (lt_or_gt_of_ne hab).elim (fun h => Or.inl (lt_diff u h x y)) fun h => Or.inr (Or.inl (lt_diff u h y x))
@[rel law] theorem beforeTrans : ∀ b c d : Obj.long.L.El, List.Nodup b → List.Nodup c → List.Nodup d → beforeR b c → beforeR c d → beforeR b d := by
  intro b c d _ _ _ h h'
  exact (beforeIff b d).2 (before_trans ((beforeIff b c).1 h) ((beforeIff c d).1 h'))
@[rel law] theorem beforeAsymm : ∀ b c : Obj.long.L.El, List.Nodup b → List.Nodup c → beforeR b c → beforeR c b → b = c := by
  intro b c _ _ h h'
  exact (before_asymm ((beforeIff b c).1 h) ((beforeIff c b).1 h')).elim
@[rel law] theorem foldNodup : ∀ xs, guardR xs xs → ∀ u, (⦇nil, GstepR⦈ : _ ⟶ Obj.long.L) xs u → List.Nodup u := by
  intro xs hg u hu
  obtain ⟨s, q, h⟩ := (guardIff xs).1 hg
  exact ((foldCand xs q (Exists.intro s h) u).1 hu).2.1
@[rel law] theorem nilLam : ∃ ys, lamDen (nil : Obj.one ⟶ Obj.long.L) () ys := by
  refine Rel.Lang.lamDen_total (A := Obj.one) (B := Obj.long.L) _ () [([] : List Int64)] (fun b hb => ?_) (fun b c hb hc _ => ?_)
  · rw [(nilIff (B := Obj.one) (C := Obj.long) () b).1 hb]; exact List.mem_singleton_self _
  · rw [(nilIff (B := Obj.one) (C := Obj.long) () b).1 hb, (nilIff (B := Obj.one) (C := Obj.long) () c).1 hc]
@[rel law] theorem GstepLam : ∀ p, ∃ ys, lamDen GstepR p ys := by
  intro p
  obtain ⟨z, c, R⟩ := p
  exact Rel.Lang.lamDen_total _ _ (z ++ [c]).sublists (fun b hb => List.mem_sublists.2 ((GstepIff z c R b).1 hb).1)
    (fun b c' _ _ e => Obj.key_inj _ b c' e)
@[rel law] theorem foldLam : ∀ xs, guardR xs xs → ∃ ys, lamDen (⦇nil, GstepR⦈ : _ ⟶ Obj.long.L) xs ys := by
  intro xs hg
  obtain ⟨s, q, h⟩ := (guardIff xs).1 hg
  exact Rel.Lang.lamDen_total _ _ (xs.map Prod.fst).sublists
    (fun b hb => List.mem_sublists.2 ((foldCand xs q (Exists.intro s h) b).1 hb).1) (fun b c' _ _ e => Obj.key_inj _ b c' e)
theorem supOneIff {X : Obj} (S : X ⟶ X) (a b : X.El) : (S ⊔ 𝟙) a b ↔ S a b ∨ a = b := Iff.rfl

/-- the greedy step read pointwise: the least candidate of the stack and the letter -/
theorem estStep (u : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (w : Obj.long.L.El) :
    (Λ GstepR ≫ est beforeR) (u, (c, R)) w ↔ Least (u ++ [c]) (· ∈ Obj.elems R) w := by
  rw [lamEst_iff_of _ _ (GstepLam (u, (c, R))) w]
  refine and_congr (GstepIff u c R w) (forall_congr' fun z => imp_congr (GstepIff u c R z) ?_)
  rw [supOneIff, beforeIff]
  exact or_comm

@[rel law] theorem greedyMono : ∀ xs x, guardR (xs ++ [x]) (xs ++ [x]) → ∀ u u' c,
    (Λ ⦇nil, GstepR⦈ ≫ est beforeR) xs u → (⦇nil, GstepR⦈ : _ ⟶ Obj.long.L) xs u' → beforeR u u' →
      GstepR (u', x) c → ∃ c', GstepR (u, x) c' ∧ (beforeR ⊔ 𝟙) c' c := by
  intro xs x hg u u' c hu hu' _ hc
  obtain ⟨cx, R⟩ := x
  obtain ⟨s, q, hs⟩ := (guardIff _).1 hg
  have hs' : LaterL s (xs ++ ((cx, R) :: q)) := by simpa using hs
  have hR := laterL_split hs' xs cx R q rfl
  have hL : (· ∈ ((cx, R) :: q).map Prod.fst) = fun t => t = cx ∨ t ∈ Obj.elems R :=
    funext fun t => by simp [setifyMem hR t]
  have hF : ∀ v, (⦇nil, GstepR⦈ : _ ⟶ Obj.long.L) xs v ↔
      Cand (xs.map Prod.fst) (fun t => t = cx ∨ t ∈ Obj.elems R) v :=
    fun v => (foldCand xs _ (Exists.intro s hs') v).trans (by rw [hL])
  rw [lamEst_iff_of _ _ (foldLam xs (guardInit xs (cx, R) hg)) u] at hu
  have hLu : Least (xs.map Prod.fst) (fun t => t = cx ∨ t ∈ Obj.elems R) u :=
    And.intro ((hF u).1 hu.1) fun z hz => ((supOneIff _ u z).1 (hu.2 z ((hF z).2 hz))).elim
      (fun h => Or.inr ((beforeIff u z).1 h)) Or.inl
  refine Exists.intro (stepF u cx (· ∈ Obj.elems R)) (And.intro ((GstepIff u cx R _).2 (step_cand hLu)) ?_)
  have hcz : Cand (xs.map Prod.fst ++ [cx]) (· ∈ Obj.elems R) c :=
    (cand_snoc _ _ _ _).2 (Exists.intro u' (And.intro ((hF u').1 hu') ((GstepIff u' cx R c).1 hc)))
  rcases (least_step hLu).2 c hcz with h | h
  · exact (supOneIff _ _ _).2 (Or.inr h)
  · exact (supOneIff _ _ _).2 (Or.inl ((beforeIff _ _).2 h))

/-- `pop` read pointwise: the stack without its top run of letters above `c` still to come -/
theorem popIff (u : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (m : Obj.long.L.El) :
    popR (u, (c, R)) m ↔ m = pop u c (· ∈ Obj.elems R) := by
  simp only [Relation.Comp, flip, catIff, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair,
    dom, Pi.inf_apply, inf_Prop_eq, cor, Core.Rel.rdiv_apply, Pi.sup_apply, sup_Prop_eq, «∋», Rel.Lang.memDen,
    Prog.elems, Rel.Lang.elemsDen, Rel.Lang.listMem, Pi.sdiff_apply, sdiff_eq, Pi.compl_apply, compl_iff_not, last, snocIff]
  simp
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨q, hst, hq, hm⟩ := h
    exact pop_unique hst hq fun m0 e he h' => hm m0 e he h'.1 h'.2 m0 he h'.1 h'.2
  · obtain ⟨q, hst, hq, hm⟩ := pop_split u c (· ∈ Obj.elems R)
    subst h
    exact Exists.intro q (And.intro hst (And.intro hq fun m0 e he h1 h2 _ _ _ => (hm m0 e he (And.intro h1 h2)).elim))

/-- the greedy fold keeps the least candidate of each guarded prefix -/
theorem foldLeast (ys : (Obj.long × Obj.long.P).L.El) : ∀ (zs : (Obj.long × Obj.long.P).L.El),
    (∃ s, LaterL s (ys ++ zs)) → ∀ u, (⦇nil, Λ GstepR ≫ est beforeR⦈ : _ ⟶ Obj.long.L) ys u →
      Least (ys.map Prod.fst) (· ∈ zs.map Prod.fst) u := by
  induction ys using List.reverseRecOn with
  | nil =>
    intro zs _ u hu
    simp only [foldL] at hu
    rw [Rel.Lang.foldDen_empty] at hu
    simp [ran, Relation.Comp, flip, nilIff] at hu
    subst hu
    exact And.intro (And.intro (List.Sublist.refl _) (And.intro List.nodup_nil fun a ha => (List.not_mem_nil ha).elim))
      fun z hz => Or.inl (List.sublist_nil.1 hz.1).symm
  | append_singleton ys y ih =>
    intro zs hs w hw
    obtain ⟨c, R⟩ := y
    obtain ⟨s, hs⟩ := hs
    have hs' : LaterL s (ys ++ ((c, R) :: zs)) := by simpa using hs
    have hR := laterL_split hs' ys c R zs rfl
    have hL : (· ∈ ((c, R) :: zs).map Prod.fst) = fun t => t = c ∨ t ∈ Obj.elems R :=
      funext fun t => by simp [setifyMem hR t]
    have hL' : (fun t => t ∈ Obj.elems R) = (· ∈ zs.map Prod.fst) := funext fun t => propext (setifyMem hR t)
    simp only [foldL] at hw ih
    rw [Rel.Lang.foldDen_snoc] at hw
    obtain ⟨u, hu, hw⟩ := hw
    have hLu := ih ((c, R) :: zs) (Exists.intro s hs') u hu
    rw [hL] at hLu
    have hst := least_step hLu
    have hw' := least_unique ((estStep u c R w).1 hw)
      (least_sub hst (step_cand hLu) fun z hz => (cand_snoc _ _ _ _).2 (Exists.intro u (And.intro hLu.1 hz)))
    rw [hw', List.map_append, List.map_singleton, ← hL']
    exact hst

/-- `keep` read pointwise: the candidates of the stack itself with `c` and `R` still to come -/
theorem keepIff (z : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (w : Obj.long.L.El) :
    keepR (z, (c, R)) w ↔ Cand z (fun t => t = c ∨ t ∈ Obj.elems R) w := by
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply, sup_Prop_eq, Core.Rel.rdiv_apply, pair,
    Core.Rel.rpair, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, subseqIff, pairwiseIff, «∋»,
    Rel.Lang.memDen, Cand]
  simp [Prog.elems, Rel.Lang.listMem, Rel.Lang.elemsDen, Core.Rel.graph]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr ?_ (forall_congr' fun a => imp_congr_right fun _ => ?_)
  · exact Iff.intro (fun h => h.imp fun {a b} (h : a < b ∨ b < a) => h.elim ne_of_lt fun h => (ne_of_lt h).symm)
      (fun h => h.imp fun h => (lt_or_gt_of_ne h : _))
  · tauto


/-- `tops` read pointwise: the stack split under a top run above `c` still to come, with `c` -/
theorem topsIff (u : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (m : Obj.long.L.El) (c' : Obj.long.El) :
    topsR (u, (c, R)) (m, c') ↔ c' = c ∧ ∃ q, u = m ++ q ∧ ∀ t ∈ q, c < t ∧ t ∈ Obj.elems R := by
  simp only [Relation.Comp, flip, catIff, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair,
    dom, Pi.inf_apply, inf_Prop_eq, cor, Core.Rel.rdiv_apply, Pi.sup_apply, sup_Prop_eq, «∋», Rel.Lang.memDen,
    Prog.elems, Rel.Lang.elemsDen, Rel.Lang.listMem]
  simp
  exact Iff.intro (fun h => by obtain ⟨q, h1, h2, h3⟩ := h; exact And.intro h3 (Exists.intro q (And.intro h1 h2)))
    (fun h => by obtain ⟨h3, q, h1, h2⟩ := h; exact Exists.intro q (And.intro h1 (And.intro h2 h3)))

theorem topsSnocIff (u : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (w : Obj.long.L.El) :
    (topsR ≫ snoc) (u, (c, R)) w ↔ ∃ m q, u = m ++ q ∧ (∀ t ∈ q, c < t ∧ t ∈ Obj.elems R) ∧ w = m ++ [c] := by
  simp only [Relation.Comp, snocIff]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨⟨m, c'⟩, ht, rfl⟩ := h
    obtain ⟨rfl, q, h1, h2⟩ := (topsIff u c R m c').1 ht
    exact Exists.intro m (Exists.intro q (And.intro h1 (And.intro h2 rfl)))
  · obtain ⟨m, q, h1, h2, rfl⟩ := h
    exact Exists.intro (m, c) (And.intro ((topsIff u c R m c).2 (And.intro rfl (Exists.intro q (And.intro h1 h2)))) rfl)

/-- the restricted candidates: the stack when `c` is on it, else a split under a top run above `c`, with `c` -/
theorem HIff (u : Obj.long.L.El) (c : Obj.long.El) (R : Obj.long.P.El) (w : Obj.long.L.El) :
    HR (u, (c, R)) w ↔ (c ∈ u ∧ w = u) ∨
      (c ∉ u ∧ ∃ m q, u = m ++ q ∧ (∀ t ∈ q, c < t ∧ t ∈ Obj.elems R) ∧ w = m ++ [c]) := by
  have hT := topsSnocIff u c R
  generalize (topsR ≫ snoc) = T at hT ⊢
  simp only [Relation.Comp, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair,
    dom, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply, sup_Prop_eq, «∋», Rel.Lang.memDen, Rel.Lang.listMem, Pi.sdiff_apply,
    sdiff_eq, Pi.compl_apply, compl_iff_not]
  simp [hT, Core.Rel.graph, Rel.Lang.listMem]

open Classical in
/-- `pop`'s split is the least of the splits under a top run above `c`: a shorter stack ends in a letter that stays -/
theorem pop_least {st m q : List α} {c : α} {R : α → Prop} (hst : st = m ++ q) (hq : ∀ t ∈ q, c < t ∧ R t) :
    pop st c R ++ [c] = m ++ [c] ∨ Lt (pop st c R ++ [c]) (m ++ [c]) := by
  subst hst
  obtain ⟨Q, hQ, hQa, hm⟩ := pop_split (m ++ q) c R
  generalize pop (m ++ q) c R = P at hQ hm ⊢
  rcases List.append_eq_append_iff.1 hQ with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rcases List.eq_nil_or_concat a' with rfl | ⟨a0, e, rfl⟩
    · exact Or.inl (by rw [h1, List.append_nil])
    · exact (hm (m ++ a0) e (by rw [h1, List.concat_eq_append, List.append_assoc]) (hq e (by rw [h2]; simp))).elim
  · rcases c' with _ | ⟨t, r⟩
    · exact Or.inl (by rw [h1, List.append_nil])
    · have hct := (hQa t (by rw [h2]; simp)).1
      exact Or.inr (by rw [h1]; simpa using lt_diff P hct [] (r ++ [c]))

@[rel law] theorem topsLam : ∀ p, ∃ ys, Rel.Lang.lamDen (topsR ≫ snoc) p ys := by
  intro p
  obtain ⟨u, c, R⟩ := p
  exact Rel.Lang.lamDen_total _ _ (u ++ [c]).sublists (fun b hb => List.mem_sublists.2 (by
      obtain ⟨m, q, h1, -, rfl⟩ := (topsSnocIff u c R b).1 hb
      rw [h1]; exact (List.sublist_append_left m q).append (List.Sublist.refl [c])))
    (fun b c' _ _ e => Obj.key_inj _ b c' e)

@[rel law] theorem HLam : ∀ p, ∃ ys, Rel.Lang.lamDen HR p ys := by
  intro p
  obtain ⟨u, c, R⟩ := p
  refine Rel.Lang.lamDen_total _ _ (u ++ [c]).sublists (fun b hb => List.mem_sublists.2 ?_)
    (fun b c' _ _ e => Obj.key_inj _ b c' e)
  rcases (HIff u c R b).1 hb with ⟨-, rfl⟩ | ⟨-, m, q, h1, -, rfl⟩
  · exact List.sublist_append_left _ _
  · rw [h1]; exact (List.sublist_append_left m q).append (List.Sublist.refl [c])

@[rel law] theorem keepLam : ∀ p, ∃ ys, Rel.Lang.lamDen keepR p ys := by
  intro p
  obtain ⟨u, c, R⟩ := p
  exact Rel.Lang.lamDen_total _ _ u.sublists (fun b hb => List.mem_sublists.2 ((keepIff u c R b).1 hb).1)
    (fun b c' _ _ e => Obj.key_inj _ b c' e)

/-- `inv` read pointwise: the stack is its own least candidate -/
theorem invIff (p p' : (Obj.long.L × (Obj.long × Obj.long.P)).El) : invR p p' ↔ p = p' ∧ Inv p := by
  obtain ⟨u, c, R⟩ := p
  have hk : ∀ w, (Λ keepR ≫ est beforeR) (u, (c, R)) w ↔ Least u (fun t => t = c ∨ t ∈ Obj.elems R) w := fun w => by
    rw [lamEst_iff_of _ _ (keepLam (u, (c, R))) w]
    refine and_congr (keepIff u c R w) (forall_congr' fun z => imp_congr (keepIff u c R z) ?_)
    rw [supOneIff, beforeIff]
    exact or_comm
  generalize (Λ keepR ≫ est beforeR) = E at hk ⊢
  simp only [dom, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Prog.π₁, Core.Rel.π₁, Core.Rel.graph]
  simp [hk, Inv]
  rintro rfl h
  exact And.intro ((hk u).2 h) rfl

@[rel law] theorem beforeTr : (beforeR ⊔ 𝟙) ≫ (beforeR ⊔ 𝟙) ≤ beforeR ⊔ 𝟙 := by
  intro x z h
  obtain ⟨y, h1, h2⟩ := h
  rcases (supOneIff _ x y).1 h1 with h1 | rfl
  · rcases (supOneIff _ y z).1 h2 with h2 | rfl
    · exact (supOneIff _ _ _).2 (Or.inl ((beforeIff _ _).2 (before_trans ((beforeIff _ _).1 h1) ((beforeIff _ _).1 h2))))
    · exact (supOneIff _ _ _).2 (Or.inl h1)
  · exact h2

@[rel law] theorem beforeAnti : (beforeR ⊔ 𝟙) ⊓ (beforeR ⊔ 𝟙)° ≤ 𝟙 := by
  intro x y h
  obtain ⟨h1, h2⟩ := h
  rcases (supOneIff _ x y).1 h1 with h1 | e
  · rcases (supOneIff _ y x).1 h2 with h2 | e
    · exact (before_asymm ((beforeIff _ _).1 h1) ((beforeIff _ _).1 h2)).elim
    · exact e.symm
  · exact e

/-- on the reachable stacks the restricted candidates are candidates -/
@[rel law] theorem HGle : invR ≫ HR ≤ invR ≫ GstepR := by
  intro p w h
  obtain ⟨p', hp, hw⟩ := h
  obtain ⟨rfl, hI⟩ := (invIff p p').1 hp
  refine Exists.intro p (And.intro hp ?_)
  obtain ⟨u, c, R⟩ := p
  refine (GstepIff u c R w).2 ?_
  rcases (HIff u c R w).1 hw with ⟨hc, rfl⟩ | ⟨hc, m, q, h1, h2, rfl⟩
  · refine And.intro (List.sublist_append_left _ _) (And.intro hI.1.2.1 fun a ha _ => ?_)
    rcases List.mem_append.1 ha with ha | ha
    · exact ha
    · exact List.mem_singleton.1 ha ▸ hc
  · have hmu : m.Sublist u := by rw [h1]; exact List.sublist_append_left m q
    refine And.intro (by rw [h1]; exact (List.sublist_append_left m q).append (List.Sublist.refl [c]))
      (And.intro ?_ fun a ha hR => ?_)
    · rw [List.nodup_append]
      refine And.intro (hI.1.2.1.sublist hmu) (And.intro (by simp) fun a ha b hb hab => hc ?_)
      rw [List.mem_singleton.1 hb] at hab
      exact hab ▸ hmu.subset ha
    · rcases List.mem_append.1 ha with ha | ha
      · rw [h1] at ha
        rcases List.mem_append.1 ha with ha | ha
        · exact List.mem_append_left _ ha
        · exact absurd (h2 a ha).2 hR
      · exact List.mem_append_right _ ha

/-- on the reachable stacks every candidate is beaten by a restricted one: the stack step -/
@[rel law] theorem GHdom : invR ≫ GstepR ≤ invR ≫ HR ≫ (beforeR ⊔ 𝟙) := by
  intro p w h
  obtain ⟨p', hp, hw⟩ := h
  obtain ⟨rfl, hI⟩ := (invIff p p').1 hp
  refine Exists.intro p (And.intro hp ?_)
  obtain ⟨u, c, R⟩ := p
  refine Exists.intro (stepF u c (· ∈ Obj.elems R)) (And.intro ((HIff u c R _).2 ?_) ?_)
  · by_cases hc : c ∈ u
    · exact Or.inl (And.intro hc (by rw [stepF, if_pos hc]))
    · obtain ⟨q, hst, hq, -⟩ := pop_split u c (· ∈ Obj.elems R)
      exact Or.inr (And.intro hc (Exists.intro _ (Exists.intro q (And.intro hst (And.intro hq (by rw [stepF, if_neg hc]))))))
  · rcases (least_step (p := u) (st := u) hI).2 w ((GstepIff u c R w).1 hw) with e | hl
    · exact (supOneIff _ _ _).2 (Or.inr e)
    · exact (supOneIff _ _ _).2 (Or.inl ((beforeIff _ _).2 hl))

/-- the least split under a top run above `c`, with `c`, is `pop` with `c` -/
@[rel law] theorem estTops : Λ (topsR ≫ snoc) ≫ est beforeR = ⟨popR, π₂ ≫ π₁⟩ ≫ snoc := by
  funext p w
  obtain ⟨u, c, R⟩ := p
  have hp : ∀ m, popR (u, (c, R)) m ↔ m = pop u c (· ∈ Obj.elems R) := popIff u c R
  have hr : (⟨popR, π₂ ≫ π₁⟩ ≫ snoc : _ ⟶ Obj.long.L) (u, (c, R)) w ↔ w = pop u c (· ∈ Obj.elems R) ++ [c] := by
    generalize popR = P at hp ⊢
    simp only [Relation.Comp, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair, snocIff]
    simp [hp]
  refine propext ((lamEst_iff_of _ _ (topsLam (u, (c, R))) w).trans (Iff.trans ?_ hr.symm))
  have hT := topsSnocIff u c R
  generalize (topsR ≫ snoc) = T at hT ⊢
  obtain ⟨Q, hQ, hQa, -⟩ := pop_split u c (· ∈ Obj.elems R)
  have hP := (hT _).2 (Exists.intro _ (Exists.intro Q (And.intro hQ (And.intro hQa rfl))))
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨hw, hmin⟩ := h
    obtain ⟨m, q, h1, h2, rfl⟩ := (hT _).1 hw
    rcases pop_least h1 h2 with e | hl
    · exact e.symm
    · rcases (supOneIff _ _ _).1 (hmin _ hP) with hb | e
      · exact (before_asymm hl ((beforeIff _ _).1 hb)).elim
      · exact e
  · subst h
    refine And.intro hP fun b hb => ?_
    obtain ⟨m, q, h1, h2, rfl⟩ := (hT _).1 hb
    rcases pop_least h1 h2 with e | hl
    · exact (supOneIff _ _ _).2 (Or.inr e)
    · exact (supOneIff _ _ _).2 (Or.inl ((beforeIff _ _).2 hl))

/-- the reachable stacks satisfy the invariant -/
@[rel law] theorem stackInv : ∀ xs x, guardR (xs ++ [x]) (xs ++ [x]) → ∀ u,
    (⦇nil, Λ GstepR ≫ est beforeR⦈ : _ ⟶ Obj.long.L) xs u → invR (u, x) (u, x) := by
  intro xs x hg u hu
  obtain ⟨cx, R⟩ := x
  obtain ⟨s, q, hs⟩ := (guardIff _).1 hg
  have hs' : LaterL s (xs ++ ((cx, R) :: q)) := by simpa using hs
  have hR := laterL_split hs' xs cx R q rfl
  have hL : (· ∈ ((cx, R) :: q).map Prod.fst) = fun t => t = cx ∨ t ∈ Obj.elems R :=
    funext fun t => by simp [setifyMem hR t]
  have h := foldLeast xs _ (Exists.intro s hs') u hu
  rw [hL] at h
  exact (invIff _ _).2 (And.intro rfl (least_self h))

end Rel.Prog.RemoveDup
