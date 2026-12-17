import Rel.Lang.Laws.PartySetSem

/-! # The guests and the greedy fold, read pointwise (B&dM §7.3), below both preludes

`guestsBest_sem` (law 53 as sets) and `gfoldBest_sem` (the greedy fold, p. 178, law 43). `Rel/Lang/Laws/PartyGuests.lean`
reads the old `Tm` terms as them. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

section Guests
variable {B : _root_.Rel Int64 Int64} {r : _root_.Rel (Obj.El .long) (Obj.El .long)} {uN : Int64 → Prop}
  {W : Int64 → Prop} {G : Int64 → Int64 → Prop}

local notation "FB" => Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) SF)
local notation "CB" => Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) (ST r uN))

/-- What the induction on `c` carries at `e`: a fold pair whose parts cost `w` and hold the guests with `e` in (`e`
    and the guests of its grandchildren) and with `e` out (the guests of its children). -/
def GP (B : _root_.Rel Int64 Int64) (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop)
    (G : Int64 → Int64 → Prop) (e : Int64) (w : Obj.El (.prod .long .long)) : Prop :=
  ∃ p, Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) SF) e p ∧ CostI r uN p.1 w.1.toInt ∧
    CostI r uN p.2 w.2.toInt ∧ (∀ y, y ∈ p.1 ↔ y = e ∨ ∃ k, B k e ∧ ∃ g, B g k ∧ G g y) ∧
    (∀ y, y ∈ p.2 ↔ ∃ k, B k e ∧ G k y)

variable (hG : ∀ x y, G x y ↔ (W x ∧ (y = x ∨ ∃ k, B k x ∧ ∃ g, B g k ∧ G g y)) ∨ (¬ W x ∧ ∃ k, B k x ∧ G k y))
  (hW : ∀ x w, Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) (ST r uN)) x w → (W x ↔ w.2 ≤ w.1))

include hG hW in
/-- The children's pairs: the parts they contribute to `e` in and to `e` out, their costs and their guests. -/
theorem attainG : ∀ {ks : List Int64} {vs : List (Obj.El (.prod .long .long))} {ms : List Int64},
    mapDen (A := .long) (B := .prod .long .long) (fun k v => CB k v ∧ GP B r uN G k v) ks vs → mapDen (MX uN) vs ms →
    ∃ ps qs, mapDen FB ks ps ∧ mapDen CH ps qs ∧
      CostI r uN (ps.map Prod.snd).flatten (ysum (vs.map Prod.snd)) ∧ CostI r uN qs.flatten (ysum ms) ∧
      (∀ y, y ∈ (ps.map Prod.snd).flatten ↔ ∃ k ∈ ks, ∃ g, B g k ∧ G g y) ∧ (∀ y, y ∈ qs.flatten ↔ ∃ k ∈ ks, G k y)
  | [], vs, ms, hv, hm => by
    rw [(mapDen_nil_iff _ _).1 hv] at hm ⊢; rw [(mapDen_nil_iff _ _).1 hm]
    exact ⟨[], [], mapDen_nil_nil _, mapDen_nil_nil _, (costI_nil r uN _).2 rfl, (costI_nil r uN _).2 rfl,
      by simp, by simp⟩
  | k :: ks, _, _, hv, hm => by
    obtain ⟨v, vs, rfl, ⟨hcv, hv0⟩, hv⟩ := (mapDen_cons_iff _ _ _ _).1 hv
    obtain ⟨m, ms, rfl, hm0, hm⟩ := (mapDen_cons_iff _ _ _ _).1 hm
    obtain ⟨ps, qs, hp, hq, h1, h2, hm1, hm2⟩ := attainG hv hm
    obtain ⟨p, hp0, hc1, hc2, hs1, hs2⟩ := hv0
    obtain ⟨-, -, rfl⟩ := (MX_iff uN _ _).1 hm0
    have hlt := @Int64.lt_iff_toInt_lt v.2 v.1
    have hle := @Int64.le_iff_toInt_le v.2 v.1
    refine ⟨p :: ps, (if v.2 ≤ v.1 then p.1 else p.2) :: qs, (mapDen_cons_iff _ _ _ _).2 ⟨p, ps, rfl, hp0, hp⟩,
      (mapDen_cons_iff _ _ _ _).2 ⟨_, qs, rfl, by split <;> simp [CH, Core.Rel.graph], hq⟩, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, ysum_cons]
      exact (costI_append r uN _ _ _).2 ⟨_, _, hc2, h1, rfl⟩
    · simp only [List.flatten_cons, ysum_cons]
      refine (costI_append r uN _ _ _).2 ⟨_, _, ?_, h2, rfl⟩
      by_cases h : v.2 < v.1
      · rw [if_pos h, if_pos (hle.2 (Int.le_of_lt (hlt.1 h)))]; exact hc1
      · rw [if_neg h]
        by_cases h' : v.2 ≤ v.1
        · rw [if_pos h', show v.2.toInt = v.1.toInt by have := hle.1 h'; have : ¬ v.2.toInt < v.1.toInt := fun x => h (hlt.2 x); omega]
          exact hc1
        · rw [if_neg h']; exact hc2
    · intro y
      simp only [List.map_cons, List.flatten_cons, List.mem_append, hs2, hm1, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    · intro y
      simp only [List.flatten_cons, List.mem_append, hm2, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      refine or_congr_left ?_
      rw [hG k y, hW k v hcv]
      by_cases h' : v.2 ≤ v.1 <;> simp [h', hs1, hs2]

include hG hW in
/-- Induction on `c`: each value of `c` is the cost pair of a fold pair holding the guests (`GP`). -/
theorem guests_fold : ∀ e w, CB e w → GP B r uN G e w := by
  refine forest_ind (lamDen (A := Obj.long) (B := Obj.long) B°) (ST r uN) (fun e w => GP B r uN G e w) ?_
  intro e ks vs w hk hv hS
  obtain ⟨⟨y, s, hy, hyu, -, -, hs, -, hw1⟩, ms, hm, -, hw2⟩ := (ST_iff r uN _ _).1 hS
  obtain ⟨ps, qs, hps, hq, h1, h2, hm1, hm2⟩ := attainG hG hW hv hm
  refine ⟨(e :: (ps.map Prod.snd).flatten, qs.flatten),
    (forest_unfold _ SF e _).2 ⟨ks, ps, hk, hps, (SX_iff _ _ _).2 ⟨rfl, qs, hq, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact (costI_cons r uN _ _ _).2 ⟨y, _, hy, hyu, h1, by simp only at hs hw1; omega⟩
  · rw [hw2]; exact h2
  · intro x; simp only [List.mem_cons, hm1, kids_iff hk]
  · intro x; simp only [hm2, kids_iff hk]

variable (hr : ∀ e y y', r e y → r e y' → y = y')

include hr in
/-- `c` is a function: both components of a value are best costs, so two values agree. -/
theorem tally_fun {e : Int64} {w w' : Obj.El (.prod .long .long)} (h : CB e w) (h' : CB e w') : w = w' := by
  have hK : ∀ e ks ks', lamDen (A := Obj.long) (B := Obj.long) B° e ks → lamDen (A := Obj.long) (B := Obj.long) B° e ks' → ks = ks' :=
    fun _ _ _ h h' => lamDen_unique _ h h'
  obtain ⟨-, -, hb, p, hp, hc1, hc2⟩ := tally_best hK hr e w h
  obtain ⟨-, -, hb', p', hp', hc1', hc2'⟩ := tally_best hK hr e w' h'
  have := (hb p' hp').1 _ hc1'; have := (hb p' hp').2 _ hc2'
  have := (hb' p hp).1 _ hc1; have := (hb' p hp).2 _ hc2
  exact Prod.ext (Int64.toInt_inj.1 (by omega)) (Int64.toInt_inj.1 (by omega))

variable {uE : Int64 → Prop} (hKE : ∀ e ks, uE e → lamDen (A := Obj.long) (B := Obj.long) B° e ks → ∀ k ∈ ks, uE k)
  (hP : ∀ e p q, uE e → Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) SF) e p → CH p q → ∃ n, uN n ∧ CostI r uN q n.toInt)

include hG hW hr hKE hP in
/-- **The guests of `e` form, as a set, a best party of `e`**, given a fold value at `e` and the list `Lp` of `e`'s
    parties. -/
theorem guestsBest_sem (e : Int64) (he : uE e) (p0 : Obj.El (.prod (.arr .long) (.arr .long))) (hp0 : FB e p0)
    (Lp : List (List Int64)) (hL : ∀ q, q ∈ Lp ↔ ∃ p, FB e p ∧ CH p q) :
    ∃ q, (∀ y, y ∈ q ↔ G e y) ∧ q ∈ Lp ∧ ∀ c ∈ Lp, c = q ∨ ∃ a b, Cost r uN q a ∧ Cost r uN c b ∧ b ≤ a := by
  have hK : ∀ e ks ks', lamDen (A := Obj.long) (B := Obj.long) B° e ks → lamDen (A := Obj.long) (B := Obj.long) B° e ks' → ks = ks' :=
    fun _ _ _ h h' => lamDen_unique _ h h'
  obtain ⟨w, hw⟩ := tally_total hK hr hKE hP e p0 hp0 he
  obtain ⟨p, hp, hc1, hc2, hs1, hs2⟩ := guests_fold hG hW e w hw
  obtain ⟨hw1u, hw2u, -⟩ := tally_best hK hr e w hw
  obtain ⟨ps, hps, hmax, hcs⟩ := (cMax_sem hK hr hKE hP e he _ Lp hL).1 ⟨w, hw, (MX_iff uN _ _).2 ⟨hw1u, hw2u, rfl⟩⟩
  have hlt := @Int64.lt_iff_toInt_lt w.2 w.1
  have hle := @Int64.le_iff_toInt_le w.2 w.1
  have hqc : Cost r uN (if w.2 ≤ w.1 then p.1 else p.2) (if w.2 < w.1 then w.1 else w.2) := by
    by_cases h : w.2 < w.1
    · rw [if_pos h, if_pos (hle.2 (Int.le_of_lt (hlt.1 h)))]; exact ⟨hw1u, hc1⟩
    · rw [if_neg h]
      by_cases h' : w.2 ≤ w.1
      · rw [if_pos h']
        have e : w.2.toInt = w.1.toInt := by have := hle.1 h'; have : ¬ w.2.toInt < w.1.toInt := fun x => h (hlt.2 x); omega
        exact ⟨hw2u, by rw [e]; exact hc1⟩
      · rw [if_neg h']; exact ⟨hw2u, hc2⟩
  refine ⟨if w.2 ≤ w.1 then p.1 else p.2, fun y => ?_, (hL _).2 ⟨p, hp, by split <;> simp [CH, Core.Rel.graph]⟩, fun c hc => .inr ?_⟩
  · rw [hG e y, hW e w hw]
    by_cases h' : w.2 ≤ w.1 <;> simp [h', hs1, hs2]
  · rcases hmax c hc with rfl | ⟨a, b, ha, hb, hab⟩
    · exact ⟨_, _, hqc, hcs, Int64.le_iff_toInt_le.2 (Int.le_refl _)⟩
    · obtain rfl : a = _ := Int64.toInt_inj.1 (costI_fun r uN hr ha.2 hcs.2)
      exact ⟨_, b, hqc, hb, hab⟩

end Guests

/-! ### The greedy fold `hylo(⟨𝟙, kids⟩, ⟨include, exclude₁(r)⟩)` (p. 178, law 43) -/

section Greedy

/-- `R(r)° = cost(r) ≥ cost(r)°` at the costs of `N`. -/
def QC (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop) : _root_.Rel (List Int64) (List Int64) :=
  Cost r uN ≫ (GE.ge : _root_.Rel Int64 Int64) ≫ (Cost r uN)°

/-- `est(R(r)°) = ∋° ∩ (∋° ⧹ (R(r)° ∪ 𝟙)°)`: a member of the list no other member outweighs. -/
def estR (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop) : _root_.Rel (List (List Int64)) (List Int64) :=
  memDen (A := .arr .long) ⊓ (memDen (A := .arr .long))° \ (QC r uN ⊔ 𝟙 _)°

/-- `Λ(choose) est(R(r)°)`: the better part of a fold pair. -/
def PK (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop) :
    _root_.Rel (Obj.El (.prod (.arr .long) (.arr .long))) (Obj.El (.arr .long)) :=
  lamDen CH ≫ estR r uN

/-- `⟨include, exclude₁(r)⟩`: exclude keeps the better part of each child's pair. -/
abbrev SG (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop) := SX (PK r uN)

variable {B : _root_.Rel Int64 Int64} {r : _root_.Rel (Obj.El .long) (Obj.El .long)} {uN : Int64 → Prop}

local notation "FB" => Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) SF)
local notation "CB" => Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) (ST r uN))

theorem estR_iff (L : List (List Int64)) (c : List Int64) :
    estR r uN L c ↔ c ∈ L ∧ ∀ d ∈ L, d = c ∨ ∃ a b, Cost r uN c a ∧ Cost r uN d b ∧ b ≤ a := by
  simp only [estR, QC, Core.Rel.inter_apply, Core.Rel.ldiv_apply, Core.Rel.recip_apply, Core.Rel.union_apply,
    Core.Rel.comp_apply, memDen]
  refine and_congr_right fun _ => forall_congr' fun d => imp_congr_right fun _ => ?_
  constructor
  · rintro (⟨a, ha, b, hab, hb⟩ | h)
    · exact .inr ⟨a, b, ha, hb, hab⟩
    · exact .inl (show c = d from h).symm
  · rintro (h | ⟨a, b, ha, hb, hab⟩)
    · exact .inr (show c = d from h.symm)
    · exact .inl ⟨a, ha, b, hab, hb⟩

/-- The greedy pair at `e` is a fold pair whose parts cost `c`'s components. -/
def GQ (B : _root_.Rel Int64 Int64) (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop) (e : Int64)
    (g : Obj.El (.prod (.arr .long) (.arr .long))) : Prop :=
  Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) SF) e g ∧
    ∃ w, Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) (ST r uN)) e w ∧ CostI r uN g.1 w.1.toInt ∧
      CostI r uN g.2 w.2.toInt

theorem mapDen_imp {A B : Obj} {T T' : _root_.Rel A.El B.El} : ∀ {xs : List A.El} {ys : List B.El}, mapDen T xs ys →
    (∀ x ∈ xs, ∀ y, T x y → T' x y) → mapDen T' xs ys
  | [], ys, h, _ => by rw [(mapDen_nil_iff _ _).1 h]; exact mapDen_nil_nil _
  | x :: xs, _, h, hT => by
    obtain ⟨y, ys, rfl, h0, h⟩ := (mapDen_cons_iff _ _ _ _).1 h
    exact (mapDen_cons_iff _ _ _ _).2 ⟨y, ys, rfl, hT x (by simp) y h0, mapDen_imp h fun z hz => hT z (by simp [hz])⟩

variable (hr : ∀ e y y', r e y → r e y' → y = y')

include hr in
/-- The better part of a pair costing `v` is a part, and costs the larger component. -/
theorem pick_cost {p : Obj.El (.prod (.arr .long) (.arr .long))} {v : Obj.El (.prod .long .long)} {c : List Int64}
    (h1 : CostI r uN p.1 v.1.toInt) (h2 : CostI r uN p.2 v.2.toInt) (h : PK r uN p c) :
    CH p c ∧ CostI r uN c (if v.2 < v.1 then v.1 else v.2).toInt := by
  obtain ⟨L, hL, hE⟩ := h
  obtain ⟨hc, hmax⟩ := (estR_iff L c).1 hE
  have mem := ((lamDen_iff _ _ _).1 hL).2
  have hlt := @Int64.lt_iff_toInt_lt v.2 v.1
  have hch := (mem c).1 hc
  refine ⟨hch, ?_⟩
  rcases hch with rfl | rfl
  · have hle : v.2.toInt ≤ v.1.toInt := by
      rcases hmax p.2 ((mem _).2 (.inr rfl)) with he | ⟨a, b, ha, hb, hab⟩
      · rw [he] at h2; exact Int.le_of_eq (costI_fun r uN hr h2 h1)
      · rw [costI_fun r uN hr h1 ha.2, costI_fun r uN hr h2 hb.2]; exact Int64.le_iff_toInt_le.1 hab
    split <;> rename_i hs
    · exact h1
    · rw [show v.2.toInt = v.1.toInt by have : ¬ v.2.toInt < v.1.toInt := fun x => hs (hlt.2 x); omega]; exact h1
  · have hle : v.1.toInt ≤ v.2.toInt := by
      rcases hmax p.1 ((mem _).2 (.inl rfl)) with he | ⟨a, b, ha, hb, hab⟩
      · rw [he] at h1; exact Int.le_of_eq (costI_fun r uN hr h1 h2)
      · rw [costI_fun r uN hr h2 ha.2, costI_fun r uN hr h1 hb.2]; exact Int64.le_iff_toInt_le.1 hab
    split <;> rename_i hs
    · rw [show v.1.toInt = v.2.toInt by have := hlt.1 hs; omega]; exact h2
    · exact h2

include hr in
/-- The children's greedy pairs: their parts cost what `c` gives the children. -/
theorem greedy_list : ∀ {ks : List Int64} {gs : List (Obj.El (.prod (.arr .long) (.arr .long)))}
    {cs : List (List Int64)} {vs : List (Obj.El (.prod .long .long))} {ms : List Int64},
    mapDen (A := .long) (B := .prod (.arr .long) (.arr .long)) (fun k g => GQ B r uN k g) ks gs →
    mapDen (PK r uN) gs cs → mapDen (A := .long) (B := .prod .long .long) CB ks vs → mapDen (MX uN) vs ms →
    CostI r uN (gs.map Prod.snd).flatten (ysum (vs.map Prod.snd)) ∧ CostI r uN cs.flatten (ysum ms)
  | [], gs, cs, vs, ms, hg, hc, hv, hm => by
    rw [(mapDen_nil_iff _ _).1 hg] at hc ⊢; rw [(mapDen_nil_iff _ _).1 hv] at hm ⊢
    rw [(mapDen_nil_iff _ _).1 hc, (mapDen_nil_iff _ _).1 hm]
    exact ⟨(costI_nil r uN _).2 rfl, (costI_nil r uN _).2 rfl⟩
  | k :: ks, _, _, _, _, hg, hc, hv, hm => by
    obtain ⟨g, gs, rfl, ⟨-, w, hw, h1, h2⟩, hg⟩ := (mapDen_cons_iff _ _ _ _).1 hg
    obtain ⟨c, cs, rfl, hc0, hc⟩ := (mapDen_cons_iff _ _ _ _).1 hc
    obtain ⟨v, vs, rfl, hv0, hv⟩ := (mapDen_cons_iff _ _ _ _).1 hv
    obtain ⟨m, ms, rfl, hm0, hm⟩ := (mapDen_cons_iff _ _ _ _).1 hm
    obtain ⟨r3, r4⟩ := greedy_list hg hc hv hm
    obtain rfl := tally_fun hr hv0 hw
    obtain ⟨-, -, rfl⟩ := (MX_iff uN _ _).1 hm0
    obtain ⟨-, hcc⟩ := pick_cost hr h1 h2 hc0
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, ysum_cons]
      exact (costI_append r uN _ _ _).2 ⟨_, _, h2, r3, rfl⟩
    · simp only [List.flatten_cons, ysum_cons]
      exact (costI_append r uN _ _ _).2 ⟨_, _, hcc, r4, rfl⟩

variable {uE : Int64 → Prop} (hKE : ∀ e ks, uE e → lamDen (A := Obj.long) (B := Obj.long) B° e ks → ∀ k ∈ ks, uE k)
  (hP : ∀ e p q, uE e → Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) SF) e p → CH p q →
    ∃ n, uN n ∧ CostI r uN q n.toInt)

include hr hKE hP in
/-- Induction on the greedy fold: each greedy pair is a fold pair costing `c` (`GQ`). -/
theorem greedy_fold : ∀ e g, Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) (SG r uN)) e g → uE e →
    GQ B r uN e g := by
  have hK : ∀ e ks ks', lamDen (A := Obj.long) (B := Obj.long) B° e ks →
      lamDen (A := Obj.long) (B := Obj.long) B° e ks' → ks = ks' := fun _ _ _ h h' => lamDen_unique _ h h'
  refine forest_ind (lamDen (A := Obj.long) (B := Obj.long) B°) (SG r uN) (fun e g => uE e → GQ B r uN e g) ?_
  intro e ks gs g hk hgs hS he
  have hgs' : mapDen (A := .long) (B := .prod (.arr .long) (.arr .long)) (fun k g => GQ B r uN k g) ks gs :=
    mapDen_imp hgs fun k hk' _ h => h.2 (hKE e ks he hk k hk')
  obtain ⟨hg1, cs, hcs, hg2⟩ := (SX_iff _ _ _).1 hS
  have hfb : mapDen (A := .long) (B := .prod (.arr .long) (.arr .long)) FB ks gs := mapDen_imp hgs' fun _ _ _ h => h.1
  have hch : mapDen CH gs cs := mapDen_imp hcs fun _ _ c ⟨L, hL, hE⟩ =>
    (((lamDen_iff _ _ _).1 hL).2 c).1 ((estR_iff L c).1 hE).1
  have hf : FB e g := (forest_unfold _ _ e g).2 ⟨ks, gs, hk, hfb, (SX_iff _ _ _).2 ⟨hg1, cs, hch, hg2⟩⟩
  obtain ⟨w, hw⟩ := tally_total hK hr hKE hP e g hf he
  obtain ⟨ks', vs, hk', hvs, hST⟩ := (forest_unfold _ _ e w).1 hw
  obtain rfl := hK _ _ _ hk hk'
  obtain ⟨⟨y, s, hy, hyu, -, -, hs, -, hw1⟩, ms, hms, -, hw2⟩ := (ST_iff r uN _ _).1 hST
  obtain ⟨h3, h4⟩ := greedy_list hr hgs' hcs hvs hms
  refine ⟨hf, w, hw, ?_, ?_⟩
  · rw [hg1]; exact (costI_cons r uN _ _ _).2 ⟨y, _, hy, hyu, h3, by rw [hw1, hs]⟩
  · rw [hg2, hw2]; exact h4

include hr hKE hP in
/-- **The greedy pair's better part is a best party** (law 43 pointwise), given the list `Lp` of `e`'s parties. -/
theorem gfoldBest_sem (e : Int64) (he : uE e) (g : Obj.El (.prod (.arr .long) (.arr .long)))
    (hg : Core.Rel.mu (forestStep (A := Obj.long) (lamDen B°) (SG r uN)) e g) (c : List Int64) (hc : PK r uN g c)
    (Lp : List (List Int64)) (hL : ∀ q, q ∈ Lp ↔ ∃ p, FB e p ∧ CH p q) : estR r uN Lp c := by
  have hK : ∀ e ks ks', lamDen (A := Obj.long) (B := Obj.long) B° e ks →
      lamDen (A := Obj.long) (B := Obj.long) B° e ks' → ks = ks' := fun _ _ _ h h' => lamDen_unique _ h h'
  obtain ⟨hf, w, hw, h1, h2⟩ := greedy_fold hr hKE hP e g hg he
  obtain ⟨hw1u, hw2u, hb, -⟩ := tally_best hK hr e w hw
  obtain ⟨hch, hcc⟩ := pick_cost hr h1 h2 hc
  have hn : uN (if w.2 < w.1 then w.1 else w.2) := by split <;> assumption
  refine (estR_iff Lp c).2 ⟨(hL c).2 ⟨g, hf, hch⟩, fun d hd => .inr ?_⟩
  obtain ⟨p', hp', hch'⟩ := (hL d).1 hd
  obtain ⟨b, hbu, hbc⟩ := hP _ _ _ he hp' hch'
  refine ⟨_, b, ⟨hn, hcc⟩, ⟨hbu, hbc⟩, Int64.le_iff_toInt_le.2 ?_⟩
  have hlt := @Int64.lt_iff_toInt_lt w.2 w.1
  rcases hch' with rfl | rfl
  · have := (hb p' hp').1 _ hbc; split <;> rename_i h
    · omega
    · have : ¬ w.2.toInt < w.1.toInt := fun h' => h (hlt.2 h'); omega
  · have := (hb p' hp').2 _ hbc; split <;> rename_i h
    · have := hlt.1 h; omega
    · omega

end Greedy

end Rel.Lang
