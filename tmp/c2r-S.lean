import Rel.RepCata
import Rel.Lang.Laws.Lambek

namespace Rel
open Rel.Kernel Rel.Verify

/-- The `c` children of `C` from child `a` on, in child order: row `a + j`, `B.dflt` past the last. -/
def Vals.rowsAt {B : Obj} {k : USize} (C : Vals B k) (a c : Nat) : List B.El :=
  (List.range c).map fun j => if h : a + j < k.toNat then ValsB.row C ⟨a + j, h⟩ else B.dflt

theorem Vals.rowsAt_add {B : Obj} {k : USize} (C : Vals B k) (a c d : Nat) :
    Vals.rowsAt C a (c + d) = Vals.rowsAt C a c ++ Vals.rowsAt C (a + c) d := by
  simp only [Vals.rowsAt, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro j _; simp [Nat.add_assoc]

theorem Lang.PF.rollGo_row {B : Obj} {k : USize} (C : Vals B k) (Bt : ValsB true B (k + 1))
    (wB : ValsB.WFOn Bt fun j => j.1 < k.toNat)
    (rB : ∀ (j : Fin (k + 1).toNat) (hj : j.1 < k.toNat), ValsB.row Bt j = ValsB.row C ⟨j.1, hj⟩)
    (h63 : k.toNat < 2 ^ 63) :
    {o b : Bool} → (G : Lang.PF Obj b) → {n : USize} → (ix : Enc) → (S : Lang.PF.Cols o G n) →
    {R : ValsB o (G.app fun _ => B) n} → Lang.PF.rollGo C Bt G ix S = .ok R → (P : Fin n.toNat → Prop) →
    (∀ i, P i → ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + G.Sh.2 (Lang.PF.row S i) ≤ k.toNat) →
    ∀ i, P i → ValsB.row R i = G.toEl (G.join (Lang.PF.row S i)
      (Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat (G.Sh.2 (Lang.PF.row S i)))
      (by simp [Vals.rowsAt]))
  | _, _, .one, _, _, _, _, h, _, _, _, _ => by
    simp only [Lang.PF.rollGo, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | _, _, .const _, _, _, _, _, h, _, _, _, _ => by
    simp only [Lang.PF.rollGo, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | false, _, .X _, n, ix, _, R, h, P, hP, i, hi => by
    simp only [Lang.PF.rollGo] at h
    obtain ⟨j, e, r⟩ := ValsB.gather_row C h i
    have hj : j.1 < k.toNat := by have := hP i hi; simp only [Lang.PF.Sh] at this; omega
    have hc : Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat 1 = [ValsB.row C j] := by
      simp [Vals.rowsAt, e, hj]
    rw [r]; simp only [Lang.PF.Sh, hc]; rfl
  | true, _, .X _, n, ix, _, R, h, P, hP, i, hi => by
    simp only [Lang.PF.rollGo] at h
    obtain ⟨j, e, r⟩ := ValsB.gather_row Bt h i
    have hj : j.1 < k.toNat := by have := hP i hi; simp only [Lang.PF.Sh] at this; omega
    have hc : Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat 1 = [ValsB.row C ⟨j.1, hj⟩] := by
      simp [Vals.rowsAt, e, hj]
    rw [r, rB j hj]; simp only [Lang.PF.Sh, hc]; rfl
  | _, _, .prod f g _, n, ix, x, R, h, P, hP, i, hi => by
    simp only [Lang.PF.rollGo, bind, Except.bind_eq_ok', pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨c, hc, a, ha, kk, hkk, ix₂, hix₂, r₁, h₁, r₂, h₂, h⟩ := h
    subst h
    obtain ⟨-, rc⟩ := Lang.PF.nX_spec x.1 hc
    obtain ⟨-, rk⟩ := colConst_get hkk
    obtain ⟨-, -, -, ra⟩ := colMap_raw ha
    obtain ⟨-, -, -, rm⟩ := colMap_raw hix₂ (hF := Or.inr (nulFree₂ (colMap_closed (by lockstep) ha).2.2
      (colConst_plain hkk).2))
    -- below `k`, the `min` with `k` keeps `ix + nX`: row `i`'s second factor starts after the first's children
    have hw₂ : ∀ i, P i → ((Enc.raw .i64 n ix₂)[i.1]?.getD 0).toNat =
        ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i) := fun i hi => by
      have hp := hP i hi
      simp only [Lang.PF.row] at hp
      have ea := ra i.1 i.2
      simp only [Op.eval, Except.ok.injEq, rc i] at ea
      have hs : ((Enc.raw .i64 n a)[i.1]?.getD 0).toNat =
          ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i) := by
        have e : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun m => by simp
        rw [← ea, UInt64.toNat_add, e]; omega
      have em := rm i.1 i.2
      rw [rk i.1 i.2, Op.eval_min (by omega) (by rw [USize.toNat_toUInt64]; omega)] at em
      rw [← Except.ok.inj em, if_neg (by rw [USize.toNat_toUInt64]; omega), hs]
    have i1 := Lang.PF.rollGo_row C Bt wB rB h63 f ix x.1 h₁ P (fun i hi => by
      have := hP i hi; simp only [Lang.PF.row] at this; omega) i hi
    have i2 := Lang.PF.rollGo_row C Bt wB rB h63 g ix₂ x.2 h₂ P (fun i hi => by
      have := hP i hi; simp only [Lang.PF.row] at this; rw [hw₂ i hi]; omega) i hi
    rw [hw₂ i hi] at i2
    have l1 := Vals.rowsAt_add C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat (f.Sh.2 (Lang.PF.row x.1 i))
      (g.Sh.2 (Lang.PF.row x.2 i))
    have hl : (Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat (f.Sh.2 (Lang.PF.row x.1 i))).length =
        f.Sh.2 (Lang.PF.row x.1 i) := by simp [Vals.rowsAt]
    simp only [ValsB.row, i1, i2, Lang.PF.row, Lang.PF.join, Lang.PF.toEl, l1, List.take_left' hl,
      List.drop_left' hl]
  | _, _, .sum f g _, n, ix, s, R, h, P, hP, i, hi => by
    rcases hv : scView _ s with ⟨hh, x⟩ | ⟨hh, tag, x, y⟩
    · -- a band at `F(1)`: `f` is `1`, `g` the atom, and the column is read as it is
      have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
        fun _ p => by cases p; rfl
      simp only [Lang.PF.rollGo, hv] at h
      obtain ⟨hf, hg⟩ := Obj.band_some hh
      cases g with
      | const A =>
        simp only [Lang.PF.app] at hg; subst hg
        cases f with
        | X => simp [Lang.PF.isX, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | one =>
          simp only [Lang.PF.isX, Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at h
          split at h
          · split at h
            · rename_i ht; subst ht; cases h
              have hr : Lang.PF.row s i = Lang.PF.optEl _ _ hh (x.get i) := by
                simp only [Lang.PF.row]; rw [hv]; rfl
              obtain hx | ⟨u, hx⟩ : x.get i = Option.none ∨ ∃ u, x.get i = some u := by
                cases x.get i <;> simp
              · have hr' : Lang.PF.row s i = .inl () := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
              · have hr' : Lang.PF.row s i = .inr u := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
            · cases h
          · cases h
        | const B =>
          simp only [Lang.PF.app] at hf; subst hf
          simp only [Lang.PF.isX, Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at h
          split at h
          · split at h
            · rename_i ht; subst ht; cases h
              have hr : Lang.PF.row s i = Lang.PF.optEl _ _ hh (x.get i) := by
                simp only [Lang.PF.row]; rw [hv]; rfl
              obtain hx | ⟨u, hx⟩ : x.get i = Option.none ∨ ∃ u, x.get i = some u := by
                cases x.get i <;> simp
              · have hr' : Lang.PF.row s i = .inl () := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
              · have hr' : Lang.PF.row s i = .inr u := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
            · cases h
          · cases h
        | sum _ _ _ => exact nomatch hf
        | prod _ _ _ => exact nomatch hf
      | one => exact nomatch hg
      | X => exact nomatch hg
      | sum _ _ _ => exact nomatch hg
      | prod _ _ _ => exact nomatch hg
    · simp only [Lang.PF.rollGo, hv, bind, Except.bind_eq_ok'] at h
      obtain ⟨kk, hkk, d, hd, td, htd, a₁, ha₁, r₁, h₁, a₂, ha₂, r₂, h₂, h⟩ := h
      obtain ⟨-, rk⟩ := colConst_get hkk
      obtain ⟨-, -, -, rd⟩ := colMap_raw hd
      obtain ⟨-, -, -, rt⟩ := colMap_raw htd
      obtain ⟨-, -, -, r1⟩ := colMap_raw ha₁
      obtain ⟨-, -, -, r2⟩ := colMap_raw ha₂
      -- `ix + tag·(k - ix)` and `k - tag·(k - ix)`: the summand the tag names reads at `ix`, the other at `k`
      have hw : ∀ j : Fin n.toNat, (Enc.raw .i64 n a₁)[j.1]?.getD 0 =
          (if tag.get j then k.toUInt64 else (Enc.raw .i64 n ix)[j.1]?.getD 0) ∧
          (Enc.raw .i64 n a₂)[j.1]?.getD 0 = (if tag.get j then (Enc.raw .i64 n ix)[j.1]?.getD 0 else k.toUInt64) := by
        -- `k - (k - w) = w` read as `(w + (k - w)) - (k - w)`, from the two cancellations both directions have
        have u : ∀ K W : UInt64, K - (K - W) = W := fun K W => by
          have e : W + (K - W) = K := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
          calc K - (K - W) = (W + (K - W)) - (K - W) := by rw [e]
            _ = W := UInt64.add_sub_cancel _ _
        intro j
        obtain ⟨b, hb, eb⟩ := Arr.get_u1 tag j
        have e1 := rd j.1 j.2
        have e2 := rt j.1 j.2
        have e3 := r1 j.1 j.2
        have e4 := r2 j.1 j.2
        simp only [Op.eval, Except.ok.injEq, rk j.1 j.2, hb, Option.getD_some, eb] at e1 e2 e3 e4
        rw [← e3, ← e4, ← e2, ← e1]
        cases tag.get j <;> simp only [if_true, if_false, Bool.false_eq_true, UInt64.mul_one, UInt64.mul_zero,
          UInt64.add_zero, UInt64.sub_zero, true_and, and_true] <;>
          exact ⟨by rw [UInt64.add_comm, UInt64.sub_add_cancel], u _ _⟩
      have hr : ∀ j, Lang.PF.row s j = if tag.get j then .inr (Lang.PF.row y j) else .inl (Lang.PF.row x j) := by
        intro j; simp only [Lang.PF.row, hv, sumRowOf]
      have hp := hP i hi
      rw [hr i] at hp
      obtain ⟨e1, e2⟩ := hw i
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [ValsB.row, ValsB.view_ofGen, sumRowOf]
        by_cases ht' : tag.get i = true
        · have ht : tag.get i = true := ht'
          have hri : Lang.PF.row s i = .inr (Lang.PF.row y i) := by rw [hr i, if_pos ht]
          simp only [ht, if_true, hri] at hp e2 ⊢
          have i2 := Lang.PF.rollGo_row C Bt wB rB h63 g a₂ y h₂ (fun j => P j ∧ tag.get j = true)
            (fun j ⟨hj, htj⟩ => by
              have := hP j hj; rw [hr j, htj] at this; rw [(hw j).2, htj]; simpa using this) i ⟨hi, ht⟩
          rw [e2] at i2
          simp only [i2, Lang.PF.join, Lang.PF.toEl] <;> rfl
        · have ht : tag.get i = false := by simpa using ht'
          have hri : Lang.PF.row s i = .inl (Lang.PF.row x i) := by rw [hr i, if_neg ht']
          simp only [ht, Bool.false_eq_true, if_false, hri] at hp e1 ⊢
          have i1 := Lang.PF.rollGo_row C Bt wB rB h63 f a₁ x h₁ (fun j => P j ∧ tag.get j = false)
            (fun j ⟨hj, htj⟩ => by
              have := hP j hj; rw [hr j, htj] at this; rw [(hw j).1, htj]; simpa using this) i ⟨hi, ht⟩
          rw [e1] at i1
          simp only [i1, Lang.PF.join, Lang.PF.toEl] <;> rfl
      · -- none at `F(1)` but a band at `F(B)`: `g = X`, `B = t`, `f` a unit; the column is the gathered children
        rename_i t hB
        have k' : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
          fun _ p => by cases p; rfl
        obtain ⟨hf1, hg1⟩ := Obj.band_some hB
        have hgen : t ≠ .general := by
          rintro rfl; rw [hf1, hg1] at hB; simp [Obj.band, QAtomicType.width] at hB
        cases g with
        | X =>
          simp only [Lang.PF.app] at hg1; subst hg1
          -- `f` is a unit: `1` or `const 1`; `X`, sums and products have no `.one` value at `F(B)`
          cases f <;> try (simp [Lang.PF.app] at hf1; done)
          all_goals try (simp only [Lang.PF.app] at hf1; subst hf1)
          all_goals
            split at h
            · rename_i b hab
              simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
              dsimp only [Lang.PF.app, ValsB.asOpt] at hab
              simp at hab
              subst hab
              simp only [Lang.PF.rollGo, ValsB.gather, ColB.gather] at h₂
              obtain ⟨j, ej, rj⟩ := Opt.gather_row Bt h₂ i
              simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf, rj]
              simp only [ValsB.WFOn, ColB.OwnedOn] at wB
              by_cases ht' : tag.get i = true
              · -- the tag names the child: row `ix[i] < k` of `Bt`, owned, so `C`'s row
                have hri : Lang.PF.row s i = .inr () := by rw [hr i, if_pos ht']
                rw [if_pos ht'] at e2
                have hp' : ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + 1 ≤ k.toNat := by
                  simpa [if_pos ht'] using hp
                have ej' : ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat = j.1 := by rw [← e2]; exact ej
                have hj : j.1 < k.toNat := by omega
                obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ((wB j).1 hj)
                have hrow := rB j hj
                simp only [ValsB.row, ColB.get, hu, Option.getD_some] at hrow
                have hc : Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat 1 =
                    [ValsB.row C ⟨j.1, hj⟩] := by simp [Vals.rowsAt, ej', hj]
                rw [hu]; simp only [hri]
                simp only [Lang.PF.Sh, Sum.elim_inr, hc]
                simp [Obj.optEl, k', Lang.PF.join, Lang.PF.toEl, hrow]
              · -- the tag names the unit: row `k` of `Bt`, the appended null
                have hri : Lang.PF.row s i = .inl (Lang.PF.row x i) := by rw [hr i, if_neg ht']
                rw [if_neg ht'] at e2
                have hj : ¬ j.1 < k.toNat := by rw [← ej, e2, USize.toNat_toUInt64]; omega
                have hnull := (wB j).2 hj
                rw [Opt.filler_ne hgen] at hnull
                rw [hnull]; simp only [hri]
                simp [Obj.optEl, k', Lang.PF.join, Lang.PF.toEl]
            · simp [throw, throwThe, MonadExceptOf.throw] at h
        | const A =>
          simp only [Lang.PF.app] at hg1; subst hg1
          exfalso
          cases f with
          | X => simp only [Lang.PF.app] at hf1 hh hB; subst hf1; rw [hh] at hB; cases hB
          | one => simp only [Lang.PF.app] at hh hB; rw [hh] at hB; cases hB
          | const A => simp only [Lang.PF.app] at hf1 hh hB; subst hf1; rw [hh] at hB; cases hB
          | sum _ _ _ => simp [Lang.PF.app] at hf1
          | prod _ _ _ => simp [Lang.PF.app] at hf1
        | one => simp [Lang.PF.app] at hg1
        | sum _ _ _ => simp [Lang.PF.app] at hg1
        | prod _ _ _ => simp [Lang.PF.app] at hg1

end Rel
