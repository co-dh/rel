import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA7_5_Van

/-! # Laws of freyd §7.5 `AOP/A7_5_Van.lean`, in Rel (laws: `Rel/Lang/Laws/AopA7_5_Van.lean`)

A segment is a list `[α]` and a schedule a list of segments `[[α]]`. `new ≜ (τ×𝟙) cons` is B&dM p.185's `(wrap×𝟙) cons`.
The orders `R`, `H` of the book are parameters `R`, `H : α ⟶ α` where the proof reads nothing of them (stronger form,
`R = length ≤ length°` and `H = at(0) prefix° at(0)° ∪ nil° nil` are instances), and `R;H ≜ R ∩ (R° ⇒ H)` is written out. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA7_5_Van where
    new : A×[[A]] ⟶ [[A]] ≜ (τ elems×𝟙) cons
    -- Freyd.Alg.RelSet.Van.new_eq_cons, 07-optimisation.typ:1889
    theorem newEqCons(R : [[A]] ⟶ [[A]]) : (𝟙×R) new = (τ elems×R) cons by Rel.Lang.Tm.new_eq_cons_den
    -- `τ elems` is `graph (fun a => [a])` and `cons` is `graph (fun p => p.1 :: p.2)`, as `new`'s body spells them
    lean theorem newEqCons' {A : Obj} (R : _root_.Rel (Obj.arr (Obj.arr A)).El (Obj.arr (Obj.arr A)).El) :
        Core.Rel.rprodMap (𝟙 A.El) R ≫ new = Core.Rel.rprodMap (Core.Rel.graph fun a : A.El => [a]) R ≫
          Core.Rel.graph (fun p : List A.El × List (List A.El) => p.1 :: p.2) :=
      Core.Rel.ext fun x _ => ⟨fun ⟨_, ⟨e, h⟩, p, ⟨⟨_, rfl, e1⟩, e2⟩, e3⟩ => ⟨p, ⟨e1.trans (congrArg (fun a => [a]) e.symm), e2 ▸ h⟩, e3⟩,
        fun ⟨p, ⟨e1, h⟩, e3⟩ => ⟨(x.1, p.2), ⟨rfl, h⟩, p, ⟨⟨_, rfl, e1⟩, rfl⟩, e3⟩⟩
    -- Freyd.Alg.RelSet.Van.cons_mono_R, 07-optimisation.typ:1896. Stronger form: `R = ℓ O ℓ°` for a map `ℓ` and an entire
    -- `O`-monotone `u` with `cons ℓ = π₂ ℓ u`; the book's `R = length ≤ length°` is `ℓ = length`, `u = succ`, `O = ≤`
    -- (`length°` has no universe at `[[α]]`, so `R` itself cannot be written)
    theorem consMonoR(ℓ : [[A]] ⟶ C, O : C ⟶ C, u : C ⟶ C) if π₂ ℓ u ⊑ cons ℓ, cons ℓ ⊑ π₂ ℓ u, (u° O) u ⊑ O, dom(u) = 𝟙, dom(ℓ) = 𝟙, ℓ° ℓ ⊑ 𝟙 then (𝟙×(ℓ O ℓ°)) cons ⊑ cons (ℓ O ℓ°) by Rel.Lang.Tm.cons_mono_r_den
    -- any `K` for `cons`: the proof reads only `K ℓ = π₂ ℓ u`
    lean theorem consMonoR' {V L G : Obj} (K : _root_.Rel (V.prod L).El L.El) (l : _root_.Rel L.El G.El) (O u : _root_.Rel G.El G.El)
        (ha : Core.Rel.graph Prod.snd ≫ l ≫ u ≤ K ≫ l) (hb' : K ≫ l ≤ Core.Rel.graph Prod.snd ≫ l ≫ u)
        (hb : u° ≫ O ≫ u ≤ O) (hu : dom u = 𝟙 G.El) (hl : dom l = 𝟙 L.El) (hs : l° ≫ l ≤ 𝟙 G.El) :
        Core.Rel.rprodMap (𝟙 V.El) (l ≫ O ≫ l°) ≫ K ≤ K ≫ l ≫ O ≫ l° := by
      rintro ⟨s, x⟩ w ⟨⟨s', y⟩, ⟨hs', m, hm, n, hO, hy⟩, hK⟩
      subst hs'
      obtain ⟨⟨_, m'⟩, ⟨_, hu1⟩, _⟩ : dom u m m := by rw [hu]
      obtain ⟨⟨_, v⟩, ⟨_, hlw⟩, _⟩ : dom l w w := by rw [hl]
      obtain ⟨c, hKc, hlc⟩ := ha (s, x) m' ⟨x, rfl, m, hm, hu1⟩
      obtain ⟨_, rfl, g, hyg, hug⟩ := hb' (s, y) v ⟨w, hK, hlw⟩
      obtain rfl := hs g n ⟨_, hyg, hy⟩
      exact ⟨c, hKc, m', hlc, v, hb m' v ⟨m, hu1, g, hO, hug⟩, hlw⟩
    -- Freyd.Alg.RelSet.Van.RH_le_R, 07-optimisation.typ:1942 (R;H ≜ R ∩ (R° ⇒ H))
    theorem rhLeR(R : A ⟶ A, H : A ⟶ A) : (R ∩ (R° ⇒ H)) ⊑ R by Rel.Lang.Tm.rh_le_r_den
    -- `«⇒»`'s first argument `U` is the universe of the complement `∼R = (⊤ U) − R`; both laws hold at every `U`
    lean theorem rhLeR' {A : Obj} (U R H : _root_.Rel A.El A.El) : R ⊓ «⇒» U R° H ≤ R := inf_le_left
    -- Freyd.Alg.RelSet.Van.inter_le_RH, 07-optimisation.typ:1952
    theorem interLeRH(R : A ⟶ A, H : A ⟶ A) : (R ∩ H) ⊑ (R ∩ (R° ⇒ H)) by Rel.Lang.Tm.inter_le_rh_den
    lean theorem interLeRH' {A : Obj} (U R H : _root_.Rel A.El A.El) : R ⊓ H ≤ R ⊓ «⇒» U R° H :=
      inf_le_inf_left R le_sup_right

    -- Freyd.Alg.RelSet.Van.van_7_18, 07-optimisation.typ:1920. Stronger form: any `T` for the book's `⊤` (the proof reads nothing of it); `H = at(0) prefix° at(0)° ∪ nil° nil` written out
    theorem van718(T : [[A]] ⟶ [[A]]) : (𝟙×T) new ⊑ new (at(0) prefix° at(0)° ∪ (nil° nil)) by Rel.Lang.Tm.van718_den

-- not ported: RH_eq (07-optimisation.typ:1745): `R;H` is written R ∩ (R° ⇒ H) here, so the equation is a syntactic identity
-- not ported: new_eq (07-optimisation.typ:1806): `new` is defined as `(τ×𝟙) cons`, so `new = (τ×𝟙) cons` is a syntactic identity
-- not ported: glue_eq (07-optimisation.typ:1811): `glue` would be defined as the book's `(𝟙×cons°) assocl (cons×𝟙) cons`, so the equation is a syntactic identity
-- not ported: RH_eq_strict (1749): `|R| ≜ R ∩ ¬R°` needs `R` a total preorder (`length ≤ length°`), which cannot be written at `[[α]]`
-- not ported: R_eq (1687): `graph` of a Lean function `clen`; `length°` has no universe at `[[α]]`
-- not ported: partition_cata (1721): `partition` is `cconcat° ∩ allNonempty`, a host function on `ConsList`, and the fold-uniqueness proof needs list-level `cat°` reasoning
-- not ported: old_eq (1816), prog_le_greedy (2043), secure_bmax (1767), secure_prefix (1761), van_7_14 (1876), van_7_19 (1961), van_7_20 (1962), van_7_21 (1963), van_mono (1956), van_mono_new (1915), van_strict_old (2015): class parameters `[Amount A] [Van]` (a host `Int` amount and capacity); the prelude has no minus, max or signed object, so `ceiling`, `floor`, `secure` cannot be defined
-- not ported: run_glue (2057), run_new (2061), run_offers (2053), run_van (2050): `#eval`-style checks of the program on host `List`/`Nat` data, no relation statement
-- not ported: van_fusion_cond (1826), van_laws (2034), van_spec (1732): element quantifier over the transactions plus `secure`, which cannot be defined (see above)

end Rel.Programs
