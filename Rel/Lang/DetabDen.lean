module public import Rel.Programs.Detab
 public meta import Rel.Programs.Detab public meta import Rel.Lang.Laws.Prog @[expose] public section

/-! The column arithmetic of `Programs.Detab` (B&dM §10.2 p.251), pointwise on the `Int64` columns of the bounded
    `Col` (owner decision M: 0…24): the bridge facts the calc rows of `Rel/Programs/Aop/A10_2_Detab.lean` cite, which
    a `rel_module` cannot prove. The invariant of `⟨tbc, col⟩` is `cor (leq Col.U)`: held blanks ≤ column. -/

namespace Rel.Programs.Detab
open Rel Rel.Prog Rel.Prelude

/-- `succ` on the universe `lo…hi` of `Int64` is `+1` with both ends inside: `lo` above the null word keeps `a` off it,
    and `succStep` has no successor of the largest word. -/
theorem succRange {lo hi : Int} (hlo : -9223372036854775808 < lo) (a b : Int64) :
    succ (range lo hi) a b ↔ lo ≤ a.toInt ∧ a.toInt + 1 ≤ hi ∧ b.toInt = a.toInt + 1 := by
  have hnul : (Alg.nul : Int64).toInt = -9223372036854775808 := rfl
  have hs := fun (h1 : lo ≤ a.toInt) => Lang.succStep_toInt (u := a) (fun h => by rw [h, hnul] at h1; omega) b
  simp only [succ, range, Core.Rel.corefl, Relation.Comp]
  constructor
  · rintro ⟨a', ⟨rfl, h1, h2⟩, v, h, rfl, h3, h4⟩
    have := (hs h1).1 h; omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, ⟨rfl, h1, by omega⟩, b, (hs h1).2 h3, rfl, by omega, by omega⟩

/-- the constant 0 is simple -/
@[rel law] theorem zSimple {A : Obj} : (z : A ⟶ Col)° ≫ z ≤ 𝟙 := by
  rintro a b ⟨c, h1, h2⟩
  simp_all [z, lit, Singleton.singleton, Relation.Comp]

/-- the constant 0 is entire -/
@[rel law] theorem zEntire {A : Obj} : 𝟙 ≤ (z : A ⟶ Col) ≫ z° := by
  rintro a b rfl
  simp [z, lit, Singleton.singleton, Relation.Comp]

/-- `tc`'s column is `count`'s: `c + 1`, or 0 after a newline. -/
@[rel law] theorem tcCount : tc ≫ π₂ ≤ (π₂ × 𝟙) ≫ count := by
  rintro ⟨⟨t, c⟩, a⟩ r h
  have hs := succRange (lo := 0) (hi := 24) (by omega)
  simp [tc, Detab.h, k, count, z, dom, Col.U, Ch.U, bl, nl, π₁, π₂, pair, prod, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph, lit, Singleton.singleton, Relation.Comp, Function.flip_def, hs] at h ⊢
  simp [range, Core.Rel.corefl] at h ⊢
  rcases h with ⟨_, ((⟨⟨rfl, -⟩, -, h⟩ | ⟨⟨rfl, -⟩, -, h⟩) | ⟨rfl, -, rfl⟩) | ⟨⟨⟨ha, -⟩, hn⟩, -, h⟩⟩
  · exact .inr (And.intro (by decide) h)
  · exact .inr (And.intro (by decide) h)
  · exact .inl (And.intro rfl rfl)
  · exact .inr (And.intro (And.intro ha hn) h)

/-- `h` is a test: it relates a state only to itself, and only one whose character is a blank. -/
theorem hCorefl (p q : ((Col × Col) × Ch).El) : Detab.h p q ↔ q = p ∧ Detab.h p p := by
  constructor
  · intro hq
    obtain rfl : p = q := (inf_le_left.trans (domLeId _) : Detab.h ≤ 𝟙) p q hq
    exact And.intro rfl hq
  · rintro ⟨rfl, hq⟩; exact hq

theorem hBL (p : ((Col × Col) × Ch).El) (hp : Detab.h p p) : p.2 = Ch.BL := by
  have := (inf_le_left : Detab.h ≤ dom (π₂ ≫ bl)) p p hp
  simp [dom, bl, π₂, Core.Rel.graph, lit, Singleton.singleton, Relation.Comp, Function.flip_def] at this
  exact this

/-- `tc` is simple: its four guards are disjoint and each arm is a function. -/
@[rel law] theorem tcSimple : tc° ≫ tc ≤ 𝟙 := by
  rintro ⟨r1, r2⟩ ⟨s1, s2⟩ ⟨⟨⟨t, c⟩, a⟩, h1, h2⟩
  have hs := succRange (lo := 0) (hi := 24) (by omega)
  obtain ⟨H, hH, hHB⟩ : ∃ H : ((Col × Col) × Ch).El → Prop, (∀ p q, Detab.h p q ↔ q = p ∧ H p) ∧
      ∀ p, H p → p.2 = Ch.BL := ⟨_, hCorefl, hBL⟩
  simp [tc, k, z, dom, Col.U, Ch.U, bl, nl, π₁, π₂, pair, Core.Rel.rpair, Core.Rel.graph, lit, Singleton.singleton, Relation.Comp, Function.flip_def, hs, hH] at *
  simp [range, Core.Rel.corefl] at *
  have hBN : Ch.BL ≠ Ch.NL := by decide
  rcases h1 with ((h1 | h1) | h1) | h1 <;> rcases h2 with ((h2 | h2) | h2) | h2 <;>
    first
    | (simp only [← Int64.toInt_inj, Int64.toInt_zero] at *; omega)
    | (exfalso; have := hHB _ _ _ h1.1; simp_all)
    | (exfalso; have := hHB _ _ _ h2.1; simp_all)
    | (exfalso; simp_all)

/-- the seed `(0, 0)` is inside the invariant -/
@[rel law] theorem zInv : (z : Obj.one ⟶ Col) ≤ ⟨z, z⟩ ≫ cor (leq Col.U) ≫ π₂ := by
  rintro u r h
  have hs := succRange (lo := 0) (hi := 24) (by omega)
  simp [z, Col.U, π₂, pair, Core.Rel.rpair, Core.Rel.graph, lit, Singleton.singleton, Relation.Comp, hs] at *
  simp [range] at *
  simp [cor, leq, Lang.ordRelDen, Lang.leAt, dom, Relation.Comp, π₁, π₂, Core.Rel.graph, Core.Rel.corefl, Function.flip_def] at *
  subst h; decide

/-- on the invariant's states `count`'s column is `tc`'s, and `tc` keeps the invariant: held blanks grow with the
    column, or reset to 0. -/
@[rel law] theorem countInv : ((cor (leq Col.U) ≫ π₂) × 𝟙) ≫ count ≤ tc ≫ cor (leq Col.U) ≫ π₂ := by
  rintro ⟨⟨t, c⟩, a⟩ r h
  have hs := succRange (lo := 0) (hi := 24) (by omega)
  obtain ⟨H, hH, hHB⟩ : ∃ H : ((Col × Col) × Ch).El → Prop, (∀ p q, Detab.h p q ↔ q = p ∧ H p) ∧
      ∀ p, H p → p.2 = Ch.BL := ⟨_, hCorefl, hBL⟩
  simp [tc, k, count, z, dom, Col.U, Ch.U, bl, nl, π₁, π₂, pair, prod, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph, lit, Singleton.singleton, Relation.Comp, Function.flip_def, hs, hH] at *
  simp [range, Core.Rel.corefl] at *
  simp [cor, leq, Lang.ordRelDen, Lang.leAt, dom, Relation.Comp, π₁, π₂, Core.Rel.graph, Core.Rel.corefl, Function.flip_def] at *
  obtain ⟨⟨⟨ht0, ht24⟩, htc, -, hc24⟩, h⟩ := h
  rw [Int64.le_iff_toInt_le] at htc
  rcases h with ⟨rfl, rfl⟩ | ⟨⟨ha, hn⟩, hc0, hc24, hr⟩
  · exact Exists.intro 0 (And.intro (.inl (.inr (And.intro rfl (And.intro rfl rfl)))) (by decide))
  · by_cases hB : a = Ch.BL
    · subst hB
      by_cases hh : H ((t, c), Ch.BL)
      · refine Exists.intro (t + 1) (And.intro (.inl (.inl (.inl (And.intro hh ?_)))) ?_) <;>
          simp [Int64.le_iff_toInt_le, Int64.toInt_add, Int.bmod] <;> split <;> omega
      · refine Exists.intro 0 (And.intro (.inl (.inl (.inr (And.intro (And.intro rfl hh) ?_)))) ?_) <;>
          simp [Int64.le_iff_toInt_le] <;> omega
    · refine Exists.intro 0 (And.intro (.inr (And.intro (And.intro (And.intro ha hB) hn) ?_)) ?_) <;>
        simp [Int64.le_iff_toInt_le] <;> omega

end Rel.Programs.Detab
