# MONOSTACK3 handoff
Done: ae4d7e2 generalises firstAbove/push/nxt/nxtSpec/stackNext over R (hyps: s simple, R ⊓ R° ≤ 𝟙,
⟨R, ⊤⟩ ≤ ⟨⊤, R⟩ ⊔ ⊤ ≫ ⟨𝟙, R°⟩), ltCotrans in Prog, guards in Test.MonoStackCall; gates green.
Left: nxtSpec as a calc (it still cites stackNext in one rel_step).
Specs that elaborate in Lean and the reader (add to MonoStack before nxtSpec; regenerate its #guard_msgs):
  def cand (R : I ⟶ I) : I × I.L ⟶ I.L := π₂ ≫ suffix ⊓ π₁ ≫ R ≫ («at» 0)°
  def firstIn (R : I ⟶ I) : I × I.L ⟶ I := (cand R ⊓ (suffix / cand R)°) ≫ «at» 0
  def nextIn (R : I ⟶ I) : I.L ⟶ I × I := suffix ≫ cons° ≫ ⟨π₁, firstIn R⟩
  def recs (R : I ⟶ I) : I.L ⟶ I.P := ⦇Λ ⊥, Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋ ⊓ π₁ ≫ R)⦈ʳ
Calc plan: nxt unfold; foldrUP with nil/cons equations of ⟨recs R, Λ (nextIn R)⟩ (cons = firstGt_iff content);
pairOutr + dom recs = 𝟙 (foldREntire, lamLongEntire); lamEps (Λ nextIn entire via lamBoundEntire + suffix_iff);
bridge ⟨⊤,𝟙⟩ ≫ flat(Λ(⊤≫dom s)≫elems≫L s≫nextIn R) = s°≫firstAbove R s≫s (reuse link).
Residue lemmas in NextGreater (import Rel.Lang.Laws.AopA7_7_TakeWhile for suffix_iff): FirstGt ↔ head of the longest
R-headed suffix (induction on ys, List.suffix_cons_iff); NextGt ↔ a suffix a :: ys with FirstGt ys a.
Anchors: NextGreater section Stack (firstGt_iff, stackFold, stackNext); Prog foldRCons/foldRPair; foldrUP.
