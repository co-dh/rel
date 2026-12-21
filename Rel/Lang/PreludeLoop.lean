module

public import Rel.Lang.PreludeRows









@[expose] public section

/-! `loop(T : χ×υ ⟶ χ) : χ×[υ] ⟶ χ ≜ foldI(⟨𝟙,𝟙⟩, ⟨π₁π₁, ⟨π₁π₂,π₂⟩T⟩)` (`Programs/Prelude.lean`) means the row
    `loop`'s `rowDens` term `loopDen` (B10b): the definition's term is `foldI` of the key as the start and the step
    keeping the key. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

theorem Prim.den_loopRow {X Y : Obj} (T : _root_.Rel (Obj.El (.prod X Y)) (Obj.El X)) :
    Prim.den (rowOf "loop") (.prod X (.arr Y)) X [⟨.prod X Y, X, T⟩] = loopDen T := by
  have hs : (rowOf "loop").sig = ([((.prod (.var {} "X") (.var {} "Y"), .var {} "X"), some false)],
      .prod (.var {} "X") (.list (.var {} "Y")), .var {} "X") := rfl
  have ho : (rowOf "loop").objs (.prod X (.arr Y)) X [(.prod X Y, X)] = some [X, Y] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "loop").sym) = some ⟨RowCode.loop, fun σ =>
      Sem.one (X := .prod (σ₁ σ) (σ₂ σ)) (Y := σ₁ σ) loopDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩


/-- `foldI` given `e`, `S` means `foldIDen e S` (`rowDens`'s `Sem.two`). -/
theorem Prim.den_foldIRow {I A B : Obj} (Te : _root_.Rel (Obj.El I) (Obj.El (.prod B B)))
    (TS : _root_.Rel (Obj.El (.prod (.prod I B) A)) (Obj.El (.prod I B))) :
    Prim.den foldIRow (.prod I (.arr A)) B [⟨I, .prod B B, Te⟩, ⟨.prod (.prod I B) A, .prod I B, TS⟩] =
      foldIDen Te TS := by
  have ho : foldIRow.objs (.prod I (.arr A)) B [(I, .prod B B), (.prod (.prod I B) A, .prod I B)] =
      some [I, B, A] := by
    simp [Prim.objs, Prim.vars, foldIRow, Option.orElse, OExp.unify, OExp.vars,
      List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == foldIRow.sym) = some ⟨RowCode.foldI, fun σ => Sem.two (X := σ₁ σ)
      (Y := .prod (σ₂ σ) (σ₂ σ)) (X₂ := .prod (.prod (σ₁ σ) (σ₂ σ)) (σ.getD 2 .long)) (Y₂ := .prod (σ₁ σ) (σ₂ σ))
      foldIDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (by repeat' constructor)]
  simp only [Sem.two]; exact dif_pos (by repeat' constructor)

end Rel.Lang
