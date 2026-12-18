module

public import Rel.Lang.PreludeRows
public import Rel.Lang.DfnLaw
public import Rel.Run.Lang.Embed
public import Rel.Run.Lang.Expand
public import Rel.Lang.GenSound
public import Rel.Lang.ConvSpec
public import Rel.Lang.RowDen
public import Rel.Lang.Laws.Power
public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Den
public import Rel.Core.Allegory
public import Rel.Lang.Laws.Ecomp
public import Rel.Lang.Laws.EstMap
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.Laws.PermConv
public import Rel.Core.Fix
public import Rel.Core.Step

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

end Rel.Lang
