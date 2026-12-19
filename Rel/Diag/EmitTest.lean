module

public import Rel.Diag.Emit
public meta import Rel.Diag.Emit

@[expose] public section

open Rel.Lang Rel.Diag

-- freyd's `Freyd.Alg.comp_le_relCata.step_1.lhs`: two armless, legless beads `⦇R⦈` at `C` and `S` at `D`, no lanes
def step1 : Diagram :=
  { lanes := #[], top := #[], bot := #[], otop := .base "T", obot := .base "D",
    rows := #[{ shape := .text "⦇R⦈", arms := #[], legs := #[], obj := "C", src := ⟨#[], .base "C"⟩, tgt := ⟨#[], .base "C"⟩ },
              { shape := .text "S", arms := #[], legs := #[], obj := "D", src := ⟨#[], .base "C"⟩, tgt := ⟨#[], .base "C"⟩ }] }

#guard match panelCode step1 none with
  | .ok s => s == "dpanel(3.3, 3.73, 1.88,\n  (),\n  ((2.2, raw(\"⦇R⦈\")), (1.1, raw(\"S\"))),\n  ((1.88, raw(\"T\")),),\n  \
      ((1.88, raw(\"D\")),),\n  obj: ((2.2, raw(\"C\")), (1.1, raw(\"D\"))))"
  | .error _ => false

