# GEN-J16 handoff

Done:
- item 2 (7fa01d0): tardyLaws without hT/hHd (lamSnagRecipDom, lamBagifyRecipDom in Rel/Lang/PreludeLeanDen.lean).
- item 1: Core greedy_upper_context / greedy_prefixed_context / greedy_context carry a coreflexive T°-closed D
  (Rel/Core/Initial.lean, unfold_choice_corefl_le; Allegory.le_comp_corefl); greedy is its D = 𝟙 case.
  Prog.greedySnocContext takes P (hP1, hP, guarded hp); sectId gives F(𝟙) = 𝟙. tardyLaws at P = 𝟙.
  entabLaws restated over greedySnocContext at R ⊔ 𝟙 with invariant P (no hR1, guarded hp, hc on Q ⊓ T°T).

Left (program instance at Rel.Programs.Detab): V, expand, T = [nil, expand]° undefined in Detab.lean; hH (detab_cata)
unported; P = texts of length ≤ 24 and its hP, hp not stated at the program.

Gates: noreduce listban pointfree axioms exit 0.
