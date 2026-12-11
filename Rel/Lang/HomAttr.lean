module

public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp

/-! `rel_hom`: a Hom word (`Rel.Lang.Hom`), each printed definition (`Embed.LeanOut`) and each bridge
    (`Rel.Lang.PreludeBridge`) read as its den term, with the reassociation `denSimp` applies (`DenMemo.new`): with
    `rel_den` it brings a printed statement to the normal form its certified `X.rel` is stated in, so every printed
    theorem is `simpa only [rel_den, rel_hom] using X.rel`. -/

register_simp_attr rel_hom
