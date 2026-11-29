import Rel.Programs.Cylinder
open Rel.Lang Lean Elab Command Meta

/-- `#mk n c`: the def `n σ := L`, `L` the left term of the `le` the proof `c : ∀ σ ρ, le (den ρ L) _` states. -/
elab "#mk " n:ident c:ident : command => liftTermElabM do
  let ci ← getConstInfo c.getId
  forallTelescope ci.type fun xs body => do
    let L := body.appFn!.appArg!.appArg!
    let v ← mkLambdaFVars #[xs[0]!] L
    let ty ← inferType v
    addDecl (Declaration.defnDecl (mkDefinitionValEx n.getId [] ty v .opaque .safe []))

#mk lt Rel.Programs.cylinder.proof.probeL
abbrev T := (A : Rel.Obj) × (B : Rel.Obj) × Tm A B
def L1 : T → T | ⟨_, _, .comp p _⟩ => ⟨_, _, p⟩ | t => t
def R1 : T → T | ⟨_, _, .comp _ q⟩ => ⟨_, _, q⟩ | t => t
set_option maxHeartbeats 30000
example (σ) : ∃ (B : Rel.Obj), R1 ⟨_, _, lt σ⟩ = ⟨_, _, Tm.est (pairTest (Tm.var 0 : Tm B B))⟩ := ⟨_, rfl⟩
example (σ) : ∃ (B : Rel.Obj), L1 ⟨_, _, lt σ⟩ = ⟨_, _, Tm.powerTm (Tm.est (pairTest (Tm.var 0 : Tm B B)))⟩ := ⟨_, rfl⟩
set_option pp.proofs false in
#reduce (L1 ⟨_, _, lt []⟩)
