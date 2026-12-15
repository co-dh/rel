module

public import Rel.Core.Relator
public import Rel.Core.Allegory

@[expose] public section

/-! # The power relator on types (B&dM §5.4)

`P(R)` is `DivisionAllegory.powerRel` at `Core.Rel`'s membership `∈`; each relator law is the class law at `RelObj`. -/

namespace Rel.Core

/-- The power relator `P` on types (B&dM §5.4): `F(α) = Set α`, `F(R)` Egli–Milner. `map_id`, `map_comp` are
    `PowerAllegory`'s `powerRel_id`, `powerRel_comp` (through `Tabular`); `map_mono`, `map_recip` hold at any membership
    (`DivisionAllegory`). -/
def Relator.power : Relator (O := Type) where
  F α := Set α
  map {α β} R :=
    DivisionAllegory.powerRel (C := RelObj) (PowerAllegory.mem (RelObj.of α)) (PowerAllegory.mem (RelObj.of β)) R
  map_mono h := DivisionAllegory.powerRel_mono (C := RelObj) h
  map_id α := PowerAllegory.powerRel_id (C := RelObj) (X := .of α)
  map_comp R S := PowerAllegory.powerRel_comp (C := RelObj) (X := .of _) (Y := .of _) (Z := .of _) R S
  map_recip R := DivisionAllegory.powerRel_recip (C := RelObj) R

end Rel.Core
