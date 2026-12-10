import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopS2_10

/-! # Allegory laws of freyd §2.10 (`Freyd/S2_10.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. Premises `Entire R`, `Simple f` are `dom(R) = 𝟙`, `f°f ⊑ 𝟙`
(`Rel/Lang/Laws/AopS2_10.lean`). -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopS2_10 where
    theorem recipInter(R : A ⟶ B, S : A ⟶ B) : (R ∩ S)° = R° ∩ S° by Rel.Lang.Tm.recip_inter_den  -- Freyd.Alg.Allegory.recip_inter, 00-laws.typ:20
    theorem recipMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then R° ⊑ S° by Rel.Lang.Tm.recip_mono_den  -- Freyd.Alg.recip_mono, 00-laws.typ:240
    theorem domInter(R : A ⟶ B, S : A ⟶ B) : dom(R ∩ S) = 𝟙 ∩ (S R°) by Rel.Lang.Tm.dom_inter_den  -- Freyd.Alg.dom_inter, 00-laws.typ:267
    lean theorem domCompLe' {A B C : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El C.El) : Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° ≤ Eq ⊓ R0 ≫ R0° := calc
        (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° : _root_.Rel A.El A.El)
        _ ≤ (Eq ⊓ R0 ≫ R0° : _root_.Rel A.El A.El) := by rel_step [] (domComp.rel (A := A) (B := B) (C := C) R0 R1)
    -- Freyd.Alg.entire_comp, 00-laws.typ:275
    lean theorem entireComp' {A B C : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El C.El) (h1 : Eq ⊓ R0 ≫ R0° = Eq) (h2 : Eq ⊓ R1 ≫ R1° = Eq) : Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° = Eq := calc
        (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° : _root_.Rel A.El A.El)
        _ = (@pull.rel A B R0 (Eq ⊓ R1 ≫ R1°) : _root_.Rel A.El A.El) := by rel_step [] (domCompDom.rel (A := A) (B := B) (C := C) R0 R1)
        _ = (Eq ⊓ R0 ≫ R0° : _root_.Rel A.El A.El) := by rel_step [pull] h2
        _ = (Eq ⊓ R0 ≫ R0° : _root_.Rel A.El A.El) := by rel_step [] (idComm.rel (A := A) (B := B) R0)
        _ = (Eq : _root_.Rel A.El A.El) := by rel_step [] h1
    -- Freyd.Alg.entire_of_comp_entire, 00-laws.typ:280
    lean theorem entireOfCompEntire' {A B C : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El C.El) (h1 : Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° = Eq) : Eq ⊓ R0 ≫ R0° = Eq := calc
        (Eq ⊓ R0 ≫ R0° : _root_.Rel A.El A.El)
        _ = (Eq ⊓ R0 ≫ R0° ⊓ Eq : _root_.Rel A.El A.El) := by rel_step [] (meetOfLe.rel (A := A) (B := A) (Eq ⊓ R0 ≫ R0°) (Eq) (by rel_step [] (domLeId.rel (A := A) (B := B) R0)))
        _ = (Eq ⊓ R0 ≫ R0° ⊓ (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0°) : _root_.Rel A.El A.El) := by rel_step [] h1
        _ = (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° ⊓ (Eq ⊓ R0 ≫ R0°) : _root_.Rel A.El A.El) := by rel_step [] (meetComm.rel (A := A) (B := A) (Eq ⊓ R0 ≫ R0°) (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0°))
        _ = (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° : _root_.Rel A.El A.El) := by rel_step [] (meetOfLe.rel (A := A) (B := A) (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0°) (Eq ⊓ R0 ≫ R0°) (by rel_step [] (domCompLe' (A := A) (B := B) (C := C) R0 R1)))
        _ = (Eq : _root_.Rel A.El A.El) := by rel_step [] h1
    -- Freyd.Alg.simple_comp, 00-laws.typ:276
    lean theorem simpleComp' {A B C : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El C.El) (h1 : R0° ≫ R0 ≤ Eq) (h2 : R1° ≫ R1 ≤ Eq) : R1° ≫ R0° ≫ R0 ≫ R1 ≤ Eq := calc
        (R1° ≫ R0° ≫ R0 ≫ R1 : _root_.Rel C.El C.El)
        _ = (R1° ≫ R0° ≫ R0 ≫ R1 : _root_.Rel C.El C.El) := by rel_step [] (idComm.rel (A := C) (B := C) (R1° ≫ R0° ≫ R0 ≫ R1))
        _ ≤ (R1° ≫ R1 : _root_.Rel C.El C.El) := by rel_step [] h1
        _ = (R1° ≫ R1 : _root_.Rel C.El C.El) := by rel_step [] (idComm.rel (A := C) (B := C) (R1° ≫ R1))
        _ ≤ (Eq : _root_.Rel C.El C.El) := by rel_step [] h2
    -- only the entire half of `Map f` is used, so the premise is `dom(f) = 𝟙`
    -- Freyd.Alg.map_entire_le, 00-laws.typ:75
    lean theorem mapEntireLe' {A B : Obj} (R0 : _root_.Rel A.El B.El) (h1 : Eq ⊓ R0 ≫ R0° = Eq) : Eq ≤ R0 ≫ R0° := calc
        (Eq : _root_.Rel A.El A.El)
        _ = (Eq ⊓ R0 ≫ R0° : _root_.Rel A.El A.El) := by rel_step [] h1
        _ ≤ (R0 ≫ R0° : _root_.Rel A.El A.El) := by rel_step [] (domLeRecip.rel (A := A) (B := B) R0)
    theorem eqOfLeEntireSimple(X : A ⟶ B, Y : A ⟶ B) if dom(X) = 𝟙, Y°Y ⊑ 𝟙, X ⊑ Y then X = Y by Rel.Lang.Tm.eq_of_le_entire_simple_den  -- Freyd.Alg.eq_of_le_entire_simple, 07-optimisation.typ:679

    lean theorem recipInter' {α β : Type} (R S : _root_.Rel α β) : (R ⊓ S)° = R° ⊓ S° := Core.Rel.ext fun _ _ => Iff.rfl
    lean theorem recipMono' {α β : Type} (R S : _root_.Rel α β) (h : R ≤ S) : R° ≤ S° := Core.Rel.recip_mono h
    lean theorem domInter' {A B : Obj} (R S : _root_.Rel A.El B.El) : dom (R ⊓ S) = 𝟙 A.El ⊓ (S ≫ R°) := by
      rw [domDef']
      exact Core.Rel.ext fun a a' => and_congr_right fun e => by
        subst e
        exact ⟨fun ⟨b, ⟨_, hs⟩, hr, _⟩ => ⟨b, hs, hr⟩, fun ⟨b, hs, hr⟩ => ⟨b, ⟨hr, hs⟩, hr, hs⟩⟩
    lean theorem eqOfLeEntireSimple' {A B : Obj} (X Y : _root_.Rel A.El B.El) (hX : dom X = 𝟙 A.El)
        (hY : Y° ≫ Y ≤ 𝟙 B.El) (h : X ≤ Y) : X = Y :=
      le_antisymm h fun a b hy => by
        obtain ⟨⟨_, b'⟩, ⟨_, hb'⟩, _⟩ : dom X a a := by rw [hX]
        exact (hY _ _ ⟨a, h _ _ hb', hy⟩) ▸ hb'

-- not ported: recipId (Freyd.Alg.recip_id): the elaborator reduces `𝟙°` to `𝟙` (`Elab.convs`), so the statement is `𝟙 = 𝟙`, a syntactic identity
-- not ported: mapComp (map_comp): `Map (f ≫ g)` concludes entire ∧ simple, and a theorem here states one relation law; it is `entire_comp` with `simple_comp`

end Rel.Programs
