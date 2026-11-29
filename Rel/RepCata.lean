module

public import Rel.Run.Cata
public import Rel.RepPack

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.cataRounds` (`Rel/Run/Cata.lean`) on tables: the loop of a tree fold holds what its levels' steps hold. -/

namespace Rel

/-- The rounds `n - 1, …, 0` from `v` at a key: `St l k v v'` the step of level `l` at `k`. -/
def cataDen {K V : Obj} (St : Nat → K.El → V.El → V.El → Prop) (k : K.El) : Nat → V.El → V.El → Prop
  | 0, v, w => w = v
  | n + 1, v, w => ∃ v', St n k v v' ∧ cataDen St k n v' w

/-- **`Tab.cataRounds` holds the composite of its level steps**: each step `step l` is well-formed and holds `St l` per
key (`hstep`), so `n` rounds hold the chain `cataDen` from each value of `V`, key by key. -/
theorem Tab.cataRounds_holds {K V : Obj} {step : Nat → Tab K V → Except String (Tab K V)}
    (St : Nat → K.El → V.El → V.El → Prop)
    (hstep : ∀ l P T, step l P = .ok T → P.WF → T.WF ∧ ∀ k v', T.Holds k v' ↔ ∃ v, P.Holds k v ∧ St l k v v') :
    ∀ n P res, Tab.cataRounds step n P = .ok res → P.WF →
      res.WF ∧ ∀ k w, res.Holds k w ↔ ∃ v, P.Holds k v ∧ cataDen St k n v w
  | 0, P, res, h, wP => by
    simp only [Tab.cataRounds, pure, Except.pure] at h; cases h
    exact ⟨wP, fun k w => ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨v, hv, e⟩ => e ▸ hv⟩⟩
  | n + 1, P, res, h, wP => by
    simp only [Tab.cataRounds, bind, Except.bind_eq_ok'] at h
    obtain ⟨T, hT, T', hT', h⟩ := h
    obtain ⟨wT, hTh⟩ := hstep _ _ _ hT wP
    have wT' := Tab.pack_wf hT' wT
    obtain ⟨wres, ih⟩ := Tab.cataRounds_holds St hstep n T' res h wT'
    refine ⟨wres, fun k w => ?_⟩
    rw [ih k w]
    constructor
    · rintro ⟨v', hv', hd⟩
      obtain ⟨v, hv, hs⟩ := (hTh k v').1 ((Tab.pack_holds hT' wT k v').1 hv')
      exact ⟨v, hv, v', hs, hd⟩
    · rintro ⟨v, hv, v', hs, hd⟩
      exact ⟨v', (Tab.pack_holds hT' wT k v').2 ((hTh k v').2 ⟨v, hv, hs⟩), hd⟩

end Rel
