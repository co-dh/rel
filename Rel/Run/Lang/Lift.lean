module

public import Rel.Run.Lang.Tm

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! A family `fam fun i => t` (`f⟪F⟫`, §e) as one core term over the index: `Tm.lift`, its meaning `Tm.lift_den`
    (`Rel.Lang.Den`). -/

namespace Rel.Lang

/-- `t` as the constant family `⊤⟨𝟙,t⟩ : I ⟶ A×B`, the same `t` at every key (`Tm.const_den`). -/
def Tm.const (I : Obj) {A B : Obj} (t : Tm A B) : Tm I (.prod A B) := .comp (.top .id) (.pair .id t)

/-- `fam fun i => t` as one term over the index `I`, `t`'s variables read as families `I ⟶ X×Y` (`Tm.lift_den`):
    the lifting of §e (`Expr.lift`), one case per constructor, `none` where a node has no lift to a family. A leaf
    is its constant family; `RS` pairs the two families and keeps the pairs whose middles agree, `⟨R,S⟩` those whose
    sources agree. -/
def Tm.lift (I : Obj) : {A B : Obj} → Tm A B → Option (Tm I (.prod A B))
  | _, _, .var k => some (.var k)
  | _, _, .top V => return .pair (.top .id) (.comp (← V.lift I) .outr)
  | _, _, .comp R S => return (.comp (.pair (← R.lift I) (← S.lift I))
      (.comp (.meet .id (.comp (.comp .outl .outr) (.conv (.comp .outr .outl)))) (.pair (.comp .outl .outl) (.comp .outr .outr))))
  | _, _, .conv R => return .comp (← R.lift I) (.pair .outr .outl)
  | _, _, .meet R S => return .meet (← R.lift I) (← S.lift I)
  | _, _, .join R S => return .join (← R.lift I) (← S.lift I)
  | _, _, .diff R S => return .diff (← R.lift I) (← S.lift I)
  | _, _, .pair R S => return (.comp (.pair (← R.lift I) (← S.lift I))
      (.comp (.meet .id (.comp (.comp .outl .outl) (.conv (.comp .outr .outl))))
        (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) (.comp .outr .outr)))))
  -- a row's meaning at an argument that varies with the key is the row's own (`Prim.den`), which says nothing of a
  -- family; the divisions, `Λ`, the folds and the fixed points have no family body yet
  | _, _, .arg .. | _, _, .ldiv .. | _, _, .rdiv .. | _, _, .lam _ | _, _, .foldr .. | _, _, .fold ..
  | _, _, .nu .. | _, _, .mu .. | _, _, .hylo .. => none
  | _, _, t@(.val _) | _, _, t@(.uni _) | _, _, t@.zero | _, _, t@.id | _, _, t@.outl | _, _, t@.outr
  | _, _, t@(.pi ..) | _, _, t@.mem | _, _, t@.inl | _, _, t@.inr | _, _, t@(.alpha ..) | _, _, t@(.prim _)
  | _, _, t@(.call ..) => some (t.const I)

end Rel.Lang
