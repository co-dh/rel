module

public import Rel.Run.Lang.Tm

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! A family `fam fun i => t` (`f⟪F⟫`, §e) as one core term over the index: `Tm.lift`, its meaning `Tm.lift_den`
    (`Rel.Lang.Den`). -/

namespace Rel.Lang

/-- A row of `prims` of `r`'s symbol commutes with keying (`keyLift`, `Prim.keyLifts_ok`) and reads the objects of
    `r` given arguments at `ps` as `r` does, at `A ⟶ B` and keyed at `I×A ⟶ I×B` (`Prim.den` reads only these): a
    spine of `r` given families then runs once on them keyed (`Tm.liftRow`). -/
def Prim.keyed (r : Prim) (I A B : Obj) (ps : List (Obj × Obj)) : Bool :=
  let qs := ps.map fun (X, Y) => (Obj.prod I X, Obj.prod I Y)
  prims.any fun p => p.keyLift && p.sym == r.sym && decide (p.objs A B ps = r.objs A B ps) &&
    decide (p.objs (.prod I A) (.prod I B) qs = r.objs (.prod I A) (.prod I B) qs)

/-- `t` as the constant family `⊤⟨𝟙,t⟩ : I ⟶ A×B`, the same `t` at every key (`Tm.const_den`). `⊤` runs onto
    `dom t` (`⊤ dom(t) ⟨𝟙,t⟩ = ⊤⟨𝟙,t⟩`), so a closed `t` reads no universe of `A`. -/
def Tm.const (I : Obj) {A B : Obj} (t : Tm A B) : Tm I (.prod A B) := .comp (.top (Tm.dom t)) (.pair .id t)

/-- The key-preserving relation `I×A ⟶ I×B` of a family `l : I ⟶ A×B`: `(i, a)` to `(i, b)` where `l` holds `(a, b)` at `i`
    (`Tm.key_den`), so a node whose sources are not the family's own reads each fibre beside its key. -/
def Tm.key {I A B : Obj} (l : Tm I (.prod A B)) : Tm (.prod I A) (.prod I B) :=
  .comp (.pair .id (.comp .outl l))
    (.comp (.meet .id (.comp (.comp .outl .outr) (.conv (.comp .outr .outl)))) (.pair (.comp .outl .outl) (.comp .outr .outr)))

/-- The family `I ⟶ A×B` a relation `M : I×A ⟶ I×B` holds at equal keys, `key`'s inverse (`Tm.unkey_den`). Each key
    `i` reads the sources `(i,a)` of `dom M` (`(dom(M) π₁)°`, not `π₁° = ⟨𝟙,⊤⟩`), so a closed `M` reads no universe. -/
def Tm.unkey {I A B : Obj} (M : Tm (.prod I A) (.prod I B)) : Tm I (.prod A B) :=
  .comp (.conv (.comp (Tm.dom M) .outl)) (.comp (.pair .id M)
    (.comp (.meet .id (.comp (.comp .outl .outl) (.conv (.comp .outr .outl)))) (.pair (.comp .outl .outr) (.comp .outr .outr))))

mutual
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
  -- the divisions, `Λ` and the folds quantify over or collect a fibre, so each runs on the keyed relations (`key`)
  | _, _, .ldiv R S U V => return .unkey (.ldiv (← R.lift I).key (← S.lift I).key (← U.lift I).key (← V.lift I).key)
  | _, _, .rdiv R S U V => return .unkey (.rdiv (← R.lift I).key (← S.lift I).key (← U.lift I).key (← V.lift I).key)
  | _, _, .lam R => return .unkey (.pair .outl (.lam (.comp (← R.lift I).key .outr)))
  -- the accumulator carries the key, each step keeps it
  | _, _, .fold e S => return .unkey (.comp .outr (.fold (← e.lift I).key
      (.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (← S.lift I).key)))
  | _, _, .foldr e S => return .unkey (.comp .outr (.foldr (← e.lift I).key
      (.comp (.pair (.comp .outr .outl) (.pair .outl (.comp .outr .outr))) (← S.lift I).key)))
  -- a fixed point's variable is bound to a family, so each round is the family of the fibres' rounds
  | _, _, .nu k S b => return .nu k (← S.lift I) (← b.lift I)
  | _, _, .mu k w n b => return .mu k w n (← b.lift I)
  | _, _, .hylo k w b => return .hylo k w (← b.lift I)
  -- a closed spine is its constant family; an open one is its row run once on the keyed arguments (`Tm.liftRow`)
  | _, _, .arg (C := C) (D := D) f x => if (Tm.arg f x).fv.isEmpty then some ((Tm.arg f x).const I)
      else return .unkey (.arg (← f.liftRow I [(C, D)]) (← x.lift I).key)
  | _, _, t@(.val _) | _, _, t@(.uni _) | _, _, t@.zero | _, _, t@.id | _, _, t@.outl | _, _, t@.outr
  | _, _, t@(.pi ..) | _, _, t@.mem | _, _, t@.inl | _, _, t@.inr | _, _, t@(.alpha ..) | _, _, t@(.prim _)
  | _, _, t@(.call ..) => some (t.const I)

/-- A row's spine `r x₁ … xₙ`, its later arguments at `ps`, at the keyed objects `I×A ⟶ I×B`: each argument lifted
    and keyed (`Tm.key`), the row kept where it commutes with keying (`Prim.keyed`); `none` at any other head (a
    call's body reads no family). -/
def Tm.liftRow (I : Obj) (ps : List (Obj × Obj)) : {A B : Obj} → Tm A B → Option (Tm (.prod I A) (.prod I B))
  | A, B, .prim r => if r.keyed I A B ps then some (.prim r) else none
  | _, _, .arg (C := C) (D := D) f x => return .arg (← f.liftRow I ((C, D) :: ps)) (← x.lift I).key
  | _, _, _ => none
end

end Rel.Lang
