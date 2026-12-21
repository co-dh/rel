module

public import Rel.Run.Lang.Tm

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! A family `fam fun i => t` (`f⟪F⟫`, §e) as one core term over the index: `Tm.lift`, its meaning `Tm.lift_den`
    (`Rel.Lang.Den`). -/

namespace Rel.Lang

-- the call table's demand bits (`Defs.dem`): a leaf family runs closed or on demand as the term does (`Tm.constRun`)
variable (cd : CallDem)

/-- A row of `prims` of `r`'s symbol commutes with keying (`keyLift`, `Prim.keyLifts_ok`) and reads the objects of
    `r` given arguments at `ps` as `r` does, at `A ⟶ B` and keyed at `I×A ⟶ I×B` (`Prim.den` reads only these): a
    spine of `r` given families then runs once on them keyed (`Tm.liftRow`). -/
def Prim.keyed (r : Prim) (I A B : Obj) (ps : List (Obj × Obj)) : Bool :=
  let qs := ps.map fun (X, Y) => (Obj.prod I X, Obj.prod I Y)
  prims.any fun p => p.keyLift && p.sym == r.sym && decide (p.objs A B ps = r.objs A B ps) &&
    decide (p.objs (.prod I A) (.prod I B) qs = r.objs (.prod I A) (.prod I B) qs)

/-- `t` as the constant family `⊤⟨𝟙,t⟩ : I ⟶ A×B`, the same `t` at every key (`Tm.constRun_den`). A closed `t`
    (`Tm.dem` false) runs once: `⊤` onto `dom t` (`⊤ dom(t) ⟨𝟙,t⟩ = ⊤⟨𝟙,t⟩`), reading no universe of `A`. A `t` on demand
    (`𝟙`, `π₂`) has no `dom t` to run: `⊤` onto its graph `dom(π₁t ∩ π₂)` runs `t` on the pairs a meet or a
    difference hands `⊤`, where the build path read the universe of `A`. -/
def Tm.constRun (I : Obj) {A B : Obj} (t : Tm A B) : Tm I (.prod A B) :=
  if t.dem (Dem.empty cd) [] then .top (Tm.dom (.meet (.comp .outl t) .outr)) else .comp (.top (Tm.dom t)) (.pair .id t)

/-- `t` as its constant family (`Tm.const_den`), run by `Tm.constRun`: a `t` from the unit as `uni(∗) t`, which runs
    from the unit's one value where `t` alone needs keys (`Tm.closeUnit`'s rule), so no meet has to hand it its pairs. -/
def Tm.const (I : Obj) {A B : Obj} (t : Tm A B) : Tm I (.prod A B) :=
  match A, t with | .one, t => Tm.constRun cd I (.comp (.uni (m := 1) ()) t) | _, t => Tm.constRun cd I t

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

/-- A row's argument at the keyed objects, given its family `l` and its keyed form `k`: the family read at each key
    (`key(l)`) where it runs closed; on demand (`Tm.dem`) `key(l)` has no table, so `⟨π₁,k⟩` runs on the pairs in demand. -/
def Tm.keyArg {I C D : Obj} (l : Option (Tm I (.prod C D))) (k : Tm I (.prod C D) → Option (Tm (.prod I C) D)) :
    Option (Tm (.prod I C) (.prod I D)) := do
  let l ← l
  if l.dem (Dem.empty cd) [] then return .pair .outl (← k l) else return l.key

/-- `R\S` within `U`, `V` as a family over `I` of the families `Rl Sl Ul Vl` (`Tm.ldivFam_den`), on the keys in demand:
    the candidates `R°S ∪ ran(U)×ran(V)` less those with an `a`, `R a b`, missing `S a c` (`ldivDen_iff`), where the
    unlifted division read whole would need every key of `I`. -/
def Tm.ldivFam {I A B C : Obj} (Rl : Tm I (.prod A B)) (Sl : Tm I (.prod A C)) (Ul : Tm I (.prod B B))
    (Vl : Tm I (.prod C C)) : Tm I (.prod B C) :=
  let ia : Tm (.prod I (.prod A B)) (.prod I A) := .pair .outl (.comp .outr .outl)
  let cand : Tm I (.prod B C) := .join (.comp (.pair .id Rl) (.pair (.comp .outr .outr) (.comp (.comp ia Sl.key) .outr)))
    (.pair (.comp Ul .outr) (.comp Vl .outr))
  let ib : Tm (.prod I (.prod B C)) (.prod I B) := .pair .outl (.comp .outr .outl)
  let e : Tm I (.prod (.prod B C) (.prod (.prod I A) C)) := .comp (.pair .id cand)
    (.pair .outr (.pair (.comp ib (Tm.key (.comp Rl (.pair .outr .outl)))) (.comp .outr .outr)))
  .diff cand (.comp (.diff e (.comp e (.pair .outl (.pair (.comp .outr .outl) (.comp (.comp .outr .outl) (.comp Sl.key .outr)))))) .outl)

/-- `f x` lifted where `f` is the row `ran` or `dom` and `l` is `x`'s family: a composition of the family's own pairs,
    `l⟨π₂,π₂⟩`, `l⟨π₁,π₁⟩` (the build path's `lRan`, `lDom`), read from the key alone, where the row keyed would
    enumerate the sources of its keyed relation (`Tm.unkey`); `none` at any other head (`Tm.liftRanDom_den`). -/
def Tm.liftRanDom (I : Obj) {A B C D : Obj} (f : Tm A B) (l : Tm I (.prod C D)) : Option (Tm I (.prod A B)) :=
  match f with
  | .prim r =>
    if h : r.sym = ranRow.sym ∧ r.objs A B [(C, D)] = ranRow.objs A B [(C, D)] ∧ A = D ∧ B = D then
      some (cast (by rw [h.2.2.1, h.2.2.2]) (Tm.comp l (.pair .outr .outr) : Tm I (.prod D D)))
    else if h : r.sym = domRow.sym ∧ r.objs A B [(C, D)] = domRow.objs A B [(C, D)] ∧ A = C ∧ B = C then
      some (cast (by rw [h.2.2.1, h.2.2.2]) (Tm.comp l (.pair .outl .outl) : Tm I (.prod C C)))
    else none
  | _ => none

/-- `dom` keyed, `dom(k)π₂` with `k` the keyed argument: at `(i,a)` it keeps `a` when `k` has an image there, run on the
    pairs handed to it, where the family `l⟨π₁,π₁⟩` enumerates the argument's pairs from the key alone; `none` at any
    other head (`ran` keyed would enumerate the sources) (`Tm.liftDomK_den`). -/
def Tm.liftDomK (I : Obj) {A B C D : Obj} (f : Tm A B) (k : Tm (.prod I C) D) : Option (Tm (.prod I A) B) :=
  match f with
  | .prim r =>
    if h : r.sym = domRow.sym ∧ r.objs A B [(C, D)] = domRow.objs A B [(C, D)] ∧ A = C ∧ B = C then
      some (cast (by rw [h.2.2.1, h.2.2.2]) (Tm.comp (Tm.dom k) .outr : Tm (.prod I C) C))
    else none
  | _ => none

/-- Inside `μX` keyed (`X : I×A ⟶ B`, `Tm.liftK`), the family reads of `X` (at `I ⟶ A×B`) read its family form
    `unkey⟨π₁,X⟩` (`Subst.unkeyed_fib`). -/
def Subst.unkeyed (I : Obj) (k : Nat) (A B : Obj) : Subst := fun j X Y =>
  if h : j = k ∧ X = I ∧ Y = .prod A B then
    some (cast (by rw [h.2.1, h.2.2]) (Tm.unkey (.pair .outl (.var k : Tm (.prod I A) B)) : Tm I (.prod A B)))
  else none

mutual
/-- `fam fun i => t` as one term over the index `I`, `t`'s variables read as families `I ⟶ X×Y` (`Tm.lift_den`):
    the lifting of §e (`Expr.lift`), one case per constructor, `none` where a node has no lift to a family. A leaf
    is its constant family; `RS` and `⟨R,S⟩` read one operand's family and run the other keyed on its rows. -/
def Tm.lift (I : Obj) : {A B : Obj} → Tm A B → Option (Tm I (.prod A B))
  | _, _, .var k => some (.var k)
  | _, _, .top V => return .pair (.top .id) (.comp (← V.lift I) .outr)
  -- `RS`: each row `(a,b)` of `R` at its key `i` joined with `S` keyed (`Tm.liftK`) on `(i,b)`, `⟨𝟙,R⟩⟨π₂π₁,⟨π₁,π₂π₂⟩S⟩`:
  -- `S` runs on the middles `R` gives, where a pair of the two families would run `S` from the key alone
  | _, _, .comp R S => do
    let k ← S.liftK I (← S.lift I)
    return .comp (.pair .id (← R.lift I)) (.pair (.comp .outr .outl) (.comp (.pair .outl (.comp .outr .outr)) k))
  | _, _, .conv R => return .comp (← R.lift I) (.pair .outr .outl)
  | _, _, .meet R S => return .meet (← R.lift I) (← S.lift I)
  | _, _, .join R S => return .join (← R.lift I) (← S.lift I)
  | _, _, .diff R S => return .diff (← R.lift I) (← S.lift I)
  -- `⟨R,S⟩`: each row of one operand joined with the other keyed at its key and source, as `RS`; `S`'s rows where
  -- `R`'s family runs on demand (`⟨𝟙,S⟩`), since it has no rows of its own to start from
  | _, _, .pair R S => do
    let r ← R.lift I
    let s ← S.lift I
    if r.dem (Dem.empty cd) [] then
      return .comp (.pair .id s) (.pair (.comp .outr .outl) (.pair (.comp (.pair .outl (.comp .outr .outl)) (← R.liftK I r)) (.comp .outr .outr)))
    else
      return .comp (.pair .id r) (.pair (.comp .outr .outl) (.pair (.comp .outr .outr) (.comp (.pair .outl (.comp .outr .outl)) (← S.liftK I s))))
  -- the divisions quantify over a fibre: their candidates less the counterexamples, per key (`Tm.ldivFam`);
  -- `R/S = (S°\R°)°`
  | _, _, .ldiv R S U V => return Tm.ldivFam (← R.lift I) (← S.lift I) (← U.lift I) (← V.lift I)
  | _, _, .rdiv R S U V => do
    let (R', S', U', V') := (← R.lift I, ← S.lift I, ← U.lift I, ← V.lift I)
    return .comp (Tm.ldivFam (.comp S' (.pair .outr .outl)) (.comp R' (.pair .outr .outl)) V' U') (.pair .outr .outl)
  -- `Λ` and the folds collect a fibre, so each runs on the keyed relations (`key`)
  | _, _, .lam R => return .unkey (.pair .outl (.lam (.comp (← R.lift I).key .outr)))
  -- the accumulator carries the key, each step keeps it
  -- the step runs keyed (`liftK`) on the (key, accumulator, element) triples the fold reaches, where `key(S')` reads
  -- `S`'s family from the key alone, over every accumulator
  | _, _, .fold e S => return .unkey (.comp .outr (.fold (← e.lift I).key
      (.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (.pair .outl (← S.liftK I (← S.lift I))))))
  | _, _, .foldr e S => return .unkey (.comp .outr (.foldr (← e.lift I).key
      (.comp (.pair (.comp .outr .outl) (.pair .outl (.comp .outr .outr))) (.pair .outl (← S.liftK I (← S.lift I))))))
  -- a fixed point's variable is bound to a family, so each round is the family of the fibres' rounds
  | _, _, .nu k S b => return .nu k (← S.lift I) (← b.lift I)
  | _, _, .mu k w n b => return .mu k w n (← b.lift I)
  | _, _, .hylo k w b => return .hylo k w (← b.lift I)
  -- a closed spine is its constant family; an open one is its row run once on the keyed arguments (`Tm.liftRow`)
  | _, _, .arg (C := C) (D := D) f x => if (Tm.arg f x).fv.isEmpty then some ((Tm.arg f x).const cd I) else do
      let l ← x.lift I
      match Tm.liftRanDom I f l with
      | some r => return r
      | none => return .unkey (.arg (← f.liftRow I [(C, D)]) (← Tm.keyArg cd (x.lift I) (x.liftK I)))
  | _, _, t@(.val _) | _, _, t@(.uni _) | _, _, t@.zero | _, _, t@.id | _, _, t@.outl | _, _, t@.outr
  | _, _, t@(.pi ..) | _, _, t@.mem | _, _, t@.inl | _, _, t@.inr | _, _, t@(.alpha ..) | _, _, t@(.prim _)
  | _, _, t@(.call ..) => some (t.const cd I)

/-- `t` keyed, `I×A ⟶ B`, given its family `l` (`Tm.lift_den`'s third part), run on the (key, source) pairs in demand,
    as the build path's `keyed` (`liftRows`): a closed `t` is `π₂t`, `∪ ∩ −` and `⟨R,S⟩` of keyed parts are keyed, `RS` is
    `⟨π₁,Rᴵ⟩Sᴵ`, a fold the row `foldI`; any other node its family read whole at the key and cut to the source, `key(l)π₂`. -/
def Tm.liftK (I : Obj) : {A B : Obj} → Tm A B → Tm I (.prod A B) → Option (Tm (.prod I A) B)
  | _, _, t, l => if t.fv.isEmpty then some (.comp .outr t) else match t, l with
    | .comp R S, _ => do return .comp (.pair .outl (← R.liftK I (← R.lift I))) (← S.liftK I (← S.lift I))
    | .join R S, _ => do return .join (← R.liftK I (← R.lift I)) (← S.liftK I (← S.lift I))
    | .meet R S, _ => do return .meet (← R.liftK I (← R.lift I)) (← S.liftK I (← S.lift I))
    | .diff R S, _ => do return .diff (← R.liftK I (← R.lift I)) (← S.liftK I (← S.lift I))
    | .pair R S, _ => do return .pair (← R.liftK I (← R.lift I)) (← S.liftK I (← S.lift I))
    -- `⊤(V)` at `(i,a)` is `V`'s targets at `i`, read from the key: its family would enumerate `A`
    | .top V, _ => do return .comp .outl (.comp (← V.lift I) .outr)
    -- `Λ R` at `(i,a)` is the set of `R`'s targets at `a` in the fibre `i`: `Λ` of `R` keyed, run on the pairs in
    -- demand, where its family `unkey` would enumerate every source `a`
    | .lam R, _ => do return .lam (← R.liftK I (← R.lift I))
    | .fold e S, _ => do
      let e' ← e.lift I
      let k ← S.liftK I (← S.lift I)
      return .arg (.arg (.prim foldIRow) e') (.comp (.pair (.comp .outl .outl) (.pair (.comp .outl .outr) .outr)) (.pair .outl k))
    -- a row that commutes with keying (`Tm.liftRow`) runs keyed on the (key, source) pairs in demand: `⟨π₁,F⟩π₂`, where
    -- its family `unkey` would enumerate the row's whole domain
    | .arg (C := C) (D := D) f x, l => match (do Tm.liftDomK I f (← x.liftK I (← x.lift I))) with
      | some k => some k
      -- `ran` keyed is its family read at the (key, source) pairs in demand, `key(l)π₂`: the row keyed would run
      -- its keyed argument whole, which on demand has no domain (`dom` has its own, `liftDomK`)
      | none => if (do Tm.liftRanDom I f (← x.lift I)).isSome then some (.comp l.key .outr) else
        match (do return Tm.comp (.arg (← f.liftRow I [(C, D)]) (← Tm.keyArg cd (x.lift I) (x.liftK I))) .outr) with
        | some k => some k
        | none => some (.comp l.key .outr)
    -- `μX.b` keyed binds `X` keyed (`I×A ⟶ B`): `b` keyed, its family reads of `X` read `X`'s family (`Subst.unkeyed`)
    | .mu (A := A) (B := B) k w n b, l => match (do
        let kb ← b.liftK I (← b.lift I)
        if k ∈ kb.bv then none else some (Tm.mu k w n (kb.subst (Subst.unkeyed I k A B) false))) with
      | some t => some t
      | none => some (.comp l.key .outr)
    | _, l => some (.comp l.key .outr)

/-- A row's spine `r x₁ … xₙ`, its later arguments at `ps`, at the keyed objects `I×A ⟶ I×B`: each argument lifted
    and keyed (`Tm.key`), the row kept where it commutes with keying (`Prim.keyed`); `none` at any other head (a
    call's body reads no family). -/
def Tm.liftRow (I : Obj) (ps : List (Obj × Obj)) : {A B : Obj} → Tm A B → Option (Tm (.prod I A) (.prod I B))
  | A, B, .prim r => if r.keyed I A B ps then some (.prim r) else none
  | _, _, .arg (C := C) (D := D) f x => return .arg (← f.liftRow I ((C, D) :: ps)) (← Tm.keyArg cd (x.lift I) (x.liftK I))
  | _, _, _ => none
end

end Rel.Lang