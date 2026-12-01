module

public import Rel.Lang.PlanSpecFix
public import Rel.Lang.PlanSpecNone
public import Rel.Lang.PlanSpecBlocks
public import Rel.Run.Lang.TmGen

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # The native plan of a term builds what its `GenK` code runs to (PLAN-THM-E14)

`tabB σ D t` is the plan's table of `t` in the context `D`; `t.gen η` is the code the elaboration-time path runs, which
`Tm.gen_sound` ties to `t.den`. `NodeSound t` states the plan against the code, never against `den`, so that composing
it with `gen_sound` is the plan's soundness and `gen_sound` stays the one statement about `den`.

The relation is the one `nodeB`'s doc comment describes: a node on demand is read at `D`, a closed node ignores `D` and
its full table is a superset, so the plan's table and the code's agree on the pairs `D` admits (`Rel.Reps` at `K`),
neither need contain the other. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

/-- The registers `rs` hold, at the side `d` of a plan context, the values `k` a `Known` has of that side. -/
def SideHolds (A : Obj) (rs : Array Val) : Option (Nat × Cols) → Option ((n : USize) × Vals A n) → Prop
  | none, none => True
  | some (i, X), some ⟨n, x⟩ => rs[i]? = some (.size n) ∧ ColsOf A X ∧ (Cols.regs X).mapM (fun j => rs[j]?) = some x.regVals
  | _, _ => False

/-- The plan context `D` is the code context `K` in the registers `rs`: each known side's count and columns, and the
    pairs a meet hands down. -/
def DomHolds {A B : Obj} (D : Dom) (K : Known A B) (rs : Array Val) : Prop :=
  SideHolds A rs D.dom K.dom ∧ SideHolds B rs D.ran K.ran ∧ match D.pairs, K.pairs with
    | none, none => True
    | some T, some p => ColsOf A T.key ∧ ColsOf B T.val ∧ TabHolds T p rs
    | _, _ => False

/-- **The plan builder `b` builds the code `r`**: in every context `D` whose registers `rs` hold what `K` knows, where
    `r` runs on `K` to `Y`, there is a table `X` agreeing with `Y` on the pairs `K` admits that `b D` builds (registers
    `W`, sides of `A` and of `B`), whatever `kk` continues on it. `X` is fixed before `kk`, as `funT_builds` reads its
    body's answer. `rs` extends the base `R0`: a bound variable's builder answers registers fixed below it. -/
def BldSound {A B : Obj} (R0 : Array Val) (b : Dom → Bld TabB) (r : Rel A B) : Prop :=
  ∀ {D : Dom} {K : Known A B} {Y : Tab A B} {rs : Array Val}, Extends R0 rs → (∃ c, ColsOf A c) → (∃ c, ColsOf B c) →
    DomHolds D K rs → K.WF → r.runE K = .ok Y → ∃ X : Tab A B, (Rel.tab (.ok X)).Reps K (rep Y) ∧
    ∀ {fg : Array Fun × Array Fun} {kk : TabB → Bld (Array Nat)} {out : Array Val}, Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → ColsOf A W.key → ColsOf B W.val → TabHolds W X (rs ++ ys) →
      ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf fg fg' (b D >>= kk) rs out

/-- **The σ-invariant**: the plan's variables `σ` are the code's `η`, bit for bit in demand, and each variable's plan
    builder grows the state, reads no register it is not typed for (`funT_builds` closes over it), and builds the code
    `η` binds it to. -/
def VarsSound (σ : Vars) (η : Code) (R0 : Array Val) : Prop :=
  σ.dem = η.dem ∧ ∀ k d (b : (A B : Obj) → Dom → Bld TabB), σ.lookup k = some (d, b) →
    ∀ A B, (∀ D, Grows (b A B D)) ∧ (∀ m D, Typed m (fun _ => True) (b A B D)) ∧ BldSound R0 (b A B) (η k A B)

/-- **A term's plan is sound**: under every σ-invariant, `tabB σ D t` builds what `t.gen η` runs to at `D`. -/
def NodeSound {A B : Obj} (t : Tm A B) : Prop :=
  ∀ σ η R0, VarsSound σ η R0 → BldSound R0 (fun D => tabB σ D t) (t.gen η)

/-- `funTab0_builds` with the answer's sides read as sides of `A`, `B` (`ColsOf`) instead of a fixed shape: a body's
    builder lemma hands its continuation `ColsOf`, and a fixed shape is not known before the body runs. -/
theorem funTab0C_builds {A C : Obj} {b : List TabB → Bld TabB} {Y : Tab A C}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hfo : Ordered fg.1) (hb : ∀ Ts', Grows (b Ts')) (hT : Typed rs.size (fun _ => True) (b []))
    (hB : ∀ (kt : TabB → Bld (Array Nat)) (ot : Array Val), (∀ (fg2 : Array Fun × Array Fun) (W : TabB)
      (Rn : Array Val), Extends rs Rn → ColsOf A W.key → ColsOf C W.val →
      TabHolds W Y Rn → Builds abiOf fg2 fg2 (kt W) Rn ot) → ∃ fg', Builds abiOf fg fg' (b [] >>= kt) rs ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (funT [] b >>= kk) rs out := by
  let P : TabB → Prop := fun W => ColsOf A W.key ∧ ColsOf C W.val
  let o : Array Val := (tabVals Y).toArray
  obtain ⟨fg1, hB'⟩ := hB (answerRegs P) o fun fg2 W Rn _ hsk hsv hW =>
    Builds.answerRegs (P := P) ⟨hsk, hsv⟩ (tabsRegs_eq _) fun _ => by simpa [o] using reads_of hW
  obtain ⟨⟨a1, ha1⟩, hb1, hB1⟩ := hB'
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := 0) (rs := rs) (by simpa using hT)
  have e : rs ++ (#[] : Array Val) = rs := Array.append_empty
  refine funT_builds (P := P) (Us := []) (ctys := ctys) (o := o) (pv := #[]) (tabsRegs_eq []) (fun _ => by simp; rfl)
    rfl (by simpa only [e] using hB1 #[]) hfo hb
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys (by simpa using h) hR hy is) ?_
  intro U' ⟨hsk', hsv'⟩ fg2 Rr V' ys he hf ho' hRr hV'
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : Rr.toList.length = ([U'].flatMap TabB.regs).length := by
    have h1 := mapM_ok_size (hRr "")
    simp only [o, List.size_toArray] at h1
    simp [h1, TabB.regs_length hsk' hsv' Y]
  obtain ⟨V'', f1, f2, -, f4, f5⟩ := u4 Rr.toList [] hl
  rw [List.append_nil] at f1
  obtain rfl : V' = V'' := by
    have := pure_inj (hV'.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hRr "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e1', he1⟩ := he
  exact hkk fg2 V' ys ⟨a1 ++ e1', by rw [he1, ha1, Array.append_assoc]⟩ (by rw [hf]; exact hb1) ho'
    (ColsOf.shape A hsk' f4) (ColsOf.shape C hsv' f5) (by simpa [o] using hread)

/-- **The `𝟘` arm**: `nodeB`'s `zeroB A B` builds `Tab.zero`, which is the table `GenK.zero` runs to. -/
theorem nodeSound_zero {A B : Obj} : NodeSound (.zero : Tm A B) := by
  intro σ η R0 _ D K Y rs _ ⟨cA, hcA⟩ ⟨cB, hcB⟩ _ _ hY
  have hY' : (Tab.zero : Except String (Tab A B)) = .ok Y := by simpa [Tm.gen, GenK.zero, GenK.const, Rel.runE] using hY
  have hn : nodeB σ D (.zero : Tm A B) = zeroB A B := by rw [nodeB]
  refine ⟨Y, fun _ _ _ _ _ => Iff.rfl, fun {fg kk out} hfo hkk => ?_⟩
  show ∃ fg', Builds abiOf fg fg' (tabB σ D .zero >>= kk) rs out
  rw [tabB, hn]
  exact funTab0C_builds hfo (fun _ => Grows.zeroB A B) ((Typed.zeroB A B).mono fun _ _ => trivial)
    (fun kt ot hk => zeroB_builds hY' hcA hcB fun U ys hk1 hk2 hU => ⟨fg, hk fg U (rs ++ ys)
      (fun {i v} h => by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.1 h).1]; exact h) hk1 hk2 hU⟩)
    hkk

/-- **A bound variable's arm**: `nodeB`'s `var k` runs the builder `σ` binds `k` to, which builds `η k` by the
    σ-invariant. An unbound `k` is refused by the plan while `η` reads it, so `NodeSound (.var k)` needs `k` bound. -/
theorem bldSound_var {A B : Obj} {σ : Vars} {η : Code} {k : Nat} {d : Bool} {b : (A B : Obj) → Dom → Bld TabB}
    {R0 : Array Val} (hσ : VarsSound σ η R0) (hl : σ.lookup k = some (d, b)) :
    BldSound R0 (fun D => tabB σ D (.var k : Tm A B)) ((Tm.var k : Tm A B).gen η) := by
  obtain ⟨hG, hT, hS⟩ := hσ.2 k d b hl A B
  intro D K Y rs hR hA hB hD hK hY
  obtain ⟨X, hX, hbX⟩ := hS hR hA hB hD hK (by simpa [Tm.gen] using hY)
  have hn : nodeB σ D (.var k : Tm A B) = b A B D := by rw [nodeB]; simp [hl]
  refine ⟨X, hX, fun {fg kk out} hfo hkk => ?_⟩
  show ∃ fg', Builds abiOf fg fg' (tabB σ D (.var k) >>= kk) rs out
  rw [tabB, hn]
  exact funTab0C_builds hfo (fun _ => hG D) (hT _ D)
    (fun kt ot hk => hbX hfo fun fg2 W ys _ _ _ c1 c2 hW => ⟨fg2, hk fg2 W (rs ++ ys)
      (fun {i v} h => by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.1 h).1]; exact h) c1 c2 hW⟩)
    hkk

/-- **Every term's plan is sound, given the arms not yet proved** (each a named premise the next units discharge):
    induction on the term, the `𝟘` arm by `nodeSound_zero`. A premise's children are the term's own, so an arm whose
    plan reads other terms (`hylo`'s `Tm.kids`, a spine's later arguments in `argB`) states what it needs there. -/
theorem nodeSound_of
    (hVal : ∀ {A B : Obj} (R : Tab A B), NodeSound (.val R))
    (hUni : ∀ {A : Obj} {m : USize} (U : Vals A m), NodeSound (.uni U))
    (hId : ∀ {A : Obj}, NodeSound (.id : Tm A A))
    (hTop : ∀ {A B : Obj} (V : Tm B B), NodeSound V → NodeSound (.top V : Tm A B))
    (hOutl : ∀ {A B : Obj}, NodeSound (.outl : Tm (.prod A B) A))
    (hOutr : ∀ {A B : Obj}, NodeSound (.outr : Tm (.prod A B) B))
    (hComp : ∀ {A B C : Obj} (R : Tm A B) (S : Tm B C), NodeSound R → NodeSound S → NodeSound (.comp R S))
    (hConv : ∀ {A B : Obj} (R : Tm A B), NodeSound R → NodeSound (.conv R))
    (hMeet : ∀ {A B : Obj} (R S : Tm A B), NodeSound R → NodeSound S → NodeSound (.meet R S))
    (hJoin : ∀ {A B : Obj} (R S : Tm A B), NodeSound R → NodeSound S → NodeSound (.join R S))
    (hDiff : ∀ {A B : Obj} (R S : Tm A B), NodeSound R → NodeSound S → NodeSound (.diff R S))
    (hLdiv : ∀ {A B C : Obj} (R : Tm A B) (S : Tm A C) (UB : Tm B B) (UC : Tm C C), NodeSound R → NodeSound S →
      NodeSound UB → NodeSound UC → NodeSound (.ldiv R S UB UC))
    (hRdiv : ∀ {A B C : Obj} (R : Tm A C) (S : Tm B C) (UA : Tm A A) (UB : Tm B B), NodeSound R → NodeSound S →
      NodeSound UA → NodeSound UB → NodeSound (.rdiv R S UA UB))
    (hPair : ∀ {A B C : Obj} (R : Tm A B) (S : Tm A C), NodeSound R → NodeSound S → NodeSound (.pair R S))
    (hLam : ∀ {A B : Obj} (R : Tm A B), NodeSound R → NodeSound (.lam R))
    (hMem : ∀ {B : Obj}, NodeSound (.mem : Tm (.arr B) B))
    (hInl : ∀ {A B : Obj}, NodeSound (.inl : Tm A (.sum A B)))
    (hInr : ∀ {A B : Obj}, NodeSound (.inr : Tm B (.sum A B)))
    (hAlpha : ∀ {A : Obj} (F : Lang.PF Obj true) (h : A = F.app fun _ => .fix F), NodeSound (.alpha F h))
    (hPrim : ∀ {A B : Obj} (r : Prim), NodeSound (.prim r : Tm A B))
    (hFoldr : ∀ {E V : Obj} (e : Tm V V) (S : Tm (.prod E V) V), NodeSound e → NodeSound S → NodeSound (.foldr e S))
    (hFold : ∀ {E V : Obj} (e : Tm V V) (S : Tm (.prod V E) V), NodeSound e → NodeSound S → NodeSound (.fold e S))
    (hVar : ∀ {A B : Obj} (k : Nat), NodeSound (.var k : Tm A B))
    (hCall : ∀ {A B : Obj} (ks : List Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (b : Tm A B),
      NodeSound b → NodeSound (.call ks c cv os b))
    (hArg : ∀ {A B C D : Obj} (f : Tm A B) (x : Tm C D), NodeSound f → NodeSound x → NodeSound (.arg f x))
    (hNu : ∀ {A B : Obj} (k : Nat) (S b : Tm A B), NodeSound S → NodeSound b → NodeSound (.nu k S b))
    (hMu : ∀ {A B : Obj} (k : Nat) (w : String) (cap : Nat) (b : Tm A B), NodeSound b → NodeSound (.mu k w cap b))
    (hHylo : ∀ {A B : Obj} (k : Nat) (w : String) (b : Tm A B), NodeSound b → NodeSound (.hylo k w b)) :
    ∀ {A B : Obj} (t : Tm A B), NodeSound t := by
  intro A B t
  induction t with
  | val R => exact hVal R
  | uni U => exact hUni U
  | zero => exact nodeSound_zero
  | id => exact hId
  | top V ih => exact hTop V ih
  | outl => exact hOutl
  | outr => exact hOutr
  | comp R S ihR ihS => exact hComp R S ihR ihS
  | conv R ih => exact hConv R ih
  | meet R S ihR ihS => exact hMeet R S ihR ihS
  | join R S ihR ihS => exact hJoin R S ihR ihS
  | diff R S ihR ihS => exact hDiff R S ihR ihS
  | ldiv R S UB UC i1 i2 i3 i4 => exact hLdiv R S UB UC i1 i2 i3 i4
  | rdiv R S UA UB i1 i2 i3 i4 => exact hRdiv R S UA UB i1 i2 i3 i4
  | pair R S ihR ihS => exact hPair R S ihR ihS
  | lam R ih => exact hLam R ih
  | mem => exact hMem
  | inl => exact hInl
  | inr => exact hInr
  | alpha F h => exact hAlpha F h
  | prim r => exact hPrim r
  | foldr e S ihe ihS => exact hFoldr e S ihe ihS
  | fold e S ihe ihS => exact hFold e S ihe ihS
  | var k => exact hVar k
  | call ks c cv os b ih => exact hCall ks c cv os b ih
  | arg f x ihf ihx => exact hArg f x ihf ihx
  | nu k S b ihS ihb => exact hNu k S b ihS ihb
  | mu k w cap b ih => exact hMu k w cap b ih
  | hylo k w b ih => exact hHylo k w b ih

end Rel.Lang.Plan
