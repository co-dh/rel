module

public import Rel.Lang.PlanSpecBlocks

@[expose] public section

/-! # `packB` of one array column builds `ValsB.pack` (E9c-w)

The `.arr` case of `packB_builds`: `ValsB.pack` of an array column is a keep branch or a cut branch
(`pack_arr_split_false`/`pack_arr_split_true`), and `packLeafB_builds` is the plan's three-way `ite` over the same two;
the recursion on the payload is the induction hypothesis `PackIH`. -/

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

open Rel Rel.Kernel Rel.Verify

/-- **`packB` builds `ValsB.pack`** at the object `A` (`o = false`): the columns `cs` of a side of `A` whose registers hold
`x`, `ValsB.pack k x = y` on `x` well-formed on the rows `P` (all rows at `o = false`): `kk` continues with columns of `cs`'s shape whose registers hold `y`. -/
def PackIHo (I : Array Fun × Array Fun → Prop) (o : Bool) (k : Nat) (A : Obj) : Prop := ∀ {nv : USize} {x y : ValsB o A nv}
    {P : Fin nv.toNat → Prop} {cs : Cols}
    {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {kk : Cols → Bld (Array Nat)} {out : Array Val},
    ColsOf A cs → (Cols.regs cs).mapM (fun i => rs[i]?) = some x.regVals → rs[n]? = some (.size nv) →
    (o = false → ∀ i, P i) → ValsB.WFOn x P → ValsB.pack k x = .ok y → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (cs' : Cols), (∃ a, fg2.1 = fg.1 ++ a) → GExt I fg fg2 →
      Ordered fg2.1 → Extends rs R → Cols.shape cs' = Cols.shape cs →
      (Cols.regs cs').mapM (fun i => R[i]?) = some y.regVals → ∃ fg', Builds abiOf I fg2 fg' (kk cs') R out) →
    ∃ fg', Builds abiOf I fg fg' (packB o k n cs >>= kk) rs out

/-- `packB` at `o = false`, the form a payload (always owned) is packed at. -/
abbrev PackIH (I : Array Fun × Array Fun → Prop) (k : Nat) (A : Obj) : Prop := PackIHo I false k A

/-- **The recursion on a payload**, as `packLeafB_builds` asks it (`hrecK`, `hrecC`): `packB` of the payload columns `g`
(registers holding `x`, count `nv` in `T`) then the one array column over the packed payload, whose registers read
`[T, l, h]` and `y`'s. -/
theorem PackIH.build {k : Nat} {B : Obj} (ih : PackIH I k B) {nv : USize} {x y : ValsB false B nv} {f g : Cols}
    {p : String} {T l h : Nat} {fg : Array Fun × Array Fun} {R : Array Val} {lc hc : Enc}
    (hA : ColsOf B f) (hsh : Cols.shape g = Cols.shape f) (hT : R[T]? = some (.size nv))
    (hl : R[l]? = some (Reg.put lc)) (hh : R[h]? = some (Reg.put hc))
    (hg : (Cols.regs g).mapM (fun i => R[i]?) = some x.regVals) (hW : ValsB.WFOn x fun _ => True)
    (hp : ValsB.pack k x = .ok y) (hfo : Ordered fg.1) :
    ∃ fg', Builds abiOf I fg fg' (do
        let f' ← packB false k T g
        let L ← regsOf [.arr p T l h f']
        Pure.pure L.toArray) R ([.size nv, Reg.put lc, Reg.put hc] ++ y.regVals).toArray ∧ Ordered fg'.1 := by
  obtain ⟨fg', hB⟩ := ih (cs := g) (kk := fun f'' => regsOf [.arr p T l h f''] >>= fun L => Pure.pure L.toArray)
    (out := ([.size nv, Reg.put lc, Reg.put hc] ++ y.regVals).toArray) (ColsOf.shape B hA hsh) hg hT (fun _ _ => trivial) hW hp hfo
    (fun fg2 R' cs' he hgx ho hE hs hr => by
      refine ⟨fg2, ?_⟩
      simp only [regsOf_eq, pure_bind]
      refine Builds.pure fun who => reads_of ?_
      simp only [Cols.regs, Col.regs, List.append_nil, List.cons_append, List.nil_append]
      exact omapM_cons.mpr ⟨_, _, hE hT, omapM_cons.mpr ⟨_, _, hE hl, omapM_cons.mpr ⟨_, _, hE hh, hr, rfl⟩, rfl⟩, rfl⟩)
  exact ⟨fg', hB, Builds.ordered hB ((Grows.packB k false T g).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind
    fun _ => Grows.pure _) hfo⟩

theorem packArr_builds_false {k : Nat} {B : Obj} (hk : k.toUSize.toNat = k) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {A : Obj} (hK : A = .arr B ∨ A = .set B ∨ A = .nonEmpty B) (ih : PackIH I k B) : PackIH I k A := by
  rcases hK with rfl | rfl | rfl
  all_goals
    intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
    obtain ⟨p, m, lo, hi, f, rfl, hf⟩ := id hA
    obtain ⟨mv, xlo, xhi, xf⟩ := x
    obtain ⟨hOlo, hOhi, hse, hWf⟩ := hW
    -- a `set`'s and a `nonEmpty`'s `WFOn` add a conjunct on the cells, which packing does not read
    replace hWf : ValsB.WFOn xf fun _ => True := by first | exact hWf | exact hWf.1
    simp only [Cols.regs, Col.regs, List.append_nil, ValsB.regVals, List.cons_append, List.nil_append] at hx
    obtain ⟨hm, hx⟩ := mapM_get_cons hx
    obtain ⟨hlo, hx⟩ := mapM_get_cons hx
    obtain ⟨hhi, hx⟩ := mapM_get_cons hx
    obtain ⟨hb, w, z0, r0, f4, Tv, hwb, hz0, hk0, hr0, hTv, hsplit⟩ :=
      pack_arr_split_false h63 hk (fun i => hse i (hP rfl i)) hp
    obtain ⟨h1, h2, h3⟩ := cellsBound_facts h63 hb
    rcases hsplit with ⟨hkeep, f', hf', rfl⟩ | ⟨hm0, hnw, y', p', hpp, oc, hic0, lo', hi', hK, rfl, hlo', hhi'⟩
    · have hye := hf.regs_length f'
      exact packLeafB_builds (o := false) (z := .pos) (z1 := .pos) (scx := .pos) (G0 := .pos) (g1 := .pos) (uc := .pos)
        (gs := .pos) (ac := .pos) (bc := .pos) (oc := .pos) (hic0 := .pos) (loc := .pos) (hic := .pos) (f7 := none)
        (f6 := none) (f8 := none) (f9 := none) (r1 := (.pos, none)) (xk := f') hf hn hm hlo hhi hx h1 h2 h3 nofun nofun nofun
        (fun _ => rfl) (fun _ => rfl) hwb hz0 hk0 hr0 hTv hye (fun hb' hd' => (hkeep.elim hb' hd').elim) (fun _ => rfl)
        (fun _ => rfl) hfo
        (fun _ fg2 R he gx ho hE hmR hloR hhiR hxR =>
          PackIH.build ih hf rfl hmR hloR hhiR hxR hWf hf' ho)
        (fun hb' hd' => (hkeep.elim hb' hd').elim)
        (fun fg2 R c he gx ho hE hcA hsh hr => by
          refine hkk fg2 R [c] he gx ho hE hsh (hr.trans (congrArg some ?_))
          by_cases h0 : mv = 0
          · rw [if_pos (decide_eq_true h0)]; rfl
          · rw [if_neg (by simpa using h0), if_pos (decide_eq_true (hkeep.resolve_left h0))]; rfl)
    · obtain ⟨scx, z1, G0, g1, uc, gs, ac, r1, f7, f8, f9, f6, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hK
      have hye := hf.regs_length p'
      have hWy := Vals.gather_wf e11 hWf
      exact packLeafB_builds (o := false) (z := .pos) (bc := .pos) (loc := oc) (hic := hic0) (xk := xf) (ye := p'.regVals)
        hf hn hm hlo hhi hx h1 h2 h3 nofun nofun nofun (fun _ => rfl) (fun _ => rfl) hwb hz0 hk0 hr0 hTv hye
        (fun _ _ => ⟨y', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, nofun, nofun, nofun⟩) (fun _ => rfl)
        (fun _ => rfl) hfo (fun hb' => (hb'.elim hm0 hnw).elim)
        (fun _ _ y0 hgy fg2 R T' l2 h2' g' he gx ho hE hT' hl2 hh2 hsh hreg => by
          obtain rfl : y0 = y' := Except.ok.inj (hgy.symm.trans e11)
          exact (PackIH.build ih hf hsh hT' hl2 hh2 hreg hWy hpp ho).imp fun _ h => h.1)
        (fun fg2 R c he gx ho hE hcA hsh hr => by
          refine hkk fg2 R [c] he gx ho hE hsh (hr.trans (congrArg some ?_))
          rw [if_neg (by simpa using hm0), if_neg (by simpa using hnw)]
          rw [← hlo', ← hhi']; rfl)

/-- The same at `o = true`: the bounds are `Opt` columns, read as `max · 0` (`hz hsm hem`), and the cut branch's new
bounds are the two `min`s with the `big` mask `bc` (`hcut`'s last three conjuncts). -/
theorem packArr_builds_true {k : Nat} {B : Obj} (hk : k.toUSize.toNat = k) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {A : Obj} (hK : A = .arr B ∨ A = .set B ∨ A = .nonEmpty B) (ih : PackIH I k B) : PackIHo I true k A := by
  rcases hK with rfl | rfl | rfl
  all_goals
    intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
    obtain ⟨p, m, lo, hi, f, rfl, hf⟩ := id hA
    obtain ⟨mv, xlo, xhi, xf⟩ := x
    obtain ⟨hOlo, hOhi, hse, hWf⟩ := hW
    -- a `set`'s and a `nonEmpty`'s `WFOn` add a conjunct on the cells, which packing does not read
    replace hWf : ValsB.WFOn xf fun _ => True := by first | exact hWf | exact hWf.1
    simp only [Cols.regs, Col.regs, List.append_nil, ValsB.regVals, List.cons_append, List.nil_append] at hx
    obtain ⟨hm, hx⟩ := mapM_get_cons hx
    obtain ⟨hlo, hx⟩ := mapM_get_cons hx
    obtain ⟨hhi, hx⟩ := mapM_get_cons hx
    obtain ⟨hb, z, sc, ec, w, z0, r0, f4, Tv, hz, hsm, hem, hwb, hz0, hk0, hr0, hTv, hsplit⟩ :=
      pack_arr_split_true h63 hk (fun i => by
        by_cases hi : P i
        · have := hse i hi; omega
        · rw [ColB.get_unowned hOlo hi, ColB.get_unowned hOhi hi]; omega) hp
    obtain ⟨h1, h2, h3⟩ := cellsBound_facts h63 hb
    rcases hsplit with ⟨hkeep, f', hf', rfl⟩ | ⟨hm0, hnw, y', p', hpp, oc, hic0, bc, y1, y2, hK, rfl, hbc, hlc, hhc⟩
    · have hye := hf.regs_length f'
      exact packLeafB_builds (o := true) (z1 := .pos) (scx := .pos) (G0 := .pos) (g1 := .pos) (uc := .pos)
        (gs := .pos) (ac := .pos) (bc := .pos) (oc := .pos) (hic0 := .pos) (loc := .pos) (hic := .pos) (f7 := none)
        (f6 := none) (f8 := none) (f9 := none) (r1 := (.pos, none)) (xk := f') hf hn hm hlo hhi hx h1 h2 h3 (fun _ => hz)
        (fun _ => hsm) (fun _ => hem) nofun nofun hwb hz0 hk0 hr0 hTv hye (fun hb' hd' => (hkeep.elim hb' hd').elim)
        nofun nofun hfo
        (fun _ fg2 R he gx ho hE hmR hloR hhiR hxR =>
          PackIH.build ih hf rfl hmR hloR hhiR hxR hWf hf' ho)
        (fun hb' hd' => (hkeep.elim hb' hd').elim)
        (fun fg2 R c he gx ho hE hcA hsh hr => by
          refine hkk fg2 R [c] he gx ho hE hsh (hr.trans (congrArg some ?_))
          by_cases h0 : mv = 0
          · rw [if_pos (decide_eq_true h0)]; rfl
          · rw [if_neg (by simpa using h0), if_pos (decide_eq_true (hkeep.resolve_left h0))]; rfl)
    · obtain ⟨scx, z1, G0, g1, uc, gs, ac, r1, f7, f8, f9, f6, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hK
      have hye := hf.regs_length p'
      have hWy := Vals.gather_wf e11 hWf
      exact packLeafB_builds (o := true) (xk := xf) (ye := p'.regVals) (loc := y1.enc) (hic := y2.enc)
        hf hn hm hlo hhi hx h1 h2 h3 (fun _ => hz) (fun _ => hsm) (fun _ => hem) nofun nofun hwb hz0 hk0 hr0 hTv hye
        (fun _ _ => ⟨y', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, fun _ => hbc, fun _ => hlc, fun _ => hhc⟩)
        nofun nofun hfo (fun hb' => (hb'.elim hm0 hnw).elim)
        (fun _ _ y0 hgy fg2 R T' l2 h2' g' he gx ho hE hT' hl2 hh2 hsh hreg => by
          obtain rfl : y0 = y' := Except.ok.inj (hgy.symm.trans e11)
          exact (PackIH.build ih hf hsh hT' hl2 hh2 hreg hWy hpp ho).imp fun _ h => h.1)
        (fun fg2 R c he gx ho hE hcA hsh hr => by
          refine hkk fg2 R [c] he gx ho hE hsh (hr.trans (congrArg some ?_))
          rw [if_neg (by simpa using hm0), if_neg (by simpa using hnw)]
          rfl)
