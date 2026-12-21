module

public import Rel.RepDistinct


public import Rel.Run.Lang.TmGen





-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `innerJoin(a, b, x, y)` fused (`Tm.joinGen`) means its definition `asc(ran(⟨𝟙, x a (y b)°⟩)) ⟨π₁ x, π₂ y⟩`: the
meeting `H` by address is `x a (y b)°` (`Tab.compHit_canon`), with its keys the positions it is the graph of
`i ↦ H[i]`, whose pairs `asc` numbers in the order of `i` (`lt_sorted_unique`), so row `i` of the answer is `x`'s
row `i` beside `y`'s row `H[i]` (`Tab.joinPos_spec`). -/

namespace Rel.Lang

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- **`asc` on a coreflexive `T` means the numbering of its set** (`Tm.AscFn`): the row by its symbol
    (`Prim.den_ascRow`), the prelude's `iasc(T) T` by `iascDen_corefl`. -/
theorem Tm.AscFn.argDen {D : Defs} {B : Obj} {f : Tm .long B} (hf : Tm.AscFn D f) (ρ : Val) (hl : Callee.Tab ρ.δ D)
    {T : _root_.Rel B.El B.El} (hT : ∀ a b, T a b → a = b) : f.argDen ρ [⟨B, B, T⟩] = ascDen B fun b => ∃ c, T b c := by
  cases hf with
  | row ha => simp only [Tm.argDen]; rw [Prim.den_of_sym ha.1 ha.2, Prim.den_ascRow]
  | @call i k _ _ _ _ hi hf =>
    have hk : Val.args [k] [⟨B, B, T⟩] k B B = T := by simp [Val.args, Val.bind]
    rw [(Tm.call_den (hl _ (Defs.find?_mem hf))).2]
    simp only [Tm.den, Tm.argDen, hk]
    rw [Prim.den_of_sym hi.1 hi.2, Prim.den_iascRow, ← iascDen_corefl hT]; rfl

/-- **A `Tm.Corefl` term means a coreflexive** in every valuation: `dom`, `ran`, `pull` are `𝟙 ∩ …` (`Prim.den_domRow`,
    `Prim.den_ranRow`, `Prim.den_pullRow`), and a meet, difference, join of coreflexives is one, and a call where `ρ`
    reads each key `cf` passes as one (`Defs.corefl_den`). -/
theorem Tm.Corefl.den {cf : Calls fun _ _ => Bool} {B : Obj} {t : Tm B B} (h : Tm.Corefl cf t) (ρ : Val)
    (hcf : ∀ c os B, cf c os B B = true → ∀ a b, ρ.δ c os [] B B a b → a = b) : ∀ a b, t.den ρ a b → a = b := by
  induction h with
  | id => exact fun _ _ h => h
  | dom hd => simp only [Tm.den, Tm.argDen]; rw [Prim.den_of_sym hd.1 hd.2, Prim.den_domRow]; exact fun _ _ h => h.1
  | ran hr => simp only [Tm.den, Tm.argDen]; rw [Prim.den_of_sym hr.1 hr.2, Prim.den_ranRow]; exact fun _ _ h => h.1
  | pull hp => simp only [Tm.den, Tm.argDen]; rw [Prim.den_of_sym hp.1 hp.2, Prim.den_pullRow]; exact fun _ _ h => h.1
  | meetL _ ih => exact fun a b h => ih a b h.1
  | meetR _ ih => exact fun a b h => ih a b h.2
  | diff _ ih => exact fun a b h => ih a b h.1
  | join _ _ ihR ihS => exact fun a b h => h.elim (ihR a b) (ihS a b)
  | call h => exact hcf _ _ _ h

/-- **`Defs.corefl` is sound**: where `δ` reads each entry of `D` as its body, a key it passes reads a coreflexive
    (`Tm.Corefl.den` on the entry's body, its calls by the entries after it). -/
theorem Defs.corefl_den {δ : Callee} {D : Defs} (hD : Callee.Tab δ D) :
    ∀ c os B, Defs.corefl D c os B B = true → ∀ a b, δ c os [] B B a b → a = b := by
  have := Defs.read_ind (D := D) (z := fun _ _ => false)
    (f := fun e cf => if h : e.A = e.B then ((h ▸ e.t : Tm e.B e.B).corefl? cf).isSome else false)
    (fun c os A B v => v = true → ∃ h : A = B, ∀ a b, δ c os [] A B a b → h ▸ a = b) (fun _ _ _ _ h => by cases h)
    (fun ⟨c, os, ks, A, B, t⟩ he m hm => by
      dsimp only; split
      · rename_i h; subst h; intro hs
        obtain ⟨⟨hc⟩, -⟩ := Option.isSome_iff_exists.1 hs
        refine ⟨rfl, fun a b hab => ?_⟩
        rw [hD _ he []] at hab
        exact hc.den _ (fun c os B hk a b h => by obtain ⟨e, hh⟩ := hm c os B B hk; cases e; exact hh a b h) a b hab
      · intro h; cases h)
  intro c os B hk a b h
  obtain ⟨e, hh⟩ := this c os B B hk; cases e; exact hh a b h

/-- **`innerJoin`'s body means its definition** `asc(ran(⟨𝟙, X A (Y B)°⟩)) ⟨π₁ X, π₂ Y⟩` with `A`, `B`, `X`, `Y` bound at
    `ka`, `kb`, `kx`, `ky`: each row by its symbol (`Prim.den_of_sym`), each variable read back where it was bound. -/
theorem Tm.JoinBody.den {Dd : Defs} {B D K : Obj} {ka kb kx ky : Nat} {b : Tm .long (.prod B D)}
    (hb : Tm.JoinBody Dd (K := K) ka kb kx ky b) (Aa : _root_.Rel B.El K.El) (Bb : _root_.Rel D.El K.El)
    (X : _root_.Rel Obj.long.El B.El) (Y : _root_.Rel Obj.long.El D.El) (δ : Callee) (hl : Callee.Tab δ Dd) :
    b.den ⟨(Val.args [ka, kb, kx, ky] [⟨B, K, Aa⟩, ⟨D, K, Bb⟩, ⟨.long, B, X⟩, ⟨.long, D, Y⟩]).v, δ⟩ =
      ascDen (.prod .long .long) (fun p => ∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) ((X ≫ Aa) ≫ (Y ≫ Bb)°))° ≫
        (rpair (𝟙 _) ((X ≫ Aa) ≫ (Y ≫ Bb)°))°°) p c) ≫ rpair (graph Prod.fst ≫ X) (graph Prod.snd ≫ Y) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hs, hr⟩ := hb
  have va : Val.args [ka, kb, kx, ky] [⟨B, K, Aa⟩, ⟨D, K, Bb⟩, ⟨.long, B, X⟩, ⟨.long, D, Y⟩] ka B K = Aa := by
    simp [Val.args, Val.bind]
  have vb : Val.args [ka, kb, kx, ky] [⟨B, K, Aa⟩, ⟨D, K, Bb⟩, ⟨.long, B, X⟩, ⟨.long, D, Y⟩] kb D K = Bb := by
    simp [Val.args, Val.bind, Ne.symm h1]
  have vx : Val.args [ka, kb, kx, ky] [⟨B, K, Aa⟩, ⟨D, K, Bb⟩, ⟨.long, B, X⟩, ⟨.long, D, Y⟩] kx .long B = X := by
    simp [Val.args, Val.bind, Ne.symm h2, Ne.symm h4]
  have vy : Val.args [ka, kb, kx, ky] [⟨B, K, Aa⟩, ⟨D, K, Bb⟩, ⟨.long, B, X⟩, ⟨.long, D, Y⟩] ky .long D = Y := by
    simp [Val.args, Val.bind, Ne.symm h3, Ne.symm h5, Ne.symm h6]
  simp only [Tm.den, Tm.argDen, va, vb, vx, vy]
  rw [Prim.den_of_sym hr.1 hr.2, Prim.den_ranRow, hs.argDen _ hl fun _ _ h => h.1]

/-- A word read as an `Int64` that is `Int64.ofNat r`, `r < 2^63`, has `toNat` `r`. -/
theorem toInt64_eq_ofNat {u : UInt64} {r : Nat} (hr : r < 2 ^ 63) (h : u.toInt64 = Int64.ofNat r) : u.toNat = r := by
  have e := congrArg Int64.toUInt64 h
  simp at e
  rw [e]; simp; omega

/-- What `Tab.joinPos` answering `some T` ran: both sides below `2^63` rows with their positions as keys, the meeting
    `⟨x.n, Hk, Hv⟩` by address with the positions as keys, `y`'s values `G` gathered at `Hv`, `T` beside `x`'s. -/
theorem Tab.joinPos_ok {B D : Obj} {t : QAtomicType} {fa : (n : USize) → Vals B n → Vals (.atom t) n}
    {fb : (n : USize) → Vals D n → Vals (.atom t) n} {x : Tab .long B} {y : Tab .long D} {T : Tab .long (.prod B D)}
    (h : Tab.joinPos fa fb x y = .ok (some T)) :
    ∃ (Hk Hv : Vals .long x.n) (G : Vals D x.n), x.n.toNat < 2 ^ 63 ∧ y.n.toNat < 2 ^ 63 ∧
      x.keysArePos = .ok true ∧ y.keysArePos = .ok true ∧
      Tab.compHit (⟨x.n, x.key, fa x.n x.val⟩ : Tab .long (.atom t)) (⟨y.n, fb y.n y.val, y.key⟩ : Tab (.atom t) .long) =
        .ok (some ⟨x.n, Hk, Hv⟩) ∧ (⟨x.n, Hk, Hv⟩ : Tab .long .long).keysArePos = .ok true ∧
      ValsB.gather x.n (Arr.enc (t := .i64) Hv) y.val = .ok G ∧ T = ⟨x.n, x.key, (x.val, G)⟩ := by
  unfold Tab.joinPos at h
  split at h; · cases h
  rename_i hxn
  split at h; · cases h
  rename_i hyn
  obtain ⟨kx, hkx, h⟩ := GenK.bind_ok h
  cases kx; · simp [pure, Except.pure] at h
  obtain ⟨ky, hky, h⟩ := GenK.bind_ok h
  cases ky; · simp [pure, Except.pure] at h
  obtain ⟨Ho, hH, h⟩ := GenK.bind_ok h
  rcases Ho with _ | ⟨Hn, Hk, Hv⟩
  · simp [pure, Except.pure] at h
  dsimp only at h
  split at h; · simp [pure, Except.pure] at h
  rename_i hHn
  obtain rfl : Hn = x.n := Classical.not_not.1 hHn
  obtain ⟨kH, hkH, h⟩ := GenK.bind_ok h
  cases kH; · simp [pure, Except.pure] at h
  obtain ⟨G, hG, h⟩ := GenK.bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
  exact ⟨Hk, Hv, G, by omega, by omega, hkx, hky, hH, hkH, hG, h.symm⟩

/-- **`joinPos` keeps `Tab.WF`**: `x`'s columns beside `y`'s values gathered (`Vals.gather_wf`). -/
theorem Tab.joinPos_wf {B D : Obj} {t : QAtomicType} {fa : (n : USize) → Vals B n → Vals (.atom t) n}
    {fb : (n : USize) → Vals D n → Vals (.atom t) n} {x : Tab .long B} {y : Tab .long D} {T : Tab .long (.prod B D)}
    (h : Tab.joinPos fa fb x y = .ok (some T)) (wx : x.WF) (wy : y.WF) : T.WF := by
  obtain ⟨_, _, _, -, -, -, -, -, -, hG, rfl⟩ := Tab.joinPos_ok h
  exact ⟨wx.1, wx.2, Vals.gather_wf hG wy.2⟩

/-- **`x`'s rows beside the rows of `y` they meet are `innerJoin`'s definition** `asc(ran(⟨𝟙, J⟩)) ⟨π₁ X, π₂ Y⟩`,
    `J = X A (Y B)°`, `X = rep x`, `Y = rep y`, where both keys are the positions and row `r` of `x` meets exactly the
    row `H r` of `y`, which `G` reads at `r`: `J` is `r ↦ H r`, the pairs `(r, H r)` ascend in `r`, so `asc` numbers
    pair `r` as `r` (`lt_sorted_unique`). -/
theorem Tab.joinAt_spec {B D : Obj} {t : QAtomicType} {x : Tab .long B} {y : Tab .long D} {G : Vals D x.n}
    (Aa : _root_.Rel B.El (Obj.atom t).El) (Bb : _root_.Rel D.El (Obj.atom t).El)
    (hn : x.n.toNat < 2 ^ 63) (hm : y.n.toNat < 2 ^ 63) (kx : ∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1)
    (ky : ∀ i : Fin y.n.toNat, y.key.row i = Int64.ofNat i.1)
    (hH : ∀ r : Fin x.n.toNat, ∃ i : Fin y.n.toNat,
      (∀ j, ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°) (Int64.ofNat r.1) j ↔ j = Int64.ofNat i.1) ∧ G.row r = y.val.row i) :
    rep (⟨x.n, x.key, (x.val, G)⟩ : Tab .long (.prod B D)) = ascDen (.prod .long .long) (fun p => ∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°))° ≫
        (rpair (𝟙 _) ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°))°°) p c) ≫
      rpair (graph Prod.fst ≫ rep x) (graph Prod.snd ≫ rep y) := by
  choose H hJr hG using hH
  have toI : ∀ i, i < 2 ^ 63 → (Int64.ofNat i).toInt = i := fun i hi => Int64.toInt_ofNat_of_lt (by omega)
  have ofI : ∀ i j, i < 2 ^ 63 → j < 2 ^ 63 → Int64.ofNat i = Int64.ofNat j → i = j := fun i j hi hj e => by
    have := congrArg Int64.toInt e; rw [toI i hi, toI j hj] at this; exact_mod_cast this
  -- `J` relates only positions of `x`, each to its one row of `y`
  have hJ : ∀ i j, ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°) i j ↔
      ∃ r : Fin x.n.toNat, Int64.ofNat r.1 = i ∧ Int64.ofNat (H r).1 = j := fun i j =>
    ⟨fun hij => by
      obtain ⟨_, ⟨_, ⟨r, hr, _⟩, _⟩, _⟩ := id hij
      rw [kx r] at hr; subst hr
      exact ⟨r, rfl, ((hJr r j).1 hij).symm⟩,
     fun ⟨r, h1, h2⟩ => by subst h1 h2; exact (hJr r _).2 rfl⟩
  have hY : ∀ r : Fin x.n.toNat, ∃ i : Fin y.n.toNat, Int64.ofNat (H r).1 = Int64.ofNat i.1 ∧ G.row r = y.val.row i :=
    fun r => ⟨H r, rfl, hG r⟩
  generalize (rep x ≫ Aa) ≫ (rep y ≫ Bb)° = J at hJ ⊢
  have hp : ∀ p : (Obj.prod .long .long).El, (∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) J)° ≫ (rpair (𝟙 _) J)°°) p c) ↔ J p.1 p.2 :=
    fun p => ⟨fun ⟨_, _, i, ⟨e, hj⟩, _⟩ => e ▸ hj, fun hj => ⟨p, rfl, p.1, ⟨rfl, hj⟩, ⟨rfl, hj⟩⟩⟩
  have hmem : ∀ p : (Obj.prod .long .long).El,
      p ∈ List.ofFn (fun r : Fin x.n.toNat => ((Int64.ofNat r.1, Int64.ofNat (H r).1) : (Obj.prod .long .long).El)) ↔ J p.1 p.2 :=
    fun p => by
      rw [List.mem_ofFn, hJ]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨r, rfl, rfl⟩
      · rintro ⟨r, h1, h2⟩; exact ⟨r, Prod.ext h1 h2⟩
  have hsorted : (List.ofFn (fun r : Fin x.n.toNat => ((Int64.ofNat r.1, Int64.ofNat (H r).1) : (Obj.prod .long .long).El))).Pairwise
      (Obj.prod .long .long).lt := by
    rw [List.pairwise_ofFn, Obj.lt_prod_lex]
    intro i j hij
    apply Prod.Lex.left
    rw [Obj.lt_atom .i64, Int64.lt_iff_toInt_lt, toI _ (by omega), toI _ (by omega)]
    have := Fin.lt_iff_val_lt_val.1 hij; omega
  have hasc : ∀ k p, ascDen (.prod .long .long) (fun p => ∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) J)° ≫ (rpair (𝟙 _) J)°°) p c) k p ↔
      ∃ r : Fin x.n.toNat, k = Int64.ofNat r.1 ∧ p = (Int64.ofNat r.1, Int64.ofNat (H r).1) := fun k p => by
    unfold ascDen
    simp only [hp]
    constructor
    · rintro ⟨ys, hys, hm', m, hk, rfl⟩
      obtain rfl := lt_sorted_unique hys hsorted fun b => (hm' b).trans (hmem b).symm
      obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.1 hk
      rw [List.length_ofFn] at hk'
      exact ⟨⟨m, hk'⟩, rfl, by rw [← e, List.getElem_ofFn]⟩
    · rintro ⟨r, rfl, rfl⟩
      exact ⟨_, hsorted, hmem, r.1, by simp, rfl⟩
  funext k q; apply propext
  obtain ⟨v, w⟩ := q
  constructor
  · rintro ⟨r, hk, hv⟩
    obtain ⟨i, e1, e2⟩ := hY r
    refine ⟨(Int64.ofNat r.1, Int64.ofNat (H r).1), (hasc k _).2 ⟨r, by rw [← hk, kx r], rfl⟩,
      ⟨_, rfl, r, kx r, congrArg Prod.fst hv⟩, ⟨_, rfl, i, (ky i).trans e1.symm, e2.symm.trans (congrArg Prod.snd hv)⟩⟩
  · rintro ⟨p, ha, ⟨q, hq, r1, e1, e2⟩, ⟨q', hq', r2, e3, e4⟩⟩
    obtain ⟨r, rfl, rfl⟩ := (hasc k p).1 ha
    obtain ⟨i, e5, e6⟩ := hY r
    have hr1 : r1 = r := Fin.ext (ofI _ _ (by omega) (by omega) ((kx r1).symm.trans (e1.trans hq)))
    have hr2 : r2 = i := Fin.ext (ofI _ _ (by omega) (by omega) ((ky r2).symm.trans (e3.trans (hq'.trans e5))))
    subst hr1 hr2
    exact ⟨r1, kx r1, Prod.ext e2 (e6.trans e4)⟩


/-- **`joinPos` is `innerJoin`'s definition** `asc(ran(⟨𝟙, J⟩)) ⟨π₁ X, π₂ Y⟩`, `J = X A (Y B)°`, `X = rep x`,
    `Y = rep y`, where `A`, `B` read row `i` as `fa`, `fb` do: the meeting `H` is `J` (`compHit_canon`,
    `canon_holds`), with its keys the positions `J` is `i ↦ H[i]` on `i < n`, and `Y` reads `H[i]` at row `H[i]`
    (`keysArePos_pos`), so `Tab.joinAt_spec` applies. -/
theorem Tab.joinPos_spec {B D : Obj} {t : QAtomicType} {fa : (n : USize) → Vals B n → Vals (.atom t) n}
    {fb : (n : USize) → Vals D n → Vals (.atom t) n} {x : Tab .long B} {y : Tab .long D} {T : Tab .long (.prod B D)}
    (Aa : _root_.Rel B.El (Obj.atom t).El) (Bb : _root_.Rel D.El (Obj.atom t).El)
    (hA : ∀ (i : Fin x.n.toNat) s, Aa (x.val.row i) s ↔ (fa x.n x.val).row i = s)
    (hB : ∀ (j : Fin y.n.toNat) s, Bb (y.val.row j) s ↔ (fb y.n y.val).row j = s)
    (wx : x.WF) (wy : y.WF) (wa : Vals.WF (fa x.n x.val)) (wb : Vals.WF (fb y.n y.val))
    (h : Tab.joinPos fa fb x y = .ok (some T)) :
    rep T = ascDen (.prod .long .long) (fun p => ∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°))° ≫
        (rpair (𝟙 _) ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°))°°) p c) ≫
      rpair (graph Prod.fst ≫ rep x) (graph Prod.snd ≫ rep y) := by
  obtain ⟨Hk, Hv, G, hn, hm, hkx, hky, hH, hkH, hG, rfl⟩ := Tab.joinPos_ok h
  have toI : ∀ i, i < 2 ^ 63 → (Int64.ofNat i).toInt = i := fun i hi => Int64.toInt_ofNat_of_lt (by omega)
  have ofI : ∀ i j, i < 2 ^ 63 → j < 2 ^ 63 → Int64.ofNat i = Int64.ofNat j → i = j := fun i j hi hj e => by
    have := congrArg Int64.toInt e; rw [toI i hi, toI j hj] at this; exact_mod_cast this
  have kx : ∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos hkx hn i, toI i.1 (by omega)])
  have ky : ∀ i : Fin y.n.toNat, y.key.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos hky hm i, toI i.1 (by omega)])
  have kH : ∀ i : Fin x.n.toNat, Hk.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos (x := ⟨x.n, Hk, Hv⟩) hkH hn i, toI i.1 (by omega)])
  obtain ⟨U, hU, wU, hUH⟩ := Tab.compHit_canon hH ⟨wx.1, wa⟩ ⟨wb, wy.1⟩
  -- the meeting rows are `J`, each row `r` the pair `(r, H[r])`
  have hJ : ∀ i j, ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°) i j ↔ ∃ r : Fin x.n.toNat, Int64.ofNat r.1 = i ∧ Hv.row r = j :=
    fun i j => by
      have e : Tab.Holds (⟨x.n, Hk, Hv⟩ : Tab .long .long) i j ↔ ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°) i j := by
        rw [Tab.canon_holds hU wU, hUH]
        constructor
        · rintro ⟨s, ⟨r, hr1, hr2⟩, ⟨r', hr1', hr2'⟩⟩
          exact ⟨s, ⟨x.val.row r, ⟨r, hr1, rfl⟩, (hA r s).2 hr2⟩, ⟨y.val.row r', ⟨r', hr2', rfl⟩, (hB r' s).2 hr1'⟩⟩
        · rintro ⟨s, ⟨v, ⟨r, hr1, rfl⟩, hv⟩, ⟨w, ⟨r', hr1', rfl⟩, hw⟩⟩
          exact ⟨s, ⟨r, hr1, (hA r s).1 hv⟩, ⟨r', (hB r' s).1 hw, hr1'⟩⟩
      rw [← e]
      exact ⟨fun ⟨r, h1, h2⟩ => ⟨r, (kH r).symm.trans h1, h2⟩, fun ⟨r, h1, h2⟩ => ⟨r, (kH r).trans h1, h2⟩⟩
  -- row `r` of the meeting is a position of `y`, the one `G` reads at `r`
  have hY : ∀ r : Fin x.n.toNat, ∃ i : Fin y.n.toNat, Hv.row r = Int64.ofNat i.1 ∧ G.row r = y.val.row i := fun r => by
    obtain ⟨_, -, _, ⟨r', e1, -⟩, -⟩ := (hJ _ _).2 ⟨r, rfl, rfl⟩
    obtain ⟨i, hi, hg⟩ := ValsB.gather_row y.val hG r
    have hw : Hv.row r = ((Enc.raw .i64 x.n (Arr.enc (t := .i64) Hv))[r.1]?.getD 0).toInt64 := by
      rw [Vals.row_atom, Arr.get_i64]
    have e2 : Hv.row r = Int64.ofNat r'.1 := e1.symm.trans (ky r')
    have : i = r' := Fin.ext (hi.symm.trans (toInt64_eq_ofNat (by omega) (hw.symm.trans e2)))
    subst this
    exact ⟨i, e2, hg⟩
  refine Tab.joinAt_spec Aa Bb hn hm kx ky fun r => ?_
  obtain ⟨i, e1, e2⟩ := hY r
  refine ⟨i, fun j => (hJ _ j).trans ⟨fun ⟨r', h1, h2⟩ => ?_, fun hj => ⟨r, rfl, e1.trans hj.symm⟩⟩, e2⟩
  obtain rfl : r' = r := Fin.ext (ofI _ _ (by omega) (by omega) h1)
  exact h2.symm.trans e1

/-- What `Tab.joinRuns` answering `some T` ran: `Tab.joinPos`, or, with both sides below `2^63` rows and their positions
    as keys, `kseen`'s `m` runs (groups `g`, first rows `f`) of `x`'s values `a`, the meeting `⟨m, Hk, Hv⟩` of the run
    positions `P` to `a` at `f` (`aF`) with `y` by address with the positions as keys, `y`'s values `V` gathered at
    `Hv` and `G` at `g`, `T` beside `x`'s. -/
theorem Tab.joinRuns_ok {B D : Obj} {t : QAtomicType} {fa : (n : USize) → Vals B n → Vals (.atom t) n}
    {fb : (n : USize) → Vals D n → Vals (.atom t) n} {x : Tab .long B} {y : Tab .long D} {T : Tab .long (.prod B D)} (h : Tab.joinRuns fa fb x y = .ok (some T)) :
    Tab.joinPos fa fb x y = .ok (some T) ∨
    ∃ (es : List (AscKey × Enc)) (m : Nat) (g f : Enc) (P : Vals .long m.toUSize) (aF : Vals (.atom t) m.toUSize)
      (Hk Hv : Vals .long m.toUSize) (V : Vals D m.toUSize) (G : Vals D x.n),
      x.n.toNat < 2 ^ 63 ∧ y.n.toNat < 2 ^ 63 ∧ x.keysArePos = .ok true ∧ y.keysArePos = .ok true ∧
      ValsB.cols (fa x.n x.val) = .ok es ∧ kseen x.n es = .ok (m, g, f) ∧ Arr.pos m.toUSize = .ok P ∧
      ValsB.gather m.toUSize f (fa x.n x.val) = .ok aF ∧
      Tab.compHit (⟨m.toUSize, P, aF⟩ : Tab .long (.atom t)) (⟨y.n, fb y.n y.val, y.key⟩ : Tab (.atom t) .long) =
        .ok (some ⟨m.toUSize, Hk, Hv⟩) ∧ (⟨m.toUSize, Hk, Hv⟩ : Tab .long .long).keysArePos = .ok true ∧
      ValsB.gather m.toUSize (Arr.enc (t := .i64) Hv) y.val = .ok V ∧ ValsB.gather x.n g V = .ok G ∧
      T = ⟨x.n, x.key, (x.val, G)⟩ := by
  unfold Tab.joinRuns at h
  split at h; · cases h
  rename_i hxn
  split at h; · cases h
  rename_i hyn
  obtain ⟨kx, hkx, h⟩ := GenK.bind_ok h
  cases kx; · simp [pure, Except.pure] at h
  obtain ⟨ky, hky, h⟩ := GenK.bind_ok h
  cases ky; · simp [pure, Except.pure] at h
  obtain ⟨es, hes, h⟩ := GenK.bind_ok h
  rcases hks : kseen x.n es with _ | ⟨m, g, f⟩ <;> rw [hks] at h
  · exact .inl h
  dsimp only at h
  obtain ⟨P, hP, h⟩ := GenK.bind_ok h
  obtain ⟨aF, haF, h⟩ := GenK.bind_ok h
  obtain ⟨Ho, hH, h⟩ := GenK.bind_ok h
  rcases Ho with _ | ⟨Hn, Hk, Hv⟩
  · simp [pure, Except.pure] at h
  dsimp only at h
  split at h; · simp [pure, Except.pure] at h
  rename_i hHn
  obtain rfl : Hn = m.toUSize := Classical.not_not.1 hHn
  obtain ⟨kH, hkH, h⟩ := GenK.bind_ok h
  cases kH; · simp [pure, Except.pure] at h
  obtain ⟨V, hV, h⟩ := GenK.bind_ok h
  obtain ⟨G, hG, h⟩ := GenK.bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
  exact .inr ⟨es, m, g, f, P, aF, Hk, Hv, V, G, by omega, by omega, hkx, hky, hes, hks, hP, haF, hH, hkH, hV, hG,
    h.symm⟩

/-- **`joinRuns` keeps `Tab.WF`**: `joinPos`'s, or `x`'s columns beside `y`'s values gathered twice
    (`Vals.gather_wf`). -/
theorem Tab.joinRuns_wf {B D : Obj} {t : QAtomicType} {fa : (n : USize) → Vals B n → Vals (.atom t) n}
    {fb : (n : USize) → Vals D n → Vals (.atom t) n} {x : Tab .long B} {y : Tab .long D} {T : Tab .long (.prod B D)} (h : Tab.joinRuns fa fb x y = .ok (some T)) (wx : x.WF) (wy : y.WF) : T.WF := by
  rcases Tab.joinRuns_ok h with h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, hG, rfl⟩
  · exact Tab.joinPos_wf h wx wy
  · exact ⟨wx.1, wx.2, Vals.gather_wf hG (Vals.gather_wf hV wy.2)⟩

/-- **`joinRuns` is `innerJoin`'s definition**, as `joinPos` is (`Tab.joinPos_spec`): row `r` lies in run `q = g[r]`,
    whose first row holds `r`'s value (`firsts_spec`, `Vals.seenKey_iff_row`), so `r` meets exactly the rows of `y`
    run `q` meets, the one row `Hv[q]` (`compHit_canon`, keys the positions), which `G` reads at `r` through `V` at
    `q`; `Tab.joinAt_spec` then. -/
theorem Tab.joinRuns_spec {B D : Obj} {t : QAtomicType} {fa : (n : USize) → Vals B n → Vals (.atom t) n}
    {fb : (n : USize) → Vals D n → Vals (.atom t) n} {x : Tab .long B} {y : Tab .long D} {T : Tab .long (.prod B D)}
    (Aa : _root_.Rel B.El (Obj.atom t).El) (Bb : _root_.Rel D.El (Obj.atom t).El)
    (hA : ∀ (i : Fin x.n.toNat) s, Aa (x.val.row i) s ↔ (fa x.n x.val).row i = s)
    (hB : ∀ (j : Fin y.n.toNat) s, Bb (y.val.row j) s ↔ (fb y.n y.val).row j = s)
    (wx : x.WF) (wy : y.WF) (wa : Vals.WF (fa x.n x.val)) (wb : Vals.WF (fb y.n y.val))
    (h : Tab.joinRuns fa fb x y = .ok (some T)) :
    rep T = ascDen (.prod .long .long) (fun p => ∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°))° ≫
        (rpair (𝟙 _) ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°))°°) p c) ≫
      rpair (graph Prod.fst ≫ rep x) (graph Prod.snd ≫ rep y) := by
  rcases Tab.joinRuns_ok h with h | ⟨es, m, g, f, P, aF, Hk, Hv, V, G, hn, hm, hkx, hky, hes, hks, hP, hgF, hH, hkH,
    hV, hG, rfl⟩
  · exact Tab.joinPos_spec Aa Bb hA hB wx wy wa wb h
  have toI : ∀ i, i < 2 ^ 63 → (Int64.ofNat i).toInt = i := fun i hi => Int64.toInt_ofNat_of_lt (by omega)
  have ofI : ∀ i j, i < 2 ^ 63 → j < 2 ^ 63 → Int64.ofNat i = Int64.ofNat j → i = j := fun i j hi hj e => by
    have := congrArg Int64.toInt e; rw [toI i hi, toI j hj] at this; exact_mod_cast this
  have kx : ∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos hkx hn i, toI i.1 (by omega)])
  have ky : ∀ i : Fin y.n.toNat, y.key.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos hky hm i, toI i.1 (by omega)])
  -- the runs: `kseen`'s groups `g` and first rows `F` of the codes of `a`
  obtain ⟨hkF, hg, hf⟩ := Verify.kseen_ok hks
  have hlast := (Verify.firsts_spec (Verify.seenKey x.n es) x.n.toNat).2.2.2.2.2
  have hkn : m ≤ x.n.toNat := by
    rw [hkF]; unfold Verify.firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hmU : m.toUSize.toNat = m := USize.toNat_ofNat_of_lt' (by have := x.n.toNat_lt_size; omega)
  have hmn : m.toUSize.toNat < 2 ^ 63 := by omega
  have hrf : Enc.raw .i64 m.toUSize f =
      ((Verify.firstsOf (Verify.seenKey x.n es) x.n.toNat).map Nat.toUInt64).toArray := by
    rw [hf]; exact (Verify.wordsFoR_closed _ (by rw [hmU, hkF]; simp)).2.1
  have hrg : Enc.raw .i64 x.n g = Array.ofFn (n := x.n.toNat) fun i =>
      (Verify.groupOf (Verify.seenKey x.n es) x.n.toNat i.1).toUInt64 := by
    rw [hg]; exact (Verify.wordsFoR_closed _ (by simp)).2.1
  have hnub : Vals.nub (fa x.n x.val) = .ok ⟨m.toUSize, aF⟩ := by
    simp only [Vals.nub, show ¬ 2 ^ 63 ≤ x.n.toNat by omega, ↓reduceIte, hes]
    show Except.bind (Except.ok es) _ = _
    simp only [Except.bind, hks, hgF, Functor.map, Except.map]
  have hK := Vals.seenKey_iff_row hnub wa hes
  -- `aF` holds at run `q` the value at its first row `F[q]`
  have hrow : ∀ q : Fin m.toUSize.toNat, ∃ i : Fin x.n.toNat,
      (Verify.firstsOf (Verify.seenKey x.n es) x.n.toNat)[q.1]? = some i.1 ∧
        ValsB.row aF q = ValsB.row (fa x.n x.val) i := fun q => by
    obtain ⟨i, e, hr⟩ := ValsB.gather_row (fa x.n x.val) hgF q
    refine ⟨i, ?_, hr⟩
    have hrl : q.1 < (Verify.firstsOf (Verify.seenKey x.n es) x.n.toNat).length := by have := q.2; omega
    have hq := Verify.firsts_lt _ _ (List.getElem_mem hrl)
    rw [hrf] at e
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hrl, Option.map_some,
      Option.getD_some] at e
    rw [List.getElem?_eq_getElem hrl, ← e]; congr 1; simp; omega
  -- row `r` lies in run `q = g[r]`, whose value at `aF` is `r`'s
  have hgrp : ∀ r : Fin x.n.toNat, ∃ q : Fin m.toUSize.toNat, ((Enc.raw .i64 x.n g)[r.1]?.getD 0).toNat = q.1 ∧
      ValsB.row aF q = ValsB.row (fa x.n x.val) r := fun r => by
    obtain ⟨hq, _, hkey, _⟩ := hlast r.1 r.2
    have hq' : Verify.groupOf (Verify.seenKey x.n es) x.n.toNat r.1 < m.toUSize.toNat := by rw [hmU, hkF]; exact hq
    refine ⟨⟨_, hq'⟩, ?_, ?_⟩
    · rw [hrg]; simp only [Array.getElem?_ofFn, r.2, dite_true, Option.getD_some]; simp; omega
    · obtain ⟨i, hi, e⟩ := hrow ⟨_, hq'⟩
      rw [e]
      have hi' : i.1 = (Verify.firstsOf (Verify.seenKey x.n es) x.n.toNat)[Verify.groupOf (Verify.seenKey x.n es) x.n.toNat r.1]'hq :=
        Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans hi).symm
      exact (hK i r).1 (by rw [hi']; exact hkey)
  -- run `q` meets exactly the row `Hv[q]` of `y` (`compHit_canon`, both keys the positions)
  obtain ⟨U, hU, wU, hUH⟩ := Tab.compHit_canon hH ⟨trivial, Vals.gather_wf hgF wa⟩ ⟨wb, wy.1⟩
  have kP : ∀ q : Fin m.toUSize.toNat, ValsB.row (o := false) (A := .long) P q = Int64.ofNat q.1 := fun q =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP hmn q, toI _ (by omega)])
  have kH : ∀ q : Fin m.toUSize.toNat, Hk.row q = Int64.ofNat q.1 := fun q =>
    Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos (x := ⟨m.toUSize, Hk, Hv⟩) hkH hmn q, toI q.1 (by omega)])
  have hJ' : ∀ (q : Fin m.toUSize.toNat) j, (∃ i : Fin y.n.toNat,
      (fb y.n y.val).row i = ValsB.row aF q ∧ y.key.row i = j) ↔ Hv.row q = j := fun q j => by
    have e := (Tab.canon_holds hU wU (Int64.ofNat q.1) j).trans (hUH _ _)
    constructor
    · rintro ⟨i, h1, h2⟩
      obtain ⟨q', e1, e2⟩ := e.2 ⟨_, ⟨q, kP q, rfl⟩, ⟨i, h1, h2⟩⟩
      obtain rfl : q' = q := Fin.ext (ofI _ _ (by have : q'.1 < m.toUSize.toNat := q'.2; omega)
        (by have := q.2; omega) ((kH q').symm.trans e1))
      exact e2
    · rintro rfl
      obtain ⟨_, ⟨q', e1, e2⟩, ⟨i, h1, h2⟩⟩ := e.1 ⟨q, kH q, rfl⟩
      obtain rfl : q' = q := Fin.ext (ofI _ _ (by have : q'.1 < m.toUSize.toNat := q'.2; omega)
        (by have := q.2; omega) ((kP q').symm.trans e1))
      exact ⟨i, h1.trans e2.symm, h2⟩
  refine Tab.joinAt_spec Aa Bb hn hm kx ky fun r => ?_
  obtain ⟨q, hq, hqr⟩ := hgrp r
  have hJr : ∀ j, ((rep x ≫ Aa) ≫ (rep y ≫ Bb)°) (Int64.ofNat r.1) j ↔ Hv.row q = j := fun j => by
    rw [← hJ' q j, hqr]
    constructor
    · rintro ⟨s, ⟨v, ⟨r', e1, rfl⟩, hv⟩, ⟨w, ⟨i, e2, rfl⟩, hw⟩⟩
      obtain rfl : r' = r := Fin.ext (ofI _ _ (by omega) (by omega) ((kx r').symm.trans e1))
      exact ⟨i, ((hB i s).1 hw).trans ((hA r' s).1 hv).symm, e2⟩
    · rintro ⟨i, e1, e2⟩
      exact ⟨_, ⟨_, ⟨r, kx r, rfl⟩, (hA r _).2 rfl⟩, ⟨_, ⟨i, e2, rfl⟩, (hB i _).2 e1⟩⟩
  -- `Hv[q]` is the position `i` of a row of `y`, which `V` reads at `q` and `G` at `r`
  obtain ⟨i, -, e2⟩ := (hJ' q _).2 rfl
  have e3 : Hv.row q = Int64.ofNat i.1 := e2.symm.trans (ky i)
  have hw : Hv.row q = ((Enc.raw .i64 m.toUSize (Arr.enc (t := .i64) Hv))[q.1]?.getD 0).toInt64 := by
    rw [Vals.row_atom, Arr.get_i64]
  obtain ⟨q', hq', hGq⟩ := ValsB.gather_row V hG r
  obtain rfl : q' = q := Fin.ext (hq'.symm.trans hq)
  obtain ⟨i', hi', hVi⟩ := ValsB.gather_row y.val hV q'
  obtain rfl : i' = i := Fin.ext (hi'.symm.trans (toInt64_eq_ofNat (by have := i.2; omega) (hw.symm.trans e3)))
  exact ⟨i', fun j => by rw [hJr j, e3]; exact eq_comm, hGq.trans hVi⟩

end Rel.Lang
