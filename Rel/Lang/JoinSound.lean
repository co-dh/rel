module

public import Rel.RepDistinct
public import Rel.RepTabComp
public import Rel.RepCanon
public import Rel.Run.Lang.TmGen
public import Rel.Lang.GenKSpec
public import Rel.Lang.DfnLaw
public import Rel.AscOrder
public import Rel.ObjOrder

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

/-- Two rows with one symbol and one reading of their objects mean one relation (`Prim.den` reads only these). -/
theorem Prim.den_of_sym {r r' : Prim} {A B : Obj} {ss : List Sem} (hs : r.sym = r'.sym)
    (ho : r.objs A B (ss.map fun s => (s.1, s.2.1)) = r'.objs A B (ss.map fun s => (s.1, s.2.1))) :
    Prim.den r A B ss = Prim.den r' A B ss := by
  unfold Prim.den; rw [hs, ho]

/-- **`innerJoin`'s body means its definition** `asc(ran(⟨𝟙, X A (Y B)°⟩)) ⟨π₁ X, π₂ Y⟩` with `A`, `B`, `X`, `Y` bound at
    `ka`, `kb`, `kx`, `ky`: each row by its symbol (`Prim.den_of_sym`), each variable read back where it was bound. -/
theorem Tm.JoinBody.den {B D K : Obj} {ka kb kx ky : Nat} {b : Tm .long (.prod B D)}
    (hb : Tm.JoinBody (K := K) ka kb kx ky b) (Aa : _root_.Rel B.El K.El) (Bb : _root_.Rel D.El K.El)
    (X : _root_.Rel Obj.long.El B.El) (Y : _root_.Rel Obj.long.El D.El) :
    b.den (Val.args [ka, kb, kx, ky] [⟨B, K, Aa⟩, ⟨D, K, Bb⟩, ⟨.long, B, X⟩, ⟨.long, D, Y⟩]) =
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
  rw [Prim.den_of_sym hs.1 hs.2, Prim.den_ascRow, Prim.den_of_sym hr.1 hr.2, Prim.den_ranRow]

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

/-- **`joinPos` is `innerJoin`'s definition** `asc(ran(⟨𝟙, J⟩)) ⟨π₁ X, π₂ Y⟩`, `J = X A (Y B)°`, `X = rep x`,
    `Y = rep y`, where `A`, `B` read row `i` as `fa`, `fb` do: the meeting `H` is `J` (`compHit_canon`,
    `canon_holds`), with its keys the positions `J` is `i ↦ H[i]` on `i < n`, the pairs `(i, H[i])` ascend in `i`, so
    `asc` numbers pair `i` as `i` (`lt_sorted_unique`), and `Y` reads `H[i]` at row `H[i]` (`keysArePos_pos`). -/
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
  generalize (rep x ≫ Aa) ≫ (rep y ≫ Bb)° = J at hJ ⊢
  have hp : ∀ p : (Obj.prod .long .long).El, (∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) J)° ≫ (rpair (𝟙 _) J)°°) p c) ↔ J p.1 p.2 :=
    fun p => ⟨fun ⟨_, _, i, ⟨e, hj⟩, _⟩ => e ▸ hj, fun hj => ⟨p, rfl, p.1, ⟨rfl, hj⟩, ⟨rfl, hj⟩⟩⟩
  have hmem : ∀ p : (Obj.prod .long .long).El,
      p ∈ List.ofFn (fun r : Fin x.n.toNat => ((Int64.ofNat r.1, Hv.row r) : (Obj.prod .long .long).El)) ↔ J p.1 p.2 :=
    fun p => by
      rw [List.mem_ofFn, hJ]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨r, rfl, rfl⟩
      · rintro ⟨r, h1, h2⟩; exact ⟨r, Prod.ext h1 h2⟩
  have hsorted : (List.ofFn (fun r : Fin x.n.toNat => ((Int64.ofNat r.1, Hv.row r) : (Obj.prod .long .long).El))).Pairwise
      (Obj.prod .long .long).lt := by
    rw [List.pairwise_ofFn, Obj.lt_prod_lex]
    intro i j hij
    apply Prod.Lex.left
    rw [Obj.lt_atom .i64, Int64.lt_iff_toInt_lt, toI _ (by omega), toI _ (by omega)]
    have := Fin.lt_iff_val_lt_val.1 hij; omega
  have hasc : ∀ k p, ascDen (.prod .long .long) (fun p => ∃ c, (𝟙 _ ⊓ (rpair (𝟙 _) J)° ≫ (rpair (𝟙 _) J)°°) p c) k p ↔
      ∃ r : Fin x.n.toNat, k = Int64.ofNat r.1 ∧ p = (Int64.ofNat r.1, Hv.row r) := fun k p => by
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
    refine ⟨(Int64.ofNat r.1, Hv.row r), (hasc k _).2 ⟨r, by rw [← hk, kx r], rfl⟩,
      ⟨_, rfl, r, kx r, congrArg Prod.fst hv⟩, ⟨_, rfl, i, (ky i).trans e1.symm, e2.symm.trans (congrArg Prod.snd hv)⟩⟩
  · rintro ⟨p, ha, ⟨q, hq, r1, e1, e2⟩, ⟨q', hq', r2, e3, e4⟩⟩
    obtain ⟨r, rfl, rfl⟩ := (hasc k p).1 ha
    obtain ⟨i, e5, e6⟩ := hY r
    have hr1 : r1 = r := Fin.ext (ofI _ _ (by omega) (by omega) ((kx r1).symm.trans (e1.trans hq)))
    have hr2 : r2 = i := Fin.ext (ofI _ _ (by omega) (by omega) ((ky r2).symm.trans (e3.trans (hq'.trans e5))))
    subst hr1 hr2
    exact ⟨r1, kx r1, Prod.ext e2 (e6.trans e4)⟩

end Rel.Lang
