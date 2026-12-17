module

public import Rel.RepCanon
public import Rel.ObjOrder

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! **`kasc`'s order is `Obj.lt`** (PLAN S5): on any side whose columns `kasc` reads (`ascCol` answers on each), a row
whose order codes (`seenKey`) are below another's holds an element below the other's in `Obj.lt`. An atom's key is
its order code (`Obj.key_ordCode`, floats included, decision G); a pair, a sum and an array compare their codes
column after column as `Obj.key` compares its parts. So the order law `Λ` reads holds at every object
(`Vals.lamLaw`): `kasc` refuses a general atom, the one type whose codes are not its order. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- Code lists are equal where their `toNat` lists are. -/
theorem map_toNat_inj : ∀ {u v : List UInt64}, u.map UInt64.toNat = v.map UInt64.toNat → u = v
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp only [List.map_cons, List.cons.injEq] at h; rw [UInt64.toNat_inj.1 h.1, map_toNat_inj h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- **`lexLe` with distinct codes is the strict lexicographic order** of the rows' codes. -/
theorem lexLe_lt : ∀ (ks : List (Array UInt64)) {i j : Nat}, lexLe ks i j = true →
    ks.map (·[i]?.getD 0) ≠ ks.map (·[j]?.getD 0) →
    (ks.map (·[i]?.getD 0)).map UInt64.toNat < (ks.map (·[j]?.getD 0)).map UInt64.toNat
  | [], _, _, _, hne => absurd rfl hne
  | c :: cs, i, j, h, hne => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.cons_lt_cons_iff]
    rcases h with h | ⟨e, h⟩
    · exact .inl (UInt64.lt_iff_toNat_lt.1 h)
    · exact .inr ⟨congrArg _ e, lexLe_lt cs h fun h' => hne (by rw [List.map_cons, List.map_cons, e, h'])⟩

/-- Two lists of one length, different, each extended: ordered as the lists are. -/
theorem lt_of_append_lt : ∀ {l1 l2 r1 r2 : List Nat}, l1.length = l2.length → l1 ≠ l2 → l1 ++ r1 < l2 ++ r2 →
    l1 < l2
  | [], [], _, _, _, hne, _ => absurd rfl hne
  | a :: l1, b :: l2, r1, r2, hl, hne, h => by
    simp only [List.cons_append, List.cons_lt_cons_iff] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact .inl h
    · exact .inr ⟨rfl, lt_of_append_lt (by simpa using hl) (fun e => hne (by rw [e])) h⟩
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- Blocks of one length `k` over `0 … c-1`, concatenated: the first block where they differ orders them. -/
theorem flatMap_range_lt {k : Nat} {F G : Nat → List Nat} (hF : ∀ a, (F a).length = k) (hG : ∀ a, (G a).length = k) :
    ∀ c, (List.range c).flatMap F < (List.range c).flatMap G → ∃ p < c, (∀ q < p, F q = G q) ∧ F p < G p
  | 0, h => by simp only [List.range_zero, List.flatMap_nil] at h; exact absurd h (List.lt_irrefl _)
  | c + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append] at h
    by_cases e : (List.range c).flatMap F = (List.range c).flatMap G
    · rw [e, List.append_left_lt_iff] at h
      exact ⟨c, Nat.lt_succ_self c, fun q hq => (flatMap_eq_iff hF hG _).1 e q (List.mem_range.2 hq), by simpa using h⟩
    · obtain ⟨p, hp, hq, hlt⟩ := flatMap_range_lt hF hG c
        (lt_of_append_lt (by simp [List.length_flatMap, hF, hG]) e h)
      exact ⟨p, by omega, hq, hlt⟩

/-- **An array keyed element by element by its first difference** (`k` self-delimiting, `hk`): equal up to `p`, then
`xs` ends there and `ys` goes on, or both go on with `xs`' element's key below `ys`'. -/
theorem listKey_lt_of {β : Type} (k : β → List Nat) (hk : ∀ x y r s, k x ++ r = k y ++ s → k x = k y) :
    ∀ (p : Nat) (xs ys : List β), (∀ q < p, xs[q]? = ys[q]?) →
    (xs.length = p ∧ p < ys.length ∨ ∃ x y, xs[p]? = some x ∧ ys[p]? = some y ∧ k x < k y) →
      xs.foldr (fun x t => 1 :: k x ++ t) [0] < ys.foldr (fun x t => 1 :: k x ++ t) [0]
  | 0, [], [], _, h => by simp at h
  | 0, [], y :: ys, _, _ => List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one)
  | 0, _ :: _, [], _, h => by simp at h
  | 0, x :: xs, y :: ys, _, h => (listKey_lt_cons k hk x y xs ys).2 (.inl (by simpa using h))
  | _ + 1, [], _, _, h => by simp at h
  | p + 1, x :: xs, [], he, _ => by have := he 0 (by omega); simp at this
  | p + 1, x :: xs, y :: ys, he, h => by
    obtain rfl : x = y := by have := he 0 (by omega); simpa using this
    exact (listKey_lt_cons k hk x x xs ys).2 (.inr ⟨rfl, listKey_lt_of k hk p xs ys
      (fun q hq => by simpa using he (q + 1) (by omega)) (by simpa using h)⟩)

/-- **A nullable column's codes order its rows as `1+t`**: row `q`'s codes (`nulCodes`) are `[0, 0]` at a null and
`(if hasNul then [1] else []) ++ [code]` elsewhere, while `Obj.key` of `1+t` is `[0]` at the null (`inl ()`) and
`1 :: [code]` at a value (`inr`, `Obj.key_ordCode`): so code order is key order, the null least. `v` reads the rows of
the payload `e`: an `Opt`'s, or an `Arr`'s, which has no null but may hold MIN and so is no `Opt`. -/
theorem Enc.lt_of_codes {t : QAtomicType} {n : USize} {e : Enc} (hw : Enc.WF t n e) (v : Fin n.toNat → Option (El t))
    (hread : t ≠ .general → ∀ q : Fin n.toNat, v q = if (foRNuls n e)[q.1]? = some 0 then
      some (((Enc.get t n e q).bind fun a => Dep.Carrier.of? t a).getD default) else none) {cs}
    (hc : [(.atom t, e)].mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat)
    (h : (seenKey n [(.atom t, e)] i).map UInt64.toNat < (seenKey n [(.atom t, e)] i').map UInt64.toNat) :
    (Obj.opt (.atom t)).lt ((v i).elim (.inl ()) .inr) ((v i').elim (.inl ()) .inr) := by
  obtain ⟨hlen, hf⟩ := mapM_ok hc
  have hac := hf 0 _ (cs[0]'(by simp at hlen; omega)) rfl (List.getElem?_eq_getElem _)
  obtain ⟨hraw, hsz, -, hat⟩ := ascCol_ok hac
  obtain ⟨f, hof⟩ := hat t rfl
  have hv := ascCol_valid hac
  dsimp only at hv hraw
  have hs : (Enc.raw .i64 n e).size = n.toNat := by rw [← hraw]; exact hsz
  obtain ⟨⟨w, fl, s⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 hof
  have hg : t ≠ .general := by rintro rfl; simp [ascLayout, orderKind] at hl
  -- each row: the null, codes `[0, 0]` and key `[0]`; or a value, its codes ending in its code `c`, key `[1, c]`
  have row : ∀ q : Fin n.toNat,
      (hasNul e = true ∧ (seenKey n [(.atom t, e)] q).map UInt64.toNat = [0, 0] ∧
        (Obj.opt (.atom t)).key ((v q).elim (.inl ()) .inr) = [0]) ∨
      ∃ c, (seenKey n [(.atom t, e)] q).map UInt64.toNat = (if hasNul e then [1] else []) ++ [c] ∧
        (Obj.opt (.atom t)).key ((v q).elim (.inl ()) .inr) = [1, c] := fun q => by
    have hws := Array.getElem?_eq_getElem (show q.1 < _ by rw [hs]; exact q.2)
    rw [hread hg q]
    simp only [seenKey, ascKeys, ascKey, nulCodes, nulWords, hof, Option.getD_some, List.append_nil]
    by_cases h0 : (foRNuls n e)[q.1]? = some 0
    · obtain ⟨a, ha, hua, ex⟩ := Enc.get_raw_atom hw hg q h0
      rw [hws] at ha; cases ha
      refine .inr ⟨(ordCode w fl s (Enc.raw .i64 n e)[q.1]).toNat, ?_, ?_⟩
      · cases hasNul e <;> simp [Array.getElem?_mapIdx, hws, h0]
      · simp only [if_pos h0, Option.elim, ex]
        show 1 :: _ = _; rw [Obj.key_ordCode hl hg _ hua]
    · have h1 : (foRNuls n e)[q.1]? = some 1 := by
        have e1 := foRNuls_bit n e q.2
        cases hc : ((foRNuls n e)[q.1]?.getD 0 != 0) <;> rw [hc] at e1
        · exact absurd e1 h0
        · exact e1
      have hN : hasNul e = true := by
        cases hN : hasNul e; · rw [foRNuls_plain hw hN q.2] at h1; cases h1
        rfl
      refine .inl ⟨hN, ?_, by rw [if_neg h0]; rfl⟩
      simp [hN, Array.getElem?_mapIdx, hws, h1]
  show Obj.key _ _ < Obj.key _ _
  rcases row i with ⟨-, ci, ki⟩ | ⟨c, ci, ki⟩ <;> rcases row i' with ⟨hN', ci', ki'⟩ | ⟨c', ci', ki'⟩ <;>
    rw [ci, ci'] at h <;> rw [ki, ki']
  · exact absurd h (List.lt_irrefl _)
  · exact List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one)
  · rw [hN'] at h; rcases List.cons_lt_cons_iff.1 h with h | ⟨h, -⟩ <;> omega
  · refine List.cons_lt_cons_iff.2 (.inr ⟨rfl, ?_⟩)
    split at h <;> simpa using h

/-- `Enc.lt_of_codes` at an `Opt`'s rows. -/
theorem Opt.lt_of_codes {t : QAtomicType} {n : USize} (x : Opt t n) {cs}
    (hc : [(.atom t, x.enc)].mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat)
    (h : (seenKey n [(.atom t, x.enc)] i).map UInt64.toNat < (seenKey n [(.atom t, x.enc)] i').map UInt64.toNat) :
    (Obj.opt (.atom t)).lt ((x.get i).elim (.inl ()) .inr) ((x.get i').elim (.inl ()) .inr) :=
  Enc.lt_of_codes x.wf x.get (fun hg q => by
    rw [Opt.get_ne x q hg]
    cases hn : x.isNul q
    · rw [if_pos ((Opt.isNul_eq_false x q).1 hn)]; rfl
    · rw [if_neg fun e => absurd ((Opt.isNul_eq_false x q).2 e) (by simp [hn])]; rfl) hc i i' h

/-- **One column's codes order its elements**: `Enc.lt_of_codes` at a column with no null, every row `inr`. -/
theorem Arr.lt_of_codes {t : QAtomicType} {n : USize} (x : Arr t n) {cs}
    (hc : [(.atom t, x.enc)].mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat)
    (h : (seenKey n [(.atom t, x.enc)] i).map UInt64.toNat < (seenKey n [(.atom t, x.enc)] i').map UInt64.toNat) :
    (Obj.atom t).lt (x.get i) (x.get i') :=
  (Obj.lt_inr _ _ _ _).1 (Enc.lt_of_codes x.wf (fun q => some (x.get q))
    (fun hg q => by rw [if_pos (foRNuls_plain x.wf x.plain q.2), ← Arr.get_ne x q hg]) hc i i' h)

/-- **Codes below, cell below**, for a `cells` key over owned cells inside their payload: the payload's rows `r`, whose
codes are equal only at equal rows (`heq`) and ordered as their keys `k` (`hord`), make row `i`'s cell below row `i'`'s
in the order of an array keyed by `k`. The order law of an `arr` side and of a `fix F` side. -/
theorem cellsLt_of_codes {β : Type} (k : β → List Nat) (hk : ∀ x y r s, k x ++ r = k y ++ s → k x = k y)
    {o : Bool} {n c : USize} {lo hi : ColB o .i64 n} {fs : List (AscKey × Enc)} (r : Fin c.toNat → β) (d : β)
    {P : Fin n.toNat → Prop} {cs} (hl : ColB.OwnedOn lo P) (hh : ColB.OwnedOn hi P)
    (hb : ∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int))
    (hc : [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)].mapM (ascCol n) = .ok cs)
    (heq : ∀ {cs'}, fs.mapM (ascCol c) = .ok cs' → ∀ j j' : Fin c.toNat, seenKey c fs j = seenKey c fs j' → r j = r j')
    (hord : ∀ {cs'}, fs.mapM (ascCol c) = .ok cs' → ∀ j j' : Fin c.toNat,
      (seenKey c fs j).map UInt64.toNat < (seenKey c fs j').map UInt64.toNat → k (r j) < k (r j'))
    (i i' : Fin n.toNat) (hPi : P i) (hPi' : P i')
    (h : (seenKey n [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)] i).map UInt64.toNat <
      (seenKey n [(AscKey.cells n c (ColB.enc lo) (ColB.enc hi) fs, Enc.pos)] i').map UInt64.toNat) :
    (sliceRows lo hi i r).foldr (fun x t => 1 :: k x ++ t) [0] <
      (sliceRows lo hi i' r).foldr (fun x t => 1 :: k x ++ t) [0] := by
  obtain ⟨hfl, ⟨cs', hcs'⟩, -⟩ := cells_codes hl hh hb hc
  have hr : ∀ q : Fin n.toNat, P q → (seenKey n [(AscKey.cells n c lo.enc hi.enc fs, .pos)] q).map UInt64.toNat =
      (List.range c.toNat).flatMap fun p =>
        (if p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) q.1.toUInt64 then 1 else 0) ::
        (ascKeys c fs).map fun z => if p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc)
          q.1.toUInt64 then (z[cellStart (Enc.raw .i64 n lo.enc) q.1.toUInt64 + p]?.getD 0).toNat else 0 :=
    fun q hq => by
      rw [seenKey_cells_raw q (hfl q hq).1 (hfl q hq).2]
      simp only [cellFns, List.map_flatMap, List.map_cons, List.map_map, Function.comp_def]
      congr 1; funext p
      by_cases hp : p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) q.1.toUInt64 <;> simp [hp]
  rw [hr i hPi, hr i' hPi'] at h
  obtain ⟨p, -, hq, hp⟩ := flatMap_range_lt (k := (ascKeys c fs).length + 1) (by simp) (by simp) _ h
  have bound : ∀ (q : Fin n.toNat), P q → ∀ k, k < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc)
      q.1.toUInt64 → cellStart (Enc.raw .i64 n lo.enc) q.1.toUInt64 + k < c.toNat := fun q hq k hk => by
    have := cell_le_of (hfl q hq).1 (hfl q hq).2 (hb q hq); omega
  have get : ∀ (q : Fin n.toNat) (hq : P q) k (hk : k < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc)
      q.1.toUInt64), (sliceRows lo hi q r)[k]? = some (r ⟨_, bound q hq k hk⟩) :=
    fun q hq k hk => by rw [sliceRows_cell r d q (hfl q hq).1 (hfl q hq).2 (hb q hq)]; simp [hk, bound q hq k hk]
  have len : ∀ q : Fin n.toNat, P q → (sliceRows lo hi q r).length =
      cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) q.1.toUInt64 := fun q hq => by
    rw [sliceRows_cell r d q (hfl q hq).1 (hfl q hq).2 (hb q hq)]; simp
  -- below `p` the blocks agree: one reach flag, and where both reach, one element
  have flag : ∀ q < p, (q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i.1.toUInt64 ↔
      q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i'.1.toUInt64) := fun q hqp => by
    have := (List.cons.inj (hq q hqp)).1
    by_cases a1 : q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i.1.toUInt64 <;>
      by_cases a2 : q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i'.1.toUInt64 <;>
      simp [a1, a2] at this ⊢
  have elem : ∀ q < p, ∀ (h1 : q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i.1.toUInt64)
      (h2 : q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i'.1.toUInt64),
      (sliceRows lo hi i r)[q]? = (sliceRows lo hi i' r)[q]? :=
    fun q hqp h1 h2 => by
      have e := (List.cons.inj (hq q hqp)).2
      simp only [if_pos h1, if_pos h2] at e
      rw [get i hPi q h1, get i' hPi' q h2]
      exact congrArg some (heq hcs' _ _ (map_toNat_inj (by
        simpa only [seenKey, List.map_map, Function.comp_def] using e)))
  apply listKey_lt_of k hk p _ _ fun q hqp => ?_
  · simp only [List.cons_lt_cons_iff] at hp
    rcases hp with hlt | ⟨hfl, hlt⟩
    · by_cases a1 : p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i.1.toUInt64 <;>
        by_cases a2 : p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i'.1.toUInt64 <;>
        simp [a1, a2] at hlt
      refine .inl ⟨?_, by rw [len i' hPi']; exact a2⟩
      rw [len i hPi]
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · omega
      · have := (flag (p - 1) (by omega)).2 (by omega); omega
    · by_cases a1 : p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i.1.toUInt64
      · have a2 : p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i'.1.toUInt64 := by
          refine Classical.byContradiction fun a2 => ?_; simp [a1, a2] at hfl
        simp only [if_pos a1, if_pos a2] at hlt
        exact .inr ⟨_, _, get i hPi p a1, get i' hPi' p a2, hord hcs' _ _ (by
          simpa only [seenKey, List.map_map, Function.comp_def] using hlt)⟩
      · have a2 : ¬ p < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i'.1.toUInt64 := by
          intro a2; simp [a1, a2] at hfl
        simp only [if_neg a1, if_neg a2] at hlt
        exact absurd hlt (List.lt_irrefl _)
  · -- below `p` both cells reach `q`, or neither does and both rows end before `q`
    by_cases h1 : q < cellLen (Enc.raw .i64 n lo.enc) (Enc.raw .i64 n hi.enc) i.1.toUInt64
    · exact elem q hqp h1 ((flag q hqp).1 h1)
    · have h2 := mt (flag q hqp).2 h1
      rw [List.getElem?_eq_none (by rw [len i hPi]; omega), List.getElem?_eq_none (by rw [len i' hPi']; omega)]

/-- **Codes below, sum row below**, from the view of a sum side's columns: the band's codes order its `Opt` (`hband`
reads a band row's key as `1+t`'s), else the tag orders `inl` before `inr`, and on one tag the summand both rows sit
in (`hx`, `hy`) orders them, its other summand's codes tied (`hux`, `huy`). `ks` keys a sum by its tag first. -/
theorem sumLt_of_codes {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
    {ka : α → List Nat} {kb : β → List Nat} {ks : Sum α β → List Nat}
    (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    (hl : ∀ x, ks (.inl x) = 0 :: ka x) (hr : ∀ y, ks (.inr y) = 1 :: kb y)
    (hband : ∀ {t : QAtomicType} (h : bd = some t) (v : Option (El t)),
      ks (optEl h v) = (Obj.opt (.atom t)).key (v.elim (.inl ()) .inr))
    {ra : va n → Fin n.toNat → α} {rb : vb n → Fin n.toNat → β}
    {cx : va n → Except String (List (AscKey × Enc))} {cy : vb n → Except String (List (AscKey × Enc))}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hux : ∀ x P, wx x P → ∀ {es}, cx x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i')
    (huy : ∀ y P, wy y P → ∀ {es}, cy y = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, ¬P i → ¬P i' → seenKey n es i = seenKey n es i')
    (hx : ∀ x P, wx x P → ∀ {es}, cx x = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, P i → P i' → (seenKey n es i).map UInt64.toNat < (seenKey n es i').map UInt64.toNat →
        ka (ra x i) < ka (ra x i'))
    (hy : ∀ y P, wy y P → ∀ {es}, cy y = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
      ∀ i i' : Fin n.toNat, P i → P i' → (seenKey n es i).map UInt64.toNat < (seenKey n es i').map UInt64.toNat →
        kb (rb y i) < kb (rb y i'))
    (v : SV va vb n bd) (P : Fin n.toNat → Prop) (hw : sumWFOf wx wy P v) {es : List (AscKey × Enc)}
    (hes : sumColsOf cx cy v = .ok es) {cs} (hc : es.mapM (ascCol n) = .ok cs) (i i' : Fin n.toNat) (hPi : P i)
    (hPi' : P i') (h : (seenKey n es i).map UInt64.toNat < (seenKey n es i').map UInt64.toNat) :
    ks (sumRowOf optEl ra rb i v) < ks (sumRowOf optEl ra rb i' v) := by
  cases v with
  | opt hb x =>
    simp only [sumColsOf, Except.ok.injEq] at hes; subst hes
    simp only [sumRowOf, hband]
    exact Opt.lt_of_codes x hc i i' h
  | gen hb tag x y =>
    simp only [sumWFOf] at hw
    obtain ⟨xs, ys, rfl, hxs, hys⟩ := sumColsOf_gen hes
    obtain ⟨c0, c12, hc0, hc12, -⟩ := mapM_append_ok (l1 := [(.atom .u1, tag.enc)]) (l2 := xs ++ ys) hc
    obtain ⟨c1, c2, hc1, hc2, -⟩ := mapM_append_ok hc12
    obtain ⟨hvt, heq⟩ := Arr.eq_of_codes tag hc0
    have hs : ∀ (e1 e2 : List (AscKey × Enc)) q, seenKey n (e1 ++ e2) q = seenKey n e1 q ++ seenKey n e2 q :=
      fun _ _ q => by simp [seenKey, ascKeys_append]
    rw [show (AscKey.atom .u1, tag.enc) :: (xs ++ ys) = [(AscKey.atom .u1, tag.enc)] ++ (xs ++ ys) from rfl,
      hs, hs, hs, hs, List.map_append, List.map_append, List.map_append, List.map_append] at h
    simp only [sumRowOf]
    by_cases et : (seenKey n [(.atom .u1, tag.enc)] i).map UInt64.toNat =
        (seenKey n [(.atom .u1, tag.enc)] i').map UInt64.toNat
    · have ht := heq i i' (map_toNat_inj et)
      rw [et, List.append_left_lt_iff] at h
      rw [ht]
      cases htt : tag.get i'
      · have ky : seenKey n ys i = seenKey n ys i' :=
          huy y _ hw.2.2 hys hc2 i i' (fun hh => absurd (hh.2.symm.trans (ht.trans htt)) (by decide))
            (fun hh => absurd (hh.2.symm.trans htt) (by decide))
        rw [ky] at h
        have hx' : (seenKey n xs i).map UInt64.toNat < (seenKey n xs i').map UInt64.toNat := by
          by_cases e : (seenKey n xs i).map UInt64.toNat = (seenKey n xs i').map UInt64.toNat
          · rw [e] at h; exact absurd h (List.lt_irrefl _)
          · exact lt_of_append_lt (by simp [seenKey]) e h
        simp only [Bool.false_eq_true, ↓reduceIte, hl]
        exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, hx x _ hw.2.1 hxs hc1 i i' ⟨hPi, ht.trans htt⟩ ⟨hPi', htt⟩ hx'⟩)
      · have kx : seenKey n xs i = seenKey n xs i' :=
          hux x _ hw.2.1 hxs hc1 i i' (fun hh => absurd (hh.2.symm.trans (ht.trans htt)) (by decide))
            (fun hh => absurd (hh.2.symm.trans htt) (by decide))
        rw [kx, List.append_left_lt_iff] at h
        simp only [↓reduceIte, hr]
        exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, hy y _ hw.2.2 hys hc2 i i' ⟨hPi, ht.trans htt⟩ ⟨hPi', htt⟩ h⟩)
    · have hT := Arr.lt_of_codes tag hc0 i i' (lt_of_append_lt (by simp [seenKey]) et h)
      revert hT
      cases tag.get i <;> cases tag.get i' <;> intro hT
      · exact absurd hT (Obj.lt_irrefl _ _)
      · simp only [Bool.false_eq_true, ↓reduceIte, hl, hr]
        exact List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one)
      · exact absurd hT (by decide)
      · exact absurd hT (Obj.lt_irrefl _ _)

/-- A band shape row's key is `1+t`'s: `Lang.PF.optEl` reads the null as `inl ()`, a value as its `inr`. -/
theorem Lang.PF.optEl_key {a b c : Bool} (f : Lang.PF Obj a) (g : Lang.PF Obj b) (e : c = (a || b)) {t : QAtomicType}
    (h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) = some t) (v : Option (El t)) :
    (Lang.PF.sum f g e).shKey (Lang.PF.optEl f g h v) = (Obj.opt (.atom t)).key (v.elim (.inl ()) .inr) := by
  -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it
  have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
    fun _ p => by cases p; rfl
  unfold Lang.PF.optEl
  obtain ⟨hf, hg⟩ := Obj.band_some h
  cases g with
  | const A =>
    simp only [Lang.PF.app] at hg; subst hg
    cases f with
    | one => cases v <;> simp [k, Lang.PF.shKey, Obj.key]
    | X => cases v <;> simp [k, Lang.PF.shKey, Obj.key]
    | const B =>
      simp only [Lang.PF.app] at hf; subst hf
      cases v <;> simp [k, Lang.PF.shKey, Obj.key]
    | sum _ _ _ => exact nomatch hf
    | prod _ _ _ => exact nomatch hf
  | one => exact nomatch hg
  | X => exact nomatch hg
  | sum _ _ _ => exact nomatch hg
  | prod _ _ _ => exact nomatch hg

/-- **An array of ascending positions orders as its `(start, length)`** read lexicographically, every empty one first:
the order half of `Tab.spanKey_iff`. -/
theorem arr_range'_lt {b : Obj} {N : Nat} (v : Nat → b.El) (hv : ∀ x y, x < y → y < N → b.lt (v x) (v y)) :
    ∀ (len A A' len' : Nat), A + len ≤ N → A' + len' ≤ N →
      (len = 0 ∧ 0 < len' ∨ 0 < len ∧ 0 < len' ∧ (A < A' ∨ A = A' ∧ len < len')) →
      (Obj.arr b).lt ((List.range' A len).map v) ((List.range' A' len').map v)
  | 0, A, A', len', _, _, h => by
    obtain ⟨-, h⟩ | ⟨h, -⟩ := h
    · obtain ⟨m, rfl⟩ : ∃ m, len' = m + 1 := ⟨len' - 1, by omega⟩
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
      exact Obj.lt_nil_cons b _ _
    · omega
  | len + 1, A, A', len', hA, hA', h => by
    obtain ⟨m, rfl⟩ : ∃ m, len' = m + 1 := ⟨len' - 1, by omega⟩
    simp only [List.range'_succ, List.map_cons]
    rw [Obj.lt_cons]
    rcases h with ⟨h, -⟩ | ⟨-, -, h | ⟨rfl, h⟩⟩
    · omega
    · exact .inl (hv _ _ h (by omega))
    · exact .inr ⟨rfl, arr_range'_lt v hv len (A + 1) (A + 1) m (by omega) (by omega) (by omega)⟩

/-- The order code of an `i64` word below `2^63`: the word plus `2^63`. -/
theorem ordCode_i64_lt {x : UInt64} (h : x.toNat < 2 ^ 63) : (ordCode 8 false true x).toNat = x.toNat + 2 ^ 63 := by
  rw [Lang.ordCode_signed (by decide) (by decide)]; omega

/-- **Codes below, span cell below**: the order law of a span side's key (`cellsCols`), as `cellsLt_of_codes` is of a
`cells` key; a cell `[A, B)` holds `A … B-1` (`arr_range'_lt`). -/
theorem spanLt_of_codes {b : Obj} {n c : USize} {lo hi : ColB false .i64 n} {f : Vals b c}
    {P : Fin n.toNat → Prop} {e l k : Enc} (hs : Vals.isSpan f = true) (hl : ColB.OwnedOn lo P) (hh : ColB.OwnedOn hi P)
    (hb : ∀ i, P i → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (c.toNat : Int))
    (he : colMap .lt n (ColB.enc lo) (ColB.enc hi) = .ok e) (hml : colMap .mul n (ColB.enc lo) e = .ok l)
    (hmk : colMap .mul n (ColB.enc hi) e = .ok k) (i i' : Fin n.toNat) (hPi : P i) (hPi' : P i')
    (h : (seenKey n [(.atom .i64, l), (.atom .i64, k)] i).map UInt64.toNat <
      (seenKey n [(.atom .i64, l), (.atom .i64, k)] i').map UInt64.toNat) :
    (Obj.arr b).lt (sliceRows lo hi i (ValsB.row f)) (sliceRows lo hi i' (ValsB.row f)) := by
  cases b with
  | atom t =>
    cases t
    all_goals try (simp only [Vals.isSpan, Bool.false_eq_true] at hs; done)
    simp only [Vals.isSpan, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hfl := fun i hp => And.intro (ColB.flag_of_owned lo hl i hp) (ColB.flag_of_owned hi hh i hp)
    have hu : ∀ j : Fin n.toNat, (j.1.toUInt64).toNat = j.1 := fun j => by
      have := j.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
    have hcell : ∀ j : Fin n.toNat, P j → sliceRows lo hi j (ValsB.row f) =
        (List.range' (cellStart (Enc.raw .i64 n (ColB.enc lo)) j.1.toUInt64)
          (cellLen (Enc.raw .i64 n (ColB.enc lo)) (Enc.raw .i64 n (ColB.enc hi)) j.1.toUInt64)).map
          fun x => (x.toUInt64.toInt64 : (Obj.atom .i64).El) := fun j hp => by
      rw [sliceRows_cell _ default j (hfl j hp).1 (hfl j hp).2 (hb j hp)]
      have := cell_le_of (hfl j hp).1 (hfl j hp).2 (hb j hp)
      refine List.map_congr_left fun x hx => ?_
      rw [List.mem_range'_1] at hx
      rw [dif_pos (by omega), Vals.row_atom, Arr.get_of_isPos hs.1]
    have c1 := cell_le_of (hfl i hPi).1 (hfl i hPi).2 (hb i hPi)
    have c2 := cell_le_of (hfl i' hPi').1 (hfl i' hPi').2 (hb i' hPi')
    rw [hcell i hPi, hcell i' hPi']
    have hm1 := (colMap_get hml).1; have hk1 := (colMap_get hmk).1
    have hl0 := (colMap_closed (by lockstep) hml).2.2; have hk0 := (colMap_closed (by lockstep) hmk).2.2
    rw [seenKey_span hm1 hk1 hl0 hk0 i.2, seenKey_span hm1 hk1 hl0 hk0 i'.2, (span_words he hml hmk i.2).1,
      (span_words he hml hmk i.2).2, (span_words he hml hmk i'.2).1, (span_words he hml hmk i'.2).2] at h
    have hb1 := hb i hPi; have hb2 := hb i' hPi'
    rw [ColB.get_i64 lo (hfl i hPi).1, ColB.get_i64 hi (hfl i hPi).2] at hb1
    rw [ColB.get_i64 lo (hfl i' hPi').1, ColB.get_i64 hi (hfl i' hPi').2] at hb2
    simp only [cellLen, cellStart, hu] at c1 c2 ⊢
    generalize (Enc.raw .i64 n (ColB.enc lo))[i.1]?.getD 0 = a at hb1 h c1 ⊢
    generalize (Enc.raw .i64 n (ColB.enc hi))[i.1]?.getD 0 = a2 at hb1 h c1 ⊢
    generalize (Enc.raw .i64 n (ColB.enc lo))[i'.1]?.getD 0 = a' at hb2 h c2 ⊢
    generalize (Enc.raw .i64 n (ColB.enc hi))[i'.1]?.getD 0 = a2' at hb2 h c2 ⊢
    obtain ⟨ha, ha'⟩ := toInt64_nonneg hb1.1
    obtain ⟨hb, hb'⟩ := toInt64_nonneg (by omega : 0 ≤ a2.toInt64.toInt)
    obtain ⟨hA, hA'⟩ := toInt64_nonneg hb2.1
    obtain ⟨hB, hB'⟩ := toInt64_nonneg (by omega : 0 ≤ a2'.toInt64.toInt)
    simp only [List.map_cons, List.map_nil, apply_ite (ordCode 8 false true), apply_ite UInt64.toNat,
      ordCode_i64_lt ha, ordCode_i64_lt hb, ordCode_i64_lt hA, ordCode_i64_lt hB,
      ordCode_i64_lt (x := 0) (by decide), Int64.lt_iff_toInt_lt, ha', hb', hA', hB', Int.ofNat_lt,
      UInt64.toNat_zero] at h
    simp only [ha', hb', hA', hB', Int.toNat_natCast] at c1 c2 hb1 hb2 ⊢
    have q1 : a.toNat ≤ a2.toNat ∧ a2.toNat ≤ c.toNat := by omega
    have q2 : a'.toNat ≤ a2'.toNat ∧ a2'.toNat ≤ c.toNat := by omega
    have hv : ∀ x y, x < y → y < c.toNat → (Obj.atom .i64).lt (x.toUInt64.toInt64 : (Obj.atom .i64).El)
        y.toUInt64.toInt64 := fun x y hxy hy => by
      have tx := Verify.toInt_toInt64 x.toUInt64; have ty := Verify.toInt_toInt64 y.toUInt64
      rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at tx
      rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at ty
      rw [Obj.lt_atom, Int64.lt_iff_toInt_lt, tx, ty, if_pos (by omega), if_pos (by omega)]; omega
    refine arr_range'_lt _ hv _ _ _ _ (by omega) (by omega) ?_
    split_ifs at h <;> simp only [List.cons_lt_cons_iff, List.not_lt_nil] at h <;>
      (try simp only [and_false, or_false, true_and, Nat.lt_irrefl, false_or] at h) <;> omega
  | _ => simp only [Vals.isSpan, Bool.false_eq_true] at hs

mutual
/-- **Codes below, element below**, over any side whose columns `kasc` reads: row `i`'s codes (`seenKey`) below row
`i'`'s in the lexicographic order make `x`'s row `i` below its row `i'` in `Obj.lt`. -/
theorem ValsB.lt_of_codes : {A : Obj} → {o : Bool} → {n : USize} → (x : ValsB o A n) → (P : Fin n.toNat → Prop) →
    x.WFOn P → {es : List (AscKey × Enc)} → x.cols = .ok es → ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, P i → P i' → (seenKey n es i).map UInt64.toNat < (seenKey n es i').map UInt64.toNat →
      A.lt (x.row i) (x.row i')
  | .atom t, o, n, x, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes
    cases o
    · exact Arr.lt_of_codes x hc i i' h
    · have own : ∀ q, P q → ∃ v, Opt.get x q = some v := fun q hq =>
        Option.ne_none_iff_exists'.1 fun e => (hw q).1 hq e
      obtain ⟨v, hv⟩ := own i hPi
      obtain ⟨v', hv'⟩ := own i' hPi'
      have hl := Opt.lt_of_codes x hc i i' h
      rw [hv, hv'] at hl
      show (Obj.atom t).lt ((Opt.get x i).getD default) ((Opt.get x i').getD default)
      rw [hv, hv']
      exact (Obj.lt_inr _ _ _ _).1 hl
  | .prod a b, o, n, x, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs, List.map_append, List.map_append] at h
    show (Obj.prod a b).lt (ValsB.row x.1 i, ValsB.row x.2 i) (ValsB.row x.1 i', ValsB.row x.2 i')
    rw [Obj.lt_prod]
    by_cases e : (seenKey n es1 i).map UInt64.toNat = (seenKey n es1 i').map UInt64.toNat
    · rw [e, List.append_left_lt_iff] at h
      exact .inr ⟨by rw [ValsB.row_of_codes x.1 P hw.1 h1 hc1 i i' hPi hPi' (map_toNat_inj e)],
        ValsB.lt_of_codes x.2 P hw.2 h2 hc2 i i' hPi hPi' h⟩
    · exact .inl (ValsB.lt_of_codes x.1 P hw.1 h1 hc1 i i' hPi hPi' (lt_of_append_lt (by simp [seenKey]) e h))
  | .arr b, o, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    simp only [ValsB.cols, bind, Except.bind] at hes
    split at hes; · cases hes
    rename_i fs hfs
    rcases cellsCols_ok hes with rfl | ⟨rfl, hs, e, ml, mk, he, hml, hmk, rfl⟩
    swap; · exact spanLt_of_codes hs hw.1 hw.2.1 hw.2.2.1 he hml hmk i i' hPi hPi' h
    exact cellsLt_of_codes b.key (Obj.key_prefix b) (ValsB.row f) b.dflt hw.1 hw.2.1 hw.2.2.1 hc
      (fun hcs' j j' e => ValsB.row_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' j j' trivial trivial e)
      (fun hcs' j j' e => ValsB.lt_of_codes f (fun _ => True) hw.2.2.2.1 hfs hcs' j j' trivial trivial e) i i' hPi hPi' h
  | .fix F, o, n, ⟨c, lo, hi, d, f⟩, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    obtain ⟨hl, hh, hb, hwf, ht, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i fs hfs
    cases hes
    -- an owned cell is a tree (`TreeOK`), which `Obj.treeOf` reads as it is
    show (Obj.fix F).key (Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f))) <
      (Obj.fix F).key (Obj.treeOf F (sliceRows lo hi i' (Lang.PF.row f)))
    simp only [Obj.treeOf, dif_pos (ht i hPi), dif_pos (ht i' hPi'), Obj.key]
    exact cellsLt_of_codes F.shKey (Lang.PF.shKey_prefix F) (Lang.PF.row f) F.shDflt hl hh hb hc
      (fun hcs' j j' e => Lang.PF.row_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e)
      (fun hcs' j j' e => Lang.PF.lt_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e) i i' hPi hPi' h
  | .set b, o, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    obtain ⟨hl, hh, hb, hwf, ha, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind] at hes
    split at hes; · cases hes
    rename_i fs hfs
    -- an owned cell ascends, so the set's key is its array's (`Obj.key_setOf`)
    show (Obj.set b).key (b.setRd (sliceRows lo hi i (ValsB.row f))) <
      (Obj.set b).key (b.setRd (sliceRows lo hi i' (ValsB.row f)))
    rw [Obj.setRd_of_pairwise (ha i hPi), Obj.setRd_of_pairwise (ha i' hPi'), Obj.key_setOf, Obj.key_setOf]
    rcases cellsCols_ok hes with rfl | ⟨rfl, hs, e, ml, mk, he, hml, hmk, rfl⟩
    swap; · exact spanLt_of_codes hs hl hh hb he hml hmk i i' hPi hPi' h
    exact cellsLt_of_codes b.key (Obj.key_prefix b) (ValsB.row f) b.dflt hl hh hb hc
      (fun hcs' j j' e => ValsB.row_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e)
      (fun hcs' j j' e => ValsB.lt_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e) i i' hPi hPi' h
  | .bag b, o, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    obtain ⟨hl, hh, hb, hwf, ha, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind] at hes
    split at hes; · cases hes
    rename_i fs hfs
    -- an owned cell is non-decreasing by key, so the bag's key is its array's (`Obj.key_bag`)
    show (Obj.bag b).key (sliceRows lo hi i (ValsB.row f) : Multiset b.El) <
      (Obj.bag b).key (sliceRows lo hi i' (ValsB.row f) : Multiset b.El)
    rw [Obj.key_bag _ _ (ha i hPi), Obj.key_bag _ _ (ha i' hPi')]
    rcases cellsCols_ok hes with rfl | ⟨rfl, hs, e, ml, mk, he, hml, hmk, rfl⟩
    swap; · exact spanLt_of_codes hs hl hh hb he hml hmk i i' hPi hPi' h
    exact cellsLt_of_codes b.key (Obj.key_prefix b) (ValsB.row f) b.dflt hl hh hb hc
      (fun hcs' j j' e => ValsB.row_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e)
      (fun hcs' j j' e => ValsB.lt_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e) i i' hPi hPi' h
  | .vec k b, o, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    obtain ⟨hl, hh, hb, hwf, ha, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind] at hes
    split at hes; · cases hes
    rename_i fs hfs
    show (Obj.vec k b).key (Obj.vecRd k b (sliceRows lo hi i (ValsB.row f))) <
      (Obj.vec k b).key (Obj.vecRd k b (sliceRows lo hi i' (ValsB.row f)))
    simp only [Obj.vecRd, dif_pos (ha i hPi), dif_pos (ha i' hPi'), Obj.key]
    rcases cellsCols_ok hes with rfl | ⟨rfl, hs, e, ml, mk, he, hml, hmk, rfl⟩
    swap; · exact spanLt_of_codes hs hl hh hb he hml hmk i i' hPi hPi' h
    exact cellsLt_of_codes b.key (Obj.key_prefix b) (ValsB.row f) b.dflt hl hh hb hc
      (fun hcs' j j' e => ValsB.row_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e)
      (fun hcs' j j' e => ValsB.lt_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e) i i' hPi hPi' h
  | .nonEmpty b, o, n, ⟨c, lo, hi, f⟩, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    obtain ⟨hl, hh, hb, hwf, ha, -⟩ := hw
    simp only [ValsB.cols, bind, Except.bind] at hes
    split at hes; · cases hes
    rename_i fs hfs
    show (Obj.nonEmpty b).key (b.nonEmptyRd (sliceRows lo hi i (ValsB.row f))) <
      (Obj.nonEmpty b).key (b.nonEmptyRd (sliceRows lo hi i' (ValsB.row f)))
    simp only [Obj.nonEmptyRd, dif_pos (ha i hPi), dif_pos (ha i' hPi'), Obj.key]
    rcases cellsCols_ok hes with rfl | ⟨rfl, hs, e, ml, mk, he, hml, hmk, rfl⟩
    swap; · exact spanLt_of_codes hs hl hh hb he hml hmk i i' hPi hPi' h
    exact cellsLt_of_codes b.key (Obj.key_prefix b) (ValsB.row f) b.dflt hl hh hb hc
      (fun hcs' j j' e => ValsB.row_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e)
      (fun hcs' j j' e => ValsB.lt_of_codes f (fun _ => True) hwf hfs hcs' j j' trivial trivial e) i i' hPi hPi' h
  | .sum a b, o, n, s, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    simp only [ValsB.WFOn] at hw; simp only [ValsB.cols] at hes; simp only [ValsB.row]
    exact sumLt_of_codes (ks := (Obj.sum a b).key) Obj.optEl (fun _ => rfl) (fun _ => rfl)
      (fun hb v => by
        obtain ⟨rfl, rfl⟩ := Obj.band_some hb
        show (Obj.sum _ _).key (Obj.optEl hb v) = _
        unfold Obj.optEl; generalize Obj.band_some hb = p; obtain ⟨p1, p2⟩ := p; cases v <;> rfl)
      (fun x P hw _ hes _ hc i i' hp hp' => ValsB.codes_of_unowned x P hw hes hc i i' hp hp')
      (fun y P hw _ hes _ hc i i' hp hp' => ValsB.codes_of_unowned y P hw hes hc i i' hp hp')
      (fun x P hw _ hes _ hc i i' hp hp' h => ValsB.lt_of_codes x P hw hes hc i i' hp hp' h)
      (fun y P hw _ hes _ hc i i' hp hp' h => ValsB.lt_of_codes y P hw hes hc i i' hp hp' h) _ P hw hes hc i i' hPi hPi' h
  | .one, _, _, _, _, _, es, hes, _, _, _, _, _, _, h => by
    simp only [ValsB.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys] at h
/-- **Codes below, shape row below**: `ValsB.lt_of_codes` over the columns of `F`'s shape rows, in the order of their
keys (`Lang.PF.shKey`). -/
theorem Lang.PF.lt_of_codes : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    (P : Fin n.toNat → Prop) → Lang.PF.WFOn x P → {es : List (AscKey × Enc)} → Lang.PF.cols x = .ok es →
    ∀ {cs}, es.mapM (ascCol n) = .ok cs →
    ∀ i i' : Fin n.toNat, P i → P i' → (seenKey n es i).map UInt64.toNat < (seenKey n es i').map UInt64.toNat →
      F.shKey (Lang.PF.row x i) < F.shKey (Lang.PF.row x i')
  | _, _, .one, _, _, _, _, es, hes, _, _, _, _, _, _, h => by
    simp only [Lang.PF.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys] at h
  | _, _, .X _, _, _, _, _, es, hes, _, _, _, _, _, _, h => by
    simp only [Lang.PF.cols, Except.ok.injEq] at hes; subst hes; simp [seenKey, ascKeys] at h
  | _, _, .const _, _, x, P, hw, _, hes, _, hc, i, i', hPi, hPi', h => ValsB.lt_of_codes x P hw hes hc i i' hPi hPi' h
  | _, _, .prod f g _, n, x, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    simp only [Lang.PF.cols, bind, Except.bind, pure, Except.pure] at hes
    split at hes; · cases hes
    rename_i es1 h1
    split at hes; · cases hes
    rename_i es2 h2
    cases hes
    obtain ⟨cs1, cs2, hc1, hc2, -⟩ := mapM_append_ok hc
    have hs : ∀ q, seenKey n (es1 ++ es2) q = seenKey n es1 q ++ seenKey n es2 q := fun q => by
      simp [seenKey, ascKeys_append]
    rw [hs, hs, List.map_append, List.map_append] at h
    show f.shKey (Lang.PF.row x.1 i) ++ g.shKey (Lang.PF.row x.2 i) <
      f.shKey (Lang.PF.row x.1 i') ++ g.shKey (Lang.PF.row x.2 i')
    by_cases e : (seenKey n es1 i).map UInt64.toNat = (seenKey n es1 i').map UInt64.toNat
    · rw [e, List.append_left_lt_iff] at h
      rw [Lang.PF.row_of_codes x.1 P hw.1 h1 hc1 i i' hPi hPi' (map_toNat_inj e), List.append_left_lt_iff]
      exact Lang.PF.lt_of_codes x.2 P hw.2 h2 hc2 i i' hPi hPi' h
    · have l1 := Lang.PF.lt_of_codes x.1 P hw.1 h1 hc1 i i' hPi hPi' (lt_of_append_lt (by simp [seenKey]) e h)
      exact (lt_append_iff_of (Lang.PF.shKey_prefix f _ _) (fun e => List.lt_irrefl _ (e ▸ l1)) _ _).2 l1
  | _, _, .sum f g e', n, s, P, hw, es, hes, cs, hc, i, i', hPi, hPi', h => by
    simp only [Lang.PF.WFOn] at hw; simp only [Lang.PF.cols] at hes; simp only [Lang.PF.row]
    exact sumLt_of_codes (ks := (Lang.PF.sum f g e').shKey) (Lang.PF.optEl f g) (fun _ => rfl) (fun _ => rfl)
      (fun hb v => Lang.PF.optEl_key f g e' hb v)
      (fun x P hw _ hes _ hc i i' hp hp' => Lang.PF.codes_of_unowned x P hw hes hc i i' hp hp')
      (fun y P hw _ hes _ hc i i' hp hp' => Lang.PF.codes_of_unowned y P hw hes hc i i' hp hp')
      (fun x P hw _ hes _ hc i i' hp hp' h => Lang.PF.lt_of_codes x P hw hes hc i i' hp hp' h)
      (fun y P hw _ hes _ hc i i' hp hp' h => Lang.PF.lt_of_codes y P hw hes hc i i' hp hp' h) _ P hw hes hc i i' hPi hPi' h
end

/-- **`Λ`'s order law**: on a side of pairs whose columns `kasc` reads, two rows of one key whose codes
ascend strictly hold values ascending in `Obj.lt`. -/
theorem Vals.lamLaw {A B : Obj} {m : USize} (x : Vals (.prod A B) m) (hw : Vals.WF x) {es : List (AscKey × Enc)}
    (hes : ValsB.cols x = .ok es) {cs} (hc : es.mapM (ascCol m) = .ok cs) (i i' : Fin m.toNat)
    (h1 : (x.row i).1 = (x.row i').1) (hl : lexLe (ascKeys m es) i i' = true) (hne : seenKey m es i ≠ seenKey m es i') :
    B.lt (x.row i).2 (x.row i').2 := by
  have h := ValsB.lt_of_codes x (fun _ => True) hw hes hc i i' trivial trivial (lexLe_lt _ hl hne)
  change (Obj.prod A B).lt ((x.row i).1, (x.row i).2) ((x.row i').1, (x.row i').2) at h
  rw [Obj.lt_prod, h1] at h
  exact h.resolve_left (Obj.lt_irrefl _ _) |>.2

end Rel
