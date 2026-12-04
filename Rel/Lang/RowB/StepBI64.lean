module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`stepB .i64` builds `stepCols`**: `wordsB n nulWord`, `wordsB n 0`, and the verb-specific `mapB`s
    (`+`, `-`, `*`, `div`, `mod`, `max`, `min`), bridging `colMap .first ... [(.ne, nulWord)]` / `[(.eq, 0)]` /
    `[(.le, 0)]` to `mapB .ne` / `.eq` / `.ge` via `colMap_const_eq`. -/
theorem stepB_i64_builds {fg : Array Fun × Array Fun} {rs : Array Val} {k : UInt8} {n a b : Nat}
    {nv : USize} {x y w : Arr .i64 nv} {flag : Enc}
    (hn : rs[n]? = some (.size nv)) (ha : rs[a]? = some (Reg.put x.enc))
    (hb : rs[b]? = some (Reg.put y.enc)) (hs : stepCols k nv x y = .ok (w, flag)) :
    Builds abiOf I fg fg (do let (wr, fr) ← stepB .i64 k n a b; Pure.pure #[wr, fr]) rs
      #[Reg.put w.enc, Reg.put flag] := by
  unfold stepB
  unfold stepCols at hs
  dsimp only at hs ⊢
  have bridge {op op' : Kernel.Op} {c : UInt64} {a k e : Enc}
      (hk : colConst nv c = .ok k) (he : colMap .first nv a a .i64 .i64 [] [(op', c)] = .ok e)
      (ha : hasNul a = false)
      (hf : ∀ x y, op'.eval c x = .ok y → op.eval x c = .ok y)
      (ht : ∀ x y, ∃ z, op.eval x y = .ok z)
      (hfirst : op ≠ .first) (hnul : op ≠ .null)
      (hst : kscanStream op [(nv, a), (nv, k)] [] [] = false) (hnf : op.nulFold = none) :
      colMap op nv a k = .ok e := by
    obtain ⟨o, ho⟩ := colMap_ok (t := .i64) (by decide) (colMap_chain he).1 (colConst_get hk).1
      ha (colConst_plain hk).2 (fun _ _ x => ht x _) hfirst hnul
    exact (colMap_const_eq hk ho he hf hst hnul (Or.inl hnf)) ▸ ho
  obtain ⟨nm, np, hc⟩ := colConst_ok nv nulWord
  obtain ⟨zm, zp, hz⟩ := colConst_ok nv 0
  have hne {v : Arr .i64 nv} {e : Enc}
      (h : colMap .first nv v.enc v.enc .i64 .i64 [] [(.ne, nulWord)] = .ok e) :
      colMap .ne nv v.enc (.foR nm np) = .ok e := by
    exact bridge hc h v.plain (by simpa only [Kernel.Op.eval, bne_comm] using fun _ _ h => h)
      (fun _ _ => ⟨_, rfl⟩) (by decide) (by decide) (by lockstep) rfl
  have heq {v : Arr .i64 nv} {e : Enc}
      (h : colMap .first nv v.enc v.enc .i64 .i64 [] [(.eq, 0)] = .ok e) :
      colMap .eq nv v.enc (.foR zm zp) = .ok e := by
    exact bridge hz h v.plain (by
      intro x y h
      by_cases hx : x = 0
      · subst x
        exact h
      · simpa [Kernel.Op.eval, beq_false_of_ne hx, beq_false_of_ne (Ne.symm hx)] using h)
      (fun _ _ => ⟨_, rfl⟩) (by decide) (by decide) (by lockstep) rfl
  have hge {v : Arr .i64 nv} {e : Enc}
      (h : colMap .first nv v.enc v.enc .i64 .i64 [] [(.le, 0)] = .ok e) :
      colMap .ge nv v.enc (.foR zm zp) = .ok e :=
    bridge hz h v.plain (fun _ _ h => h) (fun _ _ => ⟨_, rfl⟩)
      (by decide) (by decide) (by lockstep) rfl
  have bindMap {op : Kernel.Op} {R : Array Val} {p q : Nat} {e1 e2 e3 : Enc}
      {next : Nat → Bld (Array Nat)}
      (hn : R[n]? = some (.size nv)) (hp : R[p]? = some (Reg.put e1))
      (hq : R[q]? = some (Reg.put e2)) (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
      (hm : colMap op nv e1 e2 = .ok e3)
      (hk : ∀ r S, S[r]? = some (Reg.put e3) → Extends R S → Builds abiOf I fg fg (next r) S
        #[Reg.put w.enc, Reg.put flag]) :
      Builds abiOf I fg fg (mapB op n p q >>= next) R #[Reg.put w.enc, Reg.put flag] := by
    obtain ⟨f, hscan⟩ := colMap_kscan hm
    exact Builds.bind1G (mapB_builds hn hp (enc_get_put _) hq (enc_get_put _) hop
      (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hscan) hk
  obtain ⟨xa, hxa, hs⟩ := Except.bind_eq_ok'.1 hs
  obtain ⟨yb, hyb, hs⟩ := Except.bind_eq_ok'.1 hs
  obtain ⟨both, hboth, hs⟩ := Except.bind_eq_ok'.1 hs
  rw [Rel.colConst_eq] at hc hz
  simp only [bind_assoc]
  refine Builds.bind1G (wordsB_builds hn hc) fun rn R1 hrn E1 => ?_
  refine Builds.bind1G (wordsB_builds (E1 hn) hz) fun rz R2 hrz E2 => ?_
  have hn := E2 (E1 hn)
  have ha := E2 (E1 ha)
  have hb := E2 (E1 hb)
  have hrn := E2 hrn
  refine bindMap hn ha hrn (by rop) (hne hxa) fun rxa _ hrxa E3 => ?_
  refine bindMap (E3 hn) (E3 hb) (E3 hrn) (by rop) (hne hyb) fun ryb _ hryb E4 => ?_
  refine bindMap (E4 (E3 hn)) (E4 hrxa) hryb (by rop) hboth fun rboth _ hrboth E5 => ?_
  split at hs
  · rename_i haddsub
    rw [if_pos haddsub]
    by_cases hadd : (k == Ew.add) = true
    · simp only [if_pos hadd, bind_assoc, pure_bind] at hs ⊢
      obtain ⟨result, hresult, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨ord, hord, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨bge, hbge, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨ex, hex, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨nonul, hnonul, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨live, hlive, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨wf, hwf, hs⟩ := Except.bind_eq_ok'.1 hs
      cases hs
      have hResult := colArr_ok hresult
      refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 ha))) (E5 (E4 (E3 hb))) (by rop) hResult fun rr _ hrr E6 => ?_
      refine bindMap (E6 (E5 (E4 (E3 hn)))) (E6 (E5 (E4 (E3 ha)))) hrr (by rop) hord fun rord _ hrord E7 => ?_
      refine bindMap (E7 (E6 (E5 (E4 (E3 hn))))) (E7 (E6 (E5 (E4 (E3 hb))))) (E7 (E6 (E5 (E4 (E3 hrz))))) (by rop) (hge hbge) fun rbge _ hrbge E8 => ?_
      refine bindMap (E8 (E7 (E6 (E5 (E4 (E3 hn)))))) hrbge (E8 hrord) (by rop) hex fun rex _ hrex E9 => ?_
      refine bindMap (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))) (E9 (E8 (E7 hrr))) (E9 (E8 (E7 (E6 (E5 (E4 (E3 hrn))))))) (by rop) (hne hnonul) fun rnonul _ hrnonul E10 => ?_
      refine bindMap (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn)))))))) (E10 (E9 (E8 (E7 (E6 hrboth))))) hrnonul (by rop) hlive fun rlive _ hrlive E11 => ?_
      refine bindMap (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))))) hrlive (E11 (E10 hrex)) (by rop) hwf fun rwf _ hrwf E12 => ?_
      exact Builds.pure fun who => by simp [reg, (E12 (E11 (E10 (E9 (E8 (E7 hrr)))))), hrwf] <;> rfl
    · simp only [if_neg hadd, bind_assoc, pure_bind] at hs ⊢
      obtain ⟨result, hresult, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨ord, hord, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨bge, hbge, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨ex, hex, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨nonul, hnonul, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨live, hlive, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨wf, hwf, hs⟩ := Except.bind_eq_ok'.1 hs
      cases hs
      have hResult := colArr_ok hresult
      refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 ha))) (E5 (E4 (E3 hb))) (by rop) hResult fun rr _ hrr E6 => ?_
      refine bindMap (E6 (E5 (E4 (E3 hn)))) hrr (E6 (E5 (E4 (E3 ha)))) (by rop) hord fun rord _ hrord E7 => ?_
      refine bindMap (E7 (E6 (E5 (E4 (E3 hn))))) (E7 (E6 (E5 (E4 (E3 hb))))) (E7 (E6 (E5 (E4 (E3 hrz))))) (by rop) (hge hbge) fun rbge _ hrbge E8 => ?_
      refine bindMap (E8 (E7 (E6 (E5 (E4 (E3 hn)))))) hrbge (E8 hrord) (by rop) hex fun rex _ hrex E9 => ?_
      refine bindMap (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))) (E9 (E8 (E7 hrr))) (E9 (E8 (E7 (E6 (E5 (E4 (E3 hrn))))))) (by rop) (hne hnonul) fun rnonul _ hrnonul E10 => ?_
      refine bindMap (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn)))))))) (E10 (E9 (E8 (E7 (E6 hrboth))))) hrnonul (by rop) hlive fun rlive _ hrlive E11 => ?_
      refine bindMap (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))))) hrlive (E11 (E10 hrex)) (by rop) hwf fun rwf _ hrwf E12 => ?_
      exact Builds.pure fun who => by simp [reg, (E12 (E11 (E10 (E9 (E8 (E7 hrr)))))), hrwf] <;> rfl
  · rename_i haddsub
    rw [if_neg haddsub]
    split at hs
    · rename_i hmul
      simp only [if_pos hmul, bind_assoc, pure_bind]
      obtain ⟨result, hresult, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨a0, ha0, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨a1, ha1, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨quot, hquot, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨quotEq, hquotEq, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨ex, hex, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨nonul, hnonul, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨live, hlive, hs⟩ := Except.bind_eq_ok'.1 hs
      obtain ⟨wf, hwf, hs⟩ := Except.bind_eq_ok'.1 hs
      cases hs
      have hResult := colArr_ok hresult
      refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 ha))) (E5 (E4 (E3 hb))) (by rop) hResult fun rr _ hrr E6 => ?_
      refine bindMap (E6 (E5 (E4 (E3 hn)))) (E6 (E5 (E4 (E3 ha)))) (E6 (E5 (E4 (E3 hrz)))) (by rop) (heq ha0) fun ra0 _ hra0 E7 => ?_
      refine bindMap (E7 (E6 (E5 (E4 (E3 hn))))) (E7 (E6 (E5 (E4 (E3 ha))))) hra0 (by rop) ha1 fun ra1 _ hra1 E8 => ?_
      refine bindMap (E8 (E7 (E6 (E5 (E4 (E3 hn)))))) (E8 (E7 hrr)) hra1 (by rop) hquot fun rquot _ hrquot E9 => ?_
      refine bindMap (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))) hrquot (E9 (E8 (E7 (E6 (E5 (E4 (E3 hb))))))) (by rop) hquotEq fun rquotEq _ hrquotEq E10 => ?_
      refine bindMap (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn)))))))) hrquotEq (E10 (E9 (E8 hra0))) (by rop) hex fun rex _ hrex E11 => ?_
      refine bindMap (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))))) (E11 (E10 (E9 (E8 (E7 hrr))))) (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hrn))))))))) (by rop) (hne hnonul) fun rnonul _ hrnonul E12 => ?_
      refine bindMap (E12 (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn)))))))))) (E12 (E11 (E10 (E9 (E8 (E7 (E6 hrboth))))))) hrnonul (by rop) hlive fun rlive _ hrlive E13 => ?_
      refine bindMap (E13 (E12 (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))))))) hrlive (E13 (E12 hrex)) (by rop) hwf fun rwf _ hrwf E14 => ?_
      exact Builds.pure fun who => by simp [reg, (E14 (E13 (E12 (E11 (E10 (E9 (E8 (E7 hrr)))))))), hrwf] <;> rfl
    · rename_i hmul
      rw [if_neg hmul]
      split at hs
      · rename_i hdivmod
        simp only [if_pos hdivmod, bind_assoc, pure_bind]
        obtain ⟨b0, hb0, hs⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨b1, hb1, hs⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨result, hresult, hs⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨nonzero, hnonzero, hs⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨live, hlive, hs⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨nonul, hnonul, hs⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨wf, hwf, hs⟩ := Except.bind_eq_ok'.1 hs
        cases hs
        by_cases hdiv : (k == Ew.idiv) = true
        · simp only [if_pos hdiv] at hresult ⊢
          refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 hb))) (E5 (E4 (E3 hrz))) (by rop) (heq hb0) fun rb0 _ hrb0 E6 => ?_
          refine bindMap (E6 (E5 (E4 (E3 hn)))) (E6 (E5 (E4 (E3 hb)))) hrb0 (by rop) hb1 fun rb1 _ hrb1 E7 => ?_
          have hResult := colArr_ok hresult
          refine bindMap (E7 (E6 (E5 (E4 (E3 hn))))) (E7 (E6 (E5 (E4 (E3 ha))))) hrb1 (by rop) hResult fun rr _ hrr E8 => ?_
          refine bindMap (E8 (E7 (E6 (E5 (E4 (E3 hn)))))) (E8 (E7 hrb0)) (E8 (E7 hrb0)) (by rop) hnonzero fun rnonzero _ hrnonzero E9 => ?_
          refine bindMap (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))) (E9 (E8 (E7 (E6 hrboth)))) hrnonzero (by rop) hlive fun rlive _ hrlive E10 => ?_
          refine bindMap (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn)))))))) (E10 (E9 hrr)) (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hrn)))))))) (by rop) (hne hnonul) fun rnonul _ hrnonul E11 => ?_
          refine bindMap (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))))) (E11 hrlive) hrnonul (by rop) hwf fun rwf _ hrwf E12 => ?_
          exact Builds.pure fun who => by simp [reg, (E12 (E11 (E10 (E9 hrr)))), hrwf] <;> rfl
        · simp only [if_neg hdiv] at hresult ⊢
          refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 hb))) (E5 (E4 (E3 hrz))) (by rop) (heq hb0) fun rb0 _ hrb0 E6 => ?_
          refine bindMap (E6 (E5 (E4 (E3 hn)))) (E6 (E5 (E4 (E3 hb)))) hrb0 (by rop) hb1 fun rb1 _ hrb1 E7 => ?_
          have hResult := colArr_ok hresult
          refine bindMap (E7 (E6 (E5 (E4 (E3 hn))))) (E7 (E6 (E5 (E4 (E3 ha))))) hrb1 (by rop) hResult fun rr _ hrr E8 => ?_
          refine bindMap (E8 (E7 (E6 (E5 (E4 (E3 hn)))))) (E8 (E7 hrb0)) (E8 (E7 hrb0)) (by rop) hnonzero fun rnonzero _ hrnonzero E9 => ?_
          refine bindMap (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))) (E9 (E8 (E7 (E6 hrboth)))) hrnonzero (by rop) hlive fun rlive _ hrlive E10 => ?_
          refine bindMap (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn)))))))) (E10 (E9 hrr)) (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hrn)))))))) (by rop) (hne hnonul) fun rnonul _ hrnonul E11 => ?_
          refine bindMap (E11 (E10 (E9 (E8 (E7 (E6 (E5 (E4 (E3 hn))))))))) (E11 hrlive) hrnonul (by rop) hwf fun rwf _ hrwf E12 => ?_
          exact Builds.pure fun who => by simp [reg, (E12 (E11 (E10 (E9 hrr)))), hrwf] <;> rfl
      · rename_i hdivmod
        rw [if_neg hdivmod]
        split at hs
        · rename_i hminmax
          simp only [if_pos hminmax, bind_assoc, pure_bind]
          obtain ⟨result, hresult, hs⟩ := Except.bind_eq_ok'.1 hs
          obtain ⟨wf, hwf, hs⟩ := Except.bind_eq_ok'.1 hs
          cases hs
          by_cases hmax : (k == Ew.greater) = true
          · simp only [if_pos hmax] at hresult ⊢
            have hResult := colArr_ok hresult
            refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 ha))) (E5 (E4 (E3 hb))) (by rop) hResult fun rr _ hrr E6 => ?_
            refine bindMap (E6 (E5 (E4 (E3 hn)))) hrr (E6 (E5 (E4 (E3 hrn)))) (by rop) (hne hwf) fun rwf _ hrwf E7 => ?_
            exact Builds.pure fun who => by simp [reg, (E7 hrr), hrwf] <;> rfl
          · simp only [if_neg hmax] at hresult ⊢
            have hResult := colArr_ok hresult
            refine bindMap (E5 (E4 (E3 hn))) (E5 (E4 (E3 ha))) (E5 (E4 (E3 hb))) (by rop) hResult fun rr _ hrr E6 => ?_
            refine bindMap (E6 (E5 (E4 (E3 hn)))) hrr (E6 (E5 (E4 (E3 hrn)))) (by rop) (hne hwf) fun rwf _ hrwf E7 => ?_
            exact Builds.pure fun who => by simp [reg, (E7 hrr), hrwf] <;> rfl
        · cases hs

end Rel.Lang.Plan
