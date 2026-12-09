module
public import Rel.Run.Lang.Embed
public import Rel.Run.Lang.Expand
public import Rel.Lang.GenSound
-- `calcMatch` reads a law conversed by `Prim.den_conv` (`convRow`), so every program has it
public import Rel.Lang.ConvSpec
-- `rel_program` evaluates `Tm.shareOK` at elaboration time (`evalExpr`), which v4.33 runs only on meta imports
public meta import Rel.Lang.GenSound
-- each definition's `den` (`Embed.genRel`) reads a row by the `rel_den` simproc `rowDen`, which simp evaluates
public import Rel.Lang.RowDen
public meta import Rel.Lang.RowDen
public import Rel.Lang.Laws.Power
public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Laws.Allegory
public import Rel.Lang.Laws.Ecomp
public import Rel.Lang.Laws.EstMap
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.Laws.PermConv
public import Rel.Lang.Laws.StarLinear
@[expose] public section
/-! # The prelude: definitions every program sees (`rel_program … after prelude`), elaborated before it. A program
    that defines one of these names again gets "already defined … in the prelude". -/
namespace Rel.Programs
open scoped Rel.Core.Rel
rel_program prelude where
    obj 1 = {∗}                                   -- the terminal object: its one value

    dom(R : A ⟶ B) : A ⟶ A ≜ ⟨𝟙,R⟩π₁              -- the domain of R as a subset of 𝟙
    ran(R : A ⟶ B) : B ⟶ B ≜ dom(R°)              -- the range of R as a subset of 𝟙
    pull(f : A ⟶ B, Q : B ⟶ B) : A ⟶ A ≜ dom(f Q)                 -- f*(Q): the a whose f-image lies in the set Q (Q ⊑ 𝟙)
    any(f : A ⟶ B, P : A ⟶ A) : B ⟶ B ≜ ran(P f)                  -- ∃_f(P): the b with some f-preimage in the set P (P ⊑ 𝟙); q's any P by f
    all(f : A ⟶ B, P : A ⟶ A) : B ⟶ B ≜ ran(f) − ran((dom(f) − P) f)   -- ∀_f(P): the b of ran(f) whose f-preimages all lie in P (P ⊑ 𝟙); q's all P by f
    nil : A ⟶ [B] ≜ Λ(𝟘) elems                          -- every source to the empty list
    τ : A ⟶ P(A) ≜ Λ(𝟙)                            -- each value to its singleton set
    front(Q : B ⟶ B) : [B] ⟶ [B] ≜ Λ(∋ − (∋ (Q − Q°))) elems   -- the list's elements with no Q-predecessor in it
    flat(R : I ⟶ A×B) : I×A ⟶ B ≜ ⟨π₁R,π₂⟩dom(π₁π₁ ∩ π₂)π₁π₂   -- the family R as one relation of key and source
    foldI(e : I ⟶ B×B, S : (I×B)×A ⟶ I×B) : I×[A] ⟶ B ≜ (π₁π₁° ∩ (π₂⦇⊤ ran(⟨𝟙,e π₂⟩), S ∩ (π₁π₁π₁°)⦈))π₂   -- the fold of a family: one fold per (key, list)
    loop(T : X×U ⟶ X) : X×[U] ⟶ X ≜ foldI(⟨𝟙,𝟙⟩, ⟨π₁π₁, ⟨π₁π₂,π₂⟩T⟩)   -- the left fold of T from the pair's own first component

    length : [A] ⟶ B ≜ ⦇{(∗,0)}, π₁ succ⦈               -- the count of a list: the fold from 0 adding 1 per element
    sum : [B] ⟶ B ≜ ⦇{(∗,0)}, plus⦈                       -- the sum of a list: the fold from 0 adding each element

    -- the order of any object (O2): `Obj.lt`, the sorted pair `Λ(π₁ ∪ π₂)` starting with `x`; the row `cmpRow` runs
    -- instead at an integer-stored atom (`Tm.ltDef_den`), and as itself at a float atom, where IEEE's `<` is not this.
    -- Above `>`, `≥` and every other use of `<`: a use sees `lt` only where it is already defined (`cmpTest`)
    lt : A×A ⟶ A×A ≜ dom(Λ(π₁ ∪ π₂) elems at(0) ∩ π₁) − dom(π₁ ∩ π₂)   -- the pairs in order: the sorted pair starts with x, x ≠ y
    le : A×A ⟶ A×A ≜ lt ∪ dom(π₁ ∩ π₂)                          -- the pairs in order or equal

    ∈ : A ⟶ [A] ≜ ∋°                            -- membership, the converse of ∋
    ≥ : A ⟶ A ≜ ≤°                                -- the named converse of ≤
    > : A ⟶ A ≜ <°                                -- the named converse of <
    ≠ : A ⟶ A ≜ ∼𝟙                                -- inequality: the complement of equality, 𝟙
    _⇒_(R : A ⟶ B, S : A ⟶ B) : A ⟶ B ≜ ∼R ∪ S                  -- implication
    _⊕_(R : A ⟶ B, S : C ⟶ D) : A+C ⟶ B+D ≜ [R inl, S inr]      -- the sum of relations, A+B ⟶ C+D
    _+_(R : A ⟶ B, S : A ⟶ B) : A ⟶ B ≜ ⟨R,S⟩plus               -- the sum of two values
    frac(R : A ⟶ C, S : B ⟶ C) : A ⟶ B ≜ R/S ∩ (S/R)°           -- the symmetric division
    cor(S : A ⟶ B) : A×B ⟶ A×B ≜ dom(π₁S ∩ π₂)                  -- the pairs of S, as a coreflexive
    mid(R : A ⟶ A) : A ⟶ A×A ≜ ⟨R°,R⟩                            -- y ↦ (x,z) with x R y and y R z: mid(<) is x<y<z
    est(Q : B ⟶ B) : [B] ⟶ B ≜ ∋ − (⟨∋,∋⟩(𝟙 − cor(Q ∪ 𝟙))π₁)       -- the Q-extreme: an element with no partner outside Q ∪ 𝟙
    asc(P : B ⟶ B) : N ⟶ B ≜ (dom(P) Λ(> dom(P)) elems length)°         -- q's asc: j ↦ the j-th smallest element of dom(P), counted by the elements below it
    iasc(c : B ⟶ A) : B ⟶ B ≜ asc(ran(⟨c,𝟙⟩))π₂                  -- q's iasc: j ↦ the position of c's j-th smallest, ties by position
    unenum(I : A ⟶ B, D : B ⟶ C) : A ⟶ C ≜ I D                   -- q's unenumerate: each id of I through the dictionary D (`dictionary D : S ⟶ [C]`)
    rank(D : A ⟶ B) : A ⟶ C ≜ D asc(ran(D))°                     -- an id to its text's position in text order: iasc(D)°, the order `<` on sym compares
    -- infix operators fold left to right, so `R X` is parenthesised: `𝟙 ∪ R X` is `(𝟙 ∪ R) X`, whose `μ` is `𝟘`
    star(R : A ⟶ A) : A ⟶ A ≜ μX : 𝟙 ∪ (R X)                     -- R*, the reflexive transitive closure

    -- The list functions of B&dM written as their definitions (diagram order); `ran(nil)` is the fold's seed [].

    -- `at(0)τ ∩ 𝟙` holds the one-element arrays; it stands for τ°, whose converse does not run on demand.

    -- `cat` is a plain fold with a constant seed, by `cons` alone (`snoc` is defined from `cat`): `ys` enters as the tagged
    -- first element `inr`, the reversed `xs` (`r`, the left fold of `cons`) follows as `inl`s; `s` is `cons` on (acc, x)
    cat : [A]×[A] ⟶ [A] ≜ ⟨π₂ inr, π₁ r L(inl)⟩ cons ⦇nil, ((𝟙×inr°) π₂) ∪ ((𝟙×inl°) s)⦈ where s ≜ ⟨π₂,π₁⟩cons, r ≜ ⦇nil, s⦈   -- B&dM p.129 ⧺: (xs, ys) ↦ xs ++ ys
    snoc : [A]×A ⟶ [A] ≜ (𝟙×(τ elems)) cat                                 -- B&dM p.249 snoc: (xs, x) ↦ xs ++ [x]
    fold1(w : A ⟶ B, S : A×B ⟶ B) : [A] ⟶ B ≜ ⦇inl, (((𝟙×inl°) π₁ w) ∪ ((𝟙×inr°) S)) inr⦈ʳ inr°

    nonEmpty : [A] ⟶ [A] ≜ dom(at(0))                              -- the non-empty lists, as a coreflexive
    -- `⦇a, S⦈` is the left fold, `S` on (acc, x), building by snoc; `⦇a, S⦈ʳ` the right fold, `S` on (x, acc),
    -- kept where the meaning reads the input from its end (doc/finished/rel-rows.md, column `reads`).

    prefix : [A] ⟶ [A] ≜ cat° π₁                                  -- B&dM p.126 prefix: x ⧺ y ↦ x
    suffix : [A] ⟶ [A] ≜ cat° π₂                                  -- B&dM p.127 suffix, dual to prefix: x ⧺ y ↦ y
    take(n : 1 ⟶ ℤ) : [A] ⟶ [A] ≜ (cat° dom(π₁ length n°) π₁) ∪ (cat° dom(π₂ length (⟨{(∗,0)}, n⟩minus)°) π₂)   -- q's n#x: the first n, or for n < 0 the last −n; no image when |n| > length
    drop(n : 1 ⟶ ℤ) : [A] ⟶ [A] ≜ (cat° dom(π₁ length n°) π₂) ∪ (cat° dom(π₂ length (⟨{(∗,0)}, n⟩minus)°) π₁)   -- q's n_x: all but the first n, or for n < 0 all but the last −n
    inits : [A] ⟶ [[A]] ≜ Λ(prefix) elems                                -- the prefixes of a list, shortest first
    setify : [A] ⟶ P(A) ≜ Λ(∋)                                       -- the elements of a list as a set: sorted, no repeats
    cup : P(A)×P(A) ⟶ P(A) ≜ (elems×elems) cat setify                                -- the union of two sets (sorted, no repeats): their join as a set
    union : P P A ⟶ P A ≜ Λ(∋ ∋)    -- PPX ⟶ PX
    P(S : A ⟶ B) : P(A) ⟶ P(B) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- each member of the target has an S-preimage in the source, and each of the source an S-image in the target

    concat : [[A]] ⟶ [A] ≜ ⦇nil, cat⦈                    -- B&dM p.129
    subseq : [A] ⟶ [A] ≜ ⦇nil, snoc ∪ π₁⦈                -- B&dM p.123, on snoc lists
    tails : [A] ⟶ [[A]] ≜ ⦇nil τ elems, ⟨⟨π₁,π₂ at(0)⟩cons,π₂⟩cons⦈ʳ   -- B&dM p.127 tails = ⦇wrap nil, extend⦈
    filter(p : A ⟶ A) : [A] ⟶ [A] ≜ ⦇nil, dom(π₂p)snoc ∪ ((𝟙 − dom(π₂p))π₁)⦈      -- B&dM p.66 ⦇[nil, p outl → cons, outr]⦈
    takewhile(p : A ⟶ A) : [A] ⟶ [A] ≜ ⦇nil, dom(π₁p)cons ∪ ((𝟙 − dom(π₁p))nil)⦈ʳ  -- B&dM p.174 (7.39) ⦇[nil, p outl → cons, nil]⦈
    -- B&dM thinning `⦇nil, bump(Q)⦈ʳ`, `h = (x, head ys)`: `x Q b` gives `x :: tail ys`; `b Q x` gives `ys`; neither, or `ys = []`, gives `x :: ys`
    thinL(Q : A ⟶ A) : [A] ⟶ [A] ≜ ⦇nil, (dom(h cor(Q)) ⟨π₁, π₂ drop({(∗,1)})⟩cons) ∪ (dom(h ⟨π₂,π₁⟩ cor(Q)) π₂) ∪ ((𝟙 − dom(h cor(Q)) − dom(h ⟨π₂,π₁⟩ cor(Q))) cons)⦈ʳ where h ≜ ⟨π₁, π₂ at(0)⟩
    positions(p : A ⟶ A) : [A] ⟶ [N] ≜ (𝟙 − dom(s (𝟙 − dom(len)))) Λ(s len) elems where s ≜ cat° dom(π₂ at(0) p) π₁, len ≜ length   -- q's where of the mask dom(p): the positions of the passing elements, ascending
    merge(Q : A ⟶ A) : [A]×[A] ⟶ [A] ≜ ⟨⟨𝟙, nil⟩, cat⟩ loop(π₁ (l ⟨⟨π₁π₁ drop({(∗,1)}), π₁π₂⟩, ⟨π₂, a⟩snoc⟩ ∪ ((𝟙 − l) ⟨⟨π₁π₁, π₁π₂ drop({(∗,1)})⟩, ⟨π₂, b⟩snoc⟩))) π₂ where a ≜ π₁π₁ at(0), b ≜ π₁π₂ at(0), l ≜ dom(⟨a,b⟩ cor(Q)) ∪ (dom(a) − dom(b))   -- merge by a clocked loop: take the head `a` of the first when `a Q b` or the second is empty

    -- B&dM p.130 `perm ≜ ⦇nil, add⦈`: add puts the new element anywhere in the array so far. Its converse is
    -- itself, stated by the theorem `permConv` below (`Elab.convs`), because `perm° = perm` cannot be derived.

    perm : [A] ⟶ [A] ≜ ⦇nil, add⦈ where add ≜ (cat°×𝟙)⟨⟨π₁π₁,π₂⟩snoc,π₁π₂⟩cat
    ordered(Q : A ⟶ A) : [A] ⟶ [A] ≜ 𝟙 − dom(tails ∋ ⟨at(0),drop({(∗,1)})⟩(π₁∼Q ∩ (π₂∋)))   -- every element is Q-related to each later one
    sort(Q : A ⟶ A) : [A] ⟶ [A] ≜ perm ordered(Q)
    -- Laws of any relation; a map is `dom(f) = 𝟙` and `simple(f)`.

    simple(f : A ⟶ B) ≜ f°f ⊑ 𝟙                                   -- f relates each input to at most one output
    theorem meetComm(R : A ⟶ B, S : A ⟶ B) : R ∩ S = S ∩ R by Rel.Lang.Tm.meetComm_den
    lean theorem meetComm' {α β : Type} (R S : _root_.Rel α β) : R ⊓ S = S ⊓ R := inf_comm R S
    theorem meetLe(R : A ⟶ B, S : A ⟶ B) : R ∩ S ⊑ R by Rel.Lang.Tm.meetLe_den
    lean theorem meetLe' {α β : Type} (R S : _root_.Rel α β) : R ⊓ S ≤ R := inf_le_left
    theorem leJoinL(R : A ⟶ B, S : A ⟶ B) : R ⊑ R ∪ S by Rel.Lang.Tm.leJoinL_den
    lean theorem leJoinL' {α β : Type} (R S : _root_.Rel α β) : R ≤ R ⊔ S := le_sup_left
    theorem leJoinR(R : A ⟶ B, S : A ⟶ B) : S ⊑ R ∪ S by Rel.Lang.Tm.leJoinR_den
    lean theorem leJoinR' {α β : Type} (R S : _root_.Rel α β) : S ≤ R ⊔ S := le_sup_right
    theorem juncMono(R : A ⟶ C, R' : A ⟶ C, S : B ⟶ C, S' : B ⟶ C) if R ⊑ R', S ⊑ S' then [R, S] ⊑ [R', S'] by Rel.Lang.Tm.juncMono_den
    lean theorem juncMono' {α β γ : Type} (R R' : _root_.Rel α γ) (S S' : _root_.Rel β γ) (h1 : R ≤ R') (h2 : S ≤ S') :
        Core.Rel.junc R S ≤ Core.Rel.junc R' S' := Core.Rel.junc_mono h1 h2
    theorem compMono(T : A ⟶ B, R : B ⟶ D, S : B ⟶ D) if R ⊑ S then T R ⊑ T S by Rel.Lang.Tm.compMono_den
    lean theorem compMono' {α β γ : Type} (T : _root_.Rel α β) (R S : _root_.Rel β γ) (h : R ≤ S) : T ≫ R ≤ T ≫ S :=
      Core.Rel.comp_mono le_rfl h
    theorem idComm(R : A ⟶ B) : R 𝟙 = 𝟙 R by Rel.Lang.Tm.idComm_den
    lean theorem idComm' {α β : Type} (R : _root_.Rel α β) : R ≫ 𝟙 β = 𝟙 α ≫ R :=
      Core.Rel.ext fun a b => ⟨fun ⟨_, h, e⟩ => ⟨a, rfl, e ▸ h⟩, fun ⟨_, e, h⟩ => ⟨b, e ▸ h, rfl⟩⟩
    theorem meetOfLe(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then R ∩ S = R by Rel.Lang.Tm.meet_of_le_den
    lean theorem meetOfLe' {α β : Type} (R S : _root_.Rel α β) (h : R ≤ S) : R ⊓ S = R := inf_of_le_left h
    theorem domLeId(R : A ⟶ B) : dom(R) ⊑ 𝟙 by Rel.Lang.Tm.dom_le_id_den
    lean theorem domLeId' {A B : Obj} (R : _root_.Rel A.El B.El) : dom R ≤ 𝟙 A.El :=
      fun _ _ ⟨_, ⟨h1, _⟩, h2⟩ => h1.trans h2.symm
    theorem domDef(R : A ⟶ B) : dom(R) = 𝟙 ∩ (R R°) by Rel.Lang.Tm.dom_eq_den
    lean theorem domDef' {A B : Obj} (R : _root_.Rel A.El B.El) : dom R = 𝟙 A.El ⊓ (R ≫ R°) :=
      Core.Rel.ext fun a b => ⟨fun ⟨⟨_, y⟩, ⟨h1, hr⟩, h2⟩ => by subst h1 h2; exact ⟨rfl, y, hr, hr⟩,
        fun ⟨e, c, hr, _⟩ => ⟨(a, c), ⟨rfl, hr⟩, e.symm⟩⟩
    theorem domLeRecip(R : A ⟶ B) : dom(R) ⊑ R R° by Rel.Lang.Tm.dom_le_recip_den
    lean theorem domLeRecip' {A B : Obj} (R : _root_.Rel A.El B.El) : dom R ≤ R ≫ R° :=
      (domDef' R).le.trans inf_le_right
    theorem domComp(R : A ⟶ B, S : B ⟶ C) : dom(R S) ⊑ dom(R) by Rel.Lang.Tm.dom_comp_le_den
    lean theorem domComp' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El) : dom (R ≫ S) ≤ dom R :=
      fun _ _ ⟨p, ⟨h1, c, hr, _⟩, h2⟩ => ⟨(p.1, c), ⟨h1, hr⟩, h2⟩
    theorem entireOfIdLe(R : A ⟶ A) if 𝟙 ⊑ R then dom(R) = 𝟙 by Rel.Lang.Tm.entire_of_id_le_den
    lean theorem entireOfIdLe' {A : Obj} (R : _root_.Rel A.El A.El) (h : 𝟙 A.El ≤ R) : dom R = 𝟙 A.El :=
      le_antisymm (domLeId' R) fun a _ e => ⟨(a, a), ⟨rfl, h a a rfl⟩, e.symm⟩
    theorem domCompDom(R : A ⟶ B, S : B ⟶ C) : dom(R S) = dom(R dom(S)) by Rel.Lang.Tm.dom_comp_dom_den
    lean theorem domCompDom' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El) :
        dom (R ≫ S) = dom (R ≫ dom S) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨p, ⟨h1, c, hr, hs⟩, h2⟩ => ⟨(p.1, c), ⟨h1, c, hr, (c, p.2), ⟨rfl, hs⟩, rfl⟩, h2⟩,
        fun ⟨p, ⟨h1, c, hr, q, ⟨_, hs⟩, _⟩, h2⟩ => ⟨(p.1, q.2), ⟨h1, c, hr, hs⟩, h2⟩⟩
    theorem absorption(S : A ⟶ B, R : B ⟶ C) if dom(Λ(S)) = 𝟙 then (𝟙÷∋)E(S)E(R) = (𝟙÷∋)E(S R) by Rel.Lang.Tm.setAbsorption_den
    lean theorem absorption' {A B C : Obj} (S : _root_.Rel A.El B.El) (R : _root_.Rel B.El C.El)
        (h : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫
            (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen°) =
          Rel.Lang.lamDen (S ≫ R) ≫ Rel.Lang.elemsDen° := Core.Rel.ext fun a t => by
      obtain ⟨⟨_, s⟩, ⟨_, hs⟩, _⟩ : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) a a := by rw [h]
      have hs' := (Rel.Lang.lamSet_iff _ _ _).1 hs
      rw [Rel.Lang.lamSet_iff]
      constructor
      · rintro ⟨u, hu, ht⟩ c
        rw [Rel.Lang.lamSet_iff] at hu ht
        exact (ht c).trans (exists_congr fun b => and_congr_left fun _ => (Rel.Lang.elemsDen_memDen u b).trans (hu b))
      · intro ht
        exact ⟨s, hs, (Rel.Lang.lamSet_iff _ _ _).2 fun c => (ht c).trans (exists_congr fun b => and_congr_left fun _ =>
          ((Rel.Lang.elemsDen_memDen s b).trans (hs' b)).symm)⟩
    theorem lamEps(R : A ⟶ B) if dom(Λ(R)) = 𝟙 then Λ(R) ∋ = R by Rel.Lang.Tm.lam_eps_eq_den
    -- `Λ` into sets is `lamDen R ≫ elemsDen°` and `∋` on sets `elemsDen ≫ memDen`, as the generated `.rel` bodies spell them
    lean theorem lamEps' {A B : Obj} (R : _root_.Rel A.El B.El) (h : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) = R :=
      Core.Rel.ext fun a b => by
        constructor
        · rintro ⟨s, ⟨l, hl, rfl⟩, hm⟩
          exact (((Rel.Lang.lamDen_iff R a _).1 hl).2 b).1 ((Rel.Lang.elemsDen_memDen s b).1 hm)
        · intro hr
          obtain ⟨⟨_, s⟩, ⟨_, l, hl, rfl⟩, _⟩ : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) a a := by rw [h]
          exact ⟨s, ⟨_, hl, rfl⟩, (Rel.Lang.elemsDen_memDen s b).2 ((((Rel.Lang.lamDen_iff R a _).1 hl).2 b).2 hr)⟩
    theorem lamIdDom : dom(Λ(𝟙)) = 𝟙 by Rel.Lang.Tm.dom_lam_id_den
    lean theorem lamIdDom' {A : Obj} : dom (Rel.Lang.lamDen (𝟙 A.El) ≫ Rel.Lang.elemsDen°) = 𝟙 A.El :=
      le_antisymm (domLeId' _) fun a _ e => ⟨(a, A.setOf [a] (List.pairwise_singleton _ _)),
        ⟨rfl, _, (Rel.Lang.lamDen_iff _ _ _).2 ⟨Obj.set_sorted _, fun c => by simp [Obj.setOf, eq_comm]⟩, rfl⟩, e.symm⟩
    theorem lamMemDom : dom(Λ(elems ∋)) = 𝟙 by Rel.Lang.Tm.setLamMemDom_den
    lean theorem lamMemDom' {A : Obj} :
        dom (Rel.Lang.lamDen (Rel.Lang.elemsDen ≫ Rel.Lang.memDen (A := A)) ≫ Rel.Lang.elemsDen°) = 𝟙 (Obj.set A).El :=
      (Rel.Lang.lamSet_dom _).2 fun s => ⟨s.1, fun b h => (Rel.Lang.elemsDen_memDen s b).1 h⟩
    theorem lamCompDom(R : A ⟶ B, S : B ⟶ C) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then dom(Λ(R S)) = 𝟙 by Rel.Lang.Tm.setLamTotalComp_den
    lean theorem lamCompDom' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El)
        (hR : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El)
        (hS : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 B.El) :
        dom (Rel.Lang.lamDen (R ≫ S) ≫ Rel.Lang.elemsDen°) = 𝟙 A.El := by
      choose f hf using (Rel.Lang.lamSet_dom S).1 hS
      exact (Rel.Lang.lamSet_dom _).2 fun a => let ⟨l, hl⟩ := (Rel.Lang.lamSet_dom R).1 hR a
        ⟨l.flatMap f, fun c ⟨b, hr, hs⟩ => List.mem_flatMap.2 ⟨b, hl b hr, hf b c hs⟩⟩
    theorem lamUnion(R : A ⟶ B, S : A ⟶ B) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then Λ(R ∪ S) = ⟨Λ(R), Λ(S)⟩ cup by Rel.Lang.Tm.lam_union_den
    lean theorem lamUnion' {A B : Obj} (R S : _root_.Rel A.El B.El)
        (hR : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El)
        (hS : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        Rel.Lang.lamDen (R ⊔ S) ≫ Rel.Lang.elemsDen° =
          Core.Rel.rpair (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ cup (X0 := B) :=
      Core.Rel.ext fun a t => by
        obtain ⟨⟨_, s1⟩, ⟨_, h1⟩, _⟩ : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) a a := by rw [hR]
        obtain ⟨⟨_, s2⟩, ⟨_, h2⟩, _⟩ : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) a a := by rw [hS]
        have hc (p : (Obj.set B).El × (Obj.set B).El) (t : (Obj.set B).El) :
            cup (X0 := B) p t ↔ ∀ b, b ∈ t.1 ↔ b ∈ p.1.1 ++ p.2.1 :=
          ⟨by rintro ⟨⟨_, _⟩, ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, ht⟩; exact (Rel.Lang.lamSet_iff _ _ _).1 ht,
           fun h => ⟨(p.1.1, p.2.1), ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, (Rel.Lang.lamSet_iff _ _ _).2 h⟩⟩
        rw [Rel.Lang.lamSet_iff]
        constructor
        · intro ht
          refine ⟨(s1, s2), ⟨h1, h2⟩, (hc _ _).2 fun b => (ht b).trans ?_⟩
          rw [List.mem_append, (Rel.Lang.lamSet_iff _ _ _).1 h1, (Rel.Lang.lamSet_iff _ _ _).1 h2]; exact Iff.rfl
        · rintro ⟨⟨u1, u2⟩, ⟨g1, g2⟩, hu⟩ b
          rw [(hc _ t).1 hu b, List.mem_append, (Rel.Lang.lamSet_iff _ _ _).1 g1, (Rel.Lang.lamSet_iff _ _ _).1 g2]
          exact Iff.rfl
    theorem Eunion(R : A ⟶ B) if dom(Λ(R)) = 𝟙 then E(R) = E((𝟙÷∋)E(R))E(∋) by Rel.Lang.Tm.setEunion_den
    lean theorem Eunion' {A B : Obj} (R : _root_.Rel A.El B.El) (h : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen° =
          (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°)) ≫
              Rel.Lang.elemsDen°) ≫
            (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)) ≫
              Rel.Lang.elemsDen°) :=
      Core.Rel.ext fun xs t => by
        have total a : ∃ g, (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) a g := by
          obtain ⟨⟨_, g⟩, ⟨_, hg⟩, _⟩ : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) a a := by rw [h]
          exact ⟨g, hg⟩
        choose image him using total
        have hm a := (Rel.Lang.lamSet_iff _ _ _).1 (him a)
        obtain ⟨u, hu⟩ := Rel.Lang.set_of_list (B := .set B) (xs.1.map image)
        have members (g : (Obj.set B).El) :
            g ∈ u.1 ↔ ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°)) xs g := by
          rw [hu, List.mem_map]
          exact exists_congr fun a => and_congr (Rel.Lang.elemsDen_memDen xs a).symm
            ⟨fun e => e ▸ him a, fun hg => Rel.Lang.set_ext.2 fun b => (hm a b).trans ((Rel.Lang.lamSet_iff _ _ _).1 hg b).symm⟩
        rw [Rel.Lang.lamSet_iff]
        constructor
        · intro ht
          refine ⟨u, (Rel.Lang.lamSet_iff _ _ _).2 members, (Rel.Lang.lamSet_iff _ _ _).2 fun c => (ht c).trans ⟨?_, ?_⟩⟩
          · rintro ⟨a, ha, hr⟩
            exact ⟨image a, (Rel.Lang.elemsDen_memDen u _).2 ((members _).2 ⟨a, ha, him a⟩),
              (Rel.Lang.elemsDen_memDen _ c).2 ((hm a c).2 hr)⟩
          · rintro ⟨g, hg, hc⟩
            obtain ⟨a, ha, hr⟩ := (members g).1 ((Rel.Lang.elemsDen_memDen u g).1 hg)
            exact ⟨a, ha, ((Rel.Lang.lamSet_iff _ _ _).1 hr c).1 ((Rel.Lang.elemsDen_memDen g c).1 hc)⟩
        · rintro ⟨v, hv, ht⟩ c
          rw [Rel.Lang.lamSet_iff] at hv ht
          refine (ht c).trans ⟨?_, ?_⟩
          · rintro ⟨g, hg, hc⟩
            obtain ⟨a, ha, hr⟩ := (hv g).1 ((Rel.Lang.elemsDen_memDen v g).1 hg)
            exact ⟨a, ha, ((Rel.Lang.lamSet_iff _ _ _).1 hr c).1 ((Rel.Lang.elemsDen_memDen g c).1 hc)⟩
          · rintro ⟨a, ha, hr⟩
            exact ⟨image a, (Rel.Lang.elemsDen_memDen v _).2 ((hv _).2 ⟨a, ha, him a⟩),
              (Rel.Lang.elemsDen_memDen _ c).2 ((hm a c).2 hr)⟩
    theorem Ecomp(R : A ⟶ B, S : B ⟶ C) if dom(E(R)) = 𝟙 then E(R S) = E(R)E(S) by Rel.Lang.Tm.setEcomp_den
    -- `E(R)` is `Λ(∋ R)` into sets, `lamDen ((elemsDen ≫ memDen) ≫ R) ≫ elemsDen°`
    lean theorem Ecomp' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El)
        (h : dom (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen°) = 𝟙 (Obj.set A).El) :
        Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (R ≫ S)) ≫ Rel.Lang.elemsDen° =
          (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen°) ≫
            (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ S) ≫ Rel.Lang.elemsDen°) :=
      Core.Rel.ext fun s t => by
        have key : ∀ u, (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen°) s u → ∀ c,
            ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ S) u c ↔ ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (R ≫ S)) s c :=
          fun u hu c => by
            rw [Rel.Lang.lamSet_iff] at hu
            exact ⟨fun ⟨b, hm, hs⟩ => let ⟨x, hx, hr⟩ := (hu b).1 ((Rel.Lang.elemsDen_memDen u b).1 hm); ⟨x, hx, b, hr, hs⟩,
              fun ⟨x, hx, b, hr, hs⟩ => ⟨b, (Rel.Lang.elemsDen_memDen u b).2 ((hu b).2 ⟨x, hx, hr⟩), hs⟩⟩
        rw [Rel.Lang.lamSet_iff]
        constructor
        · intro ht
          obtain ⟨⟨_, u⟩, ⟨_, hu⟩, _⟩ :
              dom (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen°) s s := by rw [h]
          exact ⟨u, hu, (Rel.Lang.lamSet_iff _ _ _).2 fun c => (ht c).trans (key u hu c).symm⟩
        · rintro ⟨u, hu, ht⟩ c
          exact ((Rel.Lang.lamSet_iff _ _ _).1 ht c).trans (key u hu c)
    theorem estMap(f : A ⟶ B, R : B ⟶ B) if f°f ⊑ 𝟙 then (𝟙÷∋)E(f) elems est(R) = f by Rel.Lang.Tm.estMap_den
    theorem permConv : perm° = perm by Rel.Lang.Tm.permConv_den
    lean theorem permConv' {A : Obj} : (perm : _root_.Rel (Obj.arr A).El (Obj.arr A).El)° = perm := by
      rw [(Rel.Programs.prelude.perm.den Rel.Lang.Val.empty).symm.trans (Rel.Lang.Tm.permCall_den _)]
      exact Rel.Lang.permDen_conv
    theorem starLinear(R : A ⟶ A, S : A ⟶ B) : μX : S ∪ (R X) = star(R) S by Rel.Lang.Tm.starLinear_den  -- a linear recursion is star(R) on S
    theorem starFix(R : A ⟶ A) : 𝟙 ∪ (R star(R)) = star(R) by Rel.Lang.Tm.starFix_den  -- the fixed point of star's body (Core.Rel.mu_fix)
    theorem starLePrefixed(R : A ⟶ A, X : A ⟶ A) if 𝟙 ∪ (R X) ⊑ X then star(R) ⊑ X by Rel.Lang.Tm.starLePrefixed_den  -- least prefixed point (Core.Rel.mu_le)
    -- `star.rel` takes the universe `U` first, `μX : U (𝟙 ∪ R X)`; the den's `star` has none, so `starLinear'` asks `U = 𝟙`
    lean theorem starLinear' {A B : Obj} (U R : _root_.Rel A.El A.El) (S : _root_.Rel A.El B.El) (hU : U = 𝟙 A.El) :
        Core.Rel.mu (fun X => S ⊔ R ≫ X) = prelude.star.rel U R ≫ S := by
      subst hU
      delta prelude.star.rel
      have h (Y : _root_.Rel A.El A.El) : 𝟙 A.El ≫ Y = Y := Core.Rel.ext fun a b => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨a, rfl, h⟩⟩
      simp only [h]
      exact Core.Rel.starLinear R S
    lean theorem starFix' {A : Obj} (U R : _root_.Rel A.El A.El) :
        U ≫ (𝟙 A.El ⊔ R ≫ prelude.star.rel U R) = prelude.star.rel U R := by
      delta prelude.star.rel
      exact Core.Rel.mu_fix fun X Y h => Core.Rel.comp_mono le_rfl (sup_le_sup_left (Core.Rel.comp_mono le_rfl h) _)
    lean theorem starLePrefixed' {A : Obj} (U R X : _root_.Rel A.El A.El) (h : U ≫ (𝟙 A.El ⊔ R ≫ X) ≤ X) :
        prelude.star.rel U R ≤ X := by
      delta prelude.star.rel
      exact Core.Rel.mu_le h
    theorem leAntisymm(R : A ⟶ B, S : A ⟶ B) if R ⊑ S, S ⊑ R then R = S by Rel.Lang.Tm.leAntisymm_den  -- an `=` row whose proof is two `⊑` rows
    lean theorem leAntisymm' {α β : Type} (R S : _root_.Rel α β) (h1 : R ≤ S) (h2 : S ≤ R) : R = S := le_antisymm h1 h2
    theorem foldUP(e : 1 ⟶ B, S : B×A ⟶ B, X : [A] ⟶ B) if X = nil°e ∪ (snoc°(X×𝟙)S) then X = ⦇e, S⦈ by Rel.Lang.Tm.foldUP_den  -- B&dM (5.12): the left fold's universal property
    lean theorem foldUP' {A B : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod B A).El B.El)
        (X : _root_.Rel (Obj.arr A).El B.El) (h : X = nil° ≫ e ⊔ snoc° ≫ Core.Rel.rprodMap X (𝟙 _) ≫ S) :
        X = Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S := by
      refine (Rel.Lang.foldUP _ S X).1 (h.trans ?_)
      have hs : snoc (X0 := A) = Core.Rel.graph fun p : List A.El × A.El => p.1 ++ [p.2] := Core.Rel.ext fun p _ =>
        ⟨by rintro ⟨⟨_, _⟩, ⟨rfl, _, rfl, rfl⟩, rfl⟩; rfl, fun h => ⟨(p.1, [p.2]), ⟨rfl, p.2, rfl, rfl⟩, h⟩⟩
      rw [hs]
      congr 1
      refine Core.Rel.ext fun xs b => ⟨fun ⟨u, hn, he⟩ => ?_, fun ⟨_, ⟨rfl, hx⟩, _, _, rfl, _, ⟨rfl, u, _, hu⟩, _⟩ => ?_⟩
      · obtain rfl := List.eq_nil_iff_forall_not_mem.2 fun c hc => (((Rel.Lang.lamDen_iff _ _ _).1 hn).2 c).1 hc
        exact ⟨[], ⟨rfl, rfl⟩, b, trivial, rfl, b, ⟨rfl, u, he, he⟩, trivial⟩
      · exact ⟨u, hx ▸ (Rel.Lang.lamDen_iff _ _ _).2 ⟨List.Pairwise.nil, fun c => by simp⟩, hu⟩
    theorem foldrUP(e : 1 ⟶ B, S : A×B ⟶ B, X : [A] ⟶ B) if X = nil°e ∪ (cons°(𝟙×X)S) then X = ⦇e, S⦈ʳ by Rel.Lang.Tm.foldrUP_den  -- B&dM (5.12): the right fold's universal property
    -- `cons` is a primitive with no `.rel`: its den, the graph of `::`
    lean theorem foldrUP' {A B : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El)
        (X : _root_.Rel (Obj.arr A).El B.El)
        (h : X = nil° ≫ e ⊔ (Core.Rel.graph fun p : A.El × List A.El => p.1 :: p.2)° ≫ Core.Rel.rprodMap (𝟙 _) X ≫ S) :
        X = Rel.Lang.foldrDen (𝟙 _ ⊓ e° ≫ e) S := by
      refine (Rel.Lang.foldrUP _ S X).1 (h.trans ?_)
      congr 1
      refine Core.Rel.ext fun xs b => ⟨fun ⟨u, hn, he⟩ => ?_, fun ⟨_, ⟨rfl, hx⟩, _, _, rfl, _, ⟨rfl, u, _, hu⟩, _⟩ => ?_⟩
      · obtain rfl := List.eq_nil_iff_forall_not_mem.2 fun c hc => (((Rel.Lang.lamDen_iff _ _ _).1 hn).2 c).1 hc
        exact ⟨[], ⟨rfl, rfl⟩, b, trivial, rfl, b, ⟨rfl, u, he, he⟩, trivial⟩
      · exact ⟨u, hx ▸ (Rel.Lang.lamDen_iff _ _ _).2 ⟨List.Pairwise.nil, fun c => by simp⟩, hu⟩

    theorem pComp(R : A ⟶ B, S : B ⟶ D) : P(R S) = P(R) P(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then P(R) ⊑ P(S) by Rel.Lang.Tm.pMono_den
    theorem pConv(R : A ⟶ B) : P(R°) = P(R)° by Rel.Lang.Tm.pConv_den
    theorem pMap(f : A ⟶ B) if f° f ⊑ 𝟙, 𝟙 ⊑ f f° then P(f) = E(f) by Rel.Lang.Tm.setPMap_den
    theorem pId : P(𝟙) = 𝟙 by Rel.Lang.Tm.pId_den
    -- `P(R)` is no run body (its constant is its pair test): a use of it means `pDen R`, the den of `Tm.pBody`
    lean theorem pComp' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El) :
        Rel.Lang.pDen (R ≫ S) = Rel.Lang.pDen R ≫ Rel.Lang.pDen S := Rel.Lang.pDen_comp R S
    lean theorem pMono' {A B : Obj} (R S : _root_.Rel A.El B.El) (h : R ≤ S) : Rel.Lang.pDen R ≤ Rel.Lang.pDen S :=
      Rel.Lang.pDen_mono h
    lean theorem pConv' {A B : Obj} (R : _root_.Rel A.El B.El) : Rel.Lang.pDen R° = (Rel.Lang.pDen R)° := Rel.Lang.pDen_recip R
    lean theorem pId' {A : Obj} : Rel.Lang.pDen (𝟙 A.El) = 𝟙 (Obj.set A).El :=
      Core.Rel.ext fun s t => by
        rw [Rel.Lang.pDen_iff, Rel.Lang.set_ext]
        exact ⟨fun h b => ⟨fun hb => by obtain ⟨c, hc, rfl⟩ := h.2 b hb; exact hc,
          fun hb => by obtain ⟨a, ha, rfl⟩ := h.1 b hb; exact ha⟩,
          fun h => ⟨fun c hc => ⟨c, (h c).2 hc, rfl⟩, fun a ha => ⟨a, (h a).1 ha, rfl⟩⟩⟩
    -- `P(f)` at a map, as a use's `.rel` spells it (`cylinderList.gen`'s `P(al)`): `elems Λ(∋ f) elems°`
    lean theorem pMap' {A B : Obj} (f : _root_.Rel A.El B.El) (hs : f° ≫ f ≤ 𝟙 B.El) (he : 𝟙 A.El ≤ f ≫ f°) :
        Rel.Lang.pDen f = Rel.Lang.elemsDen ≫ Rel.Lang.lamDen (Rel.Lang.memDen ≫ f) ≫ Rel.Lang.elemsDen° :=
      Core.Rel.ext fun s t => by
        rw [Rel.Lang.pDen_iff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨s.1, rfl, (Rel.Lang.lamSet_iff _ _ _).2 fun c => ⟨h1 c, fun ⟨a, ha, hf⟩ => ?_⟩⟩
          obtain ⟨c', hc', hf'⟩ := h2 a ha
          exact (hs c' c ⟨a, hf', hf⟩) ▸ hc'
        · rintro ⟨_, rfl, ht⟩
          have h := (Rel.Lang.lamSet_iff _ _ _).1 ht
          refine ⟨fun c hc => (h c).1 hc, fun a ha => ?_⟩
          obtain ⟨c, hf, -⟩ := he a a rfl
          exact ⟨c, (h c).2 ⟨a, ha, hf⟩, hf⟩
    theorem lamListMemDom : dom(Λ(∋)) = 𝟙 by Rel.Lang.Tm.lamListMemDom_den
    lean theorem lamListMemDom' {A : Obj} : dom (Rel.Lang.lamDen (Rel.Lang.memDen (A := A)) ≫ Rel.Lang.elemsDen°) = 𝟙 (Obj.arr A).El :=
      (Rel.Lang.lamSet_dom _).2 fun xs => ⟨xs, fun _ h => h⟩
    theorem memLax(R : A ⟶ B) : L(R) ∋ ⊑ ∋ R by Rel.Lang.Tm.memLax_den
    lean theorem memLax' {A B : Obj} (R : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map R ≫ Rel.Lang.memDen ≤ Rel.Lang.memDen ≫ R := fun (xs : List A.El) b ⟨(ys : List B.El), h, hm⟩ => by
      change List.Forall₂ R xs ys at h
      change b ∈ ys at hm
      induction h with
      | nil => cases hm
      | cons hr t ih =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨_, List.mem_cons_self .., hr⟩
        · obtain ⟨a, ha, r⟩ := ih ⟨_, t, hm⟩ hm
          exact ⟨a, List.mem_cons_of_mem _ ha, r⟩
    theorem memLaxConv(R : A ⟶ B) : L(R)° ∋ ⊑ ∋ R° by Rel.Lang.Tm.memLaxConv_den
    lean theorem memLaxConv' {A B : Obj} (R : _root_.Rel A.El B.El) :
        (Rel.Lang.listRelator.map R)° ≫ Rel.Lang.memDen ≤ Rel.Lang.memDen ≫ R° :=
        fun (ys : List B.El) a ⟨(xs : List A.El), h, hm⟩ => by
      change List.Forall₂ R xs ys at h
      change a ∈ xs at hm
      induction h with
      | nil => cases hm
      | cons hr t ih =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨_, List.mem_cons_self .., hr⟩
        · obtain ⟨b, hb, r⟩ := ih ⟨_, t, hm⟩ hm
          exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
    theorem lamUnionDom(R : A ⟶ B, S : A ⟶ B) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then dom(Λ(R ∪ S)) = 𝟙 by Rel.Lang.Tm.setLamTotalUnion_den
    lean theorem lamUnionDom' {A B : Obj} (R S : _root_.Rel A.El B.El)
        (hR : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El)
        (hS : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        dom (Rel.Lang.lamDen (R ⊔ S) ≫ Rel.Lang.elemsDen°) = 𝟙 A.El :=
      (Rel.Lang.lamSet_dom _).2 fun a =>
        let ⟨l1, h1⟩ := (Rel.Lang.lamSet_dom R).1 hR a
        let ⟨l2, h2⟩ := (Rel.Lang.lamSet_dom S).1 hS a
        ⟨l1 ++ l2, fun b h => h.elim (fun h => List.mem_append_left _ (h1 b h)) fun h => List.mem_append_right _ (h2 b h)⟩
    theorem lamSumProdDom(R : A ⟶ B, S : D ⟶ E) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then dom(Λ([R inl, ⟨π₁ R, π₂ S⟩ inr])) = 𝟙 by Rel.Lang.Tm.lpMapLamDom_den  -- F(R,S) = [R inl, ⟨π₁R,π₂S⟩ inr] has a finite image when R and S have
    lean theorem lamSumProdDom' {A B D E : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel D.El E.El)
        (hR : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El)
        (hS : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 D.El) :
        dom (Rel.Lang.lamDen (A := .sum A (.prod A D)) (B := .sum B (.prod B E)) (Core.Rel.junc (R ≫ Core.Rel.inl)
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S) ≫ Core.Rel.inr)) ≫
          Rel.Lang.elemsDen°) = 𝟙 (Obj.sum A (.prod A D)).El := by
      choose f hf using (Rel.Lang.lamSet_dom R).1 hR
      choose g hg using (Rel.Lang.lamSet_dom S).1 hS
      refine (Rel.Lang.lamSet_dom _).2 fun x => ?_
      rcases x with a | ⟨a, d⟩
      · refine ⟨(f a).map Sum.inl, fun z h => ?_⟩
        rcases h with ⟨y, e, b, hr, rfl⟩ | ⟨_, e, _⟩
        · cases e; exact List.mem_map.2 ⟨b, hf _ b hr, rfl⟩
        · cases e
      · refine ⟨(f a).flatMap fun b => (g d).map fun c => Sum.inr (b, c), fun z h => ?_⟩
        rcases h with ⟨_, e, _⟩ | ⟨y, e, q, ⟨⟨_, rfl, hr⟩, _, rfl, hs⟩, rfl⟩
        · cases e
        · cases e; exact List.mem_flatMap.2 ⟨_, hf _ _ hr, List.mem_map.2 ⟨_, hg _ _ hs, rfl⟩⟩
    -- `Λ` is lax natural for `P` (B&dM p.181), a primitive law of `Λ`/`P`: the book takes it as the lax naturality of `∋`
    theorem lamLax(G : D ⟶ A, φ : A ⟶ B, ψ : D ⟶ E, S : E ⟶ B) if dom(Λ(ψ)) = 𝟙, G φ ⊑ ψ S, G° ψ ⊑ φ S° then G Λ(φ) ⊑ Λ(ψ) P(S) by Rel.Lang.Tm.lamSetLax_den
    lean theorem lamLax' {A B C D : Obj} (G : _root_.Rel C.El A.El) (φ : _root_.Rel A.El B.El) (ψ : _root_.Rel C.El D.El)
        (S : _root_.Rel D.El B.El) (h : dom (Rel.Lang.lamDen ψ ≫ Rel.Lang.elemsDen°) = 𝟙 C.El)
        (h1 : G ≫ φ ≤ ψ ≫ S) (h2 : G° ≫ ψ ≤ φ ≫ S°) :
        G ≫ (Rel.Lang.lamDen φ ≫ Rel.Lang.elemsDen°) ≤ (Rel.Lang.lamDen ψ ≫ Rel.Lang.elemsDen°) ≫ Rel.Lang.pDen S :=
      fun c bs ⟨a, hg, hb⟩ => by
        obtain ⟨⟨_, ds⟩, ⟨_, hd⟩, _⟩ : dom (Rel.Lang.lamDen ψ ≫ Rel.Lang.elemsDen°) c c := by rw [h]
        have hdm := (Rel.Lang.lamSet_iff _ _ _).1 hd
        have hbm := (Rel.Lang.lamSet_iff _ _ _).1 hb
        exact ⟨ds, hd, (Rel.Lang.pDen_iff _ _ _).2 ⟨fun b hmem => by
          obtain ⟨d, hm, hs⟩ := h1 c b ⟨a, hg, (hbm b).1 hmem⟩
          exact ⟨d, (hdm d).2 hm, hs⟩, fun d hmem => by
          obtain ⟨b, hm, hs⟩ := h2 a d ⟨c, hg, (hdm d).1 hmem⟩
          exact ⟨b, (hbm b).2 hm, hs⟩⟩⟩
    -- B&dM (7.11), proved there by the universal property of `est` (7.5) and transitivity of `S`
    theorem pEst(S : A ⟶ A) if S S ⊑ S then P(elems est(S)) (elems est(S)) ⊑ union (elems est(S)) by Rel.Lang.Tm.pEst_den
    theorem estUniv(H : A ⟶ B, S : A ⟶ B, R : B ⟶ B) if dom(Λ(S)) = 𝟙, H ⊑ S, H° S ⊑ R ∪ 𝟙 then H ⊑ Λ(S) elems est(R) by Rel.Lang.Tm.estUniv_den  -- B&dM (7.2): an S-image below every other one under R ∪ 𝟙 is an extreme
    -- the `est` row at a point: `b` of `xs` with every `c` of `xs` in `Q ∪ 𝟙` from `b`; the one reading the `est` laws share
    lean theorem est_rel_iff {B : Obj} (Q : _root_.Rel B.El B.El) (xs : List B.El) (b : B.El) :
        prelude.est.rel Q xs b ↔ b ∈ xs ∧ ∀ c ∈ xs, (Q ⊔ Eq) b c := by
      delta prelude.est.rel prelude.cor.rel
      refine and_congr_right fun hb => ⟨?_, ?_⟩
      · intro hn c hc
        by_contra hq
        exact hn ⟨(b, c), ⟨hb, hc⟩, (b, c), ⟨rfl, fun ⟨_, r, ⟨⟨x, hx, hxr⟩, hr⟩, _⟩ => hq (by subst hx hr; exact hxr)⟩, rfl⟩
      · rintro hall ⟨p, ⟨-, h2⟩, q, ⟨rfl, hn⟩, rfl⟩
        exact hn ⟨rfl, p.2, ⟨⟨p.1, rfl, hall _ h2⟩, rfl⟩, ⟨p.1, rfl, hall _ h2⟩, rfl⟩
    -- `estMap` with `(𝟙÷∋)E(f)` read as `Λ(f)` (`lamDen_id_EDen`), the spelling `estUniv'` shares
    lean theorem estMap' {A B : Obj} (f : _root_.Rel A.El B.El) (R : _root_.Rel B.El B.El) (hs : f° ≫ f ≤ 𝟙 B.El) :
        (Rel.Lang.lamDen f ≫ Rel.Lang.elemsDen°) ≫ (Rel.Lang.elemsDen ≫ prelude.est.rel R) = f :=
      Core.Rel.ext fun a b => ⟨fun ⟨s, hs', _, e, hb⟩ => by
          subst e; exact ((Rel.Lang.lamSet_iff _ _ _).1 hs' b).1 ((prelude.est_rel_iff R s.1 b).1 hb).1,
        fun h => by
          obtain ⟨s, hz⟩ := Rel.Lang.set_of_list (B := B) [b]
          have hm (c : B.El) : c ∈ s.1 ↔ c = b := (hz c).trans List.mem_singleton
          exact ⟨s, (Rel.Lang.lamSet_iff _ _ _).2 fun c => (hm c).trans ⟨fun e => e ▸ h, fun hc => (hs b c ⟨a, h, hc⟩).symm⟩,
            s.1, rfl, (prelude.est_rel_iff R s.1 b).2 ⟨(hm b).2 rfl, fun c hc => Or.inr ((hm c).1 hc).symm⟩⟩⟩
    lean theorem estUniv' {A B : Obj} (H S : _root_.Rel A.El B.El) (R : _root_.Rel B.El B.El)
        (h : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) (h1 : H ≤ S) (h2 : H° ≫ S ≤ R ⊔ 𝟙 B.El) :
        H ≤ (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ (Rel.Lang.elemsDen ≫ prelude.est.rel R) := fun a b hab => by
      obtain ⟨⟨_, s⟩, ⟨_, hs⟩, _⟩ : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) a a := by rw [h]
      have hm := (Rel.Lang.lamSet_iff _ _ _).1 hs
      exact ⟨s, hs, s.1, rfl, (prelude.est_rel_iff R s.1 b).2 ⟨(hm b).2 (h1 a b hab), fun c hc => h2 b c ⟨a, hab, (hm c).1 hc⟩⟩⟩
    lean theorem pEst' {A : Obj} (S : _root_.Rel A.El A.El) (h : S ≫ S ≤ S) :
        Rel.Lang.pDen (Rel.Lang.elemsDen ≫ prelude.est.rel S) ≫ (Rel.Lang.elemsDen ≫ prelude.est.rel S) ≤
          union ≫ (Rel.Lang.elemsDen ≫ prelude.est.rel S) := fun xss b ⟨ys, hP, _, e, hb⟩ => by
      subst e
      obtain ⟨hP1, hP2⟩ := (Rel.Lang.pDen_iff _ _ _).1 hP
      have he (s : (Obj.set A).El) (t : A.El) (h : (Rel.Lang.elemsDen ≫ prelude.est.rel S) s t) :
          t ∈ s.1 ∧ ∀ c ∈ s.1, (S ⊔ Eq) t c := by
        obtain ⟨_, e, h⟩ := h; subst e; exact (prelude.est_rel_iff S _ t).1 h
      obtain ⟨hby, hbmax⟩ := (prelude.est_rel_iff S ys.1 b).1 hb
      obtain ⟨z, hz⟩ := Rel.Lang.set_of_list (B := A) (xss.1.flatMap Subtype.val)
      have hzm : ∀ b, b ∈ z.1 ↔ ∃ xs ∈ xss.1, b ∈ xs.1 := fun b => (hz b).trans List.mem_flatMap
      refine ⟨z, (Rel.Lang.lamSet_iff _ _ _).2 fun c => (hzm c).trans ⟨fun ⟨xs, hx, hc⟩ => ⟨_, rfl, xs, hx, _, rfl, hc⟩,
        fun ⟨_, e, xs, hx, _, e', hc⟩ => by subst e e'; exact ⟨xs, hx, hc⟩⟩, z.1, rfl,
        (prelude.est_rel_iff S z.1 b).2 ⟨?_, fun c hc => ?_⟩⟩
      · obtain ⟨xs, hxs, hest⟩ := hP1 b hby
        exact (hzm b).2 ⟨xs, hxs, (he _ _ hest).1⟩
      · obtain ⟨xs, hxs, hcx⟩ := (hzm c).1 hc
        obtain ⟨y, hy, hest⟩ := hP2 xs hxs
        have hymax := (he _ _ hest).2 c hcx
        rcases hbmax y hy with h1 | rfl
        · rcases hymax with h2 | rfl
          · exact Or.inl (h b c ⟨y, h1, h2⟩)
          · exact Or.inl h1
        · exact hymax

end Rel.Programs

namespace Rel.Lang

/-- The declaration of each definition of the program `src` read after the prelude (`Expand.read`: every
    declaration elaborated, nothing evaluated), in order; with no program, the prelude's. -/
def typesOf (src : Option Program) : EM (List String) := do
  let prog := src.getD Programs.prelude
  -- the prelude under its own constant, as `rel_program` reads it: a definition with a fused row (`useDef`) then runs
  -- as that row, as at a use, so `foldI` at a key with no universe is the row, not its text
  let _ ← if src.isSome then Expand.read (fun _ => none) [(``Programs.prelude, Programs.prelude)] prog
    else Expand.read (fun _ => none) [] prog (own := ``Programs.prelude)
  pure (prog.filterMap fun | .defn _ n ps _ ty => some (sigOf n ps ty) | _ => none)

-- the prelude's converse table is its one `c° = c'` theorem; rows answer from `Prim.conv`, a name with neither has none
#guard convs Programs.prelude == [("perm", "perm")]
#guard convOf (convs Programs.prelude) "perm" == some "perm"
#guard convOf (convs Programs.prelude) "cons" == some "uncons"
#guard convOf (convs Programs.prelude) "length" == none

end Rel.Lang
