import Rel.Run.Lang.Embed
import Rel.Run.Lang.Expand
import Rel.Lang.GenSound
import Rel.Lang.ConvSpec
import Rel.Lang.RowDen
import Rel.Lang.Laws.Power
import Rel.Lang.Laws.Absorb
import Rel.Lang.Den
import Rel.Core.Allegory
import Rel.Lang.Laws.Ecomp
import Rel.Lang.Laws.EstMap
import Rel.Lang.Laws.FoldUP
import Rel.Lang.Laws.PermConv
import Rel.Lang.PreludeRows
import Rel.Core.Fix
import Rel.Core.Step
import Rel.RepSums
import Rel.Lang.PreludeConcat
import Rel.Lang.PreludeTails
import Rel.Lang.PreludeSetify
import Rel.ObjOrder
import Rel.Lang.PreludeLoop
import Rel.Lang.PreludeDfn
import Rel.Lang.PreludeOrd
import Rel.Lang.PreludeThinL
import Rel.Lang.PreludePositions
import Rel.Lang.PreludeTakeDrop
import Lean
import Rel.Lang.PreludeMerge
import Rel.Lang.PreludeSuffix

/-! # Laws of freyd §9.2 `AOP/A9_2_Edit.lean`, on the concrete core

An edit operation is `α+(α+α)`: `inl` copy, `inr ∘ inl` delete, `inr ∘ inr` insert. `edit` and `dropT` are right
folds whose steps are functions (`editStep`, `dropStep`), so their denotations are `List.foldr` (`foldrDen_foldr`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel

/-- `step (cpy a,(xs,ys)) = (a::xs,a::ys)`, `step (del a,(xs,ys)) = (a::xs,ys)`, `step (ins a,(xs,ys)) = (xs,a::ys)`. -/
def editStep {A : Type} : A ⊕ (A ⊕ A) → List A × List A → List A × List A
  | .inl c, (xs, ys) => (c :: xs, c :: ys)
  | .inr (.inl c), (xs, ys) => (c :: xs, ys)
  | .inr (.inr c), (xs, ys) => (xs, c :: ys)

/-- The pair step of `dropT`: the first component rebuilds the sequence, the second drops the first operation that
    writes to the target (`ins` goes, `cpy` becomes `del`). -/
def dropStep {A : Type} : A ⊕ (A ⊕ A) → List (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) → List (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A))
  | .inl c, (es, _) => (.inl c :: es, .inr (.inl c) :: es)
  | .inr (.inl c), (es, ds) => (.inr (.inl c) :: es, .inr (.inl c) :: ds)
  | .inr (.inr c), (es, _) => (.inr (.inr c) :: es, es)

theorem dropFold_fst {A : Type} : ∀ es : List (A ⊕ (A ⊕ A)), (es.foldr dropStep ([], [])).1 = es
  | [] => rfl
  | o :: es => by
    have ih := dropFold_fst es
    simp only [List.foldr_cons]
    generalize es.foldr dropStep ([], []) = d at ih
    obtain ⟨d1, d2⟩ := d
    obtain rfl : d1 = es := ih
    rcases o with c | c | c <;> rfl

/-- freyd `editFn_dropTgt`: editing the dropped sequence leaves the source and drops the head of the target. -/
theorem editDrop_core {A : Type} : ∀ es : List (A ⊕ (A ⊕ A)),
    (es.foldr dropStep ([], [])).2.foldr editStep ([], [])
      = ((es.foldr editStep ([], [])).1, (es.foldr editStep ([], [])).2.tail)
  | [] => rfl
  | o :: es => by
    have ih := editDrop_core es
    have h1 := dropFold_fst es
    simp only [List.foldr_cons]
    generalize es.foldr dropStep ([], []) = d at ih h1
    obtain ⟨d1, d2⟩ := d
    obtain rfl : es = d1 := h1.symm
    generalize hE : es.foldr editStep ([], []) = e at ih ⊢
    obtain ⟨e1, e2⟩ := e
    rcases o with c | c | c <;> simp only [dropStep, editStep, List.foldr_cons, ih, hE, List.tail_cons]

/-- A right fold seeded by `ran(e) = 𝟙 ∩ e° e` whose step is the function `f` and every value of `e` is `v₀` is
    `List.foldr f v₀` where `e` reaches `v₀`: the `.rel` of `⦇⟨nil,nil⟩, S⦈ʳ` and, through `Tm.ran_den`, its `Tm`. -/
theorem foldrDen_fun {E V : Obj} {X : Type} (e : _root_.Rel X V.El) {S : _root_.Rel (E.prod V).El V.El}
    {f : E.El → V.El → V.El} {v₀ : V.El} (he : ∀ m v, e m v → v = v₀) (hS : ∀ x a w, S (x, a) w ↔ w = f x a)
    (xs : List E.El) (w : V.El) : foldrDen (𝟙 _ ⊓ e° ≫ e) S xs w ↔ (∃ m, e m v₀) ∧ w = xs.foldr f v₀ := by
  have hF := foldrDen_foldr (I := fun _ => True) (fun x a _ w => hS x a w) (fun _ _ _ => trivial)
  rw [foldrDen_start]
  constructor
  · rintro ⟨v, ⟨a, rfl, m, hm, -⟩, h⟩
    obtain rfl := he m a hm
    exact ⟨⟨m, hm⟩, (hF xs a trivial w).1 h⟩
  · rintro ⟨⟨m, hm⟩, hw⟩
    exact ⟨v₀, ⟨v₀, rfl, m, hm, hm⟩, (hF xs v₀ trivial w).2 hw⟩

/-! ## The program's terms -/

/-- `foldrDen_fun` at the `Tm` seed `ran(R)`. -/
theorem Tm.foldrRan_fun {E V A : Obj} (ρ : Val) (R : Tm A V) (S : Tm (.prod E V) V) {f : E.El → V.El → V.El}
    {v₀ : V.El} (hR : ∀ m v, R.den ρ m v → v = v₀) (hS : ∀ x a w, S.den ρ (x, a) w ↔ w = f x a)
    (xs : List E.El) (w : V.El) :
    (Tm.foldr (Tm.ran R) S).den ρ xs w ↔ (∃ m, R.den ρ m v₀) ∧ w = xs.foldr f v₀ := by
  change foldrDen ((Tm.ran R).den ρ) (S.den ρ) xs w ↔ _
  rw [Tm.ran_den]; exact foldrDen_fun (R.den ρ) hR hS xs w

/-- The seed `P ⟨nil,nil⟩` of a pair fold reaches only `([],[])`, wherever `P` is defined. -/
theorem Tm.nilPairSeed_iff {X M C D : Obj} (ρ : Val) (P : Tm X M) (m : X.El) (v : Obj.El (.prod (.arr C) (.arr D))) :
    (P.comp (Tm.nil.pair Tm.nil)).den ρ m v ↔ v = ([], []) ∧ ∃ u, P.den ρ m u := by
  obtain ⟨v1, v2⟩ := v
  simp only [Tm.den, Tm.nil, Prim.den_nilRow, Core.Rel.rpair, Core.Rel.graph, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu, h1, h2⟩ => ⟨⟨h1, h2⟩, u, hu⟩, fun ⟨⟨h1, h2⟩, u, hu⟩ => ⟨u, hu, h1, h2⟩⟩

/-- `step = ⟨⟨π₁cpy°,π₂π₁⟩cons,⟨π₁cpy°,π₂π₂⟩cons⟩ ∪ ⟨⟨π₁del°,π₂π₁⟩cons,π₂π₂⟩ ∪ ⟨π₂π₁,⟨π₁ins°,π₂π₂⟩cons⟩` as the
    program elaborates it (`cpy = inl`, `del = inl inr`, `ins = inr inr`). -/
def Tm.editStepT (B : Obj) : Tm (.prod (.sum B (.sum B B)) (.prod (.arr B) (.arr B))) (.prod (.arr B) (.arr B)) :=
  .join (.join
    (.pair (.comp (.pair (.comp .outl (.conv .inl)) (.comp .outr .outl)) (.prim (rowOf "cons")))
      (.comp (.pair (.comp .outl (.conv .inl)) (.comp .outr .outr)) (.prim (rowOf "cons"))))
    (.pair (.comp (.pair (.comp .outl (.comp (.conv .inr) (.conv .inl))) (.comp .outr .outl)) (.prim (rowOf "cons")))
      (.comp .outr .outr)))
    (.pair (.comp .outr .outl)
      (.comp (.pair (.comp .outl (.comp (.conv .inr) (.conv .inr))) (.comp .outr .outr)) (.prim (rowOf "cons"))))

/-- `dropStep` of the program: `π₁ (cpy°cpy)`, `π₁ (del°del)`, `π₁ (ins°ins)` test the operation, `π₁cpy°del` turns a
    copy into a delete. -/
def Tm.dropStepT (B : Obj) :
    Tm (.prod (.sum B (.sum B B)) (.prod (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))))
      (.prod (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))) :=
  .join (.join
    (.pair (.comp (.pair (.comp .outl (.comp (.conv .inl) .inl)) (.comp .outr .outl)) (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      (.comp (.pair (.comp (.comp .outl (.conv .inl)) (.comp .inl .inr)) (.comp .outr .outl)) (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))))
    (.pair (.comp (.pair (.comp .outl (.comp (.comp (.conv .inr) (.conv .inl)) (.comp .inl .inr))) (.comp .outr .outl))
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      (.comp (.pair (.comp .outl (.comp (.comp (.conv .inr) (.conv .inl)) (.comp .inl .inr))) (.comp .outr .outr))
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))))
    (.pair (.comp (.pair (.comp .outl (.comp (.comp (.conv .inr) (.conv .inr)) (.comp .inr .inr))) (.comp .outr .outl))
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      (.comp .outr .outl))

theorem Tm.editStepT_iff (ρ : Val) {B : Obj} (o : Obj.El (.sum B (.sum B B))) (p : List B.El × List B.El)
    (w : List B.El × List B.El) : (Tm.editStepT B).den ρ (o, p) w ↔ w = editStep o p := by
  obtain ⟨xs, ys⟩ := p; obtain ⟨w1, w2⟩ := w
  rcases o with c | c | c <;>
    simp [Tm.editStepT, Tm.den, Prim.den_cons, editStep, Core.Rel.rpair,
      flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, and_assoc, exists_eq_left, exists_eq_left', eq_comm]

theorem Tm.dropStepT_iff (ρ : Val) {B : Obj} (o : Obj.El (.sum B (.sum B B)))
    (p : List (Obj.El (.sum B (.sum B B))) × List (Obj.El (.sum B (.sum B B))))
    (w : List (Obj.El (.sum B (.sum B B))) × List (Obj.El (.sum B (.sum B B)))) :
    (Tm.dropStepT B).den ρ (o, p) w ↔ w = dropStep o p := by
  obtain ⟨xs, ys⟩ := p; obtain ⟨w1, w2⟩ := w
  rcases o with c | c | c <;>
    simp [Tm.dropStepT, Tm.den, Prim.den_cons, dropStep, Core.Rel.rpair,
      flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, and_assoc, exists_eq_left, exists_eq_left', eq_comm]

theorem dropFold_cons {A : Type} (o : A ⊕ (A ⊕ A)) (es : List (A ⊕ (A ⊕ A))) :
    (o :: es).foldr dropStep ([], []) = dropStep o (es, (es.foldr dropStep ([], [])).2) := by
  have h := dropFold_fst es
  simp only [List.foldr_cons]
  generalize es.foldr dropStep ([], []) = d at h ⊢
  obtain ⟨d1, d2⟩ := d
  obtain rfl : es = d1 := h.symm
  rfl

/-! ## The `suffix` rows: `suffix = tail*`, so the tail/drop step of `edit` iterates along it -/

/-- The source mirror of `dropStep`: the first operation that reads the source goes (`del` goes, `cpy` becomes `ins`). -/
def dropStepS {A : Type} : A ⊕ (A ⊕ A) → List (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) → List (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A))
  | .inl c, (es, _) => (.inl c :: es, .inr (.inr c) :: es)
  | .inr (.inl c), (es, _) => (.inr (.inl c) :: es, es)
  | .inr (.inr c), (es, ds) => (.inr (.inr c) :: es, .inr (.inr c) :: ds)

theorem dropFoldS_fst {A : Type} : ∀ es : List (A ⊕ (A ⊕ A)), (es.foldr dropStepS ([], [])).1 = es
  | [] => rfl
  | o :: es => by
    have ih := dropFoldS_fst es
    simp only [List.foldr_cons]
    generalize es.foldr dropStepS ([], []) = d at ih
    obtain ⟨d1, d2⟩ := d
    obtain rfl : d1 = es := ih
    rcases o with c | c | c <;> rfl

/-- The source twin of `editDrop_core`: editing the dropped sequence drops the head of the source. -/
theorem editDropS_core {A : Type} : ∀ es : List (A ⊕ (A ⊕ A)),
    (es.foldr dropStepS ([], [])).2.foldr editStep ([], [])
      = ((es.foldr editStep ([], [])).1.tail, (es.foldr editStep ([], [])).2)
  | [] => rfl
  | o :: es => by
    have ih := editDropS_core es
    have h1 := dropFoldS_fst es
    simp only [List.foldr_cons]
    generalize es.foldr dropStepS ([], []) = d at ih h1
    obtain ⟨d1, d2⟩ := d
    obtain rfl : es = d1 := h1.symm
    generalize hE : es.foldr editStep ([], []) = e at ih ⊢
    obtain ⟨e1, e2⟩ := e
    rcases o with c | c | c <;> simp only [dropStepS, editStep, List.foldr_cons, ih, hE, List.tail_cons]

/-- `dropStepS` of the program: `π₁cpy°ins` turns a copy into an insert. -/
def Tm.dropStepST (B : Obj) :
    Tm (.prod (.sum B (.sum B B)) (.prod (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))))
      (.prod (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))) :=
  .join (.join
    (.pair (.comp (.pair (.comp .outl (.comp (.conv .inl) .inl)) (.comp .outr .outl)) (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      (.comp (.pair (.comp (.comp .outl (.conv .inl)) (.comp .inr .inr)) (.comp .outr .outl)) (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))))
    (.pair (.comp (.pair (.comp .outl (.comp (.comp (.conv .inr) (.conv .inl)) (.comp .inl .inr))) (.comp .outr .outl))
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      (.comp .outr .outl)))
    (.pair (.comp (.pair (.comp .outl (.comp (.comp (.conv .inr) (.conv .inr)) (.comp .inr .inr))) (.comp .outr .outl))
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      (.comp (.pair (.comp .outl (.comp (.comp (.conv .inr) (.conv .inr)) (.comp .inr .inr))) (.comp .outr .outr))
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))))

theorem Tm.dropStepST_iff (ρ : Val) {B : Obj} (o : Obj.El (.sum B (.sum B B)))
    (p : List (Obj.El (.sum B (.sum B B))) × List (Obj.El (.sum B (.sum B B))))
    (w : List (Obj.El (.sum B (.sum B B))) × List (Obj.El (.sum B (.sum B B)))) :
    (Tm.dropStepST B).den ρ (o, p) w ↔ w = dropStepS o p := by
  obtain ⟨xs, ys⟩ := p; obtain ⟨w1, w2⟩ := w
  rcases o with c | c | c <;>
    simp [Tm.dropStepST, Tm.den, Prim.den_cons, dropStepS, Core.Rel.rpair,
      flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, and_assoc, exists_eq_left, exists_eq_left', eq_comm]

/-- `suffix = tail*`: `Qp` answers one dropped head (`hs`, `mk` puts the shortened list back in its pair), `Qp`
    reflexive and transitive, so `Qp` answers dropping any prefix `t`, i.e. `y' <:+ t ++ y'`. -/
theorem iterSuffix {E C β : Type} (Qp : List E → List E → Prop) (hr : ∀ a, Qp a a)
    (ht : ∀ a b c, Qp a b → Qp b c → Qp a c) (F : List E → β) (mk : List C → β)
    (hs : ∀ es y c, F es = mk (c :: y) → ∃ fs, Qp es fs ∧ F fs = mk y) (y' : List C) :
    ∀ (t : List C) es, F es = mk (t ++ y') → ∃ fs, Qp es fs ∧ F fs = mk y'
  | [], es, h => ⟨es, hr _, h⟩
  | c :: t, es, h => by
    obtain ⟨fs, hq, hf⟩ := hs es (t ++ y') c h
    obtain ⟨gs, hq', hg⟩ := iterSuffix Qp hr ht F mk hs y' t fs hf
    exact ⟨gs, ht _ _ _ hq hq', hg⟩

/-! ## The laws on relations

`E`, `D`, `DS` are any relations meaning the folds of `editStep`, `dropStep`, `dropStepS` where a seed condition holds
(`cE`, `cD`, `cS`; `foldrDen_fun` gives it for the program's `.rel` and, through `Tm.foldrRan_fun`, for its `Tm`). -/

section
variable {A : Type} {cE cD cS : Prop} {E : _root_.Rel (List (A ⊕ (A ⊕ A))) (List A × List A)}
  {D DS : _root_.Rel (List (A ⊕ (A ⊕ A))) (List (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)))}
  {Q : _root_.Rel (List (A ⊕ (A ⊕ A))) (List (A ⊕ (A ⊕ A)))}

/-- One step of `Q` along `edit`'s target: from `edit es = (x, a::y)` to some `fs` with `Q es fs`, `edit fs = (x, y)`. -/
theorem editTgtStep_rel (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], [])) (hc : cD)
    (hQ : D ≫ Core.Rel.graph Prod.snd ≤ Q) (es : List (A ⊕ (A ⊕ A))) (x y : List A) (a : A)
    (h : es.foldr editStep ([], []) = (x, a :: y)) : ∃ fs, Q es fs ∧ fs.foldr editStep ([], []) = (x, y) :=
  ⟨_, hQ es _ ⟨_, (hD es _).2 ⟨hc, rfl⟩, rfl⟩, by simp [editDrop_core, h]⟩

/-- The source twin of `editTgtStep_rel`: from `edit es = (a::x, y)` to some `fs` with `edit fs = (x, y)`. -/
theorem editSrcStep_rel (hDS : ∀ es w, DS es w ↔ cS ∧ w = es.foldr dropStepS ([], [])) (hc : cS)
    (hQ : DS ≫ Core.Rel.graph Prod.snd ≤ Q) (es : List (A ⊕ (A ⊕ A))) (x y : List A) (a : A)
    (h : es.foldr editStep ([], []) = (a :: x, y)) : ∃ fs, Q es fs ∧ fs.foldr editStep ([], []) = (x, y) :=
  ⟨_, hQ es _ ⟨_, (hDS es _).2 ⟨hc, rfl⟩, rfl⟩, by simp [editDropS_core, h]⟩

/-- **edit-tail, the drop**: `edit (𝟙×T) ≤ dropTgt edit` for any `T` that drops one head, e.g. `drop({(∗,1)})`
    (freyd `edit_dropTgt` is `=`; `drop({(∗,1)})` is partial at `[]`, so only `⊑` holds). -/
theorem editDropTgt_rel (hE : ∀ es w, E es w ↔ cE ∧ w = es.foldr editStep ([], []))
    (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], [])) (hc : cE → cD) {T : _root_.Rel (List A) (List A)}
    (hT : ∀ y y', T y y' → ∃ a, y = a :: y') :
    E ≫ Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _) (Core.Rel.graph Prod.snd ≫ T) ≤
      (D ≫ Core.Rel.graph Prod.snd) ≫ E := by
  rintro es ⟨w1, w2⟩ ⟨⟨x, y⟩, he, ⟨_, rfl, rfl⟩, _, rfl, ht⟩
  obtain ⟨hcE, hxy⟩ := (hE es _).1 he
  obtain ⟨a, rfl⟩ := hT _ _ ht
  exact ⟨_, ⟨_, (hD es _).2 ⟨hc hcE, rfl⟩, rfl⟩, (hE _ _).2 ⟨hcE, by rw [editDrop_core, ← hxy]; rfl⟩⟩

/-- **dropTgt never lengthens**, at a generic `Q` for `R°` (stronger form of freyd `dropTgt_le`): the premises are
    `drop₂`'s arms — `[] Q []`, `Q` kept under `cons`, a copy `Q`-above its delete, an insert `Q`-above its tail. -/
theorem dropTgtLe_rel (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], [])) (h0 : cD → Q [] [])
    (h1 : ∀ o es fs, Q es fs → Q (o :: es) (o :: fs)) (h2 : ∀ a es, Q (.inl a :: es) (.inr (.inl a) :: es))
    (h3 : ∀ a es, Q (.inr (.inr a) :: es) es) : D ≫ Core.Rel.graph Prod.snd ≤ Q := by
  rintro es _ ⟨p, hp, rfl⟩
  obtain ⟨hc, rfl⟩ := (hD es p).1 hp
  clear hp
  induction es with
  | nil => exact h0 hc
  | cons o es ih =>
    show Q (o :: es) ((o :: es).foldr dropStep ([], [])).2
    rw [dropFold_cons]
    rcases o with a | a | a
    · exact h2 a es
    · exact h1 _ _ _ ih
    · exact h3 a es

/-- **edit-suffix, target side** at a generic `Q` for `R°`: `edit W ≤ Q edit` for any `W` that keeps the source and
    takes a suffix of the target (`𝟙×suffix`): `suffix = tail*` and `editTgtStep_rel` iterated; `𝟙 ≤ Q` and `Q Q ≤ Q`
    are `R°`'s reflexivity and transitivity. -/
theorem editSuffixRight_rel (hE : ∀ es w, E es w ↔ cE ∧ w = es.foldr editStep ([], []))
    (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], [])) (hc : cE → cD)
    (hT : D ≫ Core.Rel.graph Prod.snd ≤ Q) (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q)
    {W : _root_.Rel (List A × List A) (List A × List A)} (hW : ∀ p q, W p q → q.1 = p.1 ∧ q.2 <:+ p.2) :
    E ≫ W ≤ Q ≫ E := by
  rintro es ⟨w1, w2⟩ ⟨⟨x, y⟩, he, hw⟩
  obtain ⟨rfl, t, rfl⟩ := hW _ _ hw
  obtain ⟨hcE, hxy⟩ := (hE es _).1 he
  obtain ⟨fs, hq, hf⟩ := iterSuffix Q (fun a => h1 a a rfl) (fun a b c hab hbc => h2 a c ⟨b, hab, hbc⟩)
    (fun es => es.foldr editStep ([], [])) (fun y => (w1, y)) (fun es y a h => editTgtStep_rel hD (hc hcE) hT es _ y a h)
    w2 t es hxy.symm
  exact ⟨fs, hq, (hE fs _).2 ⟨hcE, hf.symm⟩⟩

/-- **edit-suffix, source side**: `edit W ≤ Q edit` for `W` taking a suffix of the source (`suffix×𝟙`), the mirror of
    `editSuffixRight_rel` along `dropSrc`. -/
theorem editSuffixLeft_rel (hE : ∀ es w, E es w ↔ cE ∧ w = es.foldr editStep ([], []))
    (hDS : ∀ es w, DS es w ↔ cS ∧ w = es.foldr dropStepS ([], [])) (hc : cE → cS)
    (hS : DS ≫ Core.Rel.graph Prod.snd ≤ Q) (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q)
    {W : _root_.Rel (List A × List A) (List A × List A)} (hW : ∀ p q, W p q → q.1 <:+ p.1 ∧ q.2 = p.2) :
    E ≫ W ≤ Q ≫ E := by
  rintro es ⟨w1, w2⟩ ⟨⟨x, y⟩, he, hw⟩
  obtain ⟨⟨t, rfl⟩, rfl⟩ := hW _ _ hw
  obtain ⟨hcE, hxy⟩ := (hE es _).1 he
  obtain ⟨fs, hq, hf⟩ := iterSuffix Q (fun a => h1 a a rfl) (fun a b c hab hbc => h2 a c ⟨b, hab, hbc⟩)
    (fun es => es.foldr editStep ([], [])) (fun x => (x, w2)) (fun es x a h => editSrcStep_rel hDS (hc hcE) hS es x _ a h)
    w1 t es hxy.symm
  exact ⟨fs, hq, (hE fs _).2 ⟨hcE, hf.symm⟩⟩

/-- **edit-Vrecip**: `edit W ≤ Q edit` for `W` taking a suffix of both (`suffix×suffix`, freyd `V°`): the source side
    and then the target side. -/
theorem editVrecip_rel (hE : ∀ es w, E es w ↔ cE ∧ w = es.foldr editStep ([], []))
    (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], []))
    (hDS : ∀ es w, DS es w ↔ cS ∧ w = es.foldr dropStepS ([], [])) (hc : cE → cD) (hcS : cE → cS)
    (hS : DS ≫ Core.Rel.graph Prod.snd ≤ Q) (hT : D ≫ Core.Rel.graph Prod.snd ≤ Q) (h1 : 𝟙 _ ≤ Q)
    (h2 : Q ≫ Q ≤ Q) {W : _root_.Rel (List A × List A) (List A × List A)}
    (hW : ∀ p q, W p q → q.1 <:+ p.1 ∧ q.2 <:+ p.2) : E ≫ W ≤ Q ≫ E := by
  rintro es ⟨w1, w2⟩ ⟨⟨x, y⟩, he, hw⟩
  obtain ⟨⟨t, rfl⟩, t', rfl⟩ := hW _ _ hw
  obtain ⟨hcE, hxy⟩ := (hE es _).1 he
  have hr := fun a => h1 a a rfl
  have ht := fun a b c (hab : Q a b) hbc => h2 a c ⟨b, hab, hbc⟩
  obtain ⟨fs, hq, hf⟩ := iterSuffix Q hr ht (fun es => es.foldr editStep ([], [])) (fun x => (x, t' ++ w2))
    (fun es x a h => editSrcStep_rel hDS (hcS hcE) hS es x _ a h) w1 t es hxy.symm
  obtain ⟨gs, hq', hg⟩ := iterSuffix Q hr ht (fun es => es.foldr editStep ([], [])) (fun y => (w1, y))
    (fun es y a h => editTgtStep_rel hD (hc hcE) hT es w1 y a h) w2 t' fs hf
  exact ⟨gs, ht _ _ _ hq hq', (hE gs _).2 ⟨hcE, hg.symm⟩⟩

/-- **edit-V** at any `V` whose converse takes a suffix of both (freyd's `V = suffix°×suffix°` is one):
    `V edit° ≤ edit° Q°`, the converse of `editVrecip_rel`. -/
theorem editV_rel (hE : ∀ es w, E es w ↔ cE ∧ w = es.foldr editStep ([], []))
    (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], []))
    (hDS : ∀ es w, DS es w ↔ cS ∧ w = es.foldr dropStepS ([], [])) (hc : cE → cD) (hcS : cE → cS)
    (hS : DS ≫ Core.Rel.graph Prod.snd ≤ Q) (hT : D ≫ Core.Rel.graph Prod.snd ≤ Q) (h1 : 𝟙 _ ≤ Q)
    (h2 : Q ≫ Q ≤ Q) {V : _root_.Rel (List A × List A) (List A × List A)}
    (hV : ∀ p q, V p q → p.1 <:+ q.1 ∧ p.2 <:+ q.2) : V ≫ E° ≤ E° ≫ Q° := by
  rintro p es ⟨q, hv, he⟩
  obtain ⟨fs, hq, hf⟩ := editVrecip_rel (W := V°) hE hD hDS hc hcS hS hT h1 h2 (fun q p h => hV p q h) es p ⟨q, he, hv⟩
  exact ⟨fs, hf, hq⟩

/-- **edit-thin** (Proposition 9.4 at `F(U,V) = 1+(U×V)`, the junction `[𝟙 inl, ⟨π₁U,π₂V⟩ inr]`):
    `F(U,V) F(𝟙,E°) [nil,cons] ≤ F(𝟙,E°) [nil,cons] Q°`, from `editV_rel` and `cons` lifting `Q°` under `U` (`hC`,
    freyd's `α_pres_R` at `U = ⊤`); the `1` summand needs only `𝟙 ≤ Q`. -/
theorem editThinCondition_rel (hE : ∀ es w, E es w ↔ cE ∧ w = es.foldr editStep ([], []))
    (hD : ∀ es w, D es w ↔ cD ∧ w = es.foldr dropStep ([], []))
    (hDS : ∀ es w, DS es w ↔ cS ∧ w = es.foldr dropStepS ([], [])) (hc : cE → cD) (hcS : cE → cS)
    (hS : DS ≫ Core.Rel.graph Prod.snd ≤ Q) (hT : D ≫ Core.Rel.graph Prod.snd ≤ Q) (h1 : 𝟙 _ ≤ Q)
    (h2 : Q ≫ Q ≤ Q) {U : _root_.Rel (A ⊕ (A ⊕ A)) (A ⊕ (A ⊕ A))}
    {V : _root_.Rel (List A × List A) (List A × List A)} (hV : ∀ p q, V p q → p.1 <:+ q.1 ∧ p.2 <:+ q.2)
    (hC : Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ U) (Core.Rel.graph Prod.snd ≫ Q°) ≫
        Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2) ≤
      Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2) ≫ Q°) :
    (Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl)
        (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ U) (Core.Rel.graph Prod.snd ≫ V) ≫ Core.Rel.inr) ≫
      Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°)
        ≫ Core.Rel.inr)) ≫
      Core.Rel.junc (Core.Rel.graph fun _ : Unit => []) (Core.Rel.graph fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) =>
        p.1 :: p.2) ≤
    (Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°)
        ≫ Core.Rel.inr) ≫
      Core.Rel.junc (Core.Rel.graph fun _ : Unit => []) (Core.Rel.graph fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) =>
        p.1 :: p.2)) ≫ Q° :=
  calc (Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ U) (Core.Rel.graph Prod.snd ≫ V) ≫ Core.Rel.inr) ≫ Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°) ≫ Core.Rel.inr)) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2))
    -- F is a relator: F(U, V) F(𝟙, E°) = F(U, V E°), by (R + S)[T, W] = [R T, S W]
    _ = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rprodMap U V ≫ Core.Rel.rprodMap (𝟙 (A ⊕ (A ⊕ A))) E° ≫ Core.Rel.inr) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) := by
        rel_step [] (Core.Rel.sumMap_junc (𝟙 Unit) (Core.Rel.rprodMap U V) Core.Rel.inl (Core.Rel.rprodMap (𝟙 (A ⊕ (A ⊕ A))) E° ≫ Core.Rel.inr))
    -- and (U × V)(𝟙 × E°) = U × V E°
    _ = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rprodMap U (V ≫ E°) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) := by
        rel_step [] (Core.BiRelator.prod.map_comp U (𝟙 (A ⊕ (A ⊕ A))) V E°)
    -- edit-V: V edit° ≤ edit° Q°
    _ ≤ Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rprodMap U (E° ≫ Q°) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) := by
        rel_step [] (editV_rel hE hD hDS hc hcS hS hT h1 h2 hV)
    -- F is a relator: U × E° Q° = (𝟙 × E°)(U × Q°)
    _ = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rprodMap (𝟙 (A ⊕ (A ⊕ A))) E° ≫ Core.Rel.rprodMap U Q° ≫ Core.Rel.inr) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) := by
        rel_step [] (Core.BiRelator.prod.map_comp (𝟙 (A ⊕ (A ⊕ A))) U E° Q°)
    -- and [R T, S W] = (R + S)[T, W]
    _ = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°) ≫ Core.Rel.inr) ≫ Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rprodMap U Q° ≫ Core.Rel.inr) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) := by
        rel_step [] (Core.Rel.sumMap_junc (𝟙 Unit) (Core.Rel.rprodMap (𝟙 (A ⊕ (A ⊕ A))) E°) Core.Rel.inl (Core.Rel.rprodMap U Q° ≫ Core.Rel.inr))
    -- (R + S)[T, W] = [R T, S W]
    _ = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.rprodMap U Q° ≫ Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) := by
        rel_step [] (Core.Rel.sumMap_junc (𝟙 Unit) (Core.Rel.rprodMap U Q°) (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)))
    -- 𝟙 ≤ Q°: nil ≤ nil Q°
    _ ≤ Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°) ≫ Core.Rel.inr) ≫ Core.Rel.junc ((Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) ≫ Q°) (Core.Rel.rprodMap U Q° ≫ Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.junc_mono (Relation.comp_eq.symm.le.trans
          (Core.Rel.comp_mono le_rfl ((Std.Symm.flip_eq (r := @Eq (List (A ⊕ (A ⊕ A))))).ge.trans (Core.Rel.recip_mono h1)))) le_rfl)
    -- cons lifts Q° under U (hC)
    _ ≤ Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ E°) ≫ Core.Rel.inr) ≫ Core.Rel.junc ((Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) ≫ Q°) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2) ≫ Q°) := by
        rel_step [] hC
    -- [T, W] Z = [T Z, W Z]
    _ = _ := by
        rel_step [] (Core.Rel.junc_comp (Core.Rel.graph fun _ : Unit => ([] : List (A ⊕ (A ⊕ A)))) (Core.Rel.graph (fun p : (A ⊕ (A ⊕ A)) × List (A ⊕ (A ⊕ A)) => p.1 :: p.2)) Q°)

end

/-- The seed `P ⟨nil,nil⟩` reaches `([],[])` at one pair of list types when it does at another. -/
theorem Tm.nilPairSeed_any {X M C D C' D' : Obj} (ρ : Val) (P : Tm X M)
    (h : ∃ m, (P.comp (Tm.nil.pair Tm.nil) : Tm X (.prod (.arr C) (.arr D))).den ρ m ([], [])) :
    ∃ m, (P.comp (Tm.nil.pair Tm.nil) : Tm X (.prod (.arr C') (.arr D'))).den ρ m ([], []) :=
  let ⟨m, hm⟩ := h
  ⟨m, (Tm.nilPairSeed_iff ρ P m _).2 ⟨rfl, ((Tm.nilPairSeed_iff ρ P m _).1 hm).2⟩⟩

/-- `edit` of the program, seeded by `P`: its meaning is `List.foldr editStep` (`Tm.foldrRan_fun`). -/
abbrev Tm.editF {X M : Obj} (P : Tm X M) (B : Obj) :=
  Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.editStepT B)

/-- `editDropTgt_rel` at the `Tm` terms, `T` the `drop({(∗,1)})` call (`Tm.cutLit_dropOne`). -/
theorem Tm.editDropTgt_den {B X M : Obj} {P : Tm X M} {os : List Obj} (ρ : Val) :
    Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.editStepT B)).comp
        ((Tm.outl.comp Tm.id).pair
          (Tm.outr.comp (Tm.cutLit B false .outr [1])))) ≤
      Tm.den ρ (((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr).comp
        (Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.editStepT B))) :=
  editDropTgt_rel (Tm.foldrRan_fun ρ _ (Tm.editStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1)
      (Tm.editStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepT_iff ρ))
    (Tm.nilPairSeed_any ρ P) fun _ _ h => (Tm.cutLit_dropOne ρ _ _).1 h

/-- **edit-tail** at a generic `Q` for `R°` (stronger form of freyd `edit_tail_snd`): `dropTgt ≤ Q` gives
    `edit (𝟙×drop({(∗,1)})) ≤ Q edit` (`Tm.editDropTgt_den`). -/
theorem Tm.editTailSnd_den {B X M : Obj} {P : Tm X M} {os : List Obj}
    {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))} (ρ : Val)
    (hQ : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr) ≤ Tm.den ρ Q) :
    Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.editStepT B)).comp
        ((Tm.outl.comp Tm.id).pair
          (Tm.outr.comp (Tm.cutLit B false .outr [1])))) ≤
      Tm.den ρ (Q.comp (Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.editStepT B))) :=
  (Tm.editDropTgt_den (os := os) ρ).trans (Core.Rel.comp_mono hQ le_rfl)

/-- `dropTgtLe_rel` at the `Tm` terms: the premises are the `Tm` spellings of `drop₂`'s arms. -/
theorem Tm.dropTgtLe_den {B X M : Obj} {P : Tm X M} {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))}
    (ρ : Val)
    (h0 : Tm.den ρ ((P.comp Tm.nil).conv.comp Tm.nil) ≤ Tm.den ρ Q)
    (h1 : Tm.den ρ ((Tm.outl.pair (Tm.outr.comp Q)).comp
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      ≤ Tm.den ρ ((.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))).comp Q))
    (h2 : Tm.den ρ (((((Tm.outl : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.sum B (.sum B B))).comp Tm.inl.conv).comp (Tm.inl.comp Tm.inr)).pair Tm.outr).comp
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      ≤ Tm.den ρ (((((Tm.outl : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.sum B (.sum B B))).comp (Tm.inl.conv.comp Tm.inl)).pair Tm.outr).comp
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))).comp Q))
    (h3 : Tm.den ρ ((((Tm.outl : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.sum B (.sum B B))).comp ((Tm.inr.conv.comp Tm.inr.conv).comp (Tm.inr.comp Tm.inr))).pair Tm.outr).comp
        (Tm.outr : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))))
      ≤ Tm.den ρ (((((Tm.outl : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.sum B (.sum B B))).comp ((Tm.inr.conv.comp Tm.inr.conv).comp (Tm.inr.comp Tm.inr))).pair Tm.outr).comp
        (.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))).comp Q)) :
    Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr) ≤ Tm.den ρ Q := by
  refine dropTgtLe_rel (Tm.foldrRan_fun ρ _ (Tm.dropStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1)
    (Tm.dropStepT_iff ρ)) (fun ⟨m, hm⟩ => ?_) (fun o es fs h => ?_) (fun c es => ?_) (fun c es => ?_)
  · obtain ⟨u, hu⟩ := ((Tm.nilPairSeed_iff ρ P m _).1 hm).2
    refine h0 [] [] ⟨m, ?_, ?_⟩ <;>
      simp only [Tm.den, Tm.nil, Prim.den_nilRow, flip, Function.flip_def, Core.Rel.graph] <;> first | exact ⟨u, hu, rfl⟩ | exact ⟨u, hu, trivial⟩ | trivial
  · have := h1 (o, es) (o :: fs)
      (by simp only [Tm.den, Prim.den_cons, Core.Rel.rpair, Core.Rel.graph]; exact ⟨(o, fs), ⟨rfl, _, rfl, h⟩, rfl⟩)
    simpa [Tm.den, Prim.den_cons, Core.Rel.graph] using this
  · have := h2 (Sum.inl c, es) (Sum.inr (Sum.inl c) :: es) (by
      simp [Tm.den, Prim.den_cons, Core.Rel.rpair, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
        Core.Rel.graph])
    simpa [Tm.den, Prim.den_cons, Core.Rel.rpair, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph, and_assoc, exists_eq_left] using this
  · have := h3 (Sum.inr (Sum.inr c), es) es (by
      simp [Tm.den, Core.Rel.rpair, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph])
    simpa [Tm.den, Prim.den_cons, Core.Rel.rpair, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph, and_assoc, exists_eq_left] using this

/-- `editSuffixRight_rel` at the `Tm` terms. -/
theorem Tm.editSuffixRight_den {B X M : Obj} {P : Tm X M} {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))}
    (ρ : Val)
    (hQ : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (h1 : Tm.den ρ Tm.id ≤ Tm.den ρ Q) (h2 : Tm.den ρ (Q.comp Q) ≤ Tm.den ρ Q) :
    Tm.den ρ ((Tm.editF P B).comp
        ((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B))))) ≤
      Tm.den ρ (Q.comp (Tm.editF P B)) :=
  editSuffixRight_rel (Tm.foldrRan_fun ρ _ (Tm.editStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1)
      (Tm.editStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepT_iff ρ))
    (Tm.nilPairSeed_any ρ P) hQ h1 h2 fun _ _ ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ =>
      ⟨h.symm, (Prim.den_suffix_iff _ _).1 h'⟩

/-- `editSuffixLeft_rel` at the `Tm` terms. -/
theorem Tm.editSuffixLeft_den {B X M : Obj} {P : Tm X M} {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))}
    (ρ : Val)
    (hQ : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepST B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (h1 : Tm.den ρ Tm.id ≤ Tm.den ρ Q) (h2 : Tm.den ρ (Q.comp Q) ≤ Tm.den ρ Q) :
    Tm.den ρ ((Tm.editF P B).comp
        ((Tm.outl.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B))).pair (Tm.outr.comp Tm.id))) ≤
      Tm.den ρ (Q.comp (Tm.editF P B)) :=
  editSuffixLeft_rel (Tm.foldrRan_fun ρ _ (Tm.editStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1)
      (Tm.editStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepST B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepST_iff ρ))
    (Tm.nilPairSeed_any ρ P) hQ h1 h2 fun _ _ ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ =>
      ⟨(Prim.den_suffix_iff _ _).1 h, h'.symm⟩

/-- `editVrecip_rel` at the `Tm` terms. -/
theorem Tm.editVrecip_den {B X M : Obj} {P : Tm X M} {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))}
    (ρ : Val)
    (hS : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepST B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (hT : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (h1 : Tm.den ρ Tm.id ≤ Tm.den ρ Q) (h2 : Tm.den ρ (Q.comp Q) ≤ Tm.den ρ Q) :
    Tm.den ρ ((Tm.editF P B).comp
        ((Tm.outl.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B))).pair
          (Tm.outr.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B))))) ≤
      Tm.den ρ (Q.comp (Tm.editF P B)) :=
  editVrecip_rel (Tm.foldrRan_fun ρ _ (Tm.editStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1)
      (Tm.editStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepST B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepST_iff ρ))
    (Tm.nilPairSeed_any ρ P) (Tm.nilPairSeed_any ρ P) hS hT h1 h2 fun _ _ ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ =>
      ⟨(Prim.den_suffix_iff _ _).1 h, (Prim.den_suffix_iff _ _).1 h'⟩

/-- **edit-V** at any `V` with `V° ≤ suffix×suffix` (freyd's `V = suffix°×suffix°` is one): `V edit° ≤ edit° Q°`,
    the converse of `Tm.editVrecip_den`. -/
theorem Tm.editV_den {B X M : Obj} {P : Tm X M} {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))}
    {V : Tm (.prod (.arr B) (.arr B)) (.prod (.arr B) (.arr B))} (ρ : Val)
    (hV : Tm.den ρ V.conv ≤ Tm.den ρ ((Tm.outl.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B))).pair
          (Tm.outr.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B)))))
    (hS : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepST B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (hT : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (h1 : Tm.den ρ Tm.id ≤ Tm.den ρ Q) (h2 : Tm.den ρ (Q.comp Q) ≤ Tm.den ρ Q) :
    Tm.den ρ (V.comp (Tm.id.comp (Tm.editF P B)).conv) ≤ Tm.den ρ ((Tm.id.comp (Tm.editF P B)).conv.comp Q.conv) := by
  refine fun p es h => ?_
  obtain ⟨q, hv, b, hb, he⟩ := h
  obtain rfl : es = b := hb
  obtain ⟨fs, hq, hf⟩ := (Tm.editVrecip_den ρ hS hT h1 h2) es p ⟨q, he, hV q p hv⟩
  exact ⟨fs, ⟨fs, rfl, hf⟩, hq⟩

/-- **edit-thin** (Proposition 9.4 at `F(U,V) = 1+(U×V)`, written as the junction `[𝟙 inl, ⟨π₁U,π₂V⟩ inr]`):
    `F(U,V) F(𝟙,edit°) [nil,cons] ≤ F(𝟙,edit°) [nil,cons] Q°`, from `Tm.editV_den` and `cons` lifting `Q°` under `U`
    (freyd's `α_pres_R` at `U = ⊤`); the `1` summand needs only `𝟙 ≤ Q`. -/
theorem Tm.editThinCondition_den {B X M : Obj} {P : Tm X M} {Q : Tm (.arr (.sum B (.sum B B))) (.arr (.sum B (.sum B B)))}
    {U : Tm (.sum B (.sum B B)) (.sum B (.sum B B))} {V : Tm (.prod (.arr B) (.arr B)) (.prod (.arr B) (.arr B))}
    (ρ : Val)
    (hV : Tm.den ρ V.conv ≤ Tm.den ρ ((Tm.outl.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B))).pair
          (Tm.outr.comp (Tm.prim (rowOf "suffix") : Tm (.arr B) (.arr B)))))
    (hS : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepST B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (hT : Tm.den ρ ((Tm.foldr (Tm.ran (P.comp (Tm.nil.pair Tm.nil))) (Tm.dropStepT B)).comp Tm.outr) ≤ Tm.den ρ Q)
    (h1 : Tm.den ρ Tm.id ≤ Tm.den ρ Q) (h2 : Tm.den ρ (Q.comp Q) ≤ Tm.den ρ Q)
    (hC : Tm.den ρ (((Tm.outl.comp U).pair (Tm.outr.comp Q.conv)).comp
          (Tm.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))) ≤
        Tm.den ρ ((Tm.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B)))).comp
          Q.conv)) :
    Tm.den ρ ((((Tm.inl.conv.comp (Tm.id.comp Tm.inl)).join
          (Tm.inr.conv.comp (((Tm.outl.comp U).pair (Tm.outr.comp V)).comp Tm.inr))).comp
        ((Tm.inl.conv.comp (Tm.id.comp Tm.inl)).join
          (Tm.inr.conv.comp ((Tm.outl.pair (Tm.outr.comp (Tm.id.comp (Tm.editF P B)).conv)).comp Tm.inr)))).comp
        ((Tm.inl.conv.comp (Tm.nil : Tm .one (.arr (.sum B (.sum B B))))).join (Tm.inr.conv.comp
          (Tm.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))))) ≤
      Tm.den ρ ((((Tm.inl.conv.comp (Tm.id.comp Tm.inl)).join
          (Tm.inr.conv.comp ((Tm.outl.pair (Tm.outr.comp (Tm.id.comp (Tm.editF P B)).conv)).comp Tm.inr))).comp
        ((Tm.inl.conv.comp (Tm.nil : Tm .one (.arr (.sum B (.sum B B))))).join (Tm.inr.conv.comp
          (Tm.prim (rowOf "cons") : Tm (.prod (.sum B (.sum B B)) (.arr (.sum B (.sum B B)))) (.arr (.sum B (.sum B B))))))).comp
        Q.conv) := by
  have := editThinCondition_rel (U := U.den ρ) (V := V.den ρ)
    (Tm.foldrRan_fun ρ _ (Tm.editStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.editStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepT B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepT_iff ρ))
    (Tm.foldrRan_fun ρ _ (Tm.dropStepST B) (fun m v h => ((Tm.nilPairSeed_iff ρ P m v).1 h).1) (Tm.dropStepST_iff ρ))
    (Tm.nilPairSeed_any ρ P) (Tm.nilPairSeed_any ρ P) hS hT h1 h2
    (fun p q h => let ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ := hV q p h
      ⟨(Prim.den_suffix_iff _ _).1 h, (Prim.den_suffix_iff _ _).1 h'⟩)
    (by simp only [Tm.den, Prim.den_cons] at hC; exact hC)
  simp only [Tm.den, Relation.eq_comp, Tm.nil, Prim.den_nilRow, nilDen, Prim.den_cons] at this ⊢; exact this

/-- **edit-mono** (companion 09-dynamic, B&dM p.226), "immediate from Proposition 9.2": comparing the tails by length
    and then putting an operation in front relates only sequences that length also relates once the operation is in
    front, `F(≼) α ≤ α ≼` for `α = [nil, cons]` (`listCons`) and `≼ = length ≤ length°`. `Relator.pres_of_cost` at
    `F = foldrF E`, `cost = length`, `k = [0, succ outr]`, `S = ≤`; any element type `E`, edits being `α+(α+α)`. -/
theorem edit_mono (E : Obj) :
    (foldrF E).relator.map (Core.Rel.graph List.length ≫ (· ≤ ·) ≫ (Core.Rel.graph List.length)°) ≫
        Core.Rel.graph (listCons E).alpha ≤
      Core.Rel.graph (listCons E).alpha ≫ Core.Rel.graph List.length ≫ (· ≤ ·) ≫ (Core.Rel.graph List.length)° :=
  Core.Relator.pres_of_cost (foldrF E).relator (Core.Rel.graph_map List.length).1 (Core.Rel.graph_map List.length).2
    (k := Core.Rel.graph (Sum.elim (fun _ : Unit => 0) fun p : E.El × ℕ => p.2 + 1))
    (by
      ext x n; constructor
      · rintro ⟨_, rfl, rfl⟩
        rcases x with u | ⟨o, os⟩
        · exact ⟨.inl u, .inl rfl, rfl⟩
        · exact ⟨.inr (o, os.length), .inr ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨_, (⟨h⟩ | ⟨⟨-, h⟩⟩), rfl⟩
        · cases h; exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, congrArg Nat.succ h⟩)
    (by
      rintro _ _ ⟨_, (⟨h⟩ | ⟨⟨-, h⟩⟩), rfl⟩
      · cases h; exact ⟨_, rfl, le_rfl⟩
      · exact ⟨_, rfl, Nat.succ_le_succ h⟩)

end Rel.Lang
