/-
Predicates as subobjects: the classifier interpretation of predicates `X ⟶ Ω`.

Everything in this file is proved directly from the axioms used here (pullbacks, a classifier,
and where stated the cartesian monoidal and closed structure), without the intermediate hypotheses.
The classifier is an arbitrary `𝒞 : Subobject.Classifier C` (so that, e.g., sheaf categories
with their own abstract classifier are covered); its truth domain `𝒞.Ω₀` is any terminal object.

* `Predicate.sub 𝒞 φ` is the subobject `φ^* t` classified by `φ : X ⟶ 𝒞.Ω` (the pullback of the
  true point `t = 𝒞.truth`);
  `Predicate.equivSubobject 𝒞 X : (X ⟶ 𝒞.Ω) ≃ Subobject X` is a bijection, natural under
  substitution (`sub_comp`).
* truth `tru`, conjunction `conj`, Heyting implication `impl` on `Ω`, with the order-theoretic
  universal properties of `⊤`, `⊓` and the Heyting residual on subobjects;
* universal quantification `all 𝒞 D : (D ⟹ Ω) ⟶ Ω` along product projections
  `snd D X : D ⊗ X ⟶ X`, right adjoint to pullback along the projection, with its truth
  condition at generalized elements and its substitution law.

References: Johnstone, *Elephant* A1.4, A1.6, A2.3; Mac Lane–Moerdijk ch. IV.
-/
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (𝒞 : Subobject.Classifier C)

namespace Predicate

/-! ### Generalized elements of subobjects

Small general facts about `Subobject.Factors` used throughout: inclusions and equalities of
subobjects are detected by generalized elements, and factoring through a pullback means
factoring after composition. -/

section Factors

omit [HasPullbacks C]

/-- Inclusion of subobjects is inclusion of their generalized elements. -/
theorem le_iff_forall_factors {X : C} {A B : Subobject X} :
    A ≤ B ↔ ∀ ⦃T : C⦄ (x : T ⟶ X), A.Factors x → B.Factors x :=
  ⟨fun h _ x hx => Subobject.factors_of_le x h hx,
    fun h => Subobject.le_of_factors (h _ (Subobject.factors_self A))⟩

/-- `A ≤ B` iff the arrow of `A` factors through `B`. -/
theorem le_iff_factors_arrow {X : C} {A B : Subobject X} : A ≤ B ↔ B.Factors A.arrow :=
  ⟨fun h => Subobject.factors_of_le _ h (Subobject.factors_self A), Subobject.le_of_factors⟩

/-- Subobjects with the same generalized elements are equal. -/
theorem eq_of_forall_factors_iff {X : C} {A B : Subobject X}
    (h : ∀ ⦃T : C⦄ (x : T ⟶ X), A.Factors x ↔ B.Factors x) : A = B :=
  le_antisymm (le_iff_forall_factors.2 fun _ x => (h x).1)
    (le_iff_forall_factors.2 fun _ x => (h x).2)

/-- Factoring through the subobject `mk m` means factoring through `m`. -/
theorem mk_factors_iff_exists {T Y A : C} (m : A ⟶ Y) [Mono m] (g : T ⟶ Y) :
    (Subobject.mk m).Factors g ↔ ∃ u : T ⟶ A, u ≫ m = g :=
  Iff.rfl

/-- A generalized element factors through a point `p : 𝒞.Ω₀ ⟶ Y` out of the terminal truth domain
iff it is the constant map with value `p`. -/
theorem mk_point_factors_iff {T Y : C} (p : 𝒞.Ω₀ ⟶ Y) [Mono p] (g : T ⟶ Y) :
    (Subobject.mk p).Factors g ↔ g = 𝒞.χ₀ T ≫ p := by
  rw [mk_factors_iff_exists]
  constructor
  · rintro ⟨u, rfl⟩
    -- maps into the terminal object `𝒞.Ω₀` are unique
    rw [Subsingleton.elim u (𝒞.χ₀ T)]
  · rintro rfl
    exact ⟨_, rfl⟩

/-- A generalized element `g : T ⟶ Y` satisfies the characteristic map of a point
`p : 𝒞.Ω₀ ⟶ Y` iff it is the constant map with value `p` (read off the classifying square). -/
theorem comp_χ_point_eq_iff {T Y : C} (p : 𝒞.Ω₀ ⟶ Y) [Mono p] (g : T ⟶ Y) :
    g ≫ 𝒞.χ p = 𝒞.χ₀ T ≫ 𝒞.truth ↔ g = 𝒞.χ₀ T ≫ p := by
  constructor
  · intro h
    obtain ⟨u, hu, -⟩ := (𝒞.isPullback p).exists_lift g (𝒞.χ₀ T) h
    -- maps into the terminal object `𝒞.Ω₀` are unique
    rw [← hu, Subsingleton.elim u (𝒞.χ₀ T)]
  · rintro rfl
    rw [Category.assoc, (𝒞.isPullback p).w, ← Category.assoc,
      Subsingleton.elim (𝒞.χ₀ T ≫ 𝒞.χ₀ 𝒞.Ω₀) (𝒞.χ₀ T)]

end Factors

/-- Factoring through a pulled-back subobject means factoring after composition. -/
theorem factors_pullback_iff {T X Y : C} (f : X ⟶ Y) (B : Subobject Y) (x : T ⟶ X) :
    ((Subobject.pullback f).obj B).Factors x ↔ B.Factors (x ≫ f) := by
  constructor
  · intro hx
    -- `x = u ≫ (f^* B).arrow`, hence `x ≫ f = (u ≫ pullbackπ f B) ≫ B.arrow`
    rw [← Subobject.factorThru_arrow _ _ hx, Category.assoc, ← (Subobject.isPullback f B).w,
      ← Category.assoc]
    exact Subobject.factors_comp_arrow _
  · intro hx
    -- lift `(factorThru, x)` into the pullback square defining `f^* B`
    have w : B.factorThru (x ≫ f) hx ≫ B.arrow = x ≫ f := Subobject.factorThru_arrow _ _ _
    rw [← (Subobject.isPullback f B).lift_snd _ _ w]
    exact Subobject.factors_comp_arrow _

/-! ### The basic correspondence -/

/-- The subobject `φ^* t` of `X` classified by a predicate `φ : X ⟶ 𝒞.Ω`: the pullback of the
true point `t = 𝒞.truth` along `φ`. -/
noncomputable def sub {X : C} (φ : X ⟶ 𝒞.Ω) : Subobject X :=
  (Subobject.pullback φ).obj (Subobject.mk 𝒞.truth)

/-- The characteristic map classifies the subobject it was built from. -/
theorem sub_χ {U X : C} (m : U ⟶ X) [Mono m] : sub 𝒞 (𝒞.χ m) = Subobject.mk m :=
  𝒞.pullback_χ_obj_mk_truth m

/-- Every predicate is the characteristic map of the subobject it classifies. -/
theorem χ_sub_arrow {X : C} (φ : X ⟶ 𝒞.Ω) : 𝒞.χ (sub 𝒞 φ).arrow = φ :=
  𝒞.χ_pullback_obj_mk_truth_arrow φ

/-- **The classifier interpretation of predicates**: predicates on `X` correspond bijectively to
subobjects of `X`. -/
noncomputable def equivSubobject (X : C) : (X ⟶ 𝒞.Ω) ≃ Subobject X where
  toFun := sub 𝒞
  invFun A := 𝒞.χ A.arrow
  left_inv φ := χ_sub_arrow 𝒞 φ
  right_inv A := by
    dsimp only
    rw [sub_χ, Subobject.mk_arrow]

@[simp]
theorem equivSubobject_apply {X : C} (φ : X ⟶ 𝒞.Ω) : equivSubobject 𝒞 X φ = sub 𝒞 φ := rfl

@[simp]
theorem equivSubobject_symm_apply {X : C} (A : Subobject X) :
    (equivSubobject 𝒞 X).symm A = 𝒞.χ A.arrow := rfl

theorem sub_injective {X : C} : Function.Injective (sub 𝒞 (X := X)) :=
  (equivSubobject 𝒞 X).injective

theorem sub_inj {X : C} {φ ψ : X ⟶ 𝒞.Ω} : sub 𝒞 φ = sub 𝒞 ψ ↔ φ = ψ :=
  (sub_injective 𝒞).eq_iff

/-- **Naturality under substitution**: `(h ≫ φ)^* t = h^* (φ^* t)`. -/
theorem sub_comp {X Y : C} (h : Y ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    sub 𝒞 (h ≫ φ) = (Subobject.pullback h).obj (sub 𝒞 φ) :=
  Subobject.pullback_comp h φ _

/-- The characteristic map of a pulled-back subobject is the composite. -/
theorem χ_pullback_arrow {X Y : C} (h : Y ⟶ X) (A : Subobject X) :
    𝒞.χ ((Subobject.pullback h).obj A).arrow = h ≫ 𝒞.χ A.arrow := by
  apply sub_injective 𝒞
  rw [sub_comp, sub_χ, sub_χ, Subobject.mk_arrow, Subobject.mk_arrow]

/-! ### Truth -/

/-- The constantly true predicate on `X`. -/
noncomputable def tru (X : C) : X ⟶ 𝒞.Ω := 𝒞.χ₀ X ≫ 𝒞.truth

omit [HasPullbacks C] in
@[reassoc (attr := simp)]
theorem comp_tru {X Y : C} (h : Y ⟶ X) : h ≫ tru 𝒞 X = tru 𝒞 Y := by
  -- maps into the terminal object `𝒞.Ω₀` are unique
  rw [tru, tru, ← Category.assoc, Subsingleton.elim (h ≫ 𝒞.χ₀ X) (𝒞.χ₀ Y)]

/-- **Truth** represents the top subobject. -/
theorem sub_tru (X : C) : sub 𝒞 (tru 𝒞 X) = ⊤ := by
  -- `(χ₀ ≫ truth)^* t = χ₀^* (truth^* (mk truth)) = χ₀^* ⊤ = ⊤`
  rw [tru, sub, Subobject.pullback_comp, Subobject.pullback_self, Subobject.pullback_top]

theorem sub_eq_top_iff {X : C} (φ : X ⟶ 𝒞.Ω) : sub 𝒞 φ = ⊤ ↔ φ = tru 𝒞 X := by
  rw [← sub_tru 𝒞 X, sub_inj]

/-- **Truth at generalized elements**: a generalized element `x : T ⟶ X` lies in the
subobject classified by `φ` iff `φ` is true at `x`. -/
theorem factors_sub_iff {T X : C} (x : T ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    (sub 𝒞 φ).Factors x ↔ x ≫ φ = tru 𝒞 T := by
  -- `x` factors through `φ^* (mk truth)` iff `x ≫ φ` factors through the point `truth`
  rw [sub, factors_pullback_iff, mk_point_factors_iff 𝒞, tru]

theorem le_sub_iff {X : C} (S : Subobject X) (φ : X ⟶ 𝒞.Ω) :
    S ≤ sub 𝒞 φ ↔ S.arrow ≫ φ = tru 𝒞 _ :=
  le_iff_factors_arrow.trans (factors_sub_iff 𝒞 _ _)

/-! ### Conjunction and implication -/

section Cartesian

variable [CartesianMonoidalCategory C]

/-- The conjunction `∧ : Ω ⊗ Ω ⟶ Ω`, classifying the point `(true, true)`. -/
noncomputable def conj : 𝒞.Ω ⊗ 𝒞.Ω ⟶ 𝒞.Ω :=
  haveI : Mono (lift 𝒞.truth 𝒞.truth) := Subobject.Classifier.isTerminalΩ₀.mono_from _
  𝒞.χ (lift 𝒞.truth 𝒞.truth)

omit [HasPullbacks C] in
/-- Equality of pairings into a cartesian product is componentwise equality. -/
theorem lift_eq_lift_iff {T Y Z : C} {a c : T ⟶ Y} {b d : T ⟶ Z} :
    lift a b = lift c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨by simpa using h =≫ fst _ _, by simpa using h =≫ snd _ _⟩,
    fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

omit [HasPullbacks C] in
/-- **Truth condition for `∧`** at generalized elements: `a ∧ b` is true iff both are. -/
theorem lift_comp_conj_eq_tru_iff {T : C} (a b : T ⟶ 𝒞.Ω) :
    lift a b ≫ conj 𝒞 = tru 𝒞 T ↔ a = tru 𝒞 T ∧ b = tru 𝒞 T := by
  -- `conj` classifies the point `(truth, truth) : 𝒞.Ω₀ ⟶ Ω ⊗ Ω`
  rw [conj, tru, comp_χ_point_eq_iff, comp_lift, lift_eq_lift_iff, ← tru,
    eq_comm (a := a), eq_comm (a := b)]

/-- **Conjunction** represents the intersection of subobjects, in every context. -/
theorem sub_conj {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    sub 𝒞 (lift φ ψ ≫ conj 𝒞) = sub 𝒞 φ ⊓ sub 𝒞 ψ := by
  -- compare generalized elements
  refine eq_of_forall_factors_iff fun T x => ?_
  rw [Subobject.inf_factors, factors_sub_iff, factors_sub_iff, factors_sub_iff,
    comp_lift_assoc, lift_comp_conj_eq_tru_iff]

/-- The order relation `{(p, q) | p ∧ q = p} ↪ Ω ⊗ Ω` on truth values: the equalizer of `∧` and
the first projection, constructed as the pullback of the diagonal of `Ω` along `(∧, fst)`. -/
noncomputable def leRel : pullback (lift (conj 𝒞) (fst 𝒞.Ω 𝒞.Ω)) (lift (𝟙 𝒞.Ω) (𝟙 𝒞.Ω)) ⟶
    𝒞.Ω ⊗ 𝒞.Ω :=
  pullback.fst _ _

instance mono_leRel : Mono (leRel 𝒞) := by
  dsimp [leRel]
  infer_instance

/-- The implication `⇒ : Ω ⊗ Ω ⟶ Ω`, classifying the order relation `leRel` on truth values. -/
noncomputable def impl : 𝒞.Ω ⊗ 𝒞.Ω ⟶ 𝒞.Ω :=
  𝒞.χ (leRel 𝒞)

/-- **Truth condition for `⇒`** at generalized elements: `a ⇒ b` is true iff `a ∧ b = a`. -/
theorem lift_comp_impl_eq_tru_iff {T : C} (a b : T ⟶ 𝒞.Ω) :
    lift a b ≫ impl 𝒞 = tru 𝒞 T ↔ lift a b ≫ conj 𝒞 = a := by
  -- `impl` classifies `leRel`, the pullback of the diagonal along `(∧, fst)`
  rw [← factors_sub_iff, impl, sub_χ, mk_factors_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    -- both sides equal `u ≫ pullback.snd`
    have w := pullback.condition (f := lift (conj 𝒞) (fst 𝒞.Ω 𝒞.Ω))
      (g := lift (𝟙 𝒞.Ω) (𝟙 𝒞.Ω))
    have h₁ := congrArg (· ≫ fst 𝒞.Ω 𝒞.Ω) w
    have h₂ := congrArg (· ≫ snd 𝒞.Ω 𝒞.Ω) w
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id] at h₁ h₂
    rw [leRel] at hu
    rw [← hu, Category.assoc, h₁, ← lift_fst a b, ← hu, Category.assoc, h₂]
  · intro h
    -- `(a, b)` lifts to the pullback defining `leRel` since `(a ∧ b, a) = (a, a)`
    refine ⟨pullback.lift (lift a b) a ?_, ?_⟩
    · rw [comp_lift, comp_lift, h, lift_fst, Category.comp_id]
    · rw [leRel, pullback.lift_fst]

/-- **Heyting implication**: `S ≤ (A ⇒ B) ↔ S ⊓ A ≤ B` for subobjects of any `X`. -/
theorem le_sub_impl_iff {X : C} (S : Subobject X) (φ ψ : X ⟶ 𝒞.Ω) :
    S ≤ sub 𝒞 (lift φ ψ ≫ impl 𝒞) ↔ S ⊓ sub 𝒞 φ ≤ sub 𝒞 ψ := by
  -- Step 1: `S ≤ (φ ⇒ ψ)` iff `s ≫ (φ ∧ ψ) = s ≫ φ` for `s = S.arrow`.
  rw [le_sub_iff, comp_lift_assoc, lift_comp_impl_eq_tru_iff, ← comp_lift_assoc]
  -- Step 2: translate to subobjects of `S`: `s^* (A ⊓ B) = s^* A`, i.e. `s^* A ≤ s^* B`.
  rw [← sub_inj 𝒞, sub_comp 𝒞 S.arrow, sub_comp 𝒞 S.arrow, sub_conj, Subobject.inf_pullback,
    inf_eq_left]
  -- Step 3: `map s ⊣ pullback s` and `map s (s^* A) = S ⊓ A`.
  rw [← (Subobject.mapPullbackAdj S.arrow).gc.le_iff_le, ← Subobject.inf_eq_map_pullback]

/-- The Heyting implication of two subobjects. -/
noncomputable def himp {X : C} (A B : Subobject X) : Subobject X :=
  sub 𝒞 (lift (𝒞.χ A.arrow) (𝒞.χ B.arrow) ≫ impl 𝒞)

/-- The order-theoretic universal property of the Heyting implication of subobjects. -/
theorem le_himp_iff_inf_le {X : C} (S A B : Subobject X) : S ≤ himp 𝒞 A B ↔ S ⊓ A ≤ B := by
  rw [himp, le_sub_impl_iff, sub_χ, sub_χ, Subobject.mk_arrow, Subobject.mk_arrow]

/-- Implication commutes with substitution. -/
theorem pullback_himp {X Y : C} (h : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback h).obj (himp 𝒞 A B) =
      himp 𝒞 ((Subobject.pullback h).obj A) ((Subobject.pullback h).obj B) := by
  -- substitution is precomposition of characteristic maps
  rw [himp, himp, ← sub_comp, χ_pullback_arrow, χ_pullback_arrow, comp_lift_assoc]

end Cartesian

/-- Intersection commutes with substitution (stock lemma, restated). -/
theorem pullback_inf {X Y : C} (h : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback h).obj (A ⊓ B) =
      (Subobject.pullback h).obj A ⊓ (Subobject.pullback h).obj B :=
  Subobject.inf_pullback h A B

/-! ### Universal quantification along product projections -/

section Closed

variable [CartesianMonoidalCategory C] [MonoidalClosed C]

open MonoidalClosed

/-- The name `1 ⟶ (D ⟹ Ω)` of the constantly true predicate on `D`. -/
noncomputable def truName (D : C) : 𝒞.Ω₀ ⟶ (ihom D).obj 𝒞.Ω :=
  curry (tru 𝒞 (D ⊗ 𝒞.Ω₀))

instance mono_truName (D : C) : Mono (truName 𝒞 D) :=
  Subobject.Classifier.isTerminalΩ₀.mono_from _

/-- Universal quantification over `D`: `∀_D : (D ⟹ Ω) ⟶ Ω`, the classifying map of the name
of constant truth. -/
noncomputable def all (D : C) : (ihom D).obj 𝒞.Ω ⟶ 𝒞.Ω :=
  𝒞.χ (truName 𝒞 D)

omit [HasPullbacks C] in
/-- **Truth condition for `∀`** at an arbitrary generalized element `x : T ⟶ X`:
`∀ d, r(d, x)` holds at `x` iff `r` is true on `D ⊗ T` after substituting `x`. -/
theorem comp_curry_all_eq_tru_iff {D X T : C} (r : D ⊗ X ⟶ 𝒞.Ω) (x : T ⟶ X) :
    x ≫ curry r ≫ all 𝒞 D = tru 𝒞 T ↔ (D ◁ x) ≫ r = tru 𝒞 (D ⊗ T) := by
  -- `∀_D` classifies the point `truName D`, so `x ≫ curry r ≫ ∀_D` is true iff
  -- `x ≫ curry r = χ₀ T ≫ truName D`; both sides are transposes, so compare the untransposed maps
  rw [← Category.assoc, ← curry_natural_left, all, tru, comp_χ_point_eq_iff, truName,
    ← curry_natural_left, comp_tru]
  exact curry_injective.eq_iff

/-- **`∀` is right adjoint to pullback along the projection** `snd D X : D ⊗ X ⟶ X`:
for every subobject `S` of `X`, `S ≤ ∀_D r ↔ (snd D X)^* S ≤ r`. -/
theorem le_sub_all_iff {D X : C} (r : D ⊗ X ⟶ 𝒞.Ω) (S : Subobject X) :
    S ≤ sub 𝒞 (curry r ≫ all 𝒞 D) ↔
      (Subobject.pullback (snd D X)).obj S ≤ sub 𝒞 r := by
  -- LHS: `r` is true on `D ⊗ S` after substituting `s = S.arrow`;
  -- RHS: compare generalized elements `y : T ⟶ D ⊗ X` whose second component lies in `S`.
  rw [le_sub_iff, comp_curry_all_eq_tru_iff, le_iff_forall_factors]
  constructor
  · intro h T y hy
    rw [factors_pullback_iff] at hy
    rw [factors_sub_iff]
    -- write `y = (y₁, u) ≫ (D ◁ s)` with `u ≫ s = y ≫ snd`
    have hu : S.factorThru _ hy ≫ S.arrow = y ≫ snd D X := S.factorThru_arrow _ hy
    have hy' : y = lift (y ≫ fst D X) (S.factorThru _ hy) ≫ (D ◁ S.arrow) := by
      ext <;> simp [hu]
    rw [hy', Category.assoc, h, comp_tru]
  · intro h
    -- test against the generalized element `D ◁ s : D ⊗ S ⟶ D ⊗ X`
    have hs : ((Subobject.pullback (snd D X)).obj S).Factors (D ◁ S.arrow) := by
      rw [factors_pullback_iff, whiskerLeft_snd]
      exact Subobject.factors_comp_arrow _
    exact (factors_sub_iff 𝒞 _ _).1 (h _ hs)

omit [HasPullbacks C] in
/-- **Substitution for `∀`**: `(curry r ≫ ∀_D)` reindexed along `h : Y ⟶ X` is the
quantification of `r` reindexed along `D ◁ h`. -/
theorem comp_curry_all {D X Y : C} (r : D ⊗ X ⟶ 𝒞.Ω) (h : Y ⟶ X) :
    h ≫ curry r ≫ all 𝒞 D = curry ((D ◁ h) ≫ r) ≫ all 𝒞 D := by
  rw [← Category.assoc, ← curry_natural_left]

/-- Universal quantification along `snd D X : D ⊗ X ⟶ X` on subobjects. -/
noncomputable def forallSnd (D : C) {X : C} (R : Subobject (D ⊗ X)) : Subobject X :=
  sub 𝒞 (curry (𝒞.χ R.arrow) ≫ all 𝒞 D)

/-- The adjunction `(snd D X)^* ⊣ ∀_D` on subobjects. -/
theorem le_forallSnd_iff {D X : C} (S : Subobject X) (R : Subobject (D ⊗ X)) :
    S ≤ forallSnd 𝒞 D R ↔ (Subobject.pullback (snd D X)).obj S ≤ R := by
  rw [forallSnd, le_sub_all_iff, sub_χ, Subobject.mk_arrow]

/-- Truth condition for `∀_D` on subobjects at an arbitrary generalized element. -/
theorem factors_forallSnd_iff {D X T : C} (R : Subobject (D ⊗ X)) (x : T ⟶ X) :
    (forallSnd 𝒞 D R).Factors x ↔ (Subobject.pullback (D ◁ x)).obj R = ⊤ := by
  -- truth condition for `∀_D`, then the correspondence `sub_eq_top_iff` on `D ⊗ T`
  rw [forallSnd, factors_sub_iff, comp_curry_all_eq_tru_iff, ← sub_eq_top_iff, sub_comp, sub_χ,
    Subobject.mk_arrow]

/-- **Substitution (Beck–Chevalley) for `∀_D`**: for `h : Y ⟶ X`,
`h^* (∀_D R) = ∀_D ((D ◁ h)^* R)`. -/
theorem pullback_forallSnd {D X Y : C} (h : Y ⟶ X) (R : Subobject (D ⊗ X)) :
    (Subobject.pullback h).obj (forallSnd 𝒞 D R) =
      forallSnd 𝒞 D ((Subobject.pullback (D ◁ h)).obj R) := by
  rw [forallSnd, forallSnd, ← sub_comp, comp_curry_all, χ_pullback_arrow]

end Closed

end Predicate

end ElementaryToposes
