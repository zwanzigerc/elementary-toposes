import ElementaryToposes.Predicates
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Predicates as morphisms into the subobject classifier

The classifier interpretation of predicates, in the vocabulary of the clients, for the chosen
classifier `classifier C` of a category with `[HasSubobjectClassifier C]`.  A predicate on `X` is
a morphism `X ⟶ Ω C`; `denote` sends it to the subobject it classifies and `classify` sends a
subobject to its characteristic map.  These are the two halves of the natural correspondence
`ElementaryToposes.Predicate.equivSubobject` of the independent library, whose results give the
laws below:

* `denote`/`classify` are inverse and natural under substitution (`Predicate.sub_comp`,
  `Predicate.χ_pullback_arrow`);
* truth denotes the top subobject (`Predicate.sub_tru`, `Predicate.le_sub_iff`);
* conjunction denotes intersection;
* implication is the Heyting residual on subobjects (`Predicate.himp`,
  `Predicate.le_himp_iff_inf_le`);
* universal quantification along a product projection, with its truth condition at generalized
  elements (`Predicate.all`, `Predicate.comp_curry_all_eq_tru_iff`, `Predicate.le_sub_all_iff`).

Conjunction is stated for the chosen limit products `⨯`, as used by the clients; implication
only needs finite limits, the cartesian structure being chosen locally.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

universe v u

namespace ToposPort.ClassifierLogic

open ElementaryToposes

section Basic

variable (C : Type u) [Category.{v} C] [HasSubobjectClassifier C]

/-- The chosen subobject classifier, with object `Ω C` and truth domain `Ω₀ C`. -/
abbrev classifier : Subobject.Classifier C := HasSubobjectClassifier.exists_classifier.some

variable {C}

/-- The constantly true predicate on `X`. -/
def trueArrow (X : C) : X ⟶ Ω C := (classifier C).χ₀ X ≫ (classifier C).truth

theorem trueArrow_eq_tru (X : C) : trueArrow X = Predicate.tru (classifier C) X := rfl

@[reassoc (attr := simp)]
theorem comp_trueArrow {X Y : C} (f : X ⟶ Y) : f ≫ trueArrow Y = trueArrow X :=
  Predicate.comp_tru (classifier C) f

end Basic

section Pullbacks

variable {C : Type u} [Category.{v} C] [HasSubobjectClassifier C] [HasPullbacks C]

/-- The subobject classified by a predicate. -/
def denote {X : C} (f : X ⟶ Ω C) : Subobject X := Predicate.sub (classifier C) f

/-- The characteristic map of a subobject. -/
def classify {X : C} (S : Subobject X) : X ⟶ Ω C := (classifier C).χ S.arrow

@[simp]
theorem classify_denote {X : C} (f : X ⟶ Ω C) : classify (denote f) = f :=
  Predicate.χ_sub_arrow (classifier C) f

@[simp]
theorem denote_classify {X : C} (S : Subobject X) : denote (classify S) = S :=
  (Predicate.equivSubobject (classifier C) X).right_inv S

theorem classify_injective {X : C} : Function.Injective (classify (X := X)) :=
  (Predicate.equivSubobject (classifier C) X).symm.injective

theorem denote_injective {X : C} : Function.Injective (denote (C := C) (X := X)) :=
  Predicate.sub_injective (classifier C)

/-- Substitution: the predicate `f ≫ g` denotes the inverse image of the subobject denoted by
`g`. -/
theorem denote_comp {X Y : C} (f : X ⟶ Y) (g : Y ⟶ Ω C) :
    denote (f ≫ g) = (Subobject.pullback f).obj (denote g) :=
  Predicate.sub_comp (classifier C) f g

/-- Substitution for characteristic maps. -/
theorem classify_pullback {X Y : C} (f : X ⟶ Y) (S : Subobject Y) :
    classify ((Subobject.pullback f).obj S) = f ≫ classify S :=
  Predicate.χ_pullback_arrow (classifier C) f S

@[simp]
theorem denote_trueArrow (X : C) : denote (trueArrow X) = ⊤ :=
  Predicate.sub_tru (classifier C) X

@[simp]
theorem classify_top (X : C) : classify (⊤ : Subobject X) = trueArrow X := by
  rw [← denote_trueArrow, classify_denote]

theorem denote_eq_top_iff {X : C} (f : X ⟶ Ω C) : denote f = ⊤ ↔ f = trueArrow X :=
  Predicate.sub_eq_top_iff (classifier C) f

/-- Truth at generalized elements: `x` lies in the subobject denoted by `f` iff `f` is true at
`x`. -/
theorem factors_denote_iff {T X : C} (x : T ⟶ X) (f : X ⟶ Ω C) :
    (denote f).Factors x ↔ x ≫ f = trueArrow T :=
  Predicate.factors_sub_iff (classifier C) x f

/-- A subobject lies below the subobject denoted by `f` iff `f` is true on it. -/
theorem le_denote_iff {X : C} (S : Subobject X) (f : X ⟶ Ω C) :
    S ≤ denote f ↔ S.arrow ≫ f = trueArrow _ :=
  Predicate.le_sub_iff (classifier C) S f

/-- A characteristic map is true at a generalized element iff the element factors through the
classified monomorphism. -/
theorem comp_chi_eq_true_iff {U Y : C} (m : U ⟶ Y) [Mono m] {X : C} (g : X ⟶ Y) :
    g ≫ χ m = trueArrow X ↔ ∃ h : X ⟶ U, h ≫ m = g := by
  rw [← factors_denote_iff]
  have : denote (χ m) = Subobject.mk m := Predicate.sub_χ (classifier C) m
  rw [this]
  exact Predicate.mk_factors_iff_exists m g

end Pullbacks

section Conjunction

variable {C : Type u} [Category.{v} C] [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- Internal conjunction of two predicates: the characteristic map of the intersection. -/
def meetPred {X : C} (p q : X ⟶ Ω C) : X ⟶ Ω C := classify (denote p ⊓ denote q)

/-- The conjunction connective on `Ω C ⨯ Ω C`, for the chosen limit product. -/
def andArrow : Ω C ⨯ Ω C ⟶ Ω C := meetPred prod.fst prod.snd

theorem denote_meetPred {X : C} (p q : X ⟶ Ω C) : denote (meetPred p q) = denote p ⊓ denote q :=
  denote_classify _

/-- Conjunction is computed by the connective `andArrow`, in every context. -/
theorem andArrow_lift {X : C} (p q : X ⟶ Ω C) : prod.lift p q ≫ andArrow = meetPred p q := by
  rw [andArrow, meetPred, meetPred, ← classify_pullback, Subobject.inf_pullback,
    ← denote_comp, ← denote_comp, prod.lift_fst, prod.lift_snd]

theorem comp_meetPred {X Y : C} (f : X ⟶ Y) (p q : Y ⟶ Ω C) :
    f ≫ meetPred p q = meetPred (f ≫ p) (f ≫ q) := by
  rw [meetPred, meetPred, ← classify_pullback, Subobject.inf_pullback, denote_comp, denote_comp]

end Conjunction

section Implication

variable {C : Type u} [Category.{v} C] [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- Implication of subobjects, interpreted by the classifier: the Heyting residual
`ElementaryToposes.Predicate.himp`, for the product structure chosen from the finite limits. -/
def implication {X : C} (A B : Subobject X) : Subobject X :=
  letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := C)
  Predicate.himp (classifier C) A B

/-- The introduction and elimination laws of implication. -/
theorem le_implication_iff {X : C} (S A B : Subobject X) :
    S ≤ implication A B ↔ S ⊓ A ≤ B :=
  letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := C)
  Predicate.le_himp_iff_inf_le (classifier C) S A B

/-- Implication commutes with substitution. -/
theorem pullback_implication {X Y : C} (f : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback f).obj (implication A B) =
      implication ((Subobject.pullback f).obj A) ((Subobject.pullback f).obj B) :=
  letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := C)
  Predicate.pullback_himp (classifier C) f A B

end Implication

section Forall

variable {C : Type u} [Category.{v} C] [HasSubobjectClassifier C] [CartesianMonoidalCategory C]
  [MonoidalClosed C]

/-- Universal quantification over `A`: the characteristic map of the name of constant truth. -/
def forallArrow (A : C) : (ihom A).obj (Ω C) ⟶ Ω C := Predicate.all (classifier C) A

/-- Truth condition for universal quantification in an arbitrary context `X`. -/
theorem forall_eq_true_iff (A : C) {X : C} (n : X ⟶ (ihom A).obj (Ω C)) :
    n ≫ forallArrow A = trueArrow X ↔ uncurry n = trueArrow (A ⊗ X) := by
  have h := Predicate.comp_curry_all_eq_tru_iff (classifier C) (uncurry n) (𝟙 X)
  simp only [curry_uncurry, Category.id_comp, MonoidalCategory.whiskerLeft_id] at h
  exact h

variable [HasPullbacks C]

/-- Elimination of the universal quantifier: what holds for all `a : A` holds at each `a`. -/
theorem forall_elim (A : C) {X : C} (n : X ⟶ (ihom A).obj (Ω C)) :
    denote (CartesianMonoidalCategory.snd A X ≫ n ≫ forallArrow A) ≤ denote (uncurry n) := by
  have h := (Predicate.le_sub_all_iff (classifier C) (uncurry n)
    (denote (n ≫ forallArrow A))).mp (by rw [curry_uncurry]; exact le_rfl)
  rwa [← denote_comp] at h

/-- Introduction of the universal quantifier on subobjects. -/
theorem le_denote_forall_iff (A : C) {X : C} (n : X ⟶ (ihom A).obj (Ω C)) (S : Subobject X) :
    S ≤ denote (n ≫ forallArrow A) ↔
      (Subobject.pullback (CartesianMonoidalCategory.snd A X)).obj S ≤ denote (uncurry n) := by
  have h := Predicate.le_sub_all_iff (classifier C) (uncurry n) S
  rwa [curry_uncurry] at h

end Forall

end ToposPort.ClassifierLogic
