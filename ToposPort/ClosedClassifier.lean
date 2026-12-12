import ToposPort.ClassifierLogic
import ToposPort.ClosedLimits
import ElementaryToposes.Closed.Classifier

/-!
# The subobject classifier of the closed complement

For an object `P`, the truth values above `P` form the subobject `closedOmega P ↪ Ω` of those
`q` with `∀ x : P, q`: a predicate `x : T ⟶ Ω` factors through it exactly when it is true on
`P ⊗ T`, that is `snd P T ≫ x = trueArrow (P ⊗ T)`.  It is defined for every `P` by universal
quantification along the projection `P ⊗ Ω ⟶ Ω` (`ElementaryToposes.Predicate.all`), and it is a
closed object: over `P` every truth value above `P` is true.

For subterminal `P` it is the object `Ω_{≥p}` of the independent library
(`ElementaryToposes.ClosedSubtopos.OmegaGe`): both have the same generalized elements
(`ElementaryToposes.ClosedSubtopos.factors_OmegaGe_iff`).  The library's classifier of its closed
complement (`ElementaryToposes.ClosedSubtopos.closedClassifier`) is transported along

* the equivalence between the library's closed complement `ClosedComplement P` (closedness for
  the monoidal projection `fst P X`) and the client's `ClosedObjects P` (closedness for the
  chosen limit projection `prod.fst`), the two notions of closedness being equivalent, and
* the isomorphism `Ω_{≥p} ≅ closedOmega P`,

to a classifier `closedClassifier P hP` of `ClosedObjects P` whose classifier object is exactly
`omega P`, the closed object with underlying object `closedOmega P`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open ToposPort.ClassifierLogic

universe v u

namespace ToposPort.ClosedSubtopos

section Comparison

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [CartesianMonoidalCategory C]

/-- The comparison between the monoidal product and the chosen limit product. -/
def tensorIsoProd (P A : C) : P ⊗ A ≅ P ⨯ A where
  hom := prod.lift (CartesianMonoidalCategory.fst P A) (CartesianMonoidalCategory.snd P A)
  inv := CartesianMonoidalCategory.lift prod.fst prod.snd
  hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by apply prod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem tensorIsoProd_hom_fst (P A : C) :
    (tensorIsoProd P A).hom ≫ prod.fst = CartesianMonoidalCategory.fst P A :=
  prod.lift_fst _ _

/-- Closedness for the chosen limit product agrees with closedness for the monoidal product. -/
theorem isClosed_iff_closedObj (P A : C) :
    IsClosed P A ↔ ElementaryToposes.ClosedSubtopos.closedObj P A := by
  change IsIso (prod.fst : P ⨯ A ⟶ P) ↔ IsIso (CartesianMonoidalCategory.fst P A)
  rw [← tensorIsoProd_hom_fst]
  exact (isIso_comp_left_iff (tensorIsoProd P A).hom prod.fst).symm

/-- The two closedness predicates are equal. -/
theorem closedObj_eq_isClosed (P : C) :
    ElementaryToposes.ClosedSubtopos.closedObj P = IsClosed P :=
  funext fun A => propext (isClosed_iff_closedObj P A).symm

/-- The library's closed complement and the client's category of closed objects are the same
full subcategory. -/
def closedComplementEquivalence (P : C) :
    ElementaryToposes.ClosedSubtopos.ClosedComplement P ≌ ClosedObjects P :=
  ObjectProperty.fullSubcategoryCongr (closedObj_eq_isClosed P)

end Comparison

section ClosedOmega

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasSubobjectClassifier C]
  [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- The truth values above `P`: the subobject of `Ω` denoted by `q ↦ ∀ x : P, q`. -/
def closedOmegaSubobject (P : C) : Subobject (Ω C) :=
  denote (curry (CartesianMonoidalCategory.snd P (Ω C)) ≫ forallArrow P)

/-- The object of truth values above `P`. -/
def closedOmega (P : C) : C := (closedOmegaSubobject P : C)

/-- The inclusion of the truth values above `P` into `Ω`. -/
def closedOmegaInclusion (P : C) : closedOmega P ⟶ Ω C := (closedOmegaSubobject P).arrow

instance closedOmegaInclusion_mono (P : C) : Mono (closedOmegaInclusion P) :=
  Subobject.arrow_mono _

/-- A predicate factors through the truth values above `P` iff it is true on `P ⊗ T`. -/
theorem factors_closedOmega_iff (P : C) {T : C} (x : T ⟶ Ω C) :
    (closedOmegaSubobject P).Factors x ↔
      CartesianMonoidalCategory.snd P T ≫ x = trueArrow (P ⊗ T) := by
  rw [closedOmegaSubobject, factors_denote_iff, forallArrow, trueArrow_eq_tru, trueArrow_eq_tru,
    ElementaryToposes.Predicate.comp_curry_all_eq_tru_iff,
    CartesianMonoidalCategory.whiskerLeft_snd]

/-- The inclusion itself is true on `P ⊗ closedOmega P`. -/
theorem snd_closedOmegaInclusion (P : C) :
    CartesianMonoidalCategory.snd P (closedOmega P) ≫ closedOmegaInclusion P =
      trueArrow (P ⊗ closedOmega P) :=
  (factors_closedOmega_iff P _).mp (Subobject.factors_self _)

/-- Lift a predicate which is true on `P ⊗ X` to the truth values above `P`. -/
def closedOmegaLift (P : C) {X : C} (f : X ⟶ Ω C)
    (h : CartesianMonoidalCategory.snd P X ≫ f = trueArrow (P ⊗ X)) : X ⟶ closedOmega P :=
  (closedOmegaSubobject P).factorThru f ((factors_closedOmega_iff P f).mpr h)

@[reassoc (attr := simp)]
theorem closedOmegaLift_inclusion (P : C) {X : C} (f : X ⟶ Ω C)
    (h : CartesianMonoidalCategory.snd P X ≫ f = trueArrow (P ⊗ X)) :
    closedOmegaLift P f h ≫ closedOmegaInclusion P = f :=
  Subobject.factorThru_arrow _ _ _

/-- Over `P`, every truth value above `P` is true. -/
theorem closedOmega_over (P : C) {Y : C} (t : Y ⟶ P) (a : Y ⟶ closedOmega P) :
    a ≫ closedOmegaInclusion P = trueArrow Y := by
  have h := congrArg (fun k => CartesianMonoidalCategory.lift t a ≫ k)
    (snd_closedOmegaInclusion P)
  simpa only [CartesianMonoidalCategory.lift_snd_assoc, comp_trueArrow] using h

/-- Maps from an object over `P` into the truth values above `P` agree. -/
theorem closedOmega_hom_ext (P : C) {Y : C} (t : Y ⟶ P) (a b : Y ⟶ closedOmega P) : a = b :=
  (cancel_mono (closedOmegaInclusion P)).1
    ((closedOmega_over P t a).trans (closedOmega_over P t b).symm)

/-- The true point lifts to the truth values above `P`. -/
def truthLeft (P : C) : Ω₀ C ⟶ closedOmega P :=
  closedOmegaLift P (classifier C).truth (by
    rw [trueArrow]
    congr 1
    exact (classifier C).isTerminalΩ₀.hom_ext _ _)

@[reassoc (attr := simp)]
theorem truthLeft_inclusion (P : C) :
    truthLeft P ≫ closedOmegaInclusion P = (classifier C).truth :=
  closedOmegaLift_inclusion _ _ _

/-- The truth values above `P` form a closed object. -/
theorem closedOmega_isClosed (P : C) : IsClosed P (closedOmega P) :=
  closed_of_point_hom_ext P ((classifier C).χ₀ P ≫ truthLeft P)
    fun p f g => closedOmega_hom_ext P p f g

/-- The truth values above `P`, as an object of the closed category. -/
def omega (P : C) : ClosedObjects P := ⟨closedOmega P, closedOmega_isClosed P⟩

@[simp]
theorem omega_obj (P : C) : (omega P).obj = closedOmega P := rfl

end ClosedOmega

section Classifier

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasSubobjectClassifier C]
  [CartesianMonoidalCategory C] [MonoidalClosed C]
variable (P : C) (hP : IsSubterminal P)

omit [MonoidalClosed C] in
/-- In context `T`, containing `P ⊗ T` is truth on `P ⊗ T`. -/
theorem mk_snd_le_denote_iff {T : C} (φ : T ⟶ Ω C) :
    haveI := ElementaryToposes.ClosedSubtopos.mono_snd hP T
    Subobject.mk (CartesianMonoidalCategory.snd P T) ≤
        ElementaryToposes.Predicate.sub (classifier C) φ ↔
      CartesianMonoidalCategory.snd P T ≫ φ = trueArrow (P ⊗ T) := by
  have := ElementaryToposes.ClosedSubtopos.mono_snd hP T
  rw [← denote, le_denote_iff, ← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]
  constructor
  · intro h
    rw [← cancel_epi (Subobject.underlyingIso (CartesianMonoidalCategory.snd P T)).hom, h,
      comp_trueArrow]
  · intro h
    rw [h, comp_trueArrow]

omit [MonoidalClosed C] in
include hP in
/-- For subterminal `P`, the library's `Ω_{≥p}` has the same generalized elements as the truth
values above `P`. -/
theorem factors_OmegaGe_iff_closedOmega {T : C} (φ : T ⟶ Ω C) :
    (∃ ψ : T ⟶ ElementaryToposes.ClosedSubtopos.OmegaGe (classifier C) hP,
      ψ ≫ ElementaryToposes.ClosedSubtopos.OmegaGe.ι (classifier C) hP = φ) ↔
      CartesianMonoidalCategory.snd P T ≫ φ = trueArrow (P ⊗ T) :=
  (ElementaryToposes.ClosedSubtopos.factors_OmegaGe_iff (classifier C) hP φ).trans
    (mk_snd_le_denote_iff P hP φ)

/-- For subterminal `P`, the library's `Ω_{≥p}` is the object of truth values above `P`. -/
def omegaGeIso : ElementaryToposes.ClosedSubtopos.OmegaGe (classifier C) hP ≅ closedOmega P where
  hom := closedOmegaLift P (ElementaryToposes.ClosedSubtopos.OmegaGe.ι (classifier C) hP)
    ((factors_OmegaGe_iff_closedOmega P hP
      (ElementaryToposes.ClosedSubtopos.OmegaGe.ι (classifier C) hP)).mp
        ⟨𝟙 _, Category.id_comp _⟩)
  inv := ElementaryToposes.ClosedSubtopos.OmegaGe.lift (classifier C) hP
    (closedOmegaInclusion P) ((mk_snd_le_denote_iff P hP _).mpr (snd_closedOmegaInclusion P))
  hom_inv_id := by
    apply ElementaryToposes.ClosedSubtopos.OmegaGe.hom_ext
    rw [Category.assoc, ElementaryToposes.ClosedSubtopos.OmegaGe.lift_ι,
      closedOmegaLift_inclusion, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (closedOmegaInclusion P)).1
    rw [Category.assoc, closedOmegaLift_inclusion,
      ElementaryToposes.ClosedSubtopos.OmegaGe.lift_ι, Category.id_comp]

@[reassoc (attr := simp)]
theorem omegaGeIso_hom_inclusion :
    (omegaGeIso P hP).hom ≫ closedOmegaInclusion P =
      ElementaryToposes.ClosedSubtopos.OmegaGe.ι (classifier C) hP := by
  dsimp only [omegaGeIso]
  exact closedOmegaLift_inclusion _ _ _

/-- The library's closed-complement classifier, transported to the client's closed objects. -/
def closedClassifierOfLibrary : Subobject.Classifier (ClosedObjects P) :=
  (ElementaryToposes.ClosedSubtopos.closedClassifier (classifier C) hP).ofEquivalence
    (closedComplementEquivalence P)

/-- **The classifier of the closed complement**, with classifier object `omega P`, the truth
values above `P`. -/
def closedClassifier : Subobject.Classifier (ClosedObjects P) :=
  (closedClassifierOfLibrary P hP).ofIso
    (ObjectProperty.isoMk _ (omegaGeIso P hP) : (closedClassifierOfLibrary P hP).Ω ≅ omega P)
    (Iso.refl _) (closedClassifierOfLibrary P hP).χ₀
    ((closedClassifierOfLibrary P hP).truth ≫ (ObjectProperty.isoMk _ (omegaGeIso P hP)).hom)
    (by simp)

@[simp]
theorem closedClassifier_Ω : (closedClassifier P hP).Ω = omega P := rfl

include hP in
/-- The closed complement of a subterminal object has a subobject classifier. -/
theorem closed_hasSubobjectClassifier : HasSubobjectClassifier (ClosedObjects P) :=
  ⟨⟨closedClassifier P hP⟩⟩

end Classifier

end ToposPort.ClosedSubtopos
