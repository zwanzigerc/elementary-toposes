/-
# Main results

This file restates the headline theorems of the library, each with exactly the hypotheses its
proof uses.  The standing assumptions of an *elementary
topos* `C` are `[HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]` and a
subobject classifier (`[HasSubobjectClassifier C]`, or an explicit `𝒞 : Subobject.Classifier C`).
The monoidal products need only be canonically isomorphic to the limit products.

The following two consequences of the elementary topos axioms appear as explicit hypotheses.
`ToposPort.LibraryInputs` supplies both from the power-object construction.
* `[HasFiniteColimits C]` — finite cocompleteness (Johnstone, *Elephant* A2.2.9);
* `[SlicesCartesianClosed C]` — cartesian closure of every slice (*Elephant* A2.3.2–4).

Organization:
1. a general categorical lemma (any category);
2. results using neither input;
3. the closed reflection, which uses pushouts and cartesian closure (in an elementary topos the
   pushouts are supplied by the input `HasFiniteColimits C`), and the closed complement as a
   topos (which also uses finite limits and a classifier `𝒞`);
4. results using the inputs, as indicated in their hypotheses.
-/
import ElementaryToposes.EqualizerPullback
import ElementaryToposes.DependentProduct
import ElementaryToposes.Universal
import ElementaryToposes.Regular
import ElementaryToposes.MonoPushout
import ElementaryToposes.Extensive
import ElementaryToposes.Unions
import ElementaryToposes.Predicates
import ElementaryToposes.Closed.Objects
import ElementaryToposes.Closed.Reflector
import ElementaryToposes.Closed.Products
import ElementaryToposes.Closed.Classifier
import ElementaryToposes.Closed.ReflectedMono
import ElementaryToposes.Closed.LeftExact
import ElementaryToposes.Closed.Boundary
import ElementaryToposes.Closed.Topos

namespace ElementaryToposes.Main

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open ElementaryToposes ElementaryToposes.ClosedSubtopos

universe w w' v u

/-! ## 1. A general categorical lemma (any category, no topos structure) -/

/-- An equalizer of a pair with a common retraction is a pullback of the pair, both legs being
the equalizer inclusion. -/
theorem equalizer_isPullback_of_retraction {C : Type u} [Category.{v} C] {X Y : C}
    {f g : X ⟶ Y} (r : Y ⟶ X) (hf : f ≫ r = 𝟙 X) (hg : g ≫ r = 𝟙 X) {c : Fork f g}
    (hc : IsLimit c) : IsPullback c.ι c.ι f g :=
  isPullback_of_isLimit_fork_of_retraction r hf hg hc

/-- Dual form, by passing to the opposite category: a coequalizer of a reflexive pair is a
pushout of the pair. -/
theorem coequalizer_isPushout_of_section {C : Type u} [Category.{v} C] {X Y : C}
    {f g : X ⟶ Y} (s : Y ⟶ X) (hf : s ≫ f = 𝟙 Y) (hg : s ≫ g = 𝟙 Y) {c : Cofork f g}
    (hc : IsColimit c) : IsPushout f g c.π c.π :=
  isPushout_of_isColimit_cofork_of_section s hf hg hc

/-! ## 2. Results independent of the intermediate hypotheses -/

section Predicates

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (𝒞 : Subobject.Classifier C)

/-- Predicates `X ⟶ Ω` correspond to subobjects of `X` (any classifier `𝒞`). -/
noncomputable def predicateEquiv (X : C) : (X ⟶ 𝒞.Ω) ≃ Subobject X :=
  Predicate.equivSubobject 𝒞 X

/-- The correspondence is natural under substitution. -/
theorem predicate_substitution {X Y : C} (h : Y ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    predicateEquiv 𝒞 Y (h ≫ φ) = (Subobject.pullback h).obj (predicateEquiv 𝒞 X φ) :=
  Predicate.sub_comp 𝒞 h φ

/-- Truth represents the top subobject. -/
theorem predicate_truth (X : C) : predicateEquiv 𝒞 X (Predicate.tru 𝒞 X) = ⊤ :=
  Predicate.sub_tru 𝒞 X

/-- Conjunction represents intersection, in every context. -/
theorem predicate_conj [CartesianMonoidalCategory C] {X : C} (φ ψ : X ⟶ 𝒞.Ω) :
    predicateEquiv 𝒞 X (lift φ ψ ≫ Predicate.conj 𝒞) =
      predicateEquiv 𝒞 X φ ⊓ predicateEquiv 𝒞 X ψ :=
  Predicate.sub_conj 𝒞 φ ψ

/-- Implication represents the Heyting residual, in every context. -/
theorem predicate_impl [CartesianMonoidalCategory C] {X : C} (S : Subobject X)
    (φ ψ : X ⟶ 𝒞.Ω) :
    S ≤ predicateEquiv 𝒞 X (lift φ ψ ≫ Predicate.impl 𝒞) ↔
      S ⊓ predicateEquiv 𝒞 X φ ≤ predicateEquiv 𝒞 X ψ :=
  Predicate.le_sub_impl_iff 𝒞 S φ ψ

/-- Implication of subobjects commutes with substitution. -/
theorem predicate_impl_substitution [CartesianMonoidalCategory C] {X Y : C} (h : Y ⟶ X)
    (A B : Subobject X) :
    (Subobject.pullback h).obj (Predicate.himp 𝒞 A B) =
      Predicate.himp 𝒞 ((Subobject.pullback h).obj A) ((Subobject.pullback h).obj B) :=
  Predicate.pullback_himp 𝒞 h A B

/-- Universal quantification along a product projection is right adjoint to pullback along the
projection. -/
theorem predicate_forall [CartesianMonoidalCategory C] [MonoidalClosed C] {D X : C}
    (r : D ⊗ X ⟶ 𝒞.Ω) (S : Subobject X) :
    S ≤ predicateEquiv 𝒞 X (curry r ≫ Predicate.all 𝒞 D) ↔
      (Subobject.pullback (snd D X)).obj S ≤ predicateEquiv 𝒞 (D ⊗ X) r :=
  Predicate.le_sub_all_iff 𝒞 r S

/-- Universal quantification commutes with substitution. -/
theorem predicate_forall_substitution [CartesianMonoidalCategory C] [MonoidalClosed C]
    {D X Y : C} (h : Y ⟶ X) (R : Subobject (D ⊗ X)) :
    (Subobject.pullback h).obj (Predicate.forallSnd 𝒞 D R) =
      Predicate.forallSnd 𝒞 D ((Subobject.pullback (D ◁ h)).obj R) :=
  Predicate.pullback_forallSnd 𝒞 h R

/-- Truth condition for universal quantification on subobjects at a generalized element. -/
theorem predicate_forall_factors [CartesianMonoidalCategory C] [MonoidalClosed C] {D X T : C}
    (R : Subobject (D ⊗ X)) (x : T ⟶ X) :
    (Predicate.forallSnd 𝒞 D R).Factors x ↔ (Subobject.pullback (D ◁ x)).obj R = ⊤ :=
  Predicate.factors_forallSnd_iff 𝒞 R x

end Predicates

/-- Truth condition for universal quantification at an arbitrary generalized element (no
pullbacks needed). -/
theorem predicate_forall_truth {C : Type u} [Category.{v} C] (𝒞 : Subobject.Classifier C)
    [CartesianMonoidalCategory C] [MonoidalClosed C] {D X T : C} (r : D ⊗ X ⟶ 𝒞.Ω) (x : T ⟶ X) :
    x ≫ curry r ≫ Predicate.all 𝒞 D = Predicate.tru 𝒞 T ↔
      (D ◁ x) ≫ r = Predicate.tru 𝒞 (D ⊗ T) :=
  Predicate.comp_curry_all_eq_tru_iff 𝒞 r x

section ClosedClassifier

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [CartesianMonoidalCategory C]
  (𝒞 : Subobject.Classifier C) {P : C} (hP : IsSubterminal P)

/-- Characterization of `Ω_{≥p}` at all generalized elements: `φ : T ⟶ Ω` factors through
`Ω_{≥p} ↪ Ω` iff the subobject it classifies contains `P ⊗ T`. -/
theorem closed_truthValues_factorization {T : C} (φ : T ⟶ 𝒞.Ω) :
    (∃ ψ : T ⟶ OmegaGe 𝒞 hP, ψ ≫ OmegaGe.ι 𝒞 hP = φ) ↔
      haveI := mono_snd hP T
      Subobject.mk (snd P T) ≤ Predicate.sub 𝒞 φ :=
  factors_OmegaGe_iff 𝒞 hP φ

/-- The closed complement has a subobject classifier whose object is `Ω_{≥p}` and whose truth
map is the lift of the ambient truth map. -/
theorem closedClassifier_object_and_truth :
    (closedClassifier 𝒞 hP).Ω.obj = OmegaGe 𝒞 hP ∧
      (closedClassifier 𝒞 hP).truth.hom ≫ OmegaGe.ι 𝒞 hP = 𝒞.truth :=
  ⟨closedClassifier_Ω_obj 𝒞 hP, OmegaGe.truth_ι 𝒞 hP⟩

/-- Its characteristic maps are the factorizations of the ambient ones through `Ω_{≥p}`. -/
theorem closedClassifier_characteristic {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    haveI := mono_hom_of_mono m
    ((closedClassifier 𝒞 hP).χ m).hom ≫ OmegaGe.ι 𝒞 hP = 𝒞.χ m.hom :=
  closedClassifier_χ_hom_ι 𝒞 hP m

/-- Any classifier of the closed complement has object isomorphic to `Ω_{≥p}`. -/
noncomputable def closedClassifier_unique (𝒞' : Subobject.Classifier (ClosedComplement P)) :
    (closedClassifier 𝒞 hP).Ω ≅ 𝒞'.Ω :=
  closedClassifierIso 𝒞 hP 𝒞'

end ClosedClassifier

/-- Boundary cases for `Ω_{≥p}`: for `P` initial, `Ω_{≥p} ↪ Ω` is invertible; for `P` terminal,
`Ω_{≥p}` is terminal. -/
theorem closed_truthValues_boundary {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] (𝒞 : Subobject.Classifier C) {P : C}
    (hP : IsSubterminal P) :
    (IsInitial P → IsIso (OmegaGe.ι 𝒞 hP)) ∧
      (IsTerminal P → Nonempty (IsTerminal (OmegaGe 𝒞 hP))) :=
  ⟨fun h0 => isIso_OmegaGe_ι_of_isInitial 𝒞 h0 hP,
    fun h1 => isTerminal_OmegaGe_of_isTerminal 𝒞 h1 hP⟩

/-! ## 3. The closed reflection (pushouts and cartesian closure; the topos statement also uses
finite limits and a classifier) -/

section ClosedReflection

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasPushouts C] {P : C} (hP : IsSubterminal P)

/-- **The closed reflection**: for subterminal `P`, the inclusion of the closed objects has a
left adjoint. -/
noncomputable def closedReflection : closedReflector hP ⊣ (closedObj P).ι :=
  reflectorAdj hP

/-- The reflection of `X` is `X ⨿_{P ⊗ X} P`, with unit the coprojection out of `X`. -/
theorem closedReflection_unit (X : C) :
    ((closedReflector hP).obj X).obj = pushout (snd P X) (fst P X) ∧
      (closedReflection hP).unit.app X = pushout.inl (snd P X) (fst P X) :=
  ⟨reflector_obj_obj hP X, reflectorAdj_unit_app hP X⟩

/-- The closed reflector preserves finite products (exponential ideal argument). -/
theorem closedReflection_preservesFiniteProducts :
    PreservesFiniteProducts (closedReflector hP) :=
  preservesFiniteProducts_reflector hP

/-- The closed complement is cartesian closed, has finite limits, and has the explicit classifier
with object `Ω_{≥p}`. -/
theorem closedComplement_isElementaryTopos [HasFiniteLimits C] (𝒞 : Subobject.Classifier C) :
    HasFiniteLimits (ClosedComplement P) ∧ Nonempty (MonoidalClosed (ClosedComplement P)) ∧
      HasSubobjectClassifier (ClosedComplement P) ∧
      (closedClassifier 𝒞 hP).Ω.obj = OmegaGe 𝒞 hP :=
  isElementaryTopos hP 𝒞

/-- Boundary case `P` initial: the unit `X ⟶ L X` is invertible. -/
theorem closedReflection_initial (hP0 : IsInitial P) (X : C) : IsIso (reflUnit (P := P) X) :=
  isIso_reflUnit_of_isInitial hP0 X

/-- Boundary case `P` terminal: `L X` is terminal. -/
theorem closedReflection_terminal (hP1 : IsTerminal P) (X : C) :
    Nonempty (IsTerminal (reflObj (P := P) X)) :=
  isTerminal_reflObj_of_isTerminal hP1 X

end ClosedReflection

/-! ## 4. Results using the intermediate hypotheses -/

section Inputs

variable {C : Type u} [Category.{v} C]

/-- **Dependent products** (uses `SlicesCartesianClosed C`): change of base along any
morphism has a right adjoint, with transposition `piHomEquiv` and evaluation `piEval`. -/
noncomputable def dependentProductAdj [HasPullbacks C] [SlicesCartesianClosed C] {X Y : C}
    (f : X ⟶ Y) : Over.pullback f ⊣ dependentProduct f :=
  pullbackPiAdj f

/-- Change of base along any morphism is a left adjoint (uses `SlicesCartesianClosed C`). -/
theorem pullback_isLeftAdjoint [HasPullbacks C] [SlicesCartesianClosed C] {X Y : C}
    (f : X ⟶ Y) : (Over.pullback f).IsLeftAdjoint :=
  isLeftAdjoint_pullback f

/-- **Universality** (uses `SlicesCartesianClosed C`): every existing colimit, indexed by a
category in arbitrary universes, is stable under base change. -/
theorem colimit_isUniversal [HasFiniteLimits C] [SlicesCartesianClosed C] {J : Type w}
    [Category.{w'} J] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit hc

/-- **Regularity** (uses both inputs). -/
theorem isRegular [HasFiniteLimits C] [HasFiniteColimits C] [SlicesCartesianClosed C] :
    Regular C :=
  regular

/-- **Epimorphisms are stable under pullback** (uses both inputs and the classifier). -/
theorem epi_pullback_stable [HasFiniteLimits C] [HasFiniteColimits C] [SlicesCartesianClosed C]
    [HasSubobjectClassifier C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) [Epi g] : Epi fst :=
  epi_of_isPullback h

/-- **Every epimorphism is regular and effective** (uses both inputs and the classifier). -/
theorem epi_isRegular_isEffective [HasFiniteLimits C] [HasFiniteColimits C]
    [SlicesCartesianClosed C] [HasSubobjectClassifier C] {X Y : C} (f : X ⟶ Y) [Epi f] :
    IsRegularEpi f ∧ EffectiveEpi f :=
  ⟨isRegularEpi_of_epi f, effectiveEpi_of_epi f⟩

/-- **Finitary extensivity** (uses both inputs and the classifier). -/
theorem isFinitaryExtensive [HasFiniteLimits C] [HasFiniteColimits C] [SlicesCartesianClosed C]
    [HasSubobjectClassifier C] : FinitaryExtensive C :=
  finitaryExtensive

/-- **Disjoint coproducts** (uses both inputs and the classifier): the coprojections of a binary
coproduct are monic with initial intersection. -/
theorem coproduct_disjoint [HasFiniteLimits C] [HasFiniteColimits C] [SlicesCartesianClosed C]
    [HasSubobjectClassifier C] {X Y : C} {c : BinaryCofan X Y} (hc : IsColimit c) :
    Mono c.inl ∧ Mono c.inr ∧ IsPullback (initial.to X) (initial.to Y) c.inl c.inr :=
  ⟨mono_inl_of_isColimit hc, mono_inr_of_isColimit hc, isPullback_initial_of_isColimit hc⟩

/-- **Pushouts along monos** (uses `SlicesCartesianClosed C` and the classifier): the cobase
change of a mono is mono, and the pushout square is a pullback. -/
theorem mono_isPullback_of_isPushout_of_mono [HasFiniteLimits C] [SlicesCartesianClosed C]
    [HasSubobjectClassifier C] {A B X D : C} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D}
    (h : IsPushout m g i n) [Mono m] : Mono n ∧ IsPullback m g i n :=
  ⟨mono_of_isPushout_of_mono h, isPullback_of_isPushout_of_mono h⟩

/-- **Pushouts are stable under base change** (uses `SlicesCartesianClosed C`). -/
theorem pushout_isUniversal [HasFiniteLimits C] [SlicesCartesianClosed C] {A B X D : C}
    {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D} (h : IsPushout m g i n) :
    IsUniversalColimit h.cocone :=
  isUniversalColimit_of_isPushout h

/-- **Effective unions are stable under pullback** (uses both inputs; stock join). -/
theorem sup_pullback_stable [HasFiniteLimits C] [HasFiniteColimits C] [SlicesCartesianClosed C]
    {X Y : C} (f : Y ⟶ X) (A B : Subobject X) :
    haveI := hasImages (C := C)
    (Subobject.pullback f).obj (A ⊔ B) =
      (Subobject.pullback f).obj A ⊔ (Subobject.pullback f).obj B :=
  haveI := hasImages (C := C)
  pullback_sup f A B

end Inputs

section ClosedInputs

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [SlicesCartesianClosed C]
  [HasSubobjectClassifier C] {P : C} (hP : IsSubterminal P)

omit [MonoidalClosed C] in
/-- **Equations (1)** (uses both inputs and the classifier): for a mono `a : A ↪ X`, `L a` is
mono, `η_X^*(L a) = A ⊔ P_X` and `s_X^*(L a) = ⊤`. -/
theorem closedReflection_mono {A X : C} (a : A ⟶ X) [Mono a] :
    haveI := hasImages (C := C)
    haveI := mono_reflMap hP a
    haveI := mono_snd hP X
    (Subobject.pullback (reflUnit X)).obj (Subobject.mk (reflMap (P := P) a)) =
        Subobject.mk a ⊔ Subobject.mk (snd P X) ∧
      (Subobject.pullback (reflSect X)).obj (Subobject.mk (reflMap (P := P) a)) = ⊤ :=
  haveI := hasImages (C := C)
  ⟨pullback_reflUnit_mk_reflMap_eq_sup hP a, pullback_reflSect_mk_reflMap hP a⟩

/-- **Equation (2)** on the diagonal: `(η_Y ⊗ η_Y)^* Δ_{LY} = Δ_Y ⊔ P_{Y ⊗ Y}`. -/
theorem closedReflection_diagonal (Y : C) :
    haveI := hasImages (C := C)
    haveI := mono_snd hP (Y ⊗ Y)
    (Subobject.pullback (reflUnit (P := P) Y ⊗ₘ reflUnit Y)).obj
        (Subobject.mk (lift (𝟙 (reflObj (P := P) Y)) (𝟙 _))) =
      Subobject.mk (lift (𝟙 Y) (𝟙 Y)) ⊔ Subobject.mk (snd P (Y ⊗ Y)) :=
  haveI := hasImages (C := C)
  pullback_tensorHom_reflUnit_diag_eq_sup hP Y

/-- **The equalizer comparison** over `L X`: `L (Eq(f, g)) = Eq(L f, L g)` as subobjects. -/
theorem closedReflection_equalizer {X Y : C} (f g : X ⟶ Y) :
    haveI := mono_reflMap hP (equalizer.ι f g)
    Subobject.mk (reflMap (P := P) (equalizer.ι f g)) =
      Subobject.mk (equalizer.ι (reflMap (P := P) f) (reflMap g)) :=
  mk_reflMap_equalizer_ι hP f g

/-- **Left exactness of the closed reflection** (uses both inputs and the classifier). -/
theorem closedReflection_leftExact : PreservesFiniteLimits (closedReflector hP) :=
  preservesFiniteLimits_reflector hP

end ClosedInputs

end ElementaryToposes.Main
