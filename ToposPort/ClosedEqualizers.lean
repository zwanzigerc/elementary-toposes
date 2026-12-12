import ToposPort.ClosedLocalMaps
import ToposPort.ClosedLimits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Left exactness of the closed reflection

For a subterminal object `P` of an adhesive category, the closed reflection
`A ↦ A ⨿_{P × A} P` of `ToposPort/ClosedSubtopos.lean` preserves equalizers.  The argument uses
the local maps of `ToposPort/ClosedLocalMaps.lean`, i.e. maps along which every map into a closed
object extends uniquely:

* a generalized element `z` of the reflection `L X` lifts to `X` after a local map;
* if `z` equalizes `L f` and `L g`, the lift equalizes `f` and `g` after a further local map,
  since equality after reflection is equality after a local map;
* the lift then factors through the equalizer `E`, and the resulting map into the closed object
  `L E` extends back along the local map, giving the factorization of `z` through `L E`;
* uniqueness holds because the reflection preserves monomorphisms.

Together with preservation of finite products (exponential ideal, `ToposPort/ClosedLimits.lean`)
this gives left exactness of the client reflector, for every subterminal `P`, in any adhesive
cartesian closed category with finite limits and pushouts.  In an elementary topos the
independent library proves the same statement for its own presentation of the reflector by a
different route (the effect of the reflection on monomorphisms, computed with the subobject
classifier); the client statement here is used in the adhesive generality, without a classifier.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ToposPort.ClosedSubtopos

section Equalizers

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C] [HasPushouts C]
  [Adhesive C] (P : C) (hP : IsSubterminal P)
  [PreservesColimitsOfShape WalkingSpan (prod.functor.obj P)]

include hP

/-- A generalized element of `L X` equalizing `L f` and `L g` factors through the reflection of
the equalizer of `f` and `g`. -/
theorem exists_lift_functor_map_equalizer {X Y : C} (f g : X ⟶ Y) [HasEqualizer f g] {Z : C}
    (z : Z ⟶ object P X) (hz : z ≫ (functor P).map f = z ≫ (functor P).map g) :
    ∃ w : Z ⟶ object P (equalizer f g), w ≫ (functor P).map (equalizer.ι f g) = z := by
  obtain ⟨Q, m, hm, p, hp⟩ := unit_locally_lift P hP z
  have h₁ : (p ≫ f) ≫ unit P Y = (p ≫ g) ≫ unit P Y := by
    calc (p ≫ f) ≫ unit P Y = (p ≫ unit P X) ≫ (functor P).map f := by
          rw [Category.assoc, Category.assoc, unit_map]
      _ = (m ≫ z) ≫ (functor P).map f := by rw [hp]
      _ = (m ≫ z) ≫ (functor P).map g := by rw [Category.assoc, Category.assoc, hz]
      _ = (p ≫ unit P X) ≫ (functor P).map g := by rw [hp]
      _ = (p ≫ g) ≫ unit P Y := by rw [Category.assoc, Category.assoc, unit_map]
  obtain ⟨R, n, hn, hpq⟩ := unit_eq_locally P hP (p ≫ f) (p ≫ g) h₁
  let k : R ⟶ equalizer f g :=
    equalizer.lift (n ≫ p) (by simpa only [Category.assoc] using hpq)
  have hnm : LocalMap P (n ≫ m) := hn.comp P hm
  refine ⟨hnm.extend P (object_isClosed P hP _) (k ≫ unit P _), ?_⟩
  apply hnm.hom_ext P (object_isClosed P hP X)
  calc (n ≫ m) ≫ hnm.extend P (object_isClosed P hP _) (k ≫ unit P _) ≫
        (functor P).map (equalizer.ι f g)
      = (k ≫ unit P _) ≫ (functor P).map (equalizer.ι f g) := by
        rw [← Category.assoc, LocalMap.comp_extend]
    _ = (k ≫ equalizer.ι f g) ≫ unit P X := by
        rw [Category.assoc, Category.assoc, unit_map]
    _ = n ≫ p ≫ unit P X := by
        rw [equalizer.lift_ι, Category.assoc]
    _ = (n ≫ m) ≫ z := by
        rw [← hp, Category.assoc]

/-- The reflection of an equalizer fork is an equalizer fork. -/
def isLimitForkFunctorMapEqualizer {X Y : C} (f g : X ⟶ Y) [HasEqualizer f g] :
    IsLimit (Fork.ofι ((functor P).map (equalizer.ι f g))
      (by simp only [← Functor.map_comp]; rw [equalizer.condition]) :
      Fork ((functor P).map f) ((functor P).map g)) :=
  haveI : Mono ((functor P).map (equalizer.ι f g)) := functor_map_mono P hP _
  Fork.IsLimit.mk' _ fun s =>
    ⟨(exists_lift_functor_map_equalizer P hP f g s.ι s.condition).choose,
      (exists_lift_functor_map_equalizer P hP f g s.ι s.condition).choose_spec,
      fun hm => (cancel_mono ((functor P).map (equalizer.ι f g))).1
        (hm.trans (exists_lift_functor_map_equalizer P hP f g s.ι s.condition).choose_spec.symm)⟩

/-- The closed reflection preserves equalizers. -/
theorem functor_preservesEqualizers [HasEqualizers C] :
    PreservesLimitsOfShape WalkingParallelPair (functor P) := by
  have (X Y : C) (f g : X ⟶ Y) : PreservesLimit (parallelPair f g) (functor P) :=
    preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g)
      ((isLimitMapConeForkEquiv (functor P) (equalizer.condition f g)).symm
        (isLimitForkFunctorMapEqualizer P hP f g))
  exact ⟨fun {K} => preservesLimit_of_iso_diagram (functor P) (diagramIsoParallelPair K).symm⟩

end Equalizers

section FiniteLimits

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasPushouts C] [Adhesive C]

/-- **Left exactness of the client closed reflection**: for every subterminal `P` of an adhesive
cartesian closed category with finite limits and pushouts, the endofunctor
`A ↦ A ⨿_{P × A} P` preserves finite limits. -/
theorem functor_preservesFiniteLimits (P : C) (hP : IsSubterminal P) :
    PreservesFiniteLimits (functor P) := by
  have := functor_preservesEqualizers P hP
  have := functor_preservesFiniteProducts P hP
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (functor P)

/-- **Left exactness of the client closed reflector**, with values in the closed objects. -/
theorem reflector_leftExact (P : C) (hP : IsSubterminal P) :
    PreservesFiniteLimits (reflector P hP) := by
  have h : PreservesFiniteLimits (reflector P hP ⋙ inclusion P) :=
    functor_preservesFiniteLimits P hP
  exact ⟨fun J _ _ => preservesLimitsOfShape_of_reflects_of_preserves (reflector P hP)
    (inclusion P)⟩

end FiniteLimits

end ToposPort.ClosedSubtopos
