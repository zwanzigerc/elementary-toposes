/-
Left exactness of the closed reflection.

For a subterminal `P` of an elementary topos, the closed reflector
`closedReflector hP : C ⥤ ClosedComplement P` preserves finite limits.

Hypotheses of the final results: finite limits, the cartesian monoidal structure with internal
homs, a classifier, `IsSubterminal P`, and the two inputs `HasFiniteColimits C` and
`SlicesCartesianClosed C` (used through the reflected-mono computation (1) and the stability of
unions).

Proof sketch.
* Terminal object and binary products (`Closed/Products.lean`, which needs only pushouts and
  cartesian closure): closed objects form an exponential ideal, so the stock exponential-ideal
  theorem gives preservation of finite products; the product comparison
  `L (Y ⊗ Z) ⟶ L Y ⊗ L Z` is invertible and restricts along `η_{Y ⊗ Z}` to `η_Y ⊗ η_Z`.
* Diagonal: applying (1) of `ReflectedMono` to `Δ_Y`, and using that `L Δ_Y` corresponds to the
  diagonal of `L Y`, gives `(η_Y ⊗ η_Y)^* Δ_{LY} = Δ_Y ∨ P_{Y ⊗ Y}`.                  (2)
* Equalizers: for `f g : X ⇉ Y`, let `E = Eq(f, g)` and `F = Eq(L f, L g) ↪ L X`.  Then
  `η_X^* F = (f, g)^* (η_Y ⊗ η_Y)^* Δ_{LY} = (f, g)^*(Δ_Y ∨ P_{Y⊗Y}) = E ∨ P_X` by (2) and
  stability of unions, and `s_X^* F` is the top subobject.  These agree with the restrictions of
  `L E ↪ L X` by (1), so `L E = F` as subobjects of `L X` (joint determination), and `L`
  preserves the equalizer (`mk_reflMap_equalizer_ι`, `isLimitForkReflMap`).
* `preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts` assembles the result.
-/
import ElementaryToposes.Closed.ReflectedMono
import ElementaryToposes.Closed.Products
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [SlicesCartesianClosed C]
  [HasSubobjectClassifier C] {P : C} (hP : IsSubterminal P)

namespace ClosedSubtopos

/-! ### Auxiliary lemma -/

namespace LeftExact

omit [HasFiniteColimits C] [MonoidalClosed C] [SlicesCartesianClosed C]
  [HasSubobjectClassifier C] in
/-- The equalizer of `u v : A ⟶ B` is the inverse image of the diagonal of `B` along
`lift u v : A ⟶ B ⊗ B`. -/
theorem isPullback_equalizer_diag {A B : C} (u v : A ⟶ B) :
    IsPullback (equalizer.ι u v ≫ u) (equalizer.ι u v) (lift (𝟙 B) (𝟙 B)) (lift u v) := by
  -- the two components of a cone `(a, b)` over the cospan are `a = b ≫ u` and `a = b ≫ v`
  have comps : ∀ s : PullbackCone (lift (𝟙 B) (𝟙 B)) (lift u v),
      s.fst = s.snd ≫ u ∧ s.fst = s.snd ≫ v := fun s =>
    ⟨by simpa only [Category.assoc, lift_fst, Category.comp_id] using s.condition =≫ fst B B,
      by simpa only [Category.assoc, lift_snd, Category.comp_id] using s.condition =≫ snd B B⟩
  have w : (equalizer.ι u v ≫ u) ≫ lift (𝟙 B) (𝟙 B) = equalizer.ι u v ≫ lift u v := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.comp_id]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      exact equalizer.condition u v
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => equalizer.lift s.snd (by rw [← (comps s).1, ← (comps s).2]))
    (fun s => by rw [← Category.assoc, equalizer.lift_ι, (comps s).1])
    (fun s => equalizer.lift_ι _ _)
    (fun s m _ h₂ => equalizer.hom_ext (by rw [equalizer.lift_ι, h₂]))⟩⟩

end LeftExact

include hP

/-! ### The diagonal -/

/-- **Restriction (2) of the diagonal**: `(η_Y ⊗ η_Y)^* Δ_{LY} = Δ_Y ∨ P_{Y ⊗ Y}`. -/
theorem pullback_tensorHom_reflUnit_diag (Y : C) :
    haveI := mono_snd hP (Y ⊗ Y)
    (Subobject.pullback (reflUnit (P := P) Y ⊗ₘ reflUnit Y)).obj
        (Subobject.mk (lift (𝟙 (reflObj (P := P) Y)) (𝟙 _))) =
      union (Subobject.mk (lift (𝟙 Y) (𝟙 Y))) (Subobject.mk (snd P (Y ⊗ Y))) := by
  have := mono_snd hP (Y ⊗ Y)
  have := mono_reflMap hP (lift (𝟙 Y) (𝟙 Y))
  have := isIso_lift_reflMap_fst_snd hP Y Y
  -- along the product comparison `e : L (Y ⊗ Y) ≅ L Y ⊗ L Y`, the diagonal of `L Y` pulls back
  -- to `L Δ_Y`, since `L Δ_Y ≫ e = Δ_{LY}` and `e` is invertible
  have he : (Subobject.pullback (lift (reflMap (P := P) (fst Y Y)) (reflMap (snd Y Y)))).obj
      (Subobject.mk (lift (𝟙 (reflObj (P := P) Y)) (𝟙 _))) =
      Subobject.mk (reflMap (P := P) (lift (𝟙 Y) (𝟙 Y))) :=
    Subobject.pullback_obj_mk (IsPullback.of_horiz_isIso
      ⟨by rw [Category.id_comp, reflMap_diag_comp_lift]⟩)
  -- `η_Y ⊗ η_Y = η_{Y ⊗ Y} ≫ e`, and then (1) applies to the mono `Δ_Y`
  rw [← reflUnit_comp_lift, Subobject.pullback_comp, he]
  exact pullback_reflUnit_mk_reflMap hP _

/-- Equation (2) with the stock join: `(η_Y ⊗ η_Y)^* Δ_{LY} = Δ_Y ⊔ P_{Y ⊗ Y}`. -/
theorem pullback_tensorHom_reflUnit_diag_eq_sup [HasImages C] (Y : C) :
    haveI := mono_snd hP (Y ⊗ Y)
    (Subobject.pullback (reflUnit (P := P) Y ⊗ₘ reflUnit Y)).obj
        (Subobject.mk (lift (𝟙 (reflObj (P := P) Y)) (𝟙 _))) =
      Subobject.mk (lift (𝟙 Y) (𝟙 Y)) ⊔ Subobject.mk (snd P (Y ⊗ Y)) := by
  rw [pullback_tensorHom_reflUnit_diag hP Y, union_eq_sup]

/-! ### Equalizers -/

/-- **The equalizer comparison over `L X`**: as subobjects of `L X`,
`L (Eq(f, g)) = Eq(L f, L g)`.  Both have restriction `E ∨ P_X` along `η_X` and the top
subobject along `s_X`. -/
theorem mk_reflMap_equalizer_ι {X Y : C} (f g : X ⟶ Y) :
    haveI := mono_reflMap hP (equalizer.ι f g)
    Subobject.mk (reflMap (P := P) (equalizer.ι f g)) =
      Subobject.mk (equalizer.ι (reflMap (P := P) f) (reflMap g)) := by
  have := mono_reflMap hP (equalizer.ι f g)
  have := mono_snd hP X
  have := mono_snd hP (Y ⊗ Y)
  apply subobject_ext_of_pullback_eq
  · -- along `η_X`: the left side is `E ∨ P_X` by (1); for the right side, write
    -- `F = (lift (L f) (L g))^* Δ_{LY}` and `η_X ≫ lift (L f) (L g) = lift f g ≫ (η_Y ⊗ η_Y)`
    rw [pullback_reflUnit_mk_reflMap hP,
      ← Subobject.pullback_obj_mk (LeftExact.isPullback_equalizer_diag (reflMap f) (reflMap g)),
      ← Subobject.pullback_comp]
    have hη : reflUnit X ≫ lift (reflMap (P := P) f) (reflMap g) =
        lift f g ≫ (reflUnit Y ⊗ₘ reflUnit Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, reflUnit_reflMap, Category.assoc, tensorHom_fst,
          lift_fst_assoc]
      · rw [Category.assoc, lift_snd, reflUnit_reflMap, Category.assoc, tensorHom_snd,
          lift_snd_assoc]
    -- then use (2), stability of unions, `(lift f g)^* Δ_Y = E` and `(lift f g)^* P_{Y⊗Y} = P_X`
    rw [hη, Subobject.pullback_comp, pullback_tensorHom_reflUnit_diag hP, pullback_union,
      Subobject.pullback_obj_mk (LeftExact.isPullback_equalizer_diag f g),
      Subobject.pullback_obj_mk (isPullback_whiskerLeft_snd (lift f g))]
  · -- along `s_X`: the left side is `⊤` by (1); `s_X` factors through `F`, as
    -- `s_X ≫ L f = s_Y = s_X ≫ L g`
    rw [pullback_reflSect_mk_reflMap hP]
    have hs : reflSect X ≫ reflMap (P := P) f = reflSect X ≫ reflMap g := by
      rw [reflSect_reflMap, reflSect_reflMap]
    rw [← equalizer.lift_ι (reflSect X) hs, Subobject.pullback_comp, Subobject.pullback_self,
      Subobject.pullback_top]

/-- The reflected equalizer fork `(L E, L e)` is an equalizer of `(L f, L g)` in `C`: it is
isomorphic to the chosen equalizer fork, by `mk_reflMap_equalizer_ι`. -/
noncomputable def isLimitForkReflMap {X Y : C} (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (reflMap (P := P) (equalizer.ι f g))
      (by rw [← reflMap_comp, equalizer.condition, reflMap_comp]) :
        Fork (reflMap (P := P) f) (reflMap g)) :=
  haveI := mono_reflMap hP (equalizer.ι f g)
  (equalizerIsEqualizer (reflMap f) (reflMap g)).ofIsoLimit
    (Fork.ext (Subobject.isoOfMkEqMk _ _ (mk_reflMap_equalizer_ι hP f g)).symm
      (by simp only [Fork.ofι_pt, Iso.symm_hom, Subobject.isoOfMkEqMk_inv, Fork.ι_ofι,
        Subobject.ofMkLEMk_comp]))

/-- **The closed reflector preserves equalizers.** -/
theorem preservesEqualizers_reflector :
    PreservesLimitsOfShape WalkingParallelPair (closedReflector hP) := by
  -- it suffices to treat the diagrams `parallelPair f g`
  have key : ∀ {X Y : C} (f g : X ⟶ Y), PreservesLimit (parallelPair f g) (closedReflector hP) := by
    intro X Y f g
    -- the image of the equalizer fork is a limit in `ClosedComplement P`: its image under the
    -- fully faithful inclusion is (definitionally) the limit fork `isLimitForkReflMap`
    have hD := isLimitOfIsLimitForkMap (closedObj P).ι
      (h := (closedReflector hP).map (equalizer.ι f g)) (f := (closedReflector hP).map f)
      (g := (closedReflector hP).map g)
      (by simp only [← Functor.map_comp]; rw [equalizer.condition])
      (isLimitForkReflMap hP f g)
    exact preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g)
      ((isLimitMapConeForkEquiv _ _).symm hD)
  exact ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoParallelPair K).symm⟩

/-! ### Finite limits -/

/-- **Left exactness of the closed reflection.** For a subterminal `P` of an elementary topos
(with both inputs),
the reflector `L : C ⥤ ClosedComplement P`, `X ↦ X ⨿_{P ⊗ X} P`, preserves finite limits. -/
theorem preservesFiniteLimits_reflector : PreservesFiniteLimits (closedReflector hP) := by
  have := preservesFiniteProducts_reflector hP
  have := preservesEqualizers_reflector hP
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (closedReflector hP)

end ClosedSubtopos

end ElementaryToposes
