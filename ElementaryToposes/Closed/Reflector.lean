/-
The closed reflection.

Let `P` be a subterminal object of a cartesian closed category with pushouts.  For every `X`,
the pushout `L X = X ⨿_{P ⊗ X} P` of the two projections `snd P X : P ⊗ X ⟶ X` and
`fst P X : P ⊗ X ⟶ P` is closed, and the coprojection `η_X = pushout.inl : X ⟶ L X` is a
reflection of `X` into the closed objects.  This gives a left adjoint `closedReflector hP` to the
inclusion of the full subcategory of closed objects, whose composite with the inclusion has value
`X ⨿_{P ⊗ X} P` on `X` and unit the coprojection out of `X`.

Hypotheses: `[HasPushouts C]` (supplied in an elementary topos by the input
`HasFiniteColimits C`) and cartesian closure of `C` (so that `P ⊗ -` preserves pushouts).
No further topos assumption is used, and `P` need not be complemented.

Proof sketch.  `P ⊗ -` preserves the pushout (it is a left adjoint); with
`P ⊗ P ≅ P` the new pushout glues an identity on `P ⊗ X` along `P ⊗ X ⟶ P`, so
`P ⊗ L X ⟶ P` is invertible with inverse `⟨𝟙, s_X⟩`.  For closed `Z`, a map `X ⟶ Z` extends by
the unique map `P ⟶ Z`; the two composites from `P ⊗ X` agree by uniqueness.

Reference: Johnstone, *Elephant* A4.5.3; Faul–Manuell–Siqueira, *Artin glueings of toposes as
adjoint split extensions*, §2.2.
-/
import ElementaryToposes.Closed.Objects
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Adjunction.Limits

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasPushouts C]

namespace ClosedSubtopos

variable {P : C} (hP : IsSubterminal P)

/-- The underlying object of the reflection: `X ⨿_{P ⊗ X} P`. -/
noncomputable abbrev reflObj (X : C) : C := pushout (snd P X) (fst P X)

/-- The unit `η_X : X ⟶ X ⨿_{P ⊗ X} P`, the coprojection out of `X`. -/
noncomputable abbrev reflUnit (X : C) : X ⟶ reflObj (P := P) X := pushout.inl _ _

/-- The second coprojection `s_X : P ⟶ X ⨿_{P ⊗ X} P`. -/
noncomputable abbrev reflSect (X : C) : P ⟶ reflObj (P := P) X := pushout.inr _ _

/-- The action of the reflection on morphisms: the map of pushouts induced by `f`, characterized
by `η_Y ∘ f` on `X` and `s_Y` on `P`. -/
noncomputable def reflMap {X Y : C} (f : X ⟶ Y) : reflObj (P := P) X ⟶ reflObj (P := P) Y :=
  pushout.desc (f ≫ reflUnit Y) (reflSect Y) (by
    rw [← Category.assoc, ← whiskerLeft_snd P f, Category.assoc, pushout.condition,
      ← Category.assoc, whiskerLeft_fst])

omit [MonoidalClosed C] in
@[reassoc (attr := simp)]
theorem reflUnit_reflMap {X Y : C} (f : X ⟶ Y) :
    reflUnit X ≫ reflMap (P := P) f = f ≫ reflUnit Y :=
  pushout.inl_desc _ _ _

omit [MonoidalClosed C] in
@[reassoc (attr := simp)]
theorem reflSect_reflMap {X Y : C} (f : X ⟶ Y) :
    reflSect X ≫ reflMap (P := P) f = reflSect Y :=
  pushout.inr_desc _ _ _

omit [MonoidalClosed C] in
/-- The defining pushout square of `L X = X ⨿_{P ⊗ X} P`. -/
theorem isPushout_reflObj (X : C) :
    IsPushout (snd P X) (fst P X) (reflUnit (P := P) X) (reflSect X) :=
  IsPushout.of_hasPushout _ _

omit [MonoidalClosed C] in
/-- Functoriality of `reflMap` on composites: both sides are `η_Z ∘ f ∘ g` on `X` and `s_Z` on
`P`. -/
theorem reflMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    reflMap (P := P) (f ≫ g) = reflMap f ≫ reflMap g := by
  apply pushout.hom_ext
  · simp only [reflUnit_reflMap, Category.assoc, reflUnit_reflMap_assoc]
  · simp only [reflSect_reflMap, reflSect_reflMap_assoc]

omit [MonoidalClosed C] in
/-- Functoriality of `reflMap` on identities. -/
theorem reflMap_id (X : C) : reflMap (P := P) (𝟙 X) = 𝟙 _ := by
  apply pushout.hom_ext
  · simp only [reflUnit_reflMap, Category.id_comp, Category.comp_id]
  · simp only [reflSect_reflMap, Category.comp_id]

/-- `P ⊗ -` carries the defining pushout of `reflObj X` to a pushout: it is a left adjoint (to
`ihom P`), hence preserves colimits. -/
theorem isPushout_whiskerLeft_reflObj (X : C) :
    IsPushout (P ◁ snd P X) (P ◁ fst P X) (P ◁ reflUnit (P := P) X)
      (P ◁ reflSect (P := P) X) :=
  (IsPushout.of_hasPushout (snd P X) (fst P X)).map (tensorLeft P)

include hP in
/-- The key identity on `P ⊗ reflObj X`: the second projection factors as the first projection
followed by `s_X`.  Both sides are checked on the two legs of the pushout
`P ⊗ reflObj X = (P ⊗ X) ⨿_{P ⊗ (P ⊗ X)} (P ⊗ P)`: on `P ⊗ X` this is the gluing equation of
the pushout, on `P ⊗ P` it is the equality of the two projections, as `P` is subterminal. -/
theorem fst_reflSect (X : C) :
    fst P (reflObj (P := P) X) ≫ reflSect X = snd P (reflObj (P := P) X) := by
  apply (isPushout_whiskerLeft_reflObj X).hom_ext
  · -- leg `P ◁ η_X`: reduces to `fst P X ≫ s_X = snd P X ≫ η_X`
    rw [whiskerLeft_fst_assoc, whiskerLeft_snd]
    exact pushout.condition.symm
  · -- leg `P ◁ s_X`: reduces to `fst P P ≫ s_X = snd P P ≫ s_X`
    rw [whiskerLeft_fst_assoc, whiskerLeft_snd, hP (fst P P) (snd P P)]

include hP in
/-- The pushout `X ⨿_{P ⊗ X} P` is closed. -/
theorem closedObj_reflObj (X : C) : closedObj P (reflObj (P := P) X) := by
  -- the inverse of `fst P (reflObj X)` is `⟨𝟙 P, s_X⟩ : P ⟶ P ⊗ reflObj X`
  show IsIso (fst P (reflObj (P := P) X))
  refine ⟨⟨lift (𝟙 P) (reflSect X), ?_, lift_fst _ _⟩⟩
  ext
  · simp
  · simp [fst_reflSect hP X]

/-- **The closed reflector** `L : C ⥤ ClosedComplement P`, `X ↦ X ⨿_{P ⊗ X} P`. -/
noncomputable def closedReflector : C ⥤ ClosedComplement P where
  obj X := ⟨reflObj X, closedObj_reflObj hP X⟩
  map f := ObjectProperty.homMk (reflMap f)
  map_id X := by
    ext <;> simp
  map_comp f g := by
    ext <;> simp

/-- The composite of the reflector with the inclusion has value `X ⨿_{P ⊗ X} P` on `X`. -/
theorem reflector_obj_obj (X : C) :
    ((closedReflector hP).obj X).obj = pushout (snd P X) (fst P X) := rfl

theorem reflector_map_hom {X Y : C} (f : X ⟶ Y) :
    ((closedReflector hP).map f).hom = reflMap f := rfl

/-- The extension of `x : X ⟶ Z` into a closed `Z` along `η_X`: it is `x` on `X` and the unique
map `P ⟶ Z` on `P`; the two composites from `P ⊗ X` agree since `P ⊗ X` lies over `P`. -/
noncomputable def reflDesc {X Z : C} (hZ : closedObj P Z) (x : X ⟶ Z) :
    reflObj (P := P) X ⟶ Z :=
  pushout.desc x (closedObj.lift hZ (𝟙 P)) (closedObj.hom_ext hZ (fst P X) _ _)

omit [MonoidalClosed C] in
@[reassoc (attr := simp)]
theorem reflUnit_reflDesc {X Z : C} (hZ : closedObj P Z) (x : X ⟶ Z) :
    reflUnit X ≫ reflDesc hZ x = x :=
  pushout.inl_desc _ _ _

omit [MonoidalClosed C] in
/-- Maps from `reflObj X` to a closed object are determined by their restriction along `η_X`:
on the other leg `P` they agree since `P` lies over `P` (via `𝟙 P`). -/
theorem reflObj_hom_ext {X Z : C} (hZ : closedObj P Z) {f g : reflObj (P := P) X ⟶ Z}
    (h : reflUnit X ≫ f = reflUnit X ≫ g) : f = g :=
  pushout.hom_ext h (closedObj.hom_ext hZ (𝟙 P) _ _)

/-- **The closed reflection** `L ⊣ i`.  The hom-set bijection
`(L X ⟶ Z) ≃ (X ⟶ Z)` is restriction along `η_X`, with inverse the extension `reflDesc`. -/
noncomputable def reflectorAdj : closedReflector hP ⊣ (closedObj P).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Z =>
        { toFun := fun φ => reflUnit X ≫ φ.hom
          invFun := fun x => ObjectProperty.homMk (reflDesc Z.property x)
          left_inv := fun φ => by
            ext
            exact reflObj_hom_ext Z.property (reflUnit_reflDesc _ _)
          right_inv := fun x => reflUnit_reflDesc _ _ }
      homEquiv_naturality_left_symm := fun {X' X Z} f g => by
        ext
        -- unfold the bijection and the functor on morphisms (definitionally)
        change reflDesc Z.property (f ≫ g) = reflMap f ≫ reflDesc Z.property g
        -- both sides restrict along `η_{X'}` to `f ≫ g`
        apply reflObj_hom_ext Z.property
        rw [reflUnit_reflDesc, reflUnit_reflMap_assoc, reflUnit_reflDesc]
      homEquiv_naturality_right := fun {X Z Z'} f g =>
        -- `(f ≫ g).hom = f.hom ≫ g.hom` definitionally
        (Category.assoc _ _ _).symm }

/-- The unit of the closed reflection is the coprojection out of `X`. -/
theorem reflectorAdj_unit_app (X : C) :
    (reflectorAdj hP).unit.app X = reflUnit X :=
  -- by construction the unit is the image of `𝟙 (L X)` under the bijection, i.e. `η_X ≫ 𝟙`
  Category.comp_id _

/-- The closed reflection as a stock `Reflective` structure on the inclusion. -/
@[instance_reducible]
noncomputable def closedReflective : Reflective (closedObj P).ι where
  L := closedReflector hP
  adj := reflectorAdj hP

end ClosedSubtopos

end ElementaryToposes
