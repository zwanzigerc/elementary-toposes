/-
Boundary cases of the closed complement.

* For `P` initial (the empty open), every object is closed, the unit `η_X : X ⟶ L X` is an
  isomorphism and `Ω_{≥p} ↪ Ω` is an isomorphism.
* For `P` terminal (the whole topos as open), the closed objects are exactly the terminal
  objects, `L X` is terminal and `Ω_{≥p}` is terminal.

These specialize both the direction of the truth-value inequality and the two pushout legs.
-/
import ElementaryToposes.Closed.Classifier
import ElementaryToposes.Closed.Reflector

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace ClosedSubtopos

section Initial

variable [MonoidalClosed C] {P : C} (hP0 : IsInitial P)

include hP0

/-- In a cartesian closed category an initial object is subterminal (it is strict). -/
theorem isSubterminal_of_isInitial : IsSubterminal P := fun Z f g => by
  have : IsIso f := strict_initial hP0 f
  exact (IsInitial.ofIso hP0 (asIso f).symm).hom_ext f g

/-- For `P` initial, every object is closed. -/
theorem closedObj_of_isInitial (X : C) : closedObj P X :=
  strict_initial hP0 (fst P X)

/-- For `P` initial, the unit `η_X : X ⟶ X ⨿_{P ⊗ X} P` is an isomorphism: `L X ≅ X`. -/
theorem isIso_reflUnit_of_isInitial [HasPushouts C] (X : C) :
    IsIso (reflUnit (P := P) X) := by
  have : IsIso (fst P X) := closedObj_of_isInitial hP0 X
  exact (IsPushout.of_hasPushout (snd P X) (fst P X)).isIso_inl_of_isIso

end Initial

section Terminal

variable {P : C} (hP1 : IsTerminal P)

include hP1

/-- For `P` terminal, the closed objects are exactly the terminal objects. -/
theorem closedObj_iff_isTerminal_of_isTerminal (X : C) :
    closedObj P X ↔ Nonempty (IsTerminal X) := by
  constructor
  · intro hX
    exact ⟨IsTerminal.ofUniqueHom (fun T => closedObj.lift hX (hP1.from T))
      (fun T x => closedObj.hom_ext hX (hP1.from T) _ _)⟩
  · rintro ⟨hX⟩
    rw [closedObj_iff]
    intro T _
    exact ⟨⟨⟨hX.from T⟩, fun x => hX.hom_ext _ _⟩⟩

/-- For `P` terminal, the reflection `X ⨿_{P ⊗ X} P` of any object is terminal. -/
theorem isTerminal_reflObj_of_isTerminal [MonoidalClosed C] [HasPushouts C] (X : C) :
    Nonempty (IsTerminal (reflObj (P := P) X)) :=
  (closedObj_iff_isTerminal_of_isTerminal hP1 _).mp
    (closedObj_reflObj (isSubterminal_of_isTerminal hP1) X)

end Terminal

section Classifier

variable [HasFiniteLimits C] (𝒞 : Subobject.Classifier C)

/-- For `P` initial, `Ω_{≥p} ↪ Ω` is an isomorphism: every truth value lies above `p = false`. -/
theorem isIso_OmegaGe_ι_of_isInitial [MonoidalClosed C] {P : C} (hP0 : IsInitial P)
    (hP : IsSubterminal P) : IsIso (OmegaGe.ι 𝒞 hP) := by
  obtain ⟨ψ, hψ⟩ := (factors_OmegaGe_iff 𝒞 hP (𝟙 𝒞.Ω)).mpr (by
    -- `P ⊗ Ω` is initial, so the subobject it represents is below everything.
    have := mono_snd hP 𝒞.Ω
    have : IsIso (fst P 𝒞.Ω) := closedObj_of_isInitial hP0 𝒞.Ω
    have : IsInitial (P ⊗ 𝒞.Ω) :=
      IsInitial.ofIso hP0 (asIso (fst P 𝒞.Ω)).symm
    exact Subobject.mk_le_of_comm (this.to _) (this.hom_ext _ _))
  have : IsSplitEpi (OmegaGe.ι 𝒞 hP) := IsSplitEpi.mk' ⟨ψ, hψ⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- For `P` terminal, `Ω_{≥p}` is terminal: the only truth value above `p = true` is `true`. -/
theorem isTerminal_OmegaGe_of_isTerminal {P : C} (hP1 : IsTerminal P) (hP : IsSubterminal P) :
    Nonempty (IsTerminal (OmegaGe 𝒞 hP)) :=
  (closedObj_iff_isTerminal_of_isTerminal hP1 _).mp (closedObj_OmegaGe 𝒞 hP)

end Classifier

end ClosedSubtopos

end ElementaryToposes
