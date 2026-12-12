/-
A small general categorical result, independent of any topos structure.

In any category, an equalizer of a pair `f g : X ⟶ Y` which has a common retraction
`r : Y ⟶ X` (`f ≫ r = 𝟙 X = g ≫ r`, i.e. a coreflexive pair) is also a pullback of that pair,
with both legs equal to the equalizer inclusion.  Dually (proved by passing to the opposite
category), a coequalizer of a reflexive pair is a pushout of that pair.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers

namespace ElementaryToposes

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C]

section Equalizer

variable {X Y : C} {f g : X ⟶ Y}

/-- If `f` and `g` have a common retraction, then any two maps `a b` with `a ≫ f = b ≫ g`
are equal. -/
theorem eq_of_comp_eq_of_retraction (r : Y ⟶ X) (hf : f ≫ r = 𝟙 X) (hg : g ≫ r = 𝟙 X)
    {W : C} {a b : W ⟶ X} (h : a ≫ f = b ≫ g) : a = b :=
  calc a = a ≫ f ≫ r := by rw [hf, Category.comp_id]
    _ = b ≫ g ≫ r := by rw [← Category.assoc, h, Category.assoc]
    _ = b := by rw [hg, Category.comp_id]

/-- An equalizer of a pair with a common retraction is a pullback of the pair, with both legs
the equalizer inclusion. -/
theorem isPullback_of_isLimit_fork_of_retraction (r : Y ⟶ X) (hf : f ≫ r = 𝟙 X)
    (hg : g ≫ r = 𝟙 X) {c : Fork f g} (hc : IsLimit c) :
    IsPullback c.ι c.ι f g := by
  have key : ∀ s : PullbackCone f g, s.fst = s.snd := fun s =>
    eq_of_comp_eq_of_retraction r hf hg s.condition
  refine ⟨⟨c.condition⟩, ⟨PullbackCone.IsLimit.mk c.condition
    (fun s => Fork.IsLimit.lift hc s.fst (by rw [s.condition, key s]))
    (fun s => Fork.IsLimit.lift_ι' hc _ _) (fun s => by rw [Fork.IsLimit.lift_ι' hc, key s])
    (fun s m h₁ _ => Fork.IsLimit.hom_ext hc (by rw [h₁, Fork.IsLimit.lift_ι' hc]))⟩⟩

/-- Variant of `isPullback_of_isLimit_fork_of_retraction` for a coreflexive pair. -/
theorem isPullback_of_isLimit_fork [IsCoreflexivePair f g] {c : Fork f g} (hc : IsLimit c) :
    IsPullback c.ι c.ι f g := by
  obtain ⟨r, hf, hg⟩ := IsCoreflexivePair.common_retraction f g
  exact isPullback_of_isLimit_fork_of_retraction r hf hg hc

end Equalizer

section Coequalizer

variable {X Y : C} {f g : X ⟶ Y}

/-- Dual statement, obtained from `isPullback_of_isLimit_fork_of_retraction` in `Cᵒᵖ`:
a coequalizer of a pair with a common section is a pushout of the pair, with both legs the
coequalizer projection. -/
theorem isPushout_of_isColimit_cofork_of_section (s : Y ⟶ X) (hf : s ≫ f = 𝟙 Y)
    (hg : s ≫ g = 𝟙 Y) {c : Cofork f g} (hc : IsColimit c) :
    IsPushout f g c.π c.π := by
  have h := isPullback_of_isLimit_fork_of_retraction (C := Cᵒᵖ) (f := f.op) (g := g.op) s.op
    (by rw [← op_comp, hf, op_id]) (by rw [← op_comp, hg, op_id])
    (Cofork.isColimitEquivIsLimitOp c hc)
  rw [Cofork.op_ι] at h
  exact h.flip.unop

/-- Variant of `isPushout_of_isColimit_cofork_of_section` for a reflexive pair. -/
theorem isPushout_of_isColimit_cofork [IsReflexivePair f g] {c : Cofork f g}
    (hc : IsColimit c) : IsPushout f g c.π c.π := by
  obtain ⟨s, hf, hg⟩ := IsReflexivePair.common_section f g
  exact isPushout_of_isColimit_cofork_of_section s hf hg hc

end Coequalizer

end ElementaryToposes
