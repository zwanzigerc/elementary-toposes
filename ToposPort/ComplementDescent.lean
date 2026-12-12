/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Updated in 2026 to use the general coproduct-summand definition.
-/
import ToposPort.UniversalCoproducts
import ToposPort.Heyting
import ToposPort.ComplementedInclusion
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Subobject.Limits

/-! # Complemented subobjects and descent along epimorphisms -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
open ToposPort.ClassifierLogic

universe u v

namespace ToposPort

variable {C : Type u} [Category.{v} C] [HasSubobjectClassifier C]

/-- Pullback along an epimorphism reflects equality of subobjects. -/
theorem subobject_pullback_injective_of_epi [HasFiniteLimits C] {X Y : C} (e : X ⟶ Y) [Epi e] :
    Function.Injective (Subobject.pullback e).obj := by
  intro P Q h
  apply classify_injective
  apply (cancel_epi e).mp
  simpa only [← classify_pullback] using congrArg classify h

section Descent

variable [Regular C]

/-- The image of the top subobject along an epi is top. -/
theorem subobject_exists_top_of_epi {X Y : C} (e : X ⟶ Y) [Epi e] :
    (Subobject.exists e).obj ⊤ = ⊤ := by
  apply subobject_pullback_injective_of_epi e
  rw [Subobject.pullback_top]
  apply top_unique
  exact Subobject.le_pullback_exists e ⊤

/-- Pulling back a subobject along an epi and then taking its image recovers it. -/
theorem subobject_exists_pullback_of_epi {X Y : C} (e : X ⟶ Y) [Epi e]
    (P : Subobject Y) : (Subobject.exists e).obj ((Subobject.pullback e).obj P) = P := by
  simpa [subobject_exists_top_of_epi e] using
    Regular.exists_inf_pullback_eq_exists_inf e (⊤ : Subobject X) P

variable [HasInitial C] [InitialMonoClass C]

omit [HasSubobjectClassifier C] in
lemma subobject_exists_bot {X Y : C} (e : X ⟶ Y) :
    (Subobject.exists e).obj ⊥ = ⊥ := by
  apply bot_unique
  exact (Subobject.existsPullbackAdj e).gc _ _ |>.mpr bot_le

variable [HasBinaryCoproducts C]

/-- A complement visible after an epimorphic cover descends: its image is a
complement downstairs. This proves descent on the actual categorical subobjects. -/
theorem isCompl_exists_of_epi {X Y : C} (e : X ⟶ Y) [Epi e]
    (P : Subobject Y) (R : Subobject X)
    (h : IsCompl ((Subobject.pullback e).obj P) R) :
    IsCompl P ((Subobject.exists e).obj R) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rw [inf_comm, ← Regular.exists_inf_pullback_eq_exists_inf,
      inf_comm R, h.inf_eq_bot, subobject_exists_bot]
  · rw [← subobject_exists_pullback_of_epi e P,
      ← (Subobject.existsPullbackAdj e).gc.l_sup, h.sup_eq_top,
      subobject_exists_top_of_epi]

/-- Being complemented is local for epimorphic covers. -/
theorem isComplemented_of_pullback_epi {X Y : C} (e : X ⟶ Y) [Epi e]
    (P : Subobject Y) (h : IsComplemented ((Subobject.pullback e).obj P)) :
    IsComplemented P := by
  obtain ⟨R, hR⟩ := h
  exact ⟨_, isCompl_exists_of_epi e P R hR⟩

end Descent

section Coproduct

variable [HasFiniteLimits C] [FinitaryExtensive C] [HasImages C]

/-- Disjoint subobjects have an initial intersection object. -/
def isInitial_pullback_of_disjoint (B : C) (P Q : Subobject B)
    (h : Disjoint P Q) : IsInitial (pullback P.arrow Q.arrow) := by
  have hi : IsInitial ((P ⊓ Q : Subobject B) : C) := by
    rw [h.eq_bot]
    exact initialIsInitial.ofIso Subobject.botCoeIsoInitial.symm
  exact hi.ofIso (Subobject.inf_isPullback P Q).isoPullback

omit [HasSubobjectClassifier C] [HasImages C] in
/-- The coproduct map of two monomorphisms with initial intersection is monic. -/
theorem mono_coprod_desc_of_isPullback_initial {A B Z : C}
    (a : A ⟶ Z) (b : B ⟶ Z) [Mono a] [Mono b]
    (h : IsPullback (initial.to A) (initial.to B) a b) :
    Mono (coprod.desc a b) := by
  let X : WalkingPair → C := fun i => WalkingPair.casesOn i A B
  let f : ∀ i, X i ⟶ Z := fun i => WalkingPair.casesOn i a b
  have hk := FinitaryPreExtensive.isPullback_sigmaDesc f f
  have hf : Sigma.desc f = coprod.desc a b := by
    apply coprod.hom_ext
    · exact (Sigma.ι_comp_desc f WalkingPair.left).trans (by simp [f])
    · exact (Sigma.ι_comp_desc f WalkingPair.right).trans (by simp [f])
  rw [← hf]
  apply IsKernelPair.mono_of_eq_fst_snd hk
  apply Sigma.hom_ext
  intro p
  simp only [Sigma.ι_comp_desc]
  rcases p with ⟨i,j⟩
  cases i <;> cases j
  · congr 1
    exact (cancel_mono a).mp pullback.condition
  · exact (initialIsInitial.ofIso h.isoPullback).hom_ext _ _
  · exact (initialIsInitial.ofIso h.flip.isoPullback).hom_ext _ _
  · congr 1
    exact (cancel_mono b).mp pullback.condition

omit [HasSubobjectClassifier C] [HasImages C] in
/-- The coproduct map of disjoint subobjects is monic. -/
theorem mono_coprod_desc_of_disjoint {B : C} (P Q : Subobject B)
    (h : Disjoint P Q) : Mono (coprod.desc P.arrow Q.arrow) := by
  have hi := isInitial_pullback_of_disjoint B P Q h
  apply mono_coprod_desc_of_isPullback_initial
  exact (IsPullback.of_hasPullback P.arrow Q.arrow).of_iso
    (hi.uniqueUpToIso initialIsInitial) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (hi.hom_ext _ _) (hi.hom_ext _ _) (by simp) (by simp)

omit [HasSubobjectClassifier C] in
/-- Subobjects whose join is top form a jointly epic pair. -/
theorem epi_coprod_desc_of_sup_eq_top {B : C} (P Q : Subobject B)
    (h : P ⊔ Q = ⊤) : Epi (coprod.desc P.arrow Q.arrow) := by
  constructor
  intro Z f g hh
  have hp : P ≤ equalizerSubobject f g := Subobject.le_of_factors
    (equalizerSubobject_factors f g P.arrow (by
      simpa using congrArg (fun k => coprod.inl ≫ k) hh))
  have hq : Q ≤ equalizerSubobject f g := Subobject.le_of_factors
    (equalizerSubobject_factors f g Q.arrow (by
      simpa using congrArg (fun k => coprod.inr ≫ k) hh))
  have ht : (⊤ : Subobject B) ≤ equalizerSubobject f g := by
    rw [← h]
    exact sup_le hp hq
  simpa using (equalizerSubobject_factors_iff f g (𝟙 B)).mp
    (Subobject.factors_of_le (𝟙 B) ht (Subobject.top_factors _))

/-- An order-theoretic complement supplies a genuine binary coproduct decomposition. -/
def isColimit_of_isCompl {B : C} (P Q : Subobject B) (h : IsCompl P Q) :
    IsColimit (BinaryCofan.mk P.arrow Q.arrow) := by
  have : Mono (coprod.desc P.arrow Q.arrow) := mono_coprod_desc_of_disjoint P Q h.disjoint
  have : Epi (coprod.desc P.arrow Q.arrow) := epi_coprod_desc_of_sup_eq_top P Q h.sup_eq_top
  have : IsIso (coprod.desc P.arrow Q.arrow) := isIso_of_mono_of_epi _
  have he : (coprodIsCoprod (P : C) (Q : C)).desc (BinaryCofan.mk P.arrow Q.arrow) =
      coprod.desc P.arrow Q.arrow := by
    apply coprod.hom_ext <;> simp [coprodIsCoprod]
  exact @IsColimit.ofPointIso _ _ _ _ _ _ _ (coprodIsCoprod (P : C) (Q : C))
    (by rw [he]; infer_instance)

/-- Complemented categorical subobjects are complemented inclusions. -/
theorem isComplementedInclusion_of_isComplemented {B : C} (P : Subobject B)
    (h : IsComplemented P) : IsComplementedInclusion P.arrow := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨(Q : C), Q.arrow, ⟨isColimit_of_isCompl P Q hQ⟩⟩

/-- The complemented-subobject criterion applies to the original monomorphism,
without replacing its domain by a chosen representative of its subobject. -/
theorem isComplementedInclusion_of_isComplemented_mk {Q B : C} (m : Q ⟶ B) [Mono m]
    (h : IsComplemented (Subobject.mk m)) : IsComplementedInclusion m := by
  obtain ⟨N, n, ⟨hc⟩⟩ := isComplementedInclusion_of_isComplemented (Subobject.mk m) h
  refine ⟨N, n, ⟨?_⟩⟩
  simpa only [BinaryCofan.mk_inl, BinaryCofan.mk_inr, Subobject.underlyingIso_arrow] using
    BinaryCofan.isColimitCompLeftIso (BinaryCofan.mk (Subobject.mk m).arrow n)
      (Subobject.underlyingIso m).inv hc

end Coproduct

end ToposPort
