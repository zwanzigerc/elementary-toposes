import ToposPort.Elementary
import Mathlib.CategoryTheory.Subobject.Lattice

/-! # Universal quantification and stable unions of subobjects

A right adjoint to a slice pullback functor restricts to monomorphisms and thus
to the actual subobject posets. In particular, pullback preserves binary unions.
-/

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
universe v u
namespace ToposPort
variable {C : Type u} [Category.{v} C]

/-- Right adjoints between slice categories carry subterminal slice objects to
subterminal slice objects, that is, underlying monomorphisms to monomorphisms. -/
lemma rightAdjoint_slice_mono {X Y : C} {F : Over Y ⥤ Over X} {G : Over X ⥤ Over Y}
    (adj : F ⊣ G) (m : MonoOver X) : Mono (G.obj m.obj).hom := by
  constructor
  intro Z f g h
  let Q : Over Y := Over.mk (f ≫ (G.obj m.obj).hom)
  let a : Q ⟶ G.obj m.obj := Over.homMk f
  let b : Q ⟶ G.obj m.obj := Over.homMk g h.symm
  have hab : a = b := by
    apply (adj.homEquiv Q m.obj).symm.injective
    apply Over.OverMorphism.ext
    apply (cancel_mono m.arrow).1
    rw [Over.w, Over.w]
  exact congrArg Over.Hom.left hab

variable [HasPullbacks C] {X Y : C} (f : X ⟶ Y) [(Over.pullback f).IsLeftAdjoint]

/-- Universal quantification on monomorphisms, induced by the slice right adjoint. -/
def monoOverForall : MonoOver X ⥤ MonoOver Y :=
  MonoOver.lift (Over.pullback f).rightAdjoint
    (rightAdjoint_slice_mono (Adjunction.ofIsLeftAdjoint (Over.pullback f)))

/-- The slice adjunction restricts to monomorphisms. -/
def monoOverPullbackForallAdj : MonoOver.pullback f ⊣ monoOverForall f :=
  (Adjunction.ofIsLeftAdjoint (Over.pullback f)).restrictFullyFaithful
    (MonoOver.fullyFaithfulForget Y) (MonoOver.fullyFaithfulForget X)
    (Iso.refl _) (Iso.refl _)

/-- Universal quantification on the subobject poset. -/
def subobjectForall : Subobject X ⥤ Subobject Y := Subobject.lower (monoOverForall f)

/-- Inverse image has a right adjoint on subobjects. -/
def subobjectPullbackForallAdj : Subobject.pullback f ⊣ subobjectForall f :=
  Subobject.lowerAdjunction (monoOverPullbackForallAdj f)

/-- Pullback preserves binary unions whenever its slice functor has a right adjoint. -/
theorem subobject_pullback_sup [HasImages C] [HasBinaryCoproducts C]
    (S T : Subobject Y) :
    (Subobject.pullback f).obj (S ⊔ T) =
      (Subobject.pullback f).obj S ⊔ (Subobject.pullback f).obj T :=
  (subobjectPullbackForallAdj f).gc.l_sup

end ToposPort
