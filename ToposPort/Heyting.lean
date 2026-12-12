import ToposPort.ClassifierLogic
import Mathlib.Order.Heyting.Basic

/-! # Heyting structure on the actual subobject lattices

Implication was constructed internally from the subobject classifier. This file
packages its proved adjunction into mathlib's order-theoretic interface.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ToposPort.ClassifierLogic

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [HasSubobjectClassifier C] [HasImages C] [HasBinaryCoproducts C]

/-- Every lattice of subobjects has its classifier-defined relative pseudocomplements. -/
@[instance_reducible]
def subobjectGeneralizedHeytingAlgebra (B : C) : GeneralizedHeytingAlgebra (Subobject B) where
  toLattice := inferInstanceAs (Lattice (Subobject B))
  toOrderTop := inferInstanceAs (OrderTop (Subobject B))
  himp := implication
  le_himp_iff := le_implication_iff

/-- With initial subobjects, this is a full Heyting algebra. -/
@[instance_reducible]
def subobjectHeytingAlgebra [HasInitial C] [InitialMonoClass C] (B : C) :
    HeytingAlgebra (Subobject B) where
  toGeneralizedHeytingAlgebra := subobjectGeneralizedHeytingAlgebra B
  toOrderBot := inferInstanceAs (OrderBot (Subobject B))
  compl P := implication P ⊥
  himp_bot _ := rfl

end ToposPort
