import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

open CategoryTheory CategoryTheory.Limits

namespace ToposPort

universe v u
variable {C : Type u} [Category.{v} C]

/-- A morphism is complemented when it is one leg of an actual binary coproduct. -/
def IsComplementedInclusion {A B : C} (m : A ⟶ B) : Prop :=
  ∃ (N : C) (n : N ⟶ B), Nonempty (IsColimit (BinaryCofan.mk m n))

end ToposPort
