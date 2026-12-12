import ToposPort.ElementaryResults
import ElementaryToposes.Main

open CategoryTheory CategoryTheory.Limits

universe u v

noncomputable section
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [HasSubobjectClassifier C]

-- The two supplied inputs are instances local to this test.
local instance : HasFiniteColimits C := ToposPort.elementaryTopos_hasFiniteColimits
local instance : ElementaryToposes.SlicesCartesianClosed C :=
  ToposPort.elementaryTopos_slicesCartesianClosed

example : Adhesive C := ToposPort.elementaryTopos_adhesive
example : Regular C := ElementaryToposes.Main.isRegular
example : FinitaryExtensive C := ElementaryToposes.Main.isFinitaryExtensive

variable (P : C) (hP : IsSubterminal P)

example : PreservesFiniteLimits (ElementaryToposes.ClosedSubtopos.closedReflector hP) :=
  ElementaryToposes.Main.closedReflection_leftExact hP

example : PreservesFiniteLimits (ToposPort.ClosedSubtopos.reflector P hP) :=
  ToposPort.elementaryTopos_reflector_leftExact P hP

include hP in
example : HasSubobjectClassifier (ToposPort.ClosedSubtopos.ClosedObjects P) :=
  ToposPort.ClosedSubtopos.elementaryClosedClassifier P hP

end
