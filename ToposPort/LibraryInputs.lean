import ToposPort.PowerClosed
import ToposPort.PowerColimits
import ElementaryToposes.Basic

/-!
# The intermediate inputs of the independent library, discharged

The independent library `ElementaryToposes` takes two standard consequences of the
elementary-topos axioms as explicit inputs:

* finite colimits, `[HasFiniteColimits C]`;
* cartesian closure of every slice for its stock pullback products,
  `[ElementaryToposes.SlicesCartesianClosed C]`.

Both are proved by the retained power-object development from finite limits, cartesian closure
and a subobject classifier alone: Paré's theorem gives `elementaryTopos_hasFiniteColimits`
(`ToposPort/PowerColimits.lean`), and the fundamental theorem gives `elementaryTopos_sliceClosed`
(`ToposPort/PowerClosed.lean`), whose closed structure is for the stock
`Over.cartesianMonoidalCategory`, exactly the structure named by the library's input class.

These are definitions rather than global instances, in keeping with the clients, which install
them locally where they are needed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ToposPort

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- The slice input of the independent library, discharged by the fundamental theorem of
elementary toposes. -/
@[instance_reducible]
def elementaryTopos_slicesCartesianClosed : ElementaryToposes.SlicesCartesianClosed C where
  closed B := elementaryTopos_sliceClosed B

end ToposPort
