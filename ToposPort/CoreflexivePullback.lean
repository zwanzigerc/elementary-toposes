import ElementaryToposes.EqualizerPullback

/-!
# The equalizer of a coreflexive pair is a pullback of the pair

Paré's splitting of the power image of a reflexive coequalizer needs this form of the general
lemma of the independent library: for a reflexive pair `f g : A ⟶ B` in `Cᵒᵖ`, its coequalizer
is a pushout of the pair (`ElementaryToposes.isPushout_of_isColimit_cofork`).  Read in `C`,
the equalizer of the coreflexive pair `f.unop, g.unop` is a pullback of that pair, with both
legs the equalizer inclusion.

This file depends only on that general module: it uses no elementary-topos structure, so it can
feed the proof that an elementary topos has finite colimits without circularity.
-/

namespace ToposPort

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- For a reflexive pair `f g` in `Cᵒᵖ`, the coequalizer projection, read in `C`, is a pullback
of `f.unop` and `g.unop` along itself. -/
theorem isPullback_coequalizer_unop {A B : Cᵒᵖ} (f g : A ⟶ B) [IsReflexivePair f g]
    [HasCoequalizer f g] :
    IsPullback (coequalizer.π f g).unop (coequalizer.π f g).unop f.unop g.unop :=
  (ElementaryToposes.isPushout_of_isColimit_cofork (coequalizerIsCoequalizer f g)).unop.flip

end ToposPort
