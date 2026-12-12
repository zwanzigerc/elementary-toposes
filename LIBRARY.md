# Guide to the ElementaryToposes declarations

This guide covers [ElementaryToposes](ElementaryToposes). For the power-object construction, van Kampen squares, descent of complements and theorems assembled under the elementary topos hypotheses, see the [overview](README.md#results).

## Conventions and hypotheses

An *elementary topos* `C : Type u` with `[Category.{v} C]` (independent object and hom universes)
is a category with

* finite limits `[HasFiniteLimits C]`,
* a cartesian monoidal structure with internal homs
  `[CartesianMonoidalCategory C] [MonoidalClosed C]` (the monoidal products are not assumed to
  coincide with the limit products; they are only canonically isomorphic),
* a subobject classifier: `[HasSubobjectClassifier C]` where only existence matters, or an
  explicit `𝒞 : Subobject.Classifier C` where data is needed (so that clients with their own
  abstract classifier, e.g. `Presheaf.classifier`, `Sheaf.classifier`, are covered; the classifier's
  truth domain `𝒞.Ω₀` is any terminal object).

**Intermediate results.** [ToposPort.LibraryInputs](ToposPort/LibraryInputs.lean) proves the
following consequences of the elementary topos axioms. The declarations below take them as
explicit hypotheses where needed.

* `[HasFiniteColimits C]` — finite cocompleteness (Johnstone, *Elephant* A2.2.9);
* `[SlicesCartesianClosed C]` (`ElementaryToposes/Basic.lean`) — every slice `Over B` is monoidal
  closed for the stock pullback cartesian monoidal structure `Over.cartesianMonoidalCategory B`
  (*Elephant* A2.3.2–4).  The choice of slice products does not matter:
  `SlicesCartesianClosed.ofCartesianMonoidal` builds the input from closedness for any family of
  cartesian monoidal structures on the slices.

No other intermediate input is assumed.  Nothing assumes exactness of the reflection, internal
choice, enough points, Boolean logic, cocompleteness, generators, a sheaf presentation, or any of
the conclusions.  Finite-product preservation of the closed reflector is derived from the stock
exponential-ideal theorem of mathlib (`Limits.PreservesFiniteProducts.of_exponentialIdeal`) after
proving that closed objects form an exponential ideal.

In the tables, the hypotheses column lists the class assumptions on `C` of each declaration (as
printed by `#check`), besides `[Category C]`; morphism-level instance arguments such as
`[Mono m]`, `[Epi f]` and the index category's `[Category J]` are part of the statements and are
not repeated.  `𝒞` means an explicit classifier argument and `IsSubterminal P` an explicit
argument `hP`.  Declarations about the closed complement (files `Closed/*.lean`) live in the
namespace `ElementaryToposes.ClosedSubtopos`, the predicate operations in
`ElementaryToposes.Predicate` (written with their prefix), and all others in `ElementaryToposes`.
`ElementaryToposes/Main.lean` restates the headline results with the same hypotheses, except that
`[HasImages C]` is discharged there by `hasImages`.

## Results using neither intermediate result

| Result | Declaration(s) | Hypotheses |
|---|---|---|
| Equalizer of a pair with a common retraction is a pullback of the pair (both legs the equalizer inclusion); dual for a coequalizer of a reflexive pair, proved by passing to `Cᵒᵖ` | `isPullback_of_isLimit_fork_of_retraction`, `isPullback_of_isLimit_fork` (`[IsCoreflexivePair f g]`), `isPushout_of_isColimit_cofork_of_section`, `isPushout_of_isColimit_cofork` (`[IsReflexivePair f g]`) | none (any category) |
| Predicates `X ⟶ Ω` ≃ `Subobject X`, natural under substitution | `Predicate.sub`, `Predicate.equivSubobject`, `Predicate.sub_comp`, `Predicate.sub_χ`, `Predicate.χ_sub_arrow`, `Predicate.χ_pullback_arrow` | `[HasPullbacks C]`, `𝒞` |
| Truth = top subobject; truth at generalized elements | `Predicate.tru`, `Predicate.sub_tru`, `Predicate.sub_eq_top_iff`, `Predicate.factors_sub_iff`, `Predicate.le_sub_iff` | `[HasPullbacks C]`, `𝒞` (`tru`, `comp_tru`: no pullbacks) |
| Conjunction = intersection, in every context | `Predicate.conj`, `Predicate.sub_conj`; truth condition `Predicate.lift_comp_conj_eq_tru_iff` | `[HasPullbacks C] [CartesianMonoidalCategory C]`, `𝒞` (`conj` and the truth condition: no pullbacks) |
| Implication = Heyting residual, stable under substitution | `Predicate.impl`, `Predicate.le_sub_impl_iff`, `Predicate.himp`, `Predicate.le_himp_iff_inf_le`, `Predicate.pullback_himp` | `[HasPullbacks C] [CartesianMonoidalCategory C]`, `𝒞` |
| Universal quantification along `snd D X : D ⊗ X ⟶ X`: right adjoint to pullback, truth condition at generalized elements, substitution | `Predicate.all`, `Predicate.le_sub_all_iff`, `Predicate.forallSnd`, `Predicate.le_forallSnd_iff`, `Predicate.factors_forallSnd_iff`, `Predicate.pullback_forallSnd`; `Predicate.comp_curry_all_eq_tru_iff`, `Predicate.comp_curry_all` | `[HasPullbacks C] [CartesianMonoidalCategory C] [MonoidalClosed C]`, `𝒞` (`all`, `comp_curry_all_eq_tru_iff`, `comp_curry_all`: no pullbacks) |
| Closed objects for `P`: `IsIso (fst P X)`; characterization by unique maps from objects over `P`; closure under isomorphisms and under all limits (any universes); `closedObj P P ↔ IsSubterminal P`, and `P` is then initial among closed objects; exponential ideal | `ClosedSubtopos.closedObj`, `ClosedComplement`, `closedObj_iff`, `closedObj.lift`, `closedObj.hom_ext`, instances, `closedObj_of_isTerminal`, `closedObj_self_iff`, `isInitialSelf`, `closedObj_iff_of_mono`, `mono_snd`, `isPullback_whiskerLeft_snd`; `closedObj_ihom` (+ `[MonoidalClosed C]`); `mono_hom_of_mono` (+ `[HasPullbacks C]`) | `[CartesianMonoidalCategory C]` (`mono_snd`, `isInitialSelf`: + `IsSubterminal P`) |
| `Ω_{≥p}`: the equalizer `k : Ω_{≥p} ↪ Ω`; factorization property at all generalized elements (with explicit lift and uniqueness); closedness; the truth map; the classifier of the closed complement with object `Ω_{≥p}`, its characteristic maps, and its uniqueness | `ClosedSubtopos.truthValue`, `truthValueAt`, `sub_truthValueAt`, `OmegaGe`, `OmegaGe.ι`, `factors_OmegaGe_iff`, `OmegaGe.lift`, `OmegaGe.lift_ι`, `OmegaGe.lift_unique`, `OmegaGe.hom_ext`, `OmegaGe.truth`, `OmegaGe.truth_ι`, `closedObj_OmegaGe`, `closedClassifier`, `closedClassifier_Ω_obj`, `closedClassifier_truth_hom`, `closedClassifier_χ_hom_ι`, `closedClassifierIso` | `[HasFiniteLimits C] [CartesianMonoidalCategory C]`, `𝒞`, `IsSubterminal P` (`truthValue`, `truthValueAt`: only `𝒞` and `hP`) |
| Boundary cases for `Ω_{≥p}`: `P` initial ⇒ `k` invertible; `P` terminal ⇒ `Ω_{≥p}` terminal | `ClosedSubtopos.isIso_OmegaGe_ι_of_isInitial` (+ `[MonoidalClosed C]`, `IsInitial P`), `isTerminal_OmegaGe_of_isTerminal` (`IsTerminal P`) | `[HasFiniteLimits C] [CartesianMonoidalCategory C]`, `𝒞`, `IsSubterminal P` |

## Results using pushouts and cartesian closure only

The closed reflection uses pushouts. In an elementary topos these are available from
`ToposPort.elementaryTopos_hasFiniteColimits`.

| Result | Declaration(s) | Hypotheses |
|---|---|---|
| The pushout `L X = X ⨿_{P ⊗ X} P`, its coprojections and maps | `ClosedSubtopos.reflObj`, `reflUnit`, `reflSect`, `reflMap`, `isPushout_reflObj`, `reflUnit_reflMap`, `reflSect_reflMap`, `reflMap_comp`, `reflMap_id`, `reflDesc`, `reflObj_hom_ext` | `[CartesianMonoidalCategory C] [HasPushouts C]` |
| The closed reflection `L ⊣ i`, with `i (L X) = X ⨿_{P ⊗ X} P` and unit the coprojection out of `X` | `ClosedSubtopos.closedObj_reflObj`, `closedReflector`, `reflectorAdj`, `reflector_obj_obj`, `reflector_map_hom`, `reflectorAdj_unit_app`, `closedReflective` | `[CartesianMonoidalCategory C] [MonoidalClosed C] [HasPushouts C]`, `IsSubterminal P` |
| The reflector preserves finite products; the product comparison is invertible and compatible with `η` and the diagonal | `ClosedSubtopos.exponentialIdeal` (no pushouts, no `hP`: any `P`), `preservesFiniteProducts_reflector`, `isIso_lift_reflMap_fst_snd`, `reflUnit_comp_lift`, `reflMap_diag_comp_lift` | `[CartesianMonoidalCategory C] [MonoidalClosed C] [HasPushouts C]`, `IsSubterminal P` (the last two: no closure, no `hP`) |
| The closed complement is an elementary topos: finite limits, cartesian closure (for its default cartesian structure), the classifier with object `Ω_{≥p}` | `ClosedSubtopos.monoidalClosed`, `isElementaryTopos` (+ `[HasFiniteLimits C]`, `𝒞`) | `[CartesianMonoidalCategory C] [MonoidalClosed C] [HasPushouts C]`, `IsSubterminal P` |
| Boundary cases for `L`: `P` initial ⇒ `η_X` invertible (`L X ≅ X`); `P` terminal ⇒ `L X` terminal; closed objects for terminal `P` are the terminal objects | `ClosedSubtopos.isIso_reflUnit_of_isInitial` (`IsInitial P`), `isTerminal_reflObj_of_isTerminal` (`IsTerminal P`), `closedObj_iff_isTerminal_of_isTerminal` (no closure, no pushouts) | `[CartesianMonoidalCategory C] [MonoidalClosed C] [HasPushouts C]` |

## Results using the intermediate results

| Result | Declaration(s) | Hypotheses |
|---|---|---|
| Dependent products: `Over.pullback f ⊣ dependentProduct f`, transposition, evaluation; colimit preservation by change of base; the construction from the closedness of the codomain slice alone | `dependentProduct`, `pullbackPiAdj`, `piHomEquiv`, `piEval`, `isLeftAdjoint_pullback`, `preservesColimitsOfSize_pullback`; `dependentProductOf`, `pullbackPiAdjOf` (explicit closed structure on `Over Y`, no input class) | `[HasPullbacks C] [SlicesCartesianClosed C]` |
| Universality of every existing colimit, index category in arbitrary universes | `isUniversalColimit_of_isLeftAdjoint_pullback` (generic: `[HasPullbacks C] [HasBinaryProducts C]` and all change-of-base functors left adjoints), `isUniversalColimit`, `isUniversalColimit_of_isPushout` | `[HasFiniteLimits C] [SlicesCartesianClosed C]` |
| Pushouts stable under base change, cube form | `isPushout_of_isUniversalColimit_of_cube` (any category, given a universal pushout square), `isPushout_of_cube` | `[HasFiniteLimits C] [SlicesCartesianClosed C]` |
| Regular epis stable under base change; `Regular C`; images | `regularEpi_isStableUnderBaseChange`, `isRegularEpi_of_isPullback`; `regular`, `hasImages` (+ `[HasFiniteColimits C]`) | `[HasFiniteLimits C] [SlicesCartesianClosed C]` |
| Every epi is regular and effective; epis stable under pullback | `isRegularEpi_of_epi`, `isRegularEpiCategory`, `effectiveEpi_of_epi`, `epimorphisms_isStableUnderBaseChange`, `epi_of_isPullback`, `epi_snd_of_isPullback` | `[HasFiniteLimits C] [SlicesCartesianClosed C] [HasFiniteColimits C] [HasSubobjectClassifier C]` |
| Pushout of a mono: cobase change mono, square is a pullback, universal colimit | generic (explicit universality hypothesis): `mono_of_isPushout_of_mono_of_isUniversal`, `isPullback_of_isPushout_of_mono_of_isUniversal` (`[HasPullbacks C] [HasSubobjectClassifier C]`); topos: `mono_of_isPushout_of_mono`, `mono_of_isPushout_of_mono'`, `isPullback_of_isPushout_of_mono`, `isPullback_of_isPushout_of_mono'`; chosen pushouts: `pushout_along_mono` (+ `[HasFiniteColimits C]`) | `[HasFiniteLimits C] [SlicesCartesianClosed C] [HasSubobjectClassifier C]` |
| Finite coproducts disjoint and universal; `FinitaryExtensive C`; strict initial object | `finitaryExtensive`, `mono_inl_of_isColimit`, `mono_inr_of_isColimit`, `isPullback_initial_of_isColimit`, `isVanKampenColimit_of_isColimit_binaryCofan`; `hasStrictInitialObjects` (no classifier) | `[HasFiniteLimits C] [HasFiniteColimits C] [SlicesCartesianClosed C] [HasSubobjectClassifier C]` |
| Effective unions: the pushout over the intersection is mono and the least upper bound; stable under pullback; equals the stock join | `mono_of_isPushout_of_isPullback`; `mk_le_iff_of_isPushout` (any category); `union`, `union_le_iff`, `le_union_left`, `le_union_right`, `mk_eq_union_of_isPushout`, `pullback_union` (+ `[HasFiniteColimits C]`); `union_eq_sup`, `pullback_sup` (+ `[HasFiniteColimits C] [HasImages C]`) | `[HasFiniteLimits C] [SlicesCartesianClosed C]` |
| Joint determination of subobjects of `L X` by both restrictions | `ClosedSubtopos.subobject_ext_of_pullback_eq` | `[HasPullbacks C] [HasPushouts C] [CartesianMonoidalCategory C] [HasSubobjectClassifier C]` (uses pushouts, without slice closure) |
| Equations (1): `L a` mono, `η_X^*(L a) = A ∨ P_X`, `s_X^*(L a) = ⊤` | `ClosedSubtopos.mono_reflMap`, `pullback_reflUnit_mk_reflMap`, `pullback_reflSect_mk_reflMap`; stock join: `pullback_reflUnit_mk_reflMap_eq_sup` (+ `[HasImages C]`) | `[HasFiniteLimits C] [HasFiniteColimits C] [CartesianMonoidalCategory C] [SlicesCartesianClosed C] [HasSubobjectClassifier C]`, `IsSubterminal P` |
| Equation (2) on the diagonal; the equalizer comparison over `L X`; left exactness of the closed reflection | `ClosedSubtopos.pullback_tensorHom_reflUnit_diag`, `pullback_tensorHom_reflUnit_diag_eq_sup` (+ `[HasImages C]`), `mk_reflMap_equalizer_ι`, `isLimitForkReflMap`, `preservesEqualizers_reflector`, `preservesFiniteLimits_reflector` | elementary topos (`[HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C] [HasSubobjectClassifier C]`) + both inputs, `IsSubterminal P` |

(`HasImages C` holds in an elementary topos by `hasImages`; it is stated as a hypothesis where the
stock join `⊔` on `Subobject X` appears.)

## Files

| File | Content |
|---|---|
| `Basic.lean` | conventions; the input class `SlicesCartesianClosed` and its constructor from any slice products |
| `EqualizerPullback.lean` | the general equalizer/pullback lemma and its dual |
| `DependentProduct.lean` | `dependentProduct f` and `Over.pullback f ⊣ dependentProduct f` (stock sections adjunction in the slice + iterated slice equivalence) |
| `Universal.lean` | universality of colimits; cube form for pushouts |
| `Regular.lean` | regularity and images; epis regular, effective and pullback-stable |
| `MonoPushout.lean` | pushouts along monos |
| `Extensive.lean` | finitary extensivity, disjoint and universal coproducts, strict initial object |
| `Unions.lean` | effective binary unions of subobjects, stability under pullback, the stock join |
| `Predicates.lean` | predicates as subobjects; truth, `∧`, `⇒`, `∀` |
| `Closed/Objects.lean` | closed objects, the full subcategory `ClosedComplement P` |
| `Closed/Reflector.lean` | the closed reflection `X ↦ X ⨿_{P ⊗ X} P` |
| `Closed/Products.lean` | the reflector preserves finite products (exponential ideal) |
| `Closed/Classifier.lean` | `Ω_{≥p}` and the classifier of the closed complement |
| `Closed/ReflectedMono.lean` | joint determination of subobjects of `L X`; the reflection on monos, equations (1) |
| `Closed/LeftExact.lean` | the diagonal (2), the equalizer comparison, left exactness |
| `Closed/Boundary.lean` | the boundary cases `P` initial / terminal |
| `Closed/Topos.lean` | the closed complement is an elementary topos |
| `Main.lean` | summary of the headline results with their hypotheses |
| `Tests.lean` | client tests in independent universes; stock presheaf/sheaf classifiers |

The proof of universal quantification along projections uses predicates directly. The identification of this construction with the one induced by the slice dependent product is outside the results proved here.
