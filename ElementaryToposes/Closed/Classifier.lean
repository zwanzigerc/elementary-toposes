/-
The subobject classifier of the closed complement.

Let `P` be subterminal, with truth value `p : Ω₀ ⟶ Ω` (the characteristic map of `P ↪ 1`).
The object `Ω_{≥p}` of truth values above `p` is the equalizer `k : Ω_{≥p} ↪ Ω` of
`q ↦ p ∧ q` and `q ↦ p`.  At every generalized element, a predicate `φ : T ⟶ Ω` factors
(uniquely) through `k` iff the subobject it classifies contains `P ⊗ T ↪ T`.
`Ω_{≥p}` is closed, the true point lifts to it, and `k` restricts the ambient classifier to a
subobject classifier `closedClassifier 𝒞 hP` of the full subcategory of closed objects, with
underlying object `Ω_{≥p}`.

Everything here is proved independently (no intermediate hypotheses): it uses finite limits, the
cartesian monoidal structure and an arbitrary classifier `𝒞`.

Proof sketch.  For closed `Z`, a mono `A ↪ Z` has closed domain iff it contains
`P ⊗ Z` (`closedObj_iff_of_mono`); monos of the full subcategory are monos of `C`
(`mono_hom_of_mono`).  Classifying a mono in the full subcategory means factoring its ambient
characteristic map through `k`; pulling back `t_P` along the factor gives the domain (cancel the
mono `k`).  The inclusion reflects pullbacks; uniqueness follows from ambient uniqueness and
cancellation of `k`.

Reference: Johnstone, *Elephant* A4.4–A4.5; Mac Lane–Moerdijk ch. V.
-/
import ElementaryToposes.Closed.Objects
import ElementaryToposes.Predicates

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [CartesianMonoidalCategory C]
  (𝒞 : Subobject.Classifier C) {P : C} (hP : IsSubterminal P)

namespace ClosedSubtopos

omit [HasFiniteLimits C] [CartesianMonoidalCategory C] in
include hP in
/-- The unique map from a subterminal object to the terminal truth domain is mono. -/
theorem mono_χ₀ : Mono (𝒞.χ₀ P) :=
  ⟨fun _ _ _ => hP _ _⟩

/-- The truth value `p : Ω₀ ⟶ Ω` of the subterminal `P`. -/
noncomputable def truthValue : 𝒞.Ω₀ ⟶ 𝒞.Ω :=
  haveI := mono_χ₀ 𝒞 hP
  𝒞.χ (𝒞.χ₀ P)

/-- The truth value of `P` in context `X`. -/
noncomputable def truthValueAt (X : C) : X ⟶ 𝒞.Ω := 𝒞.χ₀ X ≫ truthValue 𝒞 hP

omit [HasFiniteLimits C] [CartesianMonoidalCategory C] in
@[reassoc (attr := simp)]
theorem comp_truthValueAt {X Y : C} (h : Y ⟶ X) :
    h ≫ truthValueAt 𝒞 hP X = truthValueAt 𝒞 hP Y := by
  -- maps into the terminal object `Ω₀` are unique
  rw [truthValueAt, truthValueAt, ← Category.assoc, Subsingleton.elim (h ≫ 𝒞.χ₀ X) (𝒞.χ₀ Y)]

omit [HasFiniteLimits C] in
/-- The product square `P ⊗ X` over the terminal object `Ω₀` is a pullback square. -/
theorem isPullback_fst_snd_χ₀ (X : C) :
    IsPullback (fst P X) (snd P X) (𝒞.χ₀ P) (𝒞.χ₀ X) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct P X)
    (Subobject.Classifier.isTerminalΩ₀ (c := 𝒞))

/-- In context `X`, the truth value of `P` classifies `P ⊗ X ↪ X`. -/
theorem sub_truthValueAt (X : C) :
    haveI := mono_snd hP X
    Predicate.sub 𝒞 (truthValueAt 𝒞 hP X) = Subobject.mk (snd P X) := by
  have := mono_snd hP X
  have := mono_χ₀ 𝒞 hP
  -- `p ∘ !` classifies the pullback of `P ↪ Ω₀` along `! : X ⟶ Ω₀`, which is `P ⊗ X ↪ X`
  rw [truthValueAt, truthValue, Predicate.sub_comp, Predicate.sub_χ]
  exact Subobject.pullback_obj_mk (isPullback_fst_snd_χ₀ 𝒞 X)

/-- `Ω_{≥p}`: the truth values `q` with `p ∧ q = p`, i.e. `q ≥ p`. -/
noncomputable def OmegaGe : C :=
  equalizer (lift (truthValueAt 𝒞 hP 𝒞.Ω) (𝟙 𝒞.Ω) ≫ Predicate.conj 𝒞) (truthValueAt 𝒞 hP 𝒞.Ω)

/-- The inclusion `k : Ω_{≥p} ↪ Ω`. -/
noncomputable def OmegaGe.ι : OmegaGe 𝒞 hP ⟶ 𝒞.Ω := equalizer.ι _ _

instance mono_OmegaGe_ι : Mono (OmegaGe.ι 𝒞 hP) :=
  equalizer.ι_mono

/-- The defining equation of `Ω_{≥p}`: `p ∧ k = p` (helper, stated with `OmegaGe` rather than
the underlying `equalizer` so that it can be used by `rw`/`simp`). -/
@[reassoc]
theorem OmegaGe.condition :
    OmegaGe.ι 𝒞 hP ≫ (lift (truthValueAt 𝒞 hP 𝒞.Ω) (𝟙 𝒞.Ω) ≫ Predicate.conj 𝒞) =
      OmegaGe.ι 𝒞 hP ≫ truthValueAt 𝒞 hP 𝒞.Ω :=
  equalizer.condition _ _

/-- **Factorization property at generalized elements**: a predicate `φ : T ⟶ Ω` factors through
`Ω_{≥p} ↪ Ω` iff the subobject it classifies contains `P ⊗ T`. -/
theorem factors_OmegaGe_iff {T : C} (φ : T ⟶ 𝒞.Ω) :
    (∃ ψ : T ⟶ OmegaGe 𝒞 hP, ψ ≫ OmegaGe.ι 𝒞 hP = φ) ↔
      haveI := mono_snd hP T
      Subobject.mk (snd P T) ≤ Predicate.sub 𝒞 φ := by
  have := mono_snd hP T
  -- Step 1: `φ` factors through the equalizer iff it equalizes the parallel pair.
  have h₁ : (∃ ψ : T ⟶ OmegaGe 𝒞 hP, ψ ≫ OmegaGe.ι 𝒞 hP = φ) ↔
      φ ≫ (lift (truthValueAt 𝒞 hP 𝒞.Ω) (𝟙 𝒞.Ω) ≫ Predicate.conj 𝒞) =
        φ ≫ truthValueAt 𝒞 hP 𝒞.Ω := by
    constructor
    · rintro ⟨ψ, rfl⟩
      rw [Category.assoc, Category.assoc, OmegaGe.condition]
    · intro h
      exact ⟨equalizer.lift φ h, equalizer.lift_ι φ h⟩
  -- Step 2: substitute `φ` into the pair: `p ∧ φ = p` in context `T`.
  have h₂ : φ ≫ (lift (truthValueAt 𝒞 hP 𝒞.Ω) (𝟙 𝒞.Ω) ≫ Predicate.conj 𝒞) =
      lift (truthValueAt 𝒞 hP T) φ ≫ Predicate.conj 𝒞 := by
    rw [← Category.assoc, comp_lift, comp_truthValueAt, Category.comp_id]
  -- Step 3: pass to subobjects: `P_T ⊓ sub φ = P_T` iff `P_T ≤ sub φ`.
  rw [h₁, h₂, comp_truthValueAt, ← Predicate.sub_inj 𝒞, Predicate.sub_conj,
    sub_truthValueAt]
  exact inf_eq_left

/-- The factorization of a predicate above `p` through `Ω_{≥p}`: the equalizer lift. -/
noncomputable def OmegaGe.lift {T : C} (φ : T ⟶ 𝒞.Ω)
    (h : haveI := mono_snd hP T; Subobject.mk (snd P T) ≤ Predicate.sub 𝒞 φ) :
    T ⟶ OmegaGe 𝒞 hP :=
  equalizer.lift φ (by
    -- `φ` factors through `k` by `factors_OmegaGe_iff`, so it equalizes the defining pair
    obtain ⟨ψ, rfl⟩ := (factors_OmegaGe_iff 𝒞 hP φ).mpr h
    rw [Category.assoc, Category.assoc, OmegaGe.condition])

@[reassoc (attr := simp)]
theorem OmegaGe.lift_ι {T : C} (φ : T ⟶ 𝒞.Ω)
    (h : haveI := mono_snd hP T; Subobject.mk (snd P T) ≤ Predicate.sub 𝒞 φ) :
    OmegaGe.lift 𝒞 hP φ h ≫ OmegaGe.ι 𝒞 hP = φ :=
  equalizer.lift_ι _ _

/-- Maps into `Ω_{≥p}` are determined by their composite with `k : Ω_{≥p} ↪ Ω`. -/
theorem OmegaGe.hom_ext {T : C} {a b : T ⟶ OmegaGe 𝒞 hP}
    (h : a ≫ OmegaGe.ι 𝒞 hP = b ≫ OmegaGe.ι 𝒞 hP) : a = b :=
  (cancel_mono _).1 h

/-- Uniqueness of the factorization through `Ω_{≥p}`. -/
theorem OmegaGe.lift_unique {T : C} (φ : T ⟶ 𝒞.Ω)
    (h : haveI := mono_snd hP T; Subobject.mk (snd P T) ≤ Predicate.sub 𝒞 φ)
    (ψ : T ⟶ OmegaGe 𝒞 hP) (hψ : ψ ≫ OmegaGe.ι 𝒞 hP = φ) : ψ = OmegaGe.lift 𝒞 hP φ h :=
  OmegaGe.hom_ext 𝒞 hP (by rw [hψ, OmegaGe.lift_ι])

/-- The true point lifts to `Ω_{≥p}`. -/
noncomputable def OmegaGe.truth : 𝒞.Ω₀ ⟶ OmegaGe 𝒞 hP :=
  OmegaGe.lift 𝒞 hP 𝒞.truth (by
    -- the ambient truth is the constantly true predicate on `Ω₀`, which classifies `⊤`
    have h : 𝒞.truth = Predicate.tru 𝒞 𝒞.Ω₀ := by
      rw [Predicate.tru, Subsingleton.elim (𝒞.χ₀ 𝒞.Ω₀) (𝟙 _), Category.id_comp]
    rw [h, Predicate.sub_tru]
    exact le_top)

@[reassoc (attr := simp)]
theorem OmegaGe.truth_ι : OmegaGe.truth 𝒞 hP ≫ OmegaGe.ι 𝒞 hP = 𝒞.truth :=
  OmegaGe.lift_ι _ _ _ _

/-- `Ω_{≥p}` is a closed object. -/
theorem closedObj_OmegaGe : closedObj P (OmegaGe 𝒞 hP) := by
  rw [closedObj_iff]
  intro T t
  have := mono_snd hP T
  -- Over `P`, every map `x : T ⟶ Ω_{≥p}` composes with `k` to constant truth: the predicate
  -- `x ≫ k` lies above `p`, so it is true on `P ⊗ T`, and `P ⊗ T ⟶ T` has the section
  -- `lift t (𝟙 T)`.
  have key : ∀ x : T ⟶ OmegaGe 𝒞 hP, x ≫ OmegaGe.ι 𝒞 hP = Predicate.tru 𝒞 T := by
    intro x
    have hle := (factors_OmegaGe_iff 𝒞 hP (x ≫ OmegaGe.ι 𝒞 hP)).mp ⟨x, rfl⟩
    have hfac : snd P T ≫ x ≫ OmegaGe.ι 𝒞 hP = Predicate.tru 𝒞 (P ⊗ T) :=
      (Predicate.factors_sub_iff 𝒞 _ _).mp
        (Subobject.factors_of_le (snd P T) hle (Subobject.mk_factors_self _))
    calc x ≫ OmegaGe.ι 𝒞 hP = lift t (𝟙 T) ≫ snd P T ≫ x ≫ OmegaGe.ι 𝒞 hP := by
          rw [lift_snd_assoc, Category.id_comp]
      _ = Predicate.tru 𝒞 T := by rw [hfac, Predicate.comp_tru]
  -- Hence there is exactly one map `T ⟶ Ω_{≥p}` (cancel the mono `k`).
  refine ⟨{ default := 𝒞.χ₀ T ≫ OmegaGe.truth 𝒞 hP, uniq := fun x => ?_ }⟩
  rw [← cancel_mono (OmegaGe.ι 𝒞 hP)]
  exact (key x).trans (key _).symm

/-- The characteristic map of a mono of closed objects, factored through `Ω_{≥p}`. -/
noncomputable def closedχ {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    Z.obj ⟶ OmegaGe 𝒞 hP :=
  haveI := mono_hom_of_mono m
  OmegaGe.lift 𝒞 hP (𝒞.χ m.hom) (by
    have := mono_snd hP Z.obj
    -- `A` is closed, so `P ⊗ Z ↪ Z` factors through `m`
    obtain ⟨k, hk⟩ := (closedObj_iff_of_mono Z.property m.hom).mp A.property
    rw [Predicate.sub_χ]
    exact Subobject.mk_le_mk_of_comm k hk)

@[reassoc (attr := simp)]
theorem closedχ_ι {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    haveI := mono_hom_of_mono m
    closedχ 𝒞 hP m ≫ OmegaGe.ι 𝒞 hP = 𝒞.χ m.hom :=
  OmegaGe.lift_ι _ _ _ _

/-- The square with sides `t_P`, `𝟙`, `k`, `t` is a pullback, because `k` is mono and
`t_P ≫ k = t` (helper). -/
theorem isPullback_truth_ι :
    IsPullback (OmegaGe.truth 𝒞 hP) (𝟙 𝒞.Ω₀) (OmegaGe.ι 𝒞 hP) 𝒞.truth :=
  IsPullback.of_vert_isIso_mono ⟨by rw [OmegaGe.truth_ι, Category.id_comp]⟩

/-- In `C`, the characteristic square of a mono of closed objects, factored through `Ω_{≥p}`,
is a pullback: it is the ambient classifying square with the mono `k` cancelled (helper). -/
theorem isPullback_closedχ {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    IsPullback m.hom (𝒞.χ₀ A.obj) (closedχ 𝒞 hP m) (OmegaGe.truth 𝒞 hP) := by
  have := mono_hom_of_mono m
  -- the ambient classifying square is the vertical pasting with `isPullback_truth_ι`
  have big : IsPullback m.hom (𝒞.χ₀ A.obj ≫ 𝟙 _) (closedχ 𝒞 hP m ≫ OmegaGe.ι 𝒞 hP)
      𝒞.truth := by
    rw [Category.comp_id, closedχ_ι]
    exact 𝒞.isPullback m.hom
  refine IsPullback.of_bot big ?_ (isPullback_truth_ι 𝒞 hP)
  -- commutativity of the upper square: cancel the mono `k`
  rw [← cancel_mono (OmegaGe.ι 𝒞 hP), Category.assoc, Category.assoc, closedχ_ι,
    OmegaGe.truth_ι]
  exact (𝒞.isPullback m.hom).w

/-- **The subobject classifier of the closed complement**, with object `Ω_{≥p}` and truth map
the lift of the ambient truth. -/
noncomputable def closedClassifier : Subobject.Classifier (ClosedComplement P) where
  Ω₀ := ⟨𝒞.Ω₀, closedObj_of_isTerminal Subobject.Classifier.isTerminalΩ₀⟩
  Ω := ⟨OmegaGe 𝒞 hP, closedObj_OmegaGe 𝒞 hP⟩
  truth := ObjectProperty.homMk (OmegaGe.truth 𝒞 hP)
  mono_truth := by
    -- the domain is terminal: maps into `Ω₀` are unique
    constructor
    intro W g h _
    ext
    exact Subobject.Classifier.isTerminalΩ₀.hom_ext _ _
  χ₀ U := ObjectProperty.homMk (𝒞.χ₀ U.obj)
  χ m _ := ObjectProperty.homMk (closedχ 𝒞 hP m)
  isPullback m _ := by
    -- reflect the pullback square of `C` along the fully faithful inclusion
    exact IsPullback.of_map_of_faithful (closedObj P).ι (isPullback_closedχ 𝒞 hP m)
  uniq {_ _} m _ {χ₀'} {χ'} hχ' := by
    have := mono_hom_of_mono m
    -- the inclusion preserves finite limits, hence the given pullback square
    have h₁ : IsPullback m.hom χ₀'.hom χ'.hom (OmegaGe.truth 𝒞 hP) :=
      hχ'.map (closedObj P).ι
    -- paste with the pullback square `t_P, 𝟙, k, t` and use ambient uniqueness
    have h₂ : χ'.hom ≫ OmegaGe.ι 𝒞 hP = 𝒞.χ m.hom :=
      𝒞.uniq m.hom (h₁.paste_vert (isPullback_truth_ι 𝒞 hP))
    -- cancel the mono `k`
    ext
    exact (cancel_mono (OmegaGe.ι 𝒞 hP)).mp (h₂.trans (closedχ_ι 𝒞 hP m).symm)

/-- The classifier object of the closed complement is `Ω_{≥p}`. -/
theorem closedClassifier_Ω_obj : (closedClassifier 𝒞 hP).Ω.obj = OmegaGe 𝒞 hP := rfl

/-- The truth domain of the closed classifier is the ambient truth domain `Ω₀`. -/
theorem closedClassifier_Ω₀_obj : (closedClassifier 𝒞 hP).Ω₀.obj = 𝒞.Ω₀ := rfl

/-- The truth map of the closed classifier is the lift of the ambient truth map. -/
theorem closedClassifier_truth_hom :
    (closedClassifier 𝒞 hP).truth.hom = OmegaGe.truth 𝒞 hP := rfl

/-- The characteristic map in the closed complement is the factorization of the ambient
characteristic map through `Ω_{≥p}`. -/
theorem closedClassifier_χ_hom_ι {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    haveI := mono_hom_of_mono m
    ((closedClassifier 𝒞 hP).χ m).hom ≫ OmegaGe.ι 𝒞 hP = 𝒞.χ m.hom :=
  closedχ_ι 𝒞 hP m

/-- Any other subobject classifier of the closed complement is isomorphic to the explicit one
(stock uniqueness of classifiers). -/
noncomputable def closedClassifierIso (𝒞' : Subobject.Classifier (ClosedComplement P)) :
    (closedClassifier 𝒞 hP).Ω ≅ 𝒞'.Ω :=
  Subobject.Classifier.uniqueUpToIso _ _

end ClosedSubtopos

end ElementaryToposes
