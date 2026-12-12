/-
The closed reflection on monomorphisms.

Let `P` be subterminal, `L X = X ⨿_{P ⊗ X} P` with coprojections `η_X = reflUnit X` and
`s_X = reflSect X`, and `P_X = P ⊗ X ↪ X`.

* **Joint determination.** Subobjects of `L X` are determined by their inverse images along
  `η_X` and `s_X` (their characteristic maps agree on both pushout legs).  Hypotheses: pullbacks,
  pushouts, the cartesian monoidal structure and a classifier (any `P`).
* **Equations (1).** For a mono `a : A ↪ X`, the map `L a` is mono, with
  `η_X^*(L a) = A ∨ P_X` and `s_X^*(L a) = ⊤` (the top subobject).                  (1)
  Hypotheses: finite limits, finite colimits (input), `SlicesCartesianClosed C` (input; through
  universality of the pushout `L X` and effective unions), the cartesian monoidal structure, a
  classifier, and `IsSubterminal P`.  Cartesian closure of `C` is not used in this file.

Proof sketch of (1).  Put `S = A ∨ P_X`; by `Unions`, `S` has domain
`A ⨿_{P_A} P_X`.  Glue `χ_S` on `X` and truth on `P` across the pushout `L X` (they agree on
`P_X ≤ S`) to `b : L X ⟶ Ω` and let `H ↪ L X` be the subobject classified by `b` (the pullback
of the true point along `b`).  Its inverse images along `η_X` and `s_X` are `S` and the top
subobject.  Pulling back the pushout defining `L X` along `H ↪ L X` (universality) gives
`H ≅ S ⨿_{P_X} P`; pasting with `S ≅ A ⨿_{P_A} P_X` yields `H ≅ A ⨿_{P_A} P = L A` over `L X`,
the composite being `L a`.  Hence `L a` is mono with the stated restrictions.
-/
import ElementaryToposes.Closed.Reflector
import ElementaryToposes.Unions
import ElementaryToposes.Predicates

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

namespace ClosedSubtopos

section JointDetermination

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasPushouts C]
  [CartesianMonoidalCategory C] [HasSubobjectClassifier C] {P : C}

/-- **Joint determination**: two subobjects of `L X` with the same inverse images along both
coprojections `η_X` and `s_X` are equal. -/
theorem subobject_ext_of_pullback_eq {X : C} {A B : Subobject (reflObj (P := P) X)}
    (h₁ : (Subobject.pullback (reflUnit X)).obj A = (Subobject.pullback (reflUnit X)).obj B)
    (h₂ : (Subobject.pullback (reflSect X)).obj A = (Subobject.pullback (reflSect X)).obj B) :
    A = B := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  -- The characteristic maps of `A` and `B` agree on both legs of the pushout `L X`, since the
  -- characteristic map of an inverse image is the composite (`χ_pullback_arrow`).
  have hχ : 𝒞.χ A.arrow = 𝒞.χ B.arrow := by
    apply pushout.hom_ext
    · rw [← Predicate.χ_pullback_arrow, ← Predicate.χ_pullback_arrow, h₁]
    · rw [← Predicate.χ_pullback_arrow, ← Predicate.χ_pullback_arrow, h₂]
  -- A subobject is the subobject classified by its characteristic map.
  rw [← Subobject.mk_arrow A, ← Subobject.mk_arrow B, ← Predicate.sub_χ 𝒞, ← Predicate.sub_χ 𝒞,
    hχ]

end JointDetermination

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
  [CartesianMonoidalCategory C] [SlicesCartesianClosed C]
  [HasSubobjectClassifier C] {P : C} (hP : IsSubterminal P)

/-! ### The union `A ∨ P_X` and the reflected mono -/

/-- The map `W = A ⨿_{P ⊗ A} (P ⊗ X) ⟶ X` induced by `a` and `P_X ↪ X`; it represents the union
`A ∨ P_X` (`mk_unionMap`). -/
private noncomputable def unionMap {A X : C} (a : A ⟶ X) : pushout (snd P A) (P ◁ a) ⟶ X :=
  pushout.desc a (snd P X) (whiskerLeft_snd P a).symm

omit [HasFiniteLimits C] [SlicesCartesianClosed C] [HasSubobjectClassifier C] in
private theorem inl_unionMap {A X : C} (a : A ⟶ X) :
    pushout.inl (snd P A) (P ◁ a) ≫ unionMap a = a :=
  pushout.inl_desc _ _ _

omit [HasFiniteLimits C] [SlicesCartesianClosed C] [HasSubobjectClassifier C] in
private theorem inr_unionMap {A X : C} (a : A ⟶ X) :
    pushout.inr (snd P A) (P ◁ a) ≫ unionMap a = snd P X :=
  pushout.inr_desc _ _ _

omit [HasSubobjectClassifier C] in
include hP in
/-- Effective unions: `W ⟶ X` is mono. -/
private theorem mono_unionMap {A X : C} (a : A ⟶ X) [Mono a] : Mono (unionMap (P := P) a) :=
  haveI := mono_snd hP X
  mono_of_isPushout_of_isPullback (isPullback_whiskerLeft_snd a).flip
    (IsPushout.of_hasPushout _ _) (inl_unionMap a) (inr_unionMap a)

omit [HasSubobjectClassifier C] in
include hP in
/-- `W ⟶ X` represents the union `A ∨ P_X`. -/
private theorem mk_unionMap {A X : C} (a : A ⟶ X) [Mono a] :
    haveI := mono_unionMap hP a
    haveI := mono_snd hP X
    Subobject.mk (unionMap (P := P) a) = union (Subobject.mk a) (Subobject.mk (snd P X)) :=
  haveI := mono_unionMap hP a
  haveI := mono_snd hP X
  mk_eq_union_of_isPushout (IsPushout.of_hasPushout _ _) (inl_unionMap a) (inr_unionMap a)

include hP in
/-- **Key construction**.  Let `b : L X ⟶ Ω` glue `χ_S` (for `S = A ∨ P_X`,
represented by `w = unionMap a`) and constant truth on `P`, and let `ι : H ↪ L X` be the
subobject classified by `b`.  Pulling back the pushout `L X` along `ι` presents `H` as
`W ⨿_{P ⊗ X} P`, and pasting with `W = A ⨿_{P ⊗ A} (P ⊗ X)` presents it as `L A`.  We record:
an isomorphism `e : L A ≅ H` with `e ≫ ι = L a`, and the pullback square exhibiting `w` as the
inverse image of `ι` along `η_X`. -/
private theorem exists_iso_reflMap {A X : C} (a : A ⟶ X) [Mono a] :
    ∃ (H : C) (ι : H ⟶ reflObj (P := P) X) (_ : Mono ι) (e : reflObj (P := P) A ≅ H)
      (i' : pushout (snd P A) (P ◁ a) ⟶ H),
      e.hom ≫ ι = reflMap a ∧ IsPullback i' (unionMap a) ι (reflUnit X) := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  have := mono_snd hP X
  have := mono_unionMap hP a
  -- Notation: `w : W ↪ X` represents `S = A ∨ P_X`.
  set w := unionMap (P := P) a
  have hwU : pushout.inl (snd P A) (P ◁ a) ≫ w = a := inl_unionMap a
  have hwV : pushout.inr (snd P A) (P ◁ a) ≫ w = snd P X := inr_unionMap a
  -- `χ_S` restricts to constant truth on `P_X ≤ S`.
  have hb : snd P X ≫ 𝒞.χ w = fst P X ≫ 𝒞.χ₀ P ≫ 𝒞.truth := by
    rw [← hwV, Category.assoc, (𝒞.isPullback w).w, ← Category.assoc, ← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _
  -- Glue `χ_S` and truth on `P` across the pushout `L X`.
  let b : reflObj (P := P) X ⟶ 𝒞.Ω := pushout.desc (𝒞.χ w) (𝒞.χ₀ P ≫ 𝒞.truth) hb
  have hηb : reflUnit X ≫ b = 𝒞.χ w := pushout.inl_desc _ _ _
  have hsb : reflSect X ≫ b = 𝒞.χ₀ P ≫ 𝒞.truth := pushout.inr_desc _ _ _
  -- `ι : H ↪ L X` is the subobject classified by `b`.
  have hH : IsPullback (pullback.fst b 𝒞.truth) (pullback.snd b 𝒞.truth) b 𝒞.truth :=
    IsPullback.of_hasPullback _ _
  set ι := pullback.fst b 𝒞.truth
  -- The factorizations of `w ≫ η_X` and of `s_X` through `ι`.
  let i' : pushout (snd P A) (P ◁ a) ⟶ pullback b 𝒞.truth :=
    pullback.lift (w ≫ reflUnit X) (𝒞.χ₀ _) (by rw [Category.assoc, hηb, (𝒞.isPullback w).w])
  let n' : P ⟶ pullback b 𝒞.truth := pullback.lift (reflSect X) (𝒞.χ₀ P) hsb
  have hi'ι : i' ≫ ι = w ≫ reflUnit X := pullback.lift_fst _ _ _
  have hi'τ : i' ≫ pullback.snd b 𝒞.truth = 𝒞.χ₀ _ := pullback.lift_snd _ _ _
  have hn'ι : n' ≫ ι = reflSect X := pullback.lift_fst _ _ _
  -- The four vertical faces of the cube over the pushout square of `L X`.
  have hm : IsPullback (pushout.inr (snd P A) (P ◁ a)) (𝟙 _) w (snd P X) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hwV, Category.id_comp]⟩
  have hg : IsPullback (fst P X) (𝟙 _) (𝟙 _) (fst P X) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have hi : IsPullback i' w ι (reflUnit X) := by
    -- the outer rectangle is the classifying square of `w`
    refine IsPullback.of_right ?_ hi'ι hH.flip
    rw [hi'τ, hηb]
    exact (𝒞.isPullback w).flip
  have hn : IsPullback n' (𝟙 _) ι (reflSect X) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hn'ι, Category.id_comp]⟩
  have w' : pushout.inr (snd P A) (P ◁ a) ≫ i' = fst P X ≫ n' := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, hi'ι, hn'ι, ← Category.assoc, hwV]
    exact pushout.condition
  -- Universality: `H = W ⨿_{P ⊗ X} P`.
  have hHW : IsPushout (pushout.inr (snd P A) (P ◁ a)) (fst P X) i' n' :=
    isPushout_of_cube (isPushout_reflObj X) w' hm hg hi hn
  -- Pasting with `W = A ⨿_{P ⊗ A} (P ⊗ X)`: `H = A ⨿_{P ⊗ A} P = L A`.
  have hHA : IsPushout (snd P A) (fst P A) (pushout.inl (snd P A) (P ◁ a) ≫ i') n' := by
    have := (IsPushout.of_hasPushout (snd P A) (P ◁ a)).paste_vert hHW
    rwa [whiskerLeft_fst] at this
  refine ⟨pullback b 𝒞.truth, ι, inferInstance, hHA.isoPushout.symm, i', ?_, hi⟩
  -- The comparison `L A ≅ H ↪ L X` is `L a`: check on both legs.
  apply pushout.hom_ext
  · rw [Iso.symm_hom, IsPushout.inl_isoPushout_inv_assoc, Category.assoc, hi'ι,
      ← Category.assoc, hwU]
    exact (reflUnit_reflMap a).symm
  · rw [Iso.symm_hom, IsPushout.inr_isoPushout_inv_assoc, hn'ι]
    exact (reflSect_reflMap a).symm

include hP

/-- **The reflection of a mono is a mono.** -/
theorem mono_reflMap {A X : C} (a : A ⟶ X) [Mono a] : Mono (reflMap (P := P) a) := by
  obtain ⟨H, ι, _, e, -, he, -⟩ := exists_iso_reflMap hP a
  rw [← he]
  infer_instance

/-- **Restriction (1) along `η_X`**: `η_X^*(L a) = A ∨ P_X`. -/
theorem pullback_reflUnit_mk_reflMap {A X : C} (a : A ⟶ X) [Mono a] :
    haveI := mono_reflMap hP a
    haveI := mono_snd hP X
    (Subobject.pullback (reflUnit X)).obj (Subobject.mk (reflMap (P := P) a)) =
      union (Subobject.mk a) (Subobject.mk (snd P X)) := by
  obtain ⟨H, ι, _, e, i', he, hi⟩ := exists_iso_reflMap hP a
  have := mono_reflMap hP a
  have := mono_unionMap hP a
  -- `L a` and `ι` represent the same subobject of `L X`, whose inverse image along `η_X` is
  -- represented by `W ⟶ X`, i.e. it is `A ∨ P_X`.
  rw [Subobject.mk_eq_mk_of_comm _ _ e he, Subobject.pullback_obj_mk hi]
  exact mk_unionMap hP a

/-- **Restriction (1) along `s_X`**: `s_X^*(L a) = ⊤`. -/
theorem pullback_reflSect_mk_reflMap {A X : C} (a : A ⟶ X) [Mono a] :
    haveI := mono_reflMap hP a
    (Subobject.pullback (reflSect X)).obj (Subobject.mk (reflMap (P := P) a)) = ⊤ := by
  have := mono_reflMap hP a
  -- `s_X` factors through `L a` as `s_A`, so its inverse image is everything.
  have hsq : IsPullback (reflSect A) (𝟙 P) (reflMap (P := P) a) (reflSect X) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [reflSect_reflMap, Category.id_comp]⟩
  rw [Subobject.pullback_obj_mk hsq, Subobject.top_eq_id]

/-- Equation (1) along `η_X` with the stock join: `η_X^*(L a) = A ⊔ P_X`. -/
theorem pullback_reflUnit_mk_reflMap_eq_sup [HasImages C] {A X : C} (a : A ⟶ X) [Mono a] :
    haveI := mono_reflMap hP a
    haveI := mono_snd hP X
    (Subobject.pullback (reflUnit X)).obj (Subobject.mk (reflMap (P := P) a)) =
      Subobject.mk a ⊔ Subobject.mk (snd P X) := by
  rw [pullback_reflUnit_mk_reflMap hP a, union_eq_sup]

end ClosedSubtopos

end ElementaryToposes
