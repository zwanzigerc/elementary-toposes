/-
Pushouts along monomorphisms.

For a pushout square
```
  A --m--> B
  |        |
  g        i
  v        v
  X --n--> D
```
with `m` mono, the cobase change `n` is mono and the square is also a pullback.  It remains a
pushout under base change (it is a universal colimit; see `ElementaryToposes.Universal`).
These are the inputs needed for the separate van Kampen (adhesivity) upgrade.

Generic form: a category with pullbacks and a subobject classifier, for a pushout square which is
a universal colimit.  Topos form: discharged using `isUniversalColimit`.

Proof sketch.  Glue the characteristic map `χ_m : B ⟶ Ω` and constant truth on `X`
(they agree on `A`) to `d : D ⟶ Ω`.  Let `H ↪ D` be the subobject classified by `d`.  Its inverse
images along `i`, `n` and `m ≫ i` are `A ↪ B`, all of `X`, and all of `A`.  Pulling back the
pushout along `H ↪ D` (universality) presents `H` as the pushout of `A ← A → X` along the
identity, so `X ⟶ H` is invertible and `n` is the mono `X ≅ H ↪ D`, classified by `d`.  Then
`B ×_D X` is the subobject of `B` classified by `i ≫ d = χ_m`, namely `A`.

Organization.  The computation is done in the namespace `MonoPushout` for an explicit classifier
`𝒞 : Subobject.Classifier C` and an arbitrary pullback `H ↪ D` of `truth` along the glued map
`MonoPushout.classifyingMap 𝒞 h` (no further assumptions on `C`):
`MonoPushout.exists_isIso_comp_eq` factors `n` as an isomorphism `X ≅ H` followed by `H ↪ D`, and
`MonoPushout.mono_and_isPullback` derives both conclusions.  The generic theorems choose a
classifier and use the chosen pullback; the topos forms supply universality.
-/
import ElementaryToposes.Universal
import Mathlib.CategoryTheory.Subobject.Classifier.Defs

namespace ElementaryToposes

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C]

namespace MonoPushout

/-! ### The classifying map of the cobase change

Throughout this namespace `𝒞` is a subobject classifier (no other structure on `C` is used) and
```
  A --m--> B
  |        |
  g        i
  v        v
  X --n--> D
```
is a pushout square with `m` mono. -/

variable (𝒞 : Subobject.Classifier C)
variable {A B X D : C} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D}

/-- The map `D ⟶ Ω` glued, along the pushout `h`, from the characteristic map `χ m : B ⟶ Ω` and
constant truth on `X`.  The two agree on `A`, because `m ≫ χ m` is constant truth. -/
noncomputable def classifyingMap (h : IsPushout m g i n) [Mono m] : D ⟶ 𝒞.Ω :=
  h.desc (𝒞.χ m) (𝒞.χ₀ X ≫ 𝒞.truth) (by
    -- `m ≫ χ m = χ₀ A ≫ truth`, and `χ₀ A = g ≫ χ₀ X` since `Ω₀` is terminal.
    rw [(𝒞.isPullback m).w, ← Category.assoc, Subsingleton.elim (g ≫ 𝒞.χ₀ X) (𝒞.χ₀ A)])

@[reassoc (attr := simp)]
lemma inl_classifyingMap (h : IsPushout m g i n) [Mono m] :
    i ≫ classifyingMap 𝒞 h = 𝒞.χ m :=
  h.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_classifyingMap (h : IsPushout m g i n) [Mono m] :
    n ≫ classifyingMap 𝒞 h = 𝒞.χ₀ X ≫ 𝒞.truth :=
  h.inr_desc _ _ _

/-- **Main computation.**  Let `ι : H ⟶ D` (with `τ : H ⟶ Ω₀`) be a pullback of `truth` along
`classifyingMap 𝒞 h`, i.e. `H ↪ D` is the subobject classified by the glued map.  If the pushout
square is a universal colimit, then `n` factors as an isomorphism `n' : X ⟶ H` followed by `ι`,
and the square
```
  A --g ≫ n'--> H
  |             |
  m             ι
  v             v
  B -----i----> D
```
is a pullback.

Proof: `n` and `m ≫ i` lift through `H` (to `n'` and `i'`), since their composites with the glued
map are constant truth.  Pulling the pushout square back along `ι` gives a cube whose top face is
`A --𝟙--> A`, `A --g--> X`, `A --i'--> H`, `X --n'--> H`; its four vertical faces are pullbacks
(the face over `i` by pasting with the classifying square of `m`).  By universality the top face
is a pushout, and a pushout of an identity has invertible opposite edge `n'`. -/
theorem exists_isIso_comp_eq (h : IsPushout m g i n) [Mono m] (hu : IsUniversalColimit h.cocone)
    {H : C} {ι : H ⟶ D} {τ : H ⟶ 𝒞.Ω₀} (hH : IsPullback ι τ (classifyingMap 𝒞 h) 𝒞.truth) :
    ∃ n' : X ⟶ H, IsIso n' ∧ n' ≫ ι = n ∧ IsPullback (g ≫ n') m ι i := by
  -- `ι` is mono, being a pullback of the mono `truth`.
  have : Mono ι := hH.mono_fst_of_mono
  -- `n` lifts through `H`: its composite with the glued map is constant truth.
  obtain ⟨n', hn', -⟩ := hH.exists_lift n (𝒞.χ₀ X) (inr_classifyingMap 𝒞 h)
  -- `m ≫ i` lifts through `H`: its composite with the glued map is `m ≫ χ m`, constant truth.
  obtain ⟨i', hi', hi'τ⟩ := hH.exists_lift (m ≫ i) (𝒞.χ₀ A)
    (by rw [Category.assoc, inl_classifyingMap]; exact (𝒞.isPullback m).w)
  -- The top face of the cube commutes (check after composing with the mono `ι`).
  have w' : g ≫ n' = i' := by
    rw [← cancel_mono ι, Category.assoc, hn', hi', h.w]
  -- The four vertical faces of the cube are pullbacks.
  have hm : IsPullback (𝟙 A) (𝟙 A) m m := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  have hg : IsPullback g (𝟙 A) (𝟙 X) g := IsPullback.of_id_snd
  have hi : IsPullback i' m ι i := by
    -- Paste with `hH`: the outer rectangle is the classifying pullback square of `m`.
    refine IsPullback.of_right ?_ hi' hH.flip
    rw [hi'τ, inl_classifyingMap]
    exact (𝒞.isPullback m).flip
  have hn : IsPullback n' (𝟙 X) ι n :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hn', Category.id_comp]⟩
  -- By universality of the given pushout, the top face is a pushout.
  have top : IsPushout (𝟙 A) g i' n' :=
    isPushout_of_isUniversalColimit_of_cube h hu (by rw [Category.id_comp, w']) hm hg hi hn
  -- Its top edge is an identity, so the opposite edge `n'` is an isomorphism.
  refine ⟨n', top.isIso_inr_of_isIso, hn', ?_⟩
  rw [w']
  exact hi

/-- Both conclusions at once, for any chosen pullback `ι` of `truth` along the glued map:
`n` is mono, and the pushout square is a pullback square. -/
theorem mono_and_isPullback (h : IsPushout m g i n) [Mono m] (hu : IsUniversalColimit h.cocone)
    {H : C} {ι : H ⟶ D} {τ : H ⟶ 𝒞.Ω₀} (hH : IsPullback ι τ (classifyingMap 𝒞 h) 𝒞.truth) :
    Mono n ∧ IsPullback m g i n := by
  obtain ⟨n', _, hn', hpb⟩ := exists_isIso_comp_eq 𝒞 h hu hH
  have : Mono ι := hH.mono_fst_of_mono
  constructor
  · -- `n = n' ≫ ι` is an isomorphism followed by a mono.
    rw [← hn']
    infer_instance
  · -- Transport the pullback square `hpb` along the isomorphism `n' : X ≅ H`.
    refine (hpb.of_iso (Iso.refl _) (asIso n').symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_).flip
    · simp
    · simp
    · simp [← hn']
    · simp

end MonoPushout

section Generic

variable [HasPullbacks C] [HasSubobjectClassifier C]

variable {A B X D : C} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D}

/-- In a category with pullbacks and a subobject classifier, the cobase change of a mono along
any map, in a universal pushout square, is mono. -/
theorem mono_of_isPushout_of_mono_of_isUniversal (h : IsPushout m g i n) [Mono m]
    (hu : IsUniversalColimit h.cocone) : Mono n := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  -- Use the pullback of `truth` along the glued classifying map.
  exact (MonoPushout.mono_and_isPullback 𝒞 h hu
    (IsPullback.of_hasPullback (MonoPushout.classifyingMap 𝒞 h) 𝒞.truth)).1

/-- In a category with pullbacks and a subobject classifier, a universal pushout square along a
mono is also a pullback square. -/
theorem isPullback_of_isPushout_of_mono_of_isUniversal (h : IsPushout m g i n) [Mono m]
    (hu : IsUniversalColimit h.cocone) : IsPullback m g i n := by
  obtain ⟨𝒞⟩ := HasSubobjectClassifier.exists_classifier (C := C)
  -- Use the pullback of `truth` along the glued classifying map.
  exact (MonoPushout.mono_and_isPullback 𝒞 h hu
    (IsPullback.of_hasPullback (MonoPushout.classifyingMap 𝒞 h) 𝒞.truth)).2

end Generic

section Topos

variable [HasFiniteLimits C] [SlicesCartesianClosed C] [HasSubobjectClassifier C]

variable {A B X D : C} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D} {n : X ⟶ D}

/-- **Pushouts of monos are monos** in an elementary topos (uses the input
`SlicesCartesianClosed C`, through universality): in a pushout square along a mono
`m`, the opposite edge `n` is mono. -/
theorem mono_of_isPushout_of_mono (h : IsPushout m g i n) [Mono m] : Mono n :=
  mono_of_isPushout_of_mono_of_isUniversal h (isUniversalColimit_of_isPushout h)

/-- Symmetric form of `mono_of_isPushout_of_mono`. -/
theorem mono_of_isPushout_of_mono' (h : IsPushout m g i n) [Mono g] : Mono i :=
  mono_of_isPushout_of_mono h.flip

/-- **A pushout along a mono is a pullback** in an elementary topos (uses the input
`SlicesCartesianClosed C`, through universality). -/
theorem isPullback_of_isPushout_of_mono (h : IsPushout m g i n) [Mono m] :
    IsPullback m g i n :=
  isPullback_of_isPushout_of_mono_of_isUniversal h (isUniversalColimit_of_isPushout h)

/-- Symmetric form of `isPullback_of_isPushout_of_mono`. -/
theorem isPullback_of_isPushout_of_mono' (h : IsPushout m g i n) [Mono g] :
    IsPullback m g i n :=
  (isPullback_of_isPushout_of_mono h.flip).flip

/-- Summary of the inputs to the (separate) van Kampen upgrade: with finite colimits, every mono
`m : A ⟶ B` has a pushout along every `g : A ⟶ X`; the cobase change is mono; the pushout square
is a pullback; and it is a universal colimit (stable under base change). -/
theorem pushout_along_mono [HasFiniteColimits C] {A B X : C} (m : A ⟶ B) [Mono m]
    (g : A ⟶ X) :
    Mono (pushout.inr m g) ∧ IsPullback m g (pushout.inl m g) (pushout.inr m g) ∧
      IsUniversalColimit (IsPushout.of_hasPushout m g).cocone :=
  ⟨mono_of_isPushout_of_mono (IsPushout.of_hasPushout m g),
    isPullback_of_isPushout_of_mono (IsPushout.of_hasPushout m g),
    isUniversalColimit_of_isPushout (IsPushout.of_hasPushout m g)⟩

end Topos

end ElementaryToposes
