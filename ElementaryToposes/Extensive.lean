/-
Finite coproducts in an elementary topos are disjoint and universal; the topos is finitarily
extensive (`CategoryTheory.FinitaryExtensive`).

Inputs used: `HasFiniteColimits C` (existence of finite coproducts), universality of colimits
(`SlicesCartesianClosed C`), and the classifier (through the mono-pushout theorem).

Proof sketch.  Universality of the colimit `0 ⨿ 0 = 0` (the cofan of identities)
makes the initial object strict (stock `hasStrictInitial_of_isUniversal`).
Presenting `A ⨿ B` as the pushout of `A ← 0 → B`, the mono-pushout theorem makes the coprojections
monic, with initial intersection (disjointness).  For the van Kampen property of a binary
coproduct (`BinaryCofan.isVanKampen_iff`): if the top cofan of a map of binary cofans over a
colimiting cofan is colimiting, the left square is a pullback: a test map into the top vertex
lying over the left summand below is split by universality into its inverse images of the two
top summands; the second one is initial (disjointness and strictness), so the test map factors
through the left top coprojection, uniquely since that coprojection is monic, and compatibly
with the left summand below since the bottom coprojection is monic.  The right square follows
by symmetry.  The converse is universality.
-/
import ElementaryToposes.MonoPushout
import Mathlib.CategoryTheory.Extensive

namespace ElementaryToposes

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
  [SlicesCartesianClosed C] [HasSubobjectClassifier C]

section Helpers

/-! ### Auxiliary results used in the proof of `finitaryExtensive`

These are proved directly from universality of colimits (`isUniversalColimit`) and the
mono-pushout theorem (`mono_of_isPushout_of_mono`, `isPullback_of_isPushout_of_mono`), without
going through `FinitaryExtensive`. -/

omit [HasSubobjectClassifier C] in
/-- **Strictness of the initial object**, from universality of the colimit `⊥ ⨿ ⊥ = ⊥`
(stock `hasStrictInitial_of_isUniversal`). -/
theorem hasStrictInitialObjects_of_universality : HasStrictInitialObjects C :=
  -- The cofan `⊥ → ⊥ ← ⊥` of identities is colimiting since its left summand is initial and
  -- its right coprojection is invertible.
  hasStrictInitial_of_isUniversal (isUniversalColimit
    ((BinaryCofan.isColimit_iff_isIso_inr initialIsInitial _).mpr
      (inferInstanceAs (IsIso (𝟙 (⊥_ C))))).some)

omit [HasFiniteColimits C] [HasSubobjectClassifier C] in
/-- **Universality of binary coproducts**, unpacked: a binary cofan over a colimiting binary cofan
`c` whose two squares are pullbacks is colimiting. -/
theorem nonempty_isColimit_binaryCofan_of_isPullback {X Y : C} {c : BinaryCofan X Y}
    (hc : IsColimit c) {X' Y' : C} (c' : BinaryCofan X' Y') (αX : X' ⟶ X) (αY : Y' ⟶ Y)
    (f : c'.pt ⟶ c.pt) (hX : IsPullback c'.inl αX f c.inl)
    (hY : IsPullback c'.inr αY f c.inr) : Nonempty (IsColimit c') :=
  isUniversalColimit hc c' (mapPair αX αY) f
    (by ext ⟨⟨⟩⟩ <;> [exact hX.w.symm; exact hY.w.symm]) (.of_discrete _)
    (by rintro ⟨⟨⟩⟩ <;> assumption)

/-- **Disjointness of binary coproducts**: the coprojections of a colimiting binary cofan are
monic, with initial intersection.  The cofan is the pushout of `X ← ⊥ → Y`, and `⊥ ⟶ X` is mono
by strictness, so the mono-pushout theorem applies on both sides. -/
theorem mono_mono_isPullback_initial_of_isColimit {X Y : C} {c : BinaryCofan X Y}
    (hc : IsColimit c) :
    Mono c.inl ∧ Mono c.inr ∧ IsPullback (initial.to X) (initial.to Y) c.inl c.inr := by
  have := hasStrictInitialObjects_of_universality (C := C)
  have h : IsPushout (initial.to X) (initial.to Y) c.inl c.inr :=
    IsPushout.of_is_coproduct hc initialIsInitial
  exact ⟨mono_of_isPushout_of_mono' h, mono_of_isPushout_of_mono h,
    isPullback_of_isPushout_of_mono h⟩

/-- **Key step of extensivity.**  Given a map of colimiting binary cofans
```
  X' --c'.inl--> c'.pt <--c'.inr-- Y'
  |αX             |f                |αY
  v               v                 v
  X  --c.inl-->  c.pt  <--c.inr--  Y
```
the left square is a pullback.  Uniqueness of lifts: `c'.inl` is mono.  Existence: for
`a : T ⟶ c'.pt` and `b : T ⟶ X` with `a ≫ f = b ≫ c.inl`, universality of `c'` splits `T` as the
coproduct of the inverse images of `X'` and `Y'`; the latter maps to `X ×_{c.pt} Y`, which is
initial (disjointness), hence is initial (strictness); so the inverse image of `X'` is all of `T`,
i.e. `a` factors through `c'.inl`.  The second equation follows since `c.inl` is mono. -/
theorem isPullback_inl_of_isColimit_of_isColimit {X Y : C} {c : BinaryCofan X Y}
    (hc : IsColimit c) {X' Y' : C} {c' : BinaryCofan X' Y'} (hc' : IsColimit c')
    (αX : X' ⟶ X) (αY : Y' ⟶ Y) (f : c'.pt ⟶ c.pt) (hX : αX ≫ c.inl = c'.inl ≫ f)
    (hY : αY ≫ c.inr = c'.inr ≫ f) : IsPullback c'.inl αX f c.inl := by
  have := hasStrictInitialObjects_of_universality (C := C)
  obtain ⟨hmono, -, hdisj⟩ := mono_mono_isPullback_initial_of_isColimit hc
  obtain ⟨hmono', -, -⟩ := mono_mono_isPullback_initial_of_isColimit hc'
  refine IsPullback.mk' hX.symm ?_ ?_
  · -- Uniqueness of lifts: `c'.inl` is mono.
    intro T φ φ' h₁ _
    exact (cancel_mono c'.inl).1 h₁
  · -- Existence of lifts.
    intro T a b hab
    -- Pull back `c'` along `a`: by universality the two inverse images form a coproduct of `T`.
    have hd : Nonempty (IsColimit (BinaryCofan.mk (pullback.fst a c'.inl)
        (pullback.fst a c'.inr))) :=
      nonempty_isColimit_binaryCofan_of_isPullback hc' _ (pullback.snd a c'.inl)
        (pullback.snd a c'.inr) a (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    -- The inverse image of `Y'` maps to `X ×_{c.pt} Y = ⊥`, so it is initial.
    have hinit : IsInitial (pullback a c'.inr) := by
      refine IsInitial.ofStrict (hdisj.lift (pullback.fst a c'.inr ≫ b)
        (pullback.snd a c'.inr ≫ αY) ?_) initialIsInitial
      simp only [Category.assoc]
      rw [← hab, hY, pullback.condition_assoc]
    -- Hence the inverse image of `X'` is all of `T`.
    have : IsIso (pullback.fst a c'.inl) :=
      (BinaryCofan.isColimit_iff_isIso_inl hinit _).1 hd
    refine ⟨inv (pullback.fst a c'.inl) ≫ pullback.snd a c'.inl, ?_, ?_⟩
    · rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    · rw [← cancel_mono c.inl, Category.assoc, hX, Category.assoc, ← pullback.condition_assoc,
        IsIso.inv_hom_id_assoc, hab]

end Helpers

/-- **An elementary topos is finitarily extensive** (uses both inputs and the classifier). -/
theorem finitaryExtensive : FinitaryExtensive C := by
  constructor
  intro X Y c hc
  rw [BinaryCofan.isVanKampen_iff]
  intro X' Y' c' αX αY f hX hY
  constructor
  · -- A colimiting cofan over `c` has pullback squares (key step, applied to both sides).
    rintro ⟨hc'⟩
    exact ⟨isPullback_inl_of_isColimit_of_isColimit hc hc' αX αY f hX hY,
      isPullback_inl_of_isColimit_of_isColimit (BinaryCofan.isColimitFlip hc)
        (BinaryCofan.isColimitFlip hc') αY αX f hY hX⟩
  · -- Conversely, pullback squares give a colimit: universality.
    rintro ⟨h₁, h₂⟩
    exact nonempty_isColimit_binaryCofan_of_isPullback hc c' αX αY f h₁ h₂

omit [HasSubobjectClassifier C] in
/-- The initial object is strict (no classifier needed: universality of `⊥ ⨿ ⊥ = ⊥`). -/
theorem hasStrictInitialObjects : HasStrictInitialObjects C :=
  hasStrictInitialObjects_of_universality

/-- **Coproducts are disjoint**: the coprojections of a binary coproduct are monic. -/
theorem mono_inl_of_isColimit {X Y : C} {c : BinaryCofan X Y} (hc : IsColimit c) :
    Mono c.inl :=
  have := (finitaryExtensive (C := C))
  FinitaryExtensive.mono_inl_of_isColimit hc

/-- **Coproducts are disjoint**: the coprojections of a binary coproduct are monic. -/
theorem mono_inr_of_isColimit {X Y : C} {c : BinaryCofan X Y} (hc : IsColimit c) :
    Mono c.inr :=
  have := (finitaryExtensive (C := C))
  FinitaryExtensive.mono_inr_of_isColimit hc

/-- **Coproducts are disjoint**: the two coprojections of a binary coproduct have initial
intersection. -/
theorem isPullback_initial_of_isColimit {X Y : C} {c : BinaryCofan X Y} (hc : IsColimit c) :
    IsPullback (initial.to X) (initial.to Y) c.inl c.inr :=
  have := (finitaryExtensive (C := C))
  FinitaryExtensive.isPullback_initial_to_binaryCofan hc

/-- **Coproducts are universal**: binary coproducts are van Kampen colimits. -/
theorem isVanKampenColimit_of_isColimit_binaryCofan {X Y : C} {c : BinaryCofan X Y}
    (hc : IsColimit c) : IsVanKampenColimit c :=
  have := (finitaryExtensive (C := C))
  FinitaryExtensive.van_kampen' c hc

end ElementaryToposes
