/-
Closed objects for a subterminal `P`.

For an object `P` of a cartesian monoidal category, an object `X` is *closed* (for the closed
subtopos complementary to the open subtopos determined by `P`) if the first projection
`fst P X : P ⊗ X ⟶ P` is an isomorphism.  Equivalently, for every object `T` admitting a map
`T ⟶ P` there is exactly one map `T ⟶ X`.  This criterion is independent of the choice of
products, and shows that closed objects are closed under isomorphisms and under all limits that
exist (including the empty limit).  Hence the inclusion of the full subcategory creates limits.

Everything here is proved independently (no intermediate hypotheses).
Reference: Johnstone, *Elephant* A4.5.3; Mac Lane–Moerdijk ch. V.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.Subterminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

namespace ElementaryToposes

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w w' v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace ClosedSubtopos

variable (P : C)

/-- `X` is closed for `P` if the projection `P ⊗ X ⟶ P` is invertible. -/
def closedObj : ObjectProperty C := fun X => IsIso (fst P X)

/-- The full subcategory of closed objects: the closed complement of the open determined by
`P`. -/
abbrev ClosedComplement := (closedObj P).FullSubcategory

variable {P}

/-- **Characterization of closed objects**: `X` is closed iff every object over `P` has exactly
one map to `X`. -/
theorem closedObj_iff (X : C) :
    closedObj P X ↔ ∀ ⦃T : C⦄ (_ : T ⟶ P), Nonempty (Unique (T ⟶ X)) := by
  constructor
  · -- If `fst P X` is invertible, a map `x : T ⟶ X` is determined by `lift t x : T ⟶ P ⊗ X`,
    -- which is forced to be `t ≫ inv (fst P X)`.
    intro hX T t
    have : IsIso (fst P X) := hX
    have key : ∀ x : T ⟶ X, x = t ≫ inv (fst P X) ≫ snd P X := by
      intro x
      have h : lift t x = t ≫ inv (fst P X) := by
        rw [IsIso.eq_comp_inv, lift_fst]
      rw [← Category.assoc, ← h, lift_snd]
    exact ⟨{ default := t ≫ inv (fst P X) ≫ snd P X, uniq := key }⟩
  · -- Conversely, the inverse of `fst P X` is `lift (𝟙 P) x₀` for the unique `x₀ : P ⟶ X`.
    intro h
    obtain ⟨u⟩ := h (𝟙 P)
    -- `P ⊗ X` lies over `P` via `fst`, so it has at most one map to `X`
    obtain ⟨v⟩ := h (fst P X)
    show IsIso (fst P X)
    refine ⟨⟨lift (𝟙 P) u.default, ?_, lift_fst _ _⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact Subsingleton.elim _ _

/-- The unique map into a closed object from an object over `P`: explicitly
`T ⟶ P ≅ P ⊗ X ⟶ X`. -/
noncomputable def closedObj.lift {X : C} (hX : closedObj P X) {T : C} (t : T ⟶ P) : T ⟶ X :=
  haveI : IsIso (fst P X) := hX
  t ≫ inv (fst P X) ≫ snd P X

/-- Maps from an object over `P` to a closed object are unique. -/
theorem closedObj.hom_ext {X : C} (hX : closedObj P X) {T : C} (t : T ⟶ P) (x y : T ⟶ X) :
    x = y :=
  have := ((closedObj_iff X).mp hX t).some
  Subsingleton.elim x y

instance closedObj_isClosedUnderIsomorphisms : (closedObj P).IsClosedUnderIsomorphisms := by
  constructor
  intro X Y e hX
  rw [closedObj_iff] at hX ⊢
  intro T t
  obtain ⟨u⟩ := hX t
  -- composition with `e.hom` transports the unique map `T ⟶ X` to a unique map `T ⟶ Y`
  refine ⟨{ default := u.default ≫ e.hom, uniq := fun y => ?_ }⟩
  rw [← Iso.comp_inv_eq]
  exact u.uniq _

/-- Closed objects are closed under all limits that exist, of any shape. -/
instance closedObj_isClosedUnderLimitsOfShape (J : Type w) [Category.{w'} J] :
    (closedObj P).IsClosedUnderLimitsOfShape J := by
  constructor
  rintro X ⟨h⟩
  rw [closedObj_iff]
  intro T t
  -- The unique maps `T ⟶ h.diag.obj j` automatically form a cone over the diagram.
  let c : Cone h.diag :=
    { pt := T
      π :=
        { app := fun j => closedObj.lift (h.prop_diag_obj j) t
          naturality := fun _ j' _ => closedObj.hom_ext (h.prop_diag_obj j') t _ _ } }
  -- Its induced map is the required map; uniqueness holds componentwise.
  exact ⟨{ default := h.isLimit.lift c
           uniq := fun y =>
             h.isLimit.hom_ext fun j => closedObj.hom_ext (h.prop_diag_obj j) t _ _ }⟩

instance closedObj_isClosedUnderFiniteLimits : (closedObj P).IsClosedUnderFiniteLimits where

/-- Terminal objects are closed. -/
theorem closedObj_of_isTerminal {T : C} (hT : IsTerminal T) : closedObj P T := by
  rw [closedObj_iff]
  intro S _
  exact ⟨{ default := hT.from S, uniq := fun _ => hT.hom_ext _ _ }⟩

/-- The unit object (a terminal object) is closed, for every `P`. -/
theorem closedObj_tensorUnit : closedObj P (𝟙_ C) :=
  closedObj_of_isTerminal isTerminalTensorUnit

/-- `P` is closed for itself iff `P` is subterminal. -/
theorem closedObj_self_iff : closedObj P P ↔ IsSubterminal P :=
  ⟨fun h _ f g => closedObj.hom_ext h f f g,
    fun hP => (closedObj_iff P).2 fun _ t => ⟨{ default := t, uniq := fun _ => hP _ _ }⟩⟩

/-- For subterminal `P`, the object `P` is an initial object of the closed complement: every
closed object receives exactly one map from `P`. -/
noncomputable def isInitialSelf (hP : IsSubterminal P) :
    IsInitial (⟨P, closedObj_self_iff.2 hP⟩ : ClosedComplement P) :=
  IsInitial.ofUniqueHom (fun Z => ObjectProperty.homMk (closedObj.lift Z.property (𝟙 P)))
    (fun Z f => by
      ext
      exact closedObj.hom_ext Z.property (𝟙 P) _ _)

/-- **Exponential ideal**: if `K` is closed then so is `Y ⟹ K` for every `Y`. -/
theorem closedObj_ihom [MonoidalClosed C] {K : C} (hK : closedObj P K) (Y : C) :
    closedObj P ((ihom Y).obj K) := by
  rw [closedObj_iff]
  intro T t
  -- Maps `T ⟶ (Y ⟹ K)` are curried maps `Y ⊗ T ⟶ K`, and `Y ⊗ T` lies over `P` via
  -- `snd Y T ≫ t`, so there is exactly one of them.
  refine ⟨{ default := MonoidalClosed.curry (closedObj.lift hK (snd Y T ≫ t))
            uniq := fun f => ?_ }⟩
  show f = MonoidalClosed.curry _
  rw [← MonoidalClosed.curry_uncurry f]
  exact congrArg MonoidalClosed.curry (closedObj.hom_ext hK (snd Y T ≫ t) _ _)

/-- In the full subcategory of closed objects, monomorphisms are monomorphisms in `C`. -/
theorem mono_hom_of_mono [HasPullbacks C] {A Z : ClosedComplement P} (m : A ⟶ Z) [Mono m] :
    Mono m.hom := by
  -- The kernel pair of `m.hom` is a limit of closed objects, hence closed.
  have hK : closedObj P (pullback m.hom m.hom) :=
    (closedObj P).prop_limit _ (by rintro (_ | _ | _) <;> first | exact A.2 | exact Z.2)
  let K : ClosedComplement P := ⟨_, hK⟩
  -- Its two projections, viewed in the full subcategory, are equalized by `m`, hence equal.
  have h : (ObjectProperty.homMk (pullback.fst m.hom m.hom) : K ⟶ A) =
      ObjectProperty.homMk (pullback.snd m.hom m.hom) := by
    rw [← cancel_mono m]
    ext
    exact pullback.condition
  have h' : pullback.fst m.hom m.hom = pullback.snd m.hom m.hom :=
    congrArg InducedCategory.Hom.hom h
  -- A map whose kernel pair projections agree is a monomorphism.
  constructor
  intro T g g' hg
  calc g = pullback.lift g g' hg ≫ pullback.fst m.hom m.hom := (pullback.lift_fst _ _ _).symm
    _ = pullback.lift g g' hg ≫ pullback.snd m.hom m.hom := by rw [h']
    _ = g' := pullback.lift_snd _ _ _

/-- A subobject `A ↪ Z` of a closed object is closed iff it contains `P ⊗ Z ↪ Z`, i.e. iff
the projection `snd P Z` factors through it. -/
theorem closedObj_iff_of_mono {A Z : C} (hZ : closedObj P Z) (m : A ⟶ Z) [Mono m] :
    closedObj P A ↔ ∃ k : P ⊗ Z ⟶ A, k ≫ m = snd P Z := by
  constructor
  · -- `P ⊗ Z` lies over `P` via `fst`, so it has a map `k` to the closed object `A`;
    -- `k ≫ m` and `snd P Z` agree as maps into the closed object `Z`.
    intro hA
    exact ⟨closedObj.lift hA (fst P Z), closedObj.hom_ext hZ (fst P Z) _ _⟩
  · rintro ⟨k, -⟩
    rw [closedObj_iff]
    intro T t
    -- Existence: `T ⟶ P ⊗ Z ⟶ A`, using the unique map `T ⟶ Z`.
    -- Uniqueness: two maps `T ⟶ A` agree after composing with the mono `m`, by closedness of `Z`.
    exact ⟨{ default := lift t (closedObj.lift hZ t) ≫ k
             uniq := fun x => (cancel_mono m).mp (closedObj.hom_ext hZ t _ _) }⟩

/-- For every `h : X ⟶ Z` the square `P ◁ h`, `snd P X`, `snd P Z`, `h` is a pullback (for any
`P`).  For subterminal `P` this says that the subobject `P_Z = P ⊗ Z ↪ Z` pulls back along `h`
to `P_X`; for a mono `h = a`, it says that `P ⊗ A` is the intersection of `A` and `P_X`. -/
theorem isPullback_whiskerLeft_snd {X Z : C} (h : X ⟶ Z) :
    IsPullback (P ◁ h) (snd P X) (snd P Z) h := by
  refine ⟨⟨whiskerLeft_snd P h⟩, ⟨PullbackCone.IsLimit.mk (whiskerLeft_snd P h)
    (fun s => lift (s.fst ≫ fst P Z) s.snd) (fun s => ?_) (fun s => lift_snd _ _)
    (fun s m h₁ h₂ => ?_)⟩⟩
  · -- the lift composed with `P ◁ h` has components `s.fst ≫ fst` and `s.snd ≫ h = s.fst ≫ snd`
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
    · rw [lift_snd, h₂]

/-- For subterminal `P`, the projection `P ⊗ X ⟶ X` is mono: it represents the subobject
`P_X = P ⊗ X ↪ X`. -/
theorem mono_snd {P : C} (hP : IsSubterminal P) (X : C) : Mono (snd P X) := by
  constructor
  intro T a b h
  -- the first components agree since `P` is subterminal, the second ones by hypothesis
  exact CartesianMonoidalCategory.hom_ext _ _ (hP _ _) h

end ClosedSubtopos

end ElementaryToposes
