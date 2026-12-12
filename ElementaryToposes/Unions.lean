/-
Effective binary unions of subobjects in an elementary topos.

For monos `u : U ⟶ X` and `v : V ⟶ X`, with intersection `I = U ×_X V` and pushout
`W = U ⨿_I V`, the induced map `w : W ⟶ X` is mono and represents the least upper bound of `U`
and `V` in `Subobject X`.  This union is stable under pullback, and agrees with the stock join of
`Mathlib.CategoryTheory.Subobject.Lattice` whenever that instance is available.

Inputs used: universality of pushouts (the cube lemma `isPushout_of_cube`, which rests on the
input `SlicesCartesianClosed C`) and, for the chosen representatives in `union`,
`HasFiniteColimits C`.  The classifier is not needed.  The least-upper-bound property of a pushout
(`mk_le_iff_of_isPushout`) holds in any category.

Proof sketch.  The family `U, V ⟶ W` is jointly epic after every base change, because
the pullback of the pushout is a pushout (`Unions.eq_of_isPushout_of_forall`).  Let
`g h : T ⟶ W` with `g ≫ w = h ≫ w`.  Cover `T` by the pieces on which `g` factors through `U`
or `V`, and cover each piece by the pieces on which `h` factors through `U` or `V`.  This gives
four kinds of pieces, lying over `U ×_X U, U ×_X V, V ×_X U, V ×_X V` (the four-piece cover of
the kernel pair `W ×_X W`, applied to the test pair `(g, h)`).  On each piece `g` and `h` agree:
by monicity of `u`, `v` on the diagonal pieces, by the gluing equation on `I` on the cross
pieces.  Hence `g = h` and `w` is mono.  The pushout property gives the least-upper-bound
property.  Stability under pullback along `f : Y ⟶ X`: pull back the pushout square along
`W ×_X Y ⟶ W` (universality); the result is a pushout with legs the pullbacks of `u` and `v`,
so its mono to `Y` lies below every common upper bound of the pulled-back subobjects.
-/
import ElementaryToposes.MonoPushout
import ElementaryToposes.Regular
import Mathlib.CategoryTheory.Subobject.Lattice

namespace ElementaryToposes

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] [SlicesCartesianClosed C]

namespace Unions

/-!
### Helpers

Generic facts about a pushout square `p ≫ iU = q ≫ iV` presenting `W` from `U ← I → V`, kept in
the namespace `ElementaryToposes.Unions`.  The first one holds in any category; the other three
use universality of pushouts (`isPushout_of_cube`, hence `SlicesCartesianClosed C`).
-/

omit [HasFiniteLimits C] [SlicesCartesianClosed C] in
/-- Helper (gluing factorizations).  If `W` is a pushout of `U ← I → V` and `w : W ⟶ X` is mono,
then `mk w ≤ S` as soon as both `iU ≫ w` and `iV ≫ w` factor through `S`.  The two
factorizations agree on `I` because `S.arrow` is mono, so they glue along the pushout.
No intersection hypothesis is needed. -/
theorem mk_le_of_isPushout {I U V W X : C} {p : I ⟶ U} {q : I ⟶ V} {iU : U ⟶ W} {iV : V ⟶ W}
    (hW : IsPushout p q iU iV) {w : W ⟶ X} [Mono w] {S : Subobject X}
    (a : U ⟶ (S : C)) (ha : a ≫ S.arrow = iU ≫ w) (b : V ⟶ (S : C))
    (hb : b ≫ S.arrow = iV ≫ w) : Subobject.mk w ≤ S := by
  -- the two factorizations agree on the overlap `I`, by monicity of `S.arrow`
  have hab : p ≫ a = q ≫ b := by
    rw [← cancel_mono S.arrow, Category.assoc, Category.assoc, ha, hb, hW.w_assoc]
  -- glue them to a factorization of `w` through `S`
  refine Subobject.mk_le_of_comm (hW.desc a b hab) (hW.hom_ext ?_ ?_)
  · rw [hW.inl_desc_assoc, ha]
  · rw [hW.inr_desc_assoc, hb]

/-- Helper (base change of a pushout).  Pull back the pushout square `hW` along any
`t : T ⟶ W`, given pullback squares `hU`, `hV` of the two legs along `t`.  Then the
pulled-back legs `iU' : U' ⟶ T` and `iV' : V' ⟶ T` again form a pushout square, over the
pullback of the overlap.  This is universality of pushouts (the cube lemma `isPushout_of_cube`).
-/
theorem exists_isPushout_of_isPullback {I U V W : C} {p : I ⟶ U} {q : I ⟶ V} {iU : U ⟶ W}
    {iV : V ⟶ W} (hW : IsPushout p q iU iV) {T U' V' : C} (t : T ⟶ W)
    {iU' : U' ⟶ T} {gU : U' ⟶ U} (hU : IsPullback iU' gU t iU)
    {iV' : V' ⟶ T} {gV : V' ⟶ V} (hV : IsPullback iV' gV t iV) :
    ∃ (I' : C) (p' : I' ⟶ U') (q' : I' ⟶ V'), IsPushout p' q' iU' iV' := by
  -- the new overlap `I'` is the pullback of `p` along `gU`
  have hm : IsPullback (pullback.fst gU p) (pullback.snd gU p) gU p :=
    IsPullback.of_hasPullback gU p
  -- the induced map `q' : I' ⟶ V'`
  have hcomm : (pullback.fst gU p ≫ iU') ≫ t = (pullback.snd gU p ≫ q) ≫ iV := by
    rw [Category.assoc, hU.w, ← Category.assoc, pullback.condition, Category.assoc, hW.w,
      Category.assoc]
  obtain ⟨q', hq'₁, hq'₂⟩ := hV.exists_lift _ _ hcomm
  -- the face of the cube over `q` is a pullback: cancel the pullback square `hV` from the
  -- composite rectangle, which is the pasting of `hm` and `hU`
  have hg : IsPullback q' (pullback.snd gU p) gV q := by
    have s := hm.paste_horiz hU
    rw [← hq'₁, hW.w] at s
    exact s.of_right hq'₂ hV
  exact ⟨_, _, _, isPushout_of_cube hW hq'₁.symm hm hg hU hV⟩

/-- Helper (joint epimorphicity after base change).  Let `t : T ⟶ W` be a map into the pushout.
Two maps `α β : T ⟶ Z` are equal as soon as `s ≫ α = s ≫ β` for every `s : S ⟶ T` such that
`s ≫ t` factors through `iU` or through `iV`. -/
theorem eq_of_isPushout_of_forall {I U V W : C} {p : I ⟶ U} {q : I ⟶ V} {iU : U ⟶ W}
    {iV : V ⟶ W} (hW : IsPushout p q iU iV) {T Z : C} (t : T ⟶ W) {α β : T ⟶ Z}
    (H : ∀ (S : C) (s : S ⟶ T), ((∃ a, s ≫ t = a ≫ iU) ∨ ∃ b, s ≫ t = b ≫ iV) →
      s ≫ α = s ≫ β) : α = β := by
  -- the pullbacks of `iU` and `iV` along `t` are the legs of a pushout square with tip `T`
  obtain ⟨_, _, _, h⟩ := exists_isPushout_of_isPullback hW t (IsPullback.of_hasPullback t iU)
    (IsPullback.of_hasPullback t iV)
  exact h.hom_ext (H _ _ (Or.inl ⟨_, pullback.condition⟩))
    (H _ _ (Or.inr ⟨_, pullback.condition⟩))

/-- Helper (hard half of pullback stability).  Let `W` be a pushout of `U ← I → V`, with a mono
`w : W ⟶ X` restricting to the monos `u = iU ≫ w` and `v = iV ≫ w`.  For `f : Y ⟶ X`, the
pullback of `mk w` along `f` lies below every subobject `S` of `Y` which contains the
pullbacks of `mk u` and `mk v`.  Indeed, the pullback of the pushout square along
`W ×_X Y ⟶ W` is again a pushout, with legs the pullbacks of `u` and `v`. -/
theorem pullback_mk_le_of_isPushout {I U V W X Y : C} {p : I ⟶ U} {q : I ⟶ V}
    {iU : U ⟶ W} {iV : V ⟶ W} (hW : IsPushout p q iU iV) {w : W ⟶ X} [Mono w] (f : Y ⟶ X)
    {u : U ⟶ X} [Mono u] {v : V ⟶ X} [Mono v] (hwU : iU ≫ w = u) (hwV : iV ≫ w = v)
    {S : Subobject Y} (hu : (Subobject.pullback f).obj (Subobject.mk u) ≤ S)
    (hv : (Subobject.pullback f).obj (Subobject.mk v) ≤ S) :
    (Subobject.pullback f).obj (Subobject.mk w) ≤ S := by
  -- represent the three pulled-back subobjects by the chosen pullbacks
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback w f)]
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback u f)] at hu
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback v f)] at hv
  -- the pullback of `u` along `f` is the pullback of `iU` along `W ×_X Y ⟶ W`
  have hU : IsPullback (pullback.lift (pullback.fst u f ≫ iU) (pullback.snd u f)
      (by rw [Category.assoc, hwU, pullback.condition])) (pullback.fst u f)
      (pullback.fst w f) iU := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback w f).flip
    rw [pullback.lift_snd, hwU]
    exact (IsPullback.of_hasPullback u f).flip
  -- likewise for `v`
  have hV : IsPullback (pullback.lift (pullback.fst v f ≫ iV) (pullback.snd v f)
      (by rw [Category.assoc, hwV, pullback.condition])) (pullback.fst v f)
      (pullback.fst w f) iV := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback w f).flip
    rw [pullback.lift_snd, hwV]
    exact (IsPullback.of_hasPullback v f).flip
  -- the pulled-back square is a pushout; glue the factorizations through `S`
  obtain ⟨_, _, _, hW'⟩ := exists_isPushout_of_isPullback hW (pullback.fst w f) hU hV
  exact mk_le_of_isPushout hW' (Subobject.ofMkLE _ S hu)
    (by rw [Subobject.ofMkLE_arrow, pullback.lift_snd]) (Subobject.ofMkLE _ S hv)
    (by rw [Subobject.ofMkLE_arrow, pullback.lift_snd])

end Unions

section Presentation

variable {X U V I W : C} {u : U ⟶ X} {v : V ⟶ X} [Mono u] [Mono v]
  {p : I ⟶ U} {q : I ⟶ V} (hI : IsPullback p q u v)
  {iU : U ⟶ W} {iV : V ⟶ W} (hW : IsPushout p q iU iV) {w : W ⟶ X}
  (hwU : iU ≫ w = u) (hwV : iV ≫ w = v)

include hI hW hwU hwV

/-- **Effective unions.** The map to `X` from the pushout of two subobjects over their
intersection is a monomorphism. -/
theorem mono_of_isPushout_of_isPullback : Mono w := by
  -- Two maps into `W`, each factoring through `iU` or through `iV`, which agree after `w`,
  -- are equal.
  have key : ∀ {S : C} (g h : S ⟶ W), ((∃ a, g = a ≫ iU) ∨ ∃ b, g = b ≫ iV) →
      ((∃ a, h = a ≫ iU) ∨ ∃ b, h = b ≫ iV) → g ≫ w = h ≫ w → g = h := by
    intro S g h hg hh hgh
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hh with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [Category.assoc, hwU, hwV] at hgh
    · -- both through `U`: cancel the mono `u`
      rw [(cancel_mono u).mp hgh]
    · -- through `U` and `V`: factor through the intersection `I` and use the gluing equation
      obtain ⟨l, rfl, rfl⟩ := hI.exists_lift a b hgh
      simp only [Category.assoc, hW.w]
    · -- through `V` and `U`: likewise
      obtain ⟨l, rfl, rfl⟩ := hI.exists_lift b a hgh.symm
      simp only [Category.assoc, hW.w]
    · -- both through `V`: cancel the mono `v`
      rw [(cancel_mono v).mp hgh]
  constructor
  intro T g h hgh
  -- Cover `T` by the pieces where `g` factors through `U` or `V` ...
  refine Unions.eq_of_isPushout_of_forall hW g (fun S s hs => ?_)
  -- ... and each piece by the pieces where `h` factors through `U` or `V`.
  refine Unions.eq_of_isPushout_of_forall hW (s ≫ h) (fun S' s' hs' => ?_)
  refine key _ _ ?_ hs' (by simp only [Category.assoc, hgh])
  rcases hs with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨s' ≫ a, by rw [ha, Category.assoc]⟩
  · exact Or.inr ⟨s' ≫ b, by rw [hb, Category.assoc]⟩

omit [HasFiniteLimits C] [SlicesCartesianClosed C] hI in
/-- The pushout over the intersection represents the least upper bound of the two subobjects
(this holds in any category; only the pushout square is used). -/
theorem mk_le_iff_of_isPushout [Mono w] (S : Subobject X) :
    Subobject.mk w ≤ S ↔ Subobject.mk u ≤ S ∧ Subobject.mk v ≤ S := by
  constructor
  · -- `u` and `v` factor through `w`
    intro h
    exact ⟨(Subobject.mk_le_mk_of_comm iU hwU).trans h,
      (Subobject.mk_le_mk_of_comm iV hwV).trans h⟩
  · -- glue the two factorizations through `S` along the pushout
    rintro ⟨hU, hV⟩
    exact Unions.mk_le_of_isPushout hW (Subobject.ofMkLE u S hU)
      (by rw [Subobject.ofMkLE_arrow, hwU]) (Subobject.ofMkLE v S hV)
      (by rw [Subobject.ofMkLE_arrow, hwV])

end Presentation

variable [HasFiniteColimits C]

/-- The union of two subobjects, represented by the pushout of their representatives over their
(chosen) intersection. -/
noncomputable def union {X : C} (A B : Subobject X) : Subobject X :=
  haveI := mono_of_isPushout_of_isPullback (IsPullback.of_hasPullback A.arrow B.arrow)
    (IsPushout.of_hasPushout (pullback.fst A.arrow B.arrow) (pullback.snd A.arrow B.arrow))
    (pushout.inl_desc A.arrow B.arrow pullback.condition)
    (pushout.inr_desc A.arrow B.arrow pullback.condition)
  Subobject.mk (pushout.desc A.arrow B.arrow pullback.condition)

/-- `union A B` is the least upper bound of `A` and `B`. -/
theorem union_le_iff {X : C} (A B S : Subobject X) : union A B ≤ S ↔ A ≤ S ∧ B ≤ S := by
  -- the defining presentation of `union A B`
  have hI := IsPullback.of_hasPullback A.arrow B.arrow
  have hW := IsPushout.of_hasPushout (pullback.fst A.arrow B.arrow) (pullback.snd A.arrow B.arrow)
  have hwU := pushout.inl_desc A.arrow B.arrow pullback.condition
  have hwV := pushout.inr_desc A.arrow B.arrow pullback.condition
  have := mono_of_isPushout_of_isPullback hI hW hwU hwV
  have h := mk_le_iff_of_isPushout hW hwU hwV S
  rw [Subobject.mk_arrow, Subobject.mk_arrow] at h
  exact h

theorem le_union_left {X : C} (A B : Subobject X) : A ≤ union A B :=
  ((union_le_iff A B _).mp le_rfl).1

theorem le_union_right {X : C} (A B : Subobject X) : B ≤ union A B :=
  ((union_le_iff A B _).mp le_rfl).2

/-- A pushout of two subobjects over a common part, whose induced map `w` is mono, represents
their union.  (For the pushout over the intersection, `w` is mono by
`mono_of_isPushout_of_isPullback`.) -/
theorem mk_eq_union_of_isPushout {X U V I W : C} {u : U ⟶ X} {v : V ⟶ X}
    [Mono u] [Mono v] {p : I ⟶ U} {q : I ⟶ V}
    {iU : U ⟶ W} {iV : V ⟶ W} (hW : IsPushout p q iU iV) {w : W ⟶ X}
    (hwU : iU ≫ w = u) (hwV : iV ≫ w = v) [Mono w] :
    Subobject.mk w = union (Subobject.mk u) (Subobject.mk v) := by
  -- both sides are least upper bounds of `mk u` and `mk v`
  have h := mk_le_iff_of_isPushout hW hwU hwV
  apply le_antisymm
  · exact (h _).mpr ⟨le_union_left _ _, le_union_right _ _⟩
  · exact (union_le_iff _ _ _).mpr ((h _).mp le_rfl)

/-- The union agrees with the stock join on `Subobject X` whenever that join is defined. -/
theorem union_eq_sup [HasImages C] {X : C} (A B : Subobject X) : union A B = A ⊔ B :=
  -- both sides are least upper bounds of `A` and `B`
  le_antisymm ((union_le_iff A B _).mpr ⟨le_sup_left, le_sup_right⟩)
    (sup_le (le_union_left A B) (le_union_right A B))

/-- **Unions are stable under pullback.** -/
theorem pullback_union {X Y : C} (f : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback f).obj (union A B) =
      union ((Subobject.pullback f).obj A) ((Subobject.pullback f).obj B) := by
  apply le_antisymm
  · -- Hard inclusion: base change of the defining pushout of `union A B`.
    have hI := IsPullback.of_hasPullback A.arrow B.arrow
    have hW := IsPushout.of_hasPushout (pullback.fst A.arrow B.arrow)
      (pullback.snd A.arrow B.arrow)
    have hwU := pushout.inl_desc A.arrow B.arrow pullback.condition
    have hwV := pushout.inr_desc A.arrow B.arrow pullback.condition
    have := mono_of_isPushout_of_isPullback hI hW hwU hwV
    exact Unions.pullback_mk_le_of_isPushout hW f hwU hwV
      (by rw [Subobject.mk_arrow]; exact le_union_left _ _)
      (by rw [Subobject.mk_arrow]; exact le_union_right _ _)
  · -- Easy inclusion: pullback is monotone.
    rw [union_le_iff]
    exact ⟨(Subobject.pullback f).monotone (le_union_left A B),
      (Subobject.pullback f).monotone (le_union_right A B)⟩

/-- **Joins of subobjects are stable under pullback**, for the stock join (which exists when images
and binary coproducts exist; here the coproducts come from `HasFiniteColimits C` and, in an
elementary topos, the images from `hasImages`). -/
theorem pullback_sup [HasImages C] {X Y : C} (f : Y ⟶ X) (A B : Subobject X) :
    (Subobject.pullback f).obj (A ⊔ B) =
      (Subobject.pullback f).obj A ⊔ (Subobject.pullback f).obj B := by
  rw [← union_eq_sup, ← union_eq_sup, pullback_union]

end ElementaryToposes
