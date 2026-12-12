/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The diagram argument follows Garner and Lack, "On the axioms for adhesive
and quasiadhesive categories", Lemma 2.2 and Proposition 3.1.
-/
import ToposPort.Adhesive
import Mathlib.CategoryTheory.Adhesive.Basic

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe v u
namespace ToposPort
open CategoryTheory CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] [HasPullbacks C]

omit [HasPullbacks C] in
/-- The cube form of stability of a pushout. -/
theorem universalPushout_cube
    {W X Y Z W' X' Y' Z' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    (H : IsPushout f g h i) (hu : IsUniversalColimit H.cocone)
    (aW : W' ⟶ W) (aX : X' ⟶ X) (aY : Y' ⟶ Y) (aZ : Z' ⟶ Z)
    (hf : IsPullback f' aW aX f) (hg : IsPullback g' aW aY g)
    (hh : IsPullback h' aX aZ h) (hi : IsPullback i' aY aZ i)
    (w : CommSq f' g' h' i') : IsPushout f' g' h' i' := by
  refine ⟨w, hu w.cocone
    ⟨by rintro (_ | _ | _); exacts [aW, aX, aY], ?_⟩ aZ ?_ ?_ ?_⟩
  · rintro j _ (_ | _ | _)
    · simp
    exacts [hf.w, hg.w]
  · ext (_ | _ | _)
    · simp [hh.w, hf.w_assoc]
    exacts [hh.w.symm, hi.w.symm]
  · rintro j _ (_ | _ | _)
    · dsimp
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    exacts [hf, hg]
  · rintro (_ | _ | _)
    · dsimp; rw [PushoutCocone.condition_zero]
      exact hf.paste_horiz hh
    exacts [hh, hi]

/-- Pullback squares can be checked on the two pieces of a universal pushout,
provided that the upper pieces also form a pushout. -/
theorem isPullback_of_universalPushout
    {W X Y Z W' X' Y' Z' T T' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    (H : IsPushout f g h i) (hu : IsUniversalColimit H.cocone)
    (H' : IsPushout f' g' h' i')
    (aW : W' ⟶ W) (aX : X' ⟶ X) (aY : Y' ⟶ Y) (aZ : Z' ⟶ Z)
    (hf : IsPullback f' aW aX f) (hg : IsPullback g' aW aY g)
    (hh : CommSq h' aX aZ h) (hi : CommSq i' aY aZ i)
    (u : Z' ⟶ T') (v : Z ⟶ T) (b : T' ⟶ T)
    (w : CommSq u aZ b v)
    (hx : IsPullback (h' ≫ u) aX b (h ≫ v))
    (hy : IsPullback (i' ≫ u) aY b (i ≫ v)) : IsPullback u aZ b v := by
  let k := pullback.lift u aZ w.w
  have px : IsPullback (h' ≫ k) aX (pullback.snd b v) h := by
    apply IsPullback.of_right (t := (IsPullback.of_hasPullback b v))
    · simpa [k] using hx
    · simp [k, hh.w]
  have py : IsPullback (i' ≫ k) aY (pullback.snd b v) i := by
    apply IsPullback.of_right (t := (IsPullback.of_hasPullback b v))
    · simpa [k] using hy
    · simp [k, hi.w]
  have HP : IsPushout f' g' (h' ≫ k) (i' ≫ k) :=
    universalPushout_cube H hu aW aX aY (pullback.snd b v) hf hg px py
      ⟨by simp [← Category.assoc, H'.w]⟩
  have : IsIso k := by
    let e := H'.isColimit.coconePointUniqueUpToIso HP.isColimit
    have he : e.hom = k := by
      apply H'.hom_ext
      · exact H'.isColimit.comp_coconePointUniqueUpToIso_hom HP.isColimit WalkingSpan.left
      · exact H'.isColimit.comp_coconePointUniqueUpToIso_hom HP.isColimit WalkingSpan.right
    rw [← he]
    infer_instance
  exact (IsPullback.of_hasPullback b v).of_iso (asIso k).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [k]) (by simp [k]) (by simp) (by simp)

/-- In a cube of pushouts which are pullbacks, the face opposite the
monomorphism is a pullback. This is the first half of the van Kampen argument. -/
theorem monoPushout_cube_right
    {W X Y Z W' X' Y' Z' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    [Mono f'] [Mono i] [Mono i']
    (Hpb : IsPullback f g h i) (H'pb : IsPullback f' g' h' i')
    (H' : IsPushout f' g' h' i') (hu : IsUniversalColimit H'.cocone)
    (aW : W' ⟶ W) (aX : X' ⟶ X) (aY : Y' ⟶ Y) (aZ : Z' ⟶ Z)
    (hf : IsPullback f' aW aX f) (hg : CommSq g' aW aY g)
    (hh : CommSq h' aX aZ h) (hi : CommSq i' aY aZ i) :
    IsPullback i' aY aZ i := by
  apply IsPullback.flip
  refine isPullback_of_universalPushout H' hu
    (IsPushout.of_horiz_isIso (f := 𝟙 W') (g := g') (inl := g') (inr := 𝟙 Y')
      ⟨by simp⟩)
    (𝟙 W') f' (𝟙 Y') i'
    (IsPullback.of_horiz_isIso_mono ⟨by simp⟩)
    (IsPullback.of_vert_isIso ⟨by simp⟩)
    H'pb.flip.toCommSq (CommSq.mk (by simp)) aY aZ i hi.flip ?_ ?_
  · simpa only [hg.w, hh.w] using (hf.paste_vert Hpb).flip
  · simpa only [Category.id_comp, hi.w] using
      (IsPullback.of_vert_isIso_mono (fst := aY) (snd := 𝟙 Y')
        (f := i) (g := aY ≫ i) ⟨by simp⟩)

/-- The comparison from the pushout of two intersecting subobjects is monic. -/
theorem monoPushout_desc_mono
    {W X Y Z T : C} {f : W ⟶ X} {g : W ⟶ Y}
    {h : X ⟶ Z} {i : Y ⟶ Z} {a : X ⟶ T} {b : Y ⟶ T}
    [Mono a] [Mono b]
    (H : IsPushout f g h i) (hu : IsUniversalColimit H.cocone)
    (huf : IsUniversalColimit H.flip.cocone)
    (Hpb : IsPullback f g h i) (Hab : IsPullback f g a b)
    (k : Z ⟶ T) (hk : h ≫ k = a) (hk' : i ≫ k = b) : Mono k := by
  have : Mono f := Hab.mono_fst_of_mono
  have : Mono g := Hab.mono_snd_of_mono
  have : Mono h := mono_of_mono_fac hk
  have : Mono i := mono_of_mono_fac hk'
  have pb := monoPushout_cube_right Hab Hpb H hu (𝟙 W) (𝟙 X) (𝟙 Y) k
    (IsPullback.id_vert f) (IsPullback.id_vert g).toCommSq
    ⟨by simpa using hk⟩ ⟨by simpa using hk'⟩
  have pa := monoPushout_cube_right Hab.flip Hpb.flip H.flip
    huf (𝟙 W) (𝟙 Y) (𝟙 X) k
    (IsPullback.id_vert g) (IsPullback.id_vert f).toCommSq
    ⟨by simpa using hk'⟩ ⟨by simpa using hk⟩
  have pp : IsPullback (𝟙 Z) (𝟙 Z) k k := by
    refine isPullback_of_universalPushout H hu H (𝟙 W) (𝟙 X) (𝟙 Y) (𝟙 Z)
      (IsPullback.id_vert f) (IsPullback.id_vert g)
      (IsPullback.id_vert h).toCommSq (IsPullback.id_vert i).toCommSq
      (𝟙 Z) k k ⟨by simp⟩ ?_ ?_
    · simpa only [Category.comp_id, hk] using pa
    · simpa only [Category.comp_id, hk'] using pb
  exact IsKernelPair.mono_of_isIso_fst pp

namespace VanKampenKernel

def diagonal {X Y : C} (f : X ⟶ Y) : X ⟶ pullback f f :=
  pullback.lift (𝟙 X) (𝟙 X) (by simp)

@[reassoc (attr := simp)] theorem diagonal_fst {X Y : C} (f : X ⟶ Y) :
    diagonal f ≫ pullback.fst f f = 𝟙 X := by simp [diagonal]
@[reassoc (attr := simp)] theorem diagonal_snd {X Y : C} (f : X ⟶ Y) :
    diagonal f ≫ pullback.snd f f = 𝟙 X := by simp [diagonal]
instance {X Y : C} (f : X ⟶ Y) : Mono (diagonal f) :=
  mono_of_mono_fac (diagonal_fst f)

variable {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}

def map (sq : CommSq f g h i) : pullback g g ⟶ pullback h h :=
  pullback.lift (pullback.fst g g ≫ f) (pullback.snd g g ≫ f)
    (by simp only [Category.assoc, sq.w, pullback.condition_assoc])

@[reassoc (attr := simp)] theorem map_fst (sq : CommSq f g h i) :
    map sq ≫ pullback.fst h h = pullback.fst g g ≫ f := by simp [map]
@[reassoc (attr := simp)] theorem map_snd (sq : CommSq f g h i) :
    map sq ≫ pullback.snd h h = pullback.snd g g ≫ f := by simp [map]

instance (sq : CommSq f g h i) [Mono f] : Mono (map sq) where
  right_cancellation a b hab := by
    apply pullback.hom_ext
    · apply (cancel_mono f).mp
      simpa [Category.assoc] using congrArg (fun k => k ≫ pullback.fst h h) hab
    · apply (cancel_mono f).mp
      simpa [Category.assoc] using congrArg (fun k => k ≫ pullback.snd h h) hab

@[reassoc (attr := simp)] theorem diagonal_map (sq : CommSq f g h i) :
    diagonal g ≫ map sq = f ≫ diagonal h := by
  apply pullback.hom_ext <;> simp

/-- The intersection of the diagonal with the induced kernel-pair subobject. -/
theorem diagonal_isPullback (sq : CommSq f g h i) [Mono f] :
    IsPullback (diagonal g) f (map sq) (diagonal h) := by
  refine IsPullback.mk' (diagonal_map sq)
    (fun _ _ _ he _ => (cancel_mono (diagonal g)).mp he) ?_
  intro T a b hab
  refine ⟨a ≫ pullback.fst g g, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp
    · have he := congrArg (fun k => k ≫ pullback.fst h h) hab
      have he' := congrArg (fun k => k ≫ pullback.snd h h) hab
      simp only [Category.assoc, map_fst, map_snd, diagonal_fst, diagonal_snd,
        Category.comp_id] at he he'
      apply (cancel_mono f).mp
      simpa only [Category.assoc, diagonal_snd_assoc, Category.id_comp] using he.trans he'.symm
  · simpa using congrArg (fun k => k ≫ pullback.fst h h) hab

/-- The kernel-pair map is the pullback of the original monomorphism. -/
theorem map_isPullback_fst (sq : IsPullback f g h i) :
    IsPullback (map sq.toCommSq) (pullback.fst g g) (pullback.fst h h) f := by
  refine IsPullback.mk' (map_fst sq.toCommSq)
    (fun T a b he hk => by
      apply pullback.hom_ext
      · exact hk
      · apply sq.hom_ext
        · simpa only [Category.assoc, map_snd] using
            congrArg (fun k => k ≫ pullback.snd h h) he
        · simpa only [Category.assoc, ← pullback.condition] using
            congrArg (fun l => l ≫ g) hk) ?_
  intro T a b hab
  have hw : (a ≫ pullback.snd h h) ≫ h = (b ≫ g) ≫ i := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hab]
    simp [sq.w]
  let c := sq.lift (a ≫ pullback.snd h h) (b ≫ g) hw
  let r : T ⟶ pullback g g := pullback.lift b c (by simp [c])
  refine ⟨r, ?_, by simp [r]⟩
  apply pullback.hom_ext
  · simpa [r] using hab.symm
  · simp [r, c]

theorem map_isPullback_snd (sq : IsPullback f g h i) :
    IsPullback (map sq.toCommSq) (pullback.snd g g) (pullback.snd h h) f := by
  refine IsPullback.mk' (map_snd sq.toCommSq)
    (fun T a b he hk => by
      apply pullback.hom_ext
      · apply sq.hom_ext
        · simpa only [Category.assoc, map_fst] using
            congrArg (fun k => k ≫ pullback.fst h h) he
        · simpa only [Category.assoc, pullback.condition] using
            congrArg (fun l => l ≫ g) hk
      · exact hk) ?_
  intro T a b hab
  have hw : (a ≫ pullback.fst h h) ≫ h = (b ≫ g) ≫ i := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hab]
    simp [sq.w]
  let c := sq.lift (a ≫ pullback.fst h h) (b ≫ g) hw
  let r : T ⟶ pullback g g := pullback.lift c b (by simp [c])
  refine ⟨r, ?_, by simp [r]⟩
  apply pullback.hom_ext
  · simp [r, c]
  · simpa [r] using hab.symm

/-- Kernel-pair diagonals are preserved by a pullback square. -/
theorem diagonal_isPullback_of_isPullback (sq : IsPullback f g h i) :
    IsPullback (diagonal g) f (map sq.toCommSq) (diagonal h) := by
  apply IsPullback.of_right (t := (map_isPullback_fst sq).flip)
  · simpa only [diagonal_fst] using IsPullback.id_horiz f
  · exact diagonal_map sq.toCommSq

variable [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- Base-changing the original pushout produces its kernel-pair square. -/
theorem map_isPushout (sq : IsPushout f g h i) [Mono f] :
    IsPushout (map sq.toCommSq) (pullback.snd g g) (pullback.snd h h) f := by
  have pb := elementaryTopos_isPullback_of_mono_pushout sq
  exact universalPushout_cube sq (elementaryTopos_isUniversalColimit _ sq.isColimit)
    (pullback.fst g g) (pullback.fst h h) g h
    (map_isPullback_fst pb) (IsPullback.of_hasPullback g g).flip
    (IsPullback.of_hasPullback h h).flip pb
    ⟨map_snd sq.toCommSq⟩

/-- The kernel pair of a pushout along a monomorphism is the union of its
 diagonal and the induced kernel pair. This is Garner--Lack Lemma 2.5. -/
theorem diagonal_isPushout (sq : IsPushout f g h i) [Mono f] :
    IsPushout (diagonal g) f (map sq.toCommSq) (diagonal h) := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  let j := pushout.inl (diagonal g) f
  let e := pushout.inr (diagonal g) f
  let k := pushout.desc (map sq.toCommSq) (diagonal h) (diagonal_map sq.toCommSq)
  let t : pushout (diagonal g) f ⟶ X := pushout.desc (pullback.snd g g ≫ f) (𝟙 X) (by simp)
  have H := IsPushout.of_hasPushout (diagonal g) f
  have : Mono k := monoPushout_desc_mono H
    (elementaryTopos_isUniversalColimit _ H.isColimit)
    (elementaryTopos_isUniversalColimit _ H.flip.isColimit)
    (elementaryTopos_isPullback_of_mono_pushout H)
    (diagonal_isPullback sq.toCommSq) k (by simp [k]) (by simp [k])
  have H₁ : IsPushout (pullback.snd g g) j f t := by
    apply IsPushout.of_left (t := H)
    · simpa [j, e, t] using
        (IsPushout.of_horiz_isIso (f := 𝟙 W) (g := f) (inl := f) (inr := 𝟙 X) ⟨by simp⟩)
    · simp [t]
  have H₂ : IsPushout k t (pullback.snd h h) (𝟙 X) := by
    apply IsPushout.of_left (t := H₁.flip)
    · simpa [j, k] using map_isPushout sq
    · apply H.hom_ext <;> simp [k, t]
  have pb := elementaryTopos_isPullback_of_mono_pushout H₂
  have : IsIso k := pb.isIso_fst_of_isIso
  exact H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso k)
    (by simp) (by simp) (by simp [k]) (by simp [k])

end VanKampenKernel
end ToposPort
