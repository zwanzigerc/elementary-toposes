/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The kernel-pair argument follows Garner and Lack, "On the axioms for adhesive
and quasiadhesive categories", Proposition 3.1.
-/
import ToposPort.VanKampen

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe v u
namespace ToposPort
open CategoryTheory CategoryTheory.Limits VanKampenKernel
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasSubobjectClassifier C] [HasFiniteLimits C]

/-- The remaining face of a cube of monomorphism pushouts is a pullback.
The proof first compares their kernel-pair decompositions and then glues the
resulting pullback squares using universality. -/
theorem elementaryTopos_monoPushout_cube_left
    {W X Y Z W' X' Y' Z' : C}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    [Mono f]
    (H : IsPushout f g h i) (H' : IsPushout f' g' h' i')
    (aW : W' ⟶ W) (aX : X' ⟶ X) (aY : Y' ⟶ Y) (aZ : Z' ⟶ Z)
    (hf : IsPullback f' aW aX f) (hg : IsPullback g' aW aY g)
    (hh : CommSq h' aX aZ h) (hi : CommSq i' aY aZ i) :
    IsPullback h' aX aZ h := by
  have : Mono f' := hf.mono_fst_of_mono
  have Hpb := elementaryTopos_isPullback_of_mono_pushout H
  have H'pb := elementaryTopos_isPullback_of_mono_pushout H'
  let r := map hg.flip.toCommSq
  let s := map hh.flip
  have K := diagonal_isPushout H
  have K' := diagonal_isPushout H'
  have Kpb := diagonal_isPullback H.toCommSq
  have K'pb := diagonal_isPullback H'.toCommSq
  have hd : IsPullback (diagonal g') aW r (diagonal g) :=
    diagonal_isPullback_of_isPullback hg.flip
  have hm : CommSq (map H'.toCommSq) r s (map H.toCommSq) := by
    constructor
    apply pullback.hom_ext <;> simp [r, s, hf.w, Category.assoc]
  have he : CommSq (diagonal h') aX s (diagonal h) :=
    ⟨diagonal_map hh.flip⟩
  have hepb : IsPullback (diagonal h') aX s (diagonal h) :=
    monoPushout_cube_right Kpb K'pb K'
      (elementaryTopos_isUniversalColimit _ K'.isColimit)
      aW r aX s hd hf.toCommSq hm he
  have hmpb : IsPullback (map H'.toCommSq) r s (map H.toCommSq) :=
    monoPushout_cube_right Kpb.flip K'pb.flip K'.flip
      (elementaryTopos_isUniversalColimit _ K'.flip.isColimit)
      aW aX r s hf hd.toCommSq he hm
  have hp : IsPullback (pullback.fst h' h') s aX (pullback.fst h h) := by
    refine isPullback_of_universalPushout K
      (elementaryTopos_isUniversalColimit _ K.isColimit) K'
      aW r aX s hd hf hmpb.toCommSq hepb.toCommSq
      (pullback.fst h' h') (pullback.fst h h) aX
      ⟨(map_fst hh.flip).symm⟩ ?_ ?_
    · simpa only [map_fst] using ((map_isPullback_fst hg.flip).flip.paste_horiz hf)
    · simpa only [diagonal_fst] using
        (IsPullback.of_horiz_isIso (fst := 𝟙 X') (snd := aX) (f := aX)
          (g := 𝟙 X) ⟨by simp⟩)
  have hp' : IsPullback (pullback.snd h' h' ≫ aX) (pullback.fst h' h') h
      (h' ≫ aZ) := by
    simpa only [s, map_snd, hh.w] using
      hp.flip.paste_horiz (IsPullback.of_hasPullback h h).flip
  apply IsPullback.flip
  refine isPullback_of_universalPushout H'
    (elementaryTopos_isUniversalColimit _ H'.isColimit) (map_isPushout H')
    (pullback.fst g' g') (pullback.fst h' h') g' h'
    (map_isPullback_fst H'pb) (IsPullback.of_hasPullback g' g').flip
    (IsPullback.of_hasPullback h' h').flip.toCommSq H'pb.toCommSq
    aX aZ h hh.flip hp' ?_
  simpa only [hf.w, hi.w] using (hg.paste_vert Hpb.flip).flip

/-- Every pushout along a monomorphism in an elementary topos is van Kampen. -/
theorem elementaryTopos_monoPushout_isVanKampen
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [Mono f] (H : IsPushout f g h i) : H.IsVanKampen := by
  intro W' X' Y' Z' f' g' h' i' aW aX aY aZ hf hg hh hi w
  constructor
  · intro H'
    have : Mono f' := hf.mono_fst_of_mono
    have : Mono i := elementaryTopos_mono_pushout H
    have : Mono i' := elementaryTopos_mono_pushout H'
    exact ⟨elementaryTopos_monoPushout_cube_left H H' aW aX aY aZ hf hg hh hi,
      monoPushout_cube_right (elementaryTopos_isPullback_of_mono_pushout H)
        (elementaryTopos_isPullback_of_mono_pushout H') H'
        (elementaryTopos_isUniversalColimit _ H'.isColimit)
        aW aX aY aZ hf hg.toCommSq hh hi⟩
  · rintro ⟨hh', hi'⟩
    exact universalPushout_cube H (elementaryTopos_isUniversalColimit _ H.isColimit)
      aW aX aY aZ hf hg hh' hi' w

/-- The elementary-topos axioms imply mathlib's full van Kampen definition of
adhesivity, with all required pushouts derived from Paré's theorem. -/
theorem elementaryTopos_adhesive : Adhesive C := by
  let := elementaryTopos_hasFiniteColimits (C := C)
  exact {
    hasPullback_of_mono_left := fun _ _ => inferInstance
    hasPushout_of_mono_left := fun _ _ => inferInstance
    van_kampen := elementaryTopos_monoPushout_isVanKampen
  }

end ToposPort
