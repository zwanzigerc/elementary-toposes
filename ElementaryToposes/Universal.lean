/-
Universality of colimits: every colimit that exists is stable under arbitrary base change.

The generic theorem `isUniversalColimit_of_isLeftAdjoint_pullback` holds in any category with
pullbacks and binary products in which change of base along every morphism is a left adjoint.
In an elementary topos this hypothesis is supplied by dependent products
(`ElementaryToposes.pullbackPiAdj`, which uses the input `SlicesCartesianClosed C`).

Proof sketch.  Let `c` be a colimit of `F : J ⥤ C` with vertex `S`.  The legs of `c`
form a diagram in `Over S` with colimit `𝟙 S` (`Over.isColimitToOver`).  For `g : T ⟶ S` the
change-of-base functor `Over.pullback g` is a left adjoint, so it preserves this colimit; and
`Over.forget T` is a left adjoint (`Over.forgetAdjStar`), so it preserves the resulting colimit.
Thus the cocone with vertex `T` (up to the isomorphism `pullback (𝟙 S) g ≅ T`) on the objects
`pullback (c.ι.app j) g` is colimiting.  A competing cocone whose legs form pullback squares
is isomorphic to it, by uniqueness of pullbacks, hence is colimiting as well.
-/
import ElementaryToposes.DependentProduct
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Comma.Over.Pullback

namespace ElementaryToposes

open CategoryTheory Limits

universe w w' v u

variable {C : Type u} [Category.{v} C]

section Generic

variable [HasPullbacks C] [HasBinaryProducts C]

/-- **Universality of colimits (generic form).** If change of base along every morphism is a
left adjoint, then every colimit cocone, indexed by a category in arbitrary universes, is
universal (stable under pullback along any morphism into its vertex). -/
theorem isUniversalColimit_of_isLeftAdjoint_pullback
    (H : ∀ {X Y : C} (f : X ⟶ Y), (Over.pullback f).IsLeftAdjoint)
    {J : Type w} [Category.{w'} J] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) :
    IsUniversalColimit c := by
  -- Neither the commutativity hypothesis nor equifiberedness of `α` is needed: the pullback
  -- squares `hpb` alone determine the competing cocone `c'` up to isomorphism.
  intro F' c' α f _ _ hpb
  have := H f
  -- Step 1.  The legs of `c` form a colimit cocone `c.toOver` in `Over c.pt` (with vertex
  -- `𝟙 c.pt`).  The left adjoints `Over.pullback f` and `Over.forget c'.pt` preserve it.  The
  -- resulting colimit cocone `d` in `C` has objects `pullback (c.ι.app j) f`, vertex
  -- `pullback (𝟙 c.pt) f`, and legs induced by the `c.ι.app j` on first factors.
  let d := (Over.forget c'.pt).mapCocone ((Over.pullback f).mapCocone c.toOver)
  have hd : IsColimit d := isColimitOfPreserves (Over.forget c'.pt)
    (isColimitOfPreserves (Over.pullback f) (Over.isColimitToOver hc))
  -- Step 2.  The pullback squares `hpb j` identify `F'` with the diagram of `d`
  -- (uniqueness of pullbacks); naturality is checked on the two pullback projections.
  let e : F' ≅ ((c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt) ⋙
      Over.pullback f) ⋙ Over.forget c'.pt :=
    NatIso.ofComponents (fun j => (hpb j).flip.isoPullback) (fun {j k} u => by
      apply pullback.hom_ext
      · -- first projection: naturality of `α`
        rw [Category.assoc, Category.assoc]
        erw [(hpb k).flip.isoPullback_hom_fst, pullback.lift_fst, ← Category.assoc,
          (hpb j).flip.isoPullback_hom_fst]
        exact α.naturality u
      · -- second projection: compatibility of the legs of `c'`
        rw [Category.assoc, Category.assoc]
        erw [(hpb k).flip.isoPullback_hom_snd, pullback.lift_snd,
          (hpb j).flip.isoPullback_hom_snd]
        exact c'.w u)
  -- Step 3.  The second projection identifies the vertex `pullback (𝟙 c.pt) f` of `d` with
  -- `c'.pt`, compatibly with the legs.  Hence `c'` is isomorphic to the colimit cocone `d`
  -- transported along `e`, so `c'` is colimiting.
  let φ₀ := asIso (pullback.snd (𝟙 c.pt) f)
  let φ : d.pt ≅ c'.pt := φ₀
  refine ⟨IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e d).symm hd)
    (Cocone.ext φ fun j => ?_)⟩
  change (e.hom.app j ≫ d.ι.app j) ≫ φ.hom = c'.ι.app j
  rw [Category.assoc]
  erw [pullback.lift_snd]
  exact (hpb j).flip.isoPullback_hom_snd

end Generic

section Cube

/-- Cube form of universality for a pushout square: if the bottom face is a universal pushout
and the four vertical faces are pullbacks, then the top face is a pushout.

```
  A' --m'--> B'          A --m--> B
  |          |           |        |
  g'         i'   over   g        i
  v          v           v        v
  X' --n'--> D'          X --n--> D
```
with vertical maps `a : A' ⟶ A`, `b : B' ⟶ B`, `x : X' ⟶ X`, `d : D' ⟶ D`. -/
theorem isPushout_of_isUniversalColimit_of_cube {A B X D : C} {m : A ⟶ B} {g : A ⟶ X}
    {i : B ⟶ D} {n : X ⟶ D} (h : IsPushout m g i n) (hu : IsUniversalColimit h.cocone)
    {A' B' X' D' : C} {m' : A' ⟶ B'} {g' : A' ⟶ X'} {i' : B' ⟶ D'} {n' : X' ⟶ D'}
    (w' : m' ≫ i' = g' ≫ n') {a : A' ⟶ A} {b : B' ⟶ B} {x : X' ⟶ X} {d : D' ⟶ D}
    (hm : IsPullback m' a b m) (hg : IsPullback g' a x g)
    (hi : IsPullback i' b d i) (hn : IsPullback n' x d n) :
    IsPushout m' g' i' n' := by
  -- The top face as a pushout cocone, and the vertical maps `a, b, x` as a natural
  -- transformation between the two spans.
  let sq' : CommSq m' g' i' n' := ⟨w'⟩
  let α : span m' g' ⟶ span m g := spanHomMk a b x hm.w hg.w
  -- The vertical maps are compatible with the two cocones, via `d` on the vertices.
  have hf : α ≫ h.cocone.ι = sq'.cocone.ι ≫ (Functor.const WalkingSpan).map d := by
    ext j
    rcases j with _ | _ | _
    · change a ≫ m ≫ i = (m' ≫ i') ≫ d
      rw [Category.assoc, hi.w, reassoc_of% hm.w]
    · exact hi.w.symm
    · exact hn.w.symm
  -- The naturality squares of `α` are pullbacks: identities, and the faces over `m` and `g`.
  have hα : NatTrans.Equifibered α := by
    rintro _ _ (_ | _ | _)
    · exact IsPullback.id_horiz _
    · exact hm
    · exact hg
  -- The faces over the legs of the bottom cocone are pullbacks; over the leg `m ≫ i` out of
  -- `A`, paste the faces over `m` and over `i`.
  have hpb : ∀ j, IsPullback (sq'.cocone.ι.app j) (α.app j) d (h.cocone.ι.app j) := by
    rintro (_ | _ | _)
    · exact hm.paste_horiz hi
    · exact hi
    · exact hn
  -- Universality of the bottom face makes the top cocone colimiting.
  obtain ⟨hc⟩ := hu sq'.cocone α d hf hα hpb
  exact IsPushout.of_isColimit' sq' hc

end Cube

section Topos

variable [HasFiniteLimits C] [SlicesCartesianClosed C]

/-- **Universality of colimits in an elementary topos.** Every colimit that exists in `C`,
indexed by a category in arbitrary universes, is stable under arbitrary base change.
Uses the input `SlicesCartesianClosed C` (through dependent products). -/
theorem isUniversalColimit {J : Type w} [Category.{w'} J] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit_of_isLeftAdjoint_pullback (fun f => isLeftAdjoint_pullback f) hc

/-- Every pushout square in an elementary topos is a universal colimit (uses the input
`SlicesCartesianClosed C`). -/
theorem isUniversalColimit_of_isPushout {A B X D : C} {m : A ⟶ B} {g : A ⟶ X} {i : B ⟶ D}
    {n : X ⟶ D} (h : IsPushout m g i n) : IsUniversalColimit h.cocone :=
  isUniversalColimit h.isColimit

/-- **Pushouts are stable under base change** (cube form), in an elementary topos (uses the
input `SlicesCartesianClosed C`). -/
theorem isPushout_of_cube {A B X D : C} {m : A ⟶ B} {g : A ⟶ X}
    {i : B ⟶ D} {n : X ⟶ D} (h : IsPushout m g i n)
    {A' B' X' D' : C} {m' : A' ⟶ B'} {g' : A' ⟶ X'} {i' : B' ⟶ D'} {n' : X' ⟶ D'}
    (w' : m' ≫ i' = g' ≫ n') {a : A' ⟶ A} {b : B' ⟶ B} {x : X' ⟶ X} {d : D' ⟶ D}
    (hm : IsPullback m' a b m) (hg : IsPullback g' a x g)
    (hi : IsPullback i' b d i) (hn : IsPullback n' x d n) :
    IsPushout m' g' i' n' :=
  isPushout_of_isUniversalColimit_of_cube h (isUniversalColimit_of_isPushout h) w' hm hg hi hn

end Topos

end ElementaryToposes
