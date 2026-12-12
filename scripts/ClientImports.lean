import ToposPort.Extensive
import ToposPort.Adhesive
import ToposPort.VanKampenCube

namespace IntegrationAudit

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ w₁ w₂

section

variable {E : Type u₁} [Category.{v₁} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  [HasSubobjectClassifier E] [HasFiniteLimits E]

example : Adhesive E := ToposPort.elementaryTopos_adhesive
example : FinitaryExtensive E := ToposPort.elementaryTopos_finitaryExtensive
example : HasStrictInitialObjects E := ToposPort.strictInitialObjects

/- A mono `m : A ⟶ B` pushed out along any `f : A ⟶ C` yields a mono out of `C`, and the square
is a pullback. -/
example {A B C D : E} (m : A ⟶ B) [Mono m] (f : A ⟶ C) (i : B ⟶ D) (n : C ⟶ D)
    (h : IsPushout m f i n) : Mono n ∧ IsPullback m f i n :=
  ⟨ToposPort.elementaryTopos_mono_pushout h, ToposPort.elementaryTopos_isPullback_of_mono_pushout h⟩

/- The coproduct inclusions intersect in the initial object. -/
example [HasInitial E] [HasBinaryCoproducts E] (X Y : E) :
    IsPullback (initial.to X) (initial.to Y) (coprod.inl : X ⟶ X ⨿ Y) coprod.inr :=
  ToposPort.isPullback_coprod_initial X Y

/- With the pushouts supplied by the topos itself (Paré's theorem). -/
example {A B C : E} (m : A ⟶ B) [Mono m] (f : A ⟶ C) :
    letI := ToposPort.elementaryTopos_hasFiniteColimits (C := E)
    Mono (pushout.inr m f) :=
  letI := ToposPort.elementaryTopos_hasFiniteColimits (C := E)
  ToposPort.elementaryTopos_mono_pushout (IsPushout.of_hasPushout m f)

/- Universality for diagrams indexed in independent universes. -/
example {J : Type w₁} [Category.{w₂} J] {F : J ⥤ E} (c : Cocone F) (hc : IsColimit c) :
    IsUniversalColimit c :=
  ToposPort.elementaryTopos_isUniversalColimit c hc

/- Pushouts along monomorphisms are van Kampen. -/
example {A B C D : E} {m : A ⟶ B} [Mono m] {f : A ⟶ C} {i : B ⟶ D} {n : C ⟶ D}
    (h : IsPushout m f i n) : h.IsVanKampen :=
  ToposPort.elementaryTopos_monoPushout_isVanKampen h

end


end IntegrationAudit
