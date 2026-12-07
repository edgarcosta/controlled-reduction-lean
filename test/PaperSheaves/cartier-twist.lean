import PoleReduction.Toric.ToricCartierTwist

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

example : F.toricTwistData.val = F.toricCartier.val :=
  F.toricTwistData_val

example : F.toricTwistData.val =
    (CategoryStruct.comp F.torusHypersurfaceι F.torusImmersion).ker := rfl

example : F.toricTwistData.val.subscheme = F.toricDivisor := rfl

example : F.toricTwistData.val.subschemeι = F.toricDivisorι := rfl

example (c : F.Cone) : F.toricTwistData.val.comap (F.schemeGlueData.ι c) =
    Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
      (Ideal.span {F.equation c}) := F.toricTwistData_on_chart c

example (c : F.Cone) :
    F.toricTwistData.val.ideal (F.toricTwistChart c) =
      Ideal.span {F.toricTwistChartEquiv c (F.equation c)} :=
  F.toricTwistData_chart_ideal c

example (c : F.Cone) : Function.Injective (fun a =>
    F.toricTwistChartEquiv c (F.equation c) * a) :=
  F.toricTwistData_chart_regular c

example : IsEffectiveCartierIdeal F.schemeGlueData.glued F.toricTwistData.val :=
  F.toricTwistData.property

example (c d : F.Cone) :
    (F.toricTwistData.val.comap (F.schemeGlueData.ι c)).comap
        (Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d))))) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of
        (Localization.Away (F.overlapElement c d)))
        (Ideal.span {algebraMap (MvPolynomial s R) _ (F.equation c)}) := by
  rw [F.toricTwistData_on_chart, Projective.IdealGlue.comap_specIdeal,
    Ideal.map_span, Set.image_singleton]
  rfl

example (c d : F.Cone) :
    F.overlapHom c d (algebraMap (MvPolynomial s R) _ (F.equation d)) =
      F.equationCharacter c d (F.overlapPoint c d) *
        algebraMap (MvPolynomial s R) _ (F.equation c) :=
  F.overlapHom_equation c d

example (c d : F.Cone) :
    IsUnit (F.equationCharacter c d (F.overlapPoint c d)) :=
  F.isUnit_equationCharacter c d _ (F.isUnit_overlapPoint c d)

example {g : AddMonoidAlgebra R (Empty -> Int)} (G : SmoothFan g) :
    EffectiveCartierData G.schemeGlueData.glued := G.toricTwistData

end Projective.ToricChart.SmoothFan
