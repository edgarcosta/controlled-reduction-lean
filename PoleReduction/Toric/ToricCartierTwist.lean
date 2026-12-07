import PoleReduction.Toric.ToricDivisorScheme
import PoleReduction.DifferentialForms.SheafCartierData

/-!
# Cartier input for the toric hypersurface closure

The chart equations generate the kernel-closure ideal and are regular.
Transport to the section rings of their affine images gives the Cartier input
used by the toric-sections corollary.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

def toricTwistChart (c : F.Cone) : F.schemeGlueData.glued.affineOpens :=
  Subtype.mk ((F.schemeGlueData.ι c).opensFunctor.obj Top.top)
    ((isAffineOpen_top (Spec (CommRingCat.of (MvPolynomial s R)))).image_of_isOpenImmersion
      (F.schemeGlueData.ι c))

def toricTwistChartEquiv (c : F.Cone) :
    MvPolynomial s R ≃+* F.schemeGlueData.glued.presheaf.obj
      (Opposite.op (F.toricTwistChart c).val) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).symm.trans
    ((F.schemeGlueData.ι c).appIso Top.top).symm).commRingCatIsoToRingEquiv

private theorem toricCartier_chart_ideal (c : F.Cone) :
    F.toricCartier.val.ideal (F.toricTwistChart c) =
      Ideal.span {F.toricTwistChartEquiv c (F.equation c)} := by
  have h := congrArg (fun I => I.ideal
    (Subtype.mk Top.top (isAffineOpen_top (Spec (CommRingCat.of (MvPolynomial s R))))))
      (F.toricCartier.property.2 c).1
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h
  have hh := congrArg (Ideal.map ((F.schemeGlueData.ι c).appIso Top.top).inv.hom) h
  rw [Ideal.map_comap_of_surjective ((F.schemeGlueData.ι c).appIso Top.top).inv.hom
    ((F.schemeGlueData.ι c).appIso Top.top).symm.commRingCatIsoToRingEquiv.surjective] at hh
  simp only [Projective.IdealGlue.specIdeal, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_span, Set.image_singleton] at hh
  exact hh

private theorem toricCartier_chart_regular (c : F.Cone) :
    Function.Injective (fun a => F.toricTwistChartEquiv c (F.equation c) * a) := by
  intro a b h
  apply (F.toricTwistChartEquiv c).symm.injective
  apply (F.equation_regular c).left
  simpa only [map_mul, RingEquiv.symm_apply_apply] using
    congrArg (F.toricTwistChartEquiv c).symm h

def toricTwistData : EffectiveCartierData F.schemeGlueData.glued :=
  Subtype.mk F.toricCartier.val fun x => by
    obtain ⟨c, y, rfl⟩ := F.schemeGlueData.ι_jointly_surjective x
    refine Exists.intro (F.toricTwistChart c)
      (And.intro ?_ (Exists.intro (F.toricTwistChartEquiv c (F.equation c))
        (And.intro (F.toricCartier_chart_ideal c) (F.toricCartier_chart_regular c))))
    exact ⟨y, trivial, rfl⟩

@[simp]
theorem toricTwistData_val : F.toricTwistData.val = F.toricCartier.val := rfl

theorem toricTwistData_on_chart (c : F.Cone) :
    F.toricTwistData.val.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {F.equation c}) :=
  (F.toricCartier.property.2 c).1

theorem toricTwistData_chart_ideal (c : F.Cone) :
    F.toricTwistData.val.ideal (F.toricTwistChart c) =
      Ideal.span {F.toricTwistChartEquiv c (F.equation c)} :=
  F.toricCartier_chart_ideal c

theorem toricTwistData_chart_regular (c : F.Cone) :
    Function.Injective (fun a => F.toricTwistChartEquiv c (F.equation c) * a) :=
  F.toricCartier_chart_regular c

end Projective.ToricChart.SmoothFan
