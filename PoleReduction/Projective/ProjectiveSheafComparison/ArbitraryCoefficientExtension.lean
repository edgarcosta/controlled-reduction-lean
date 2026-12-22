import PoleReduction.Projective.ProjectiveSheafComparison.CoefficientProducts

set_option Elab.async false

open CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial KaehlerDifferential
open scoped ZeroObject BigOperators

/-!
## Arbitrary coefficient extension for projective cohomology

The integral standard complexes have torsion-free terms and cohomology.  Thus
all coefficient extensions out of the integers preserve their homology.  The
coherent coefficient maps and tensor associativity then imply the same result
for an arbitrary homomorphism of commutative coefficient rings.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct ChangeOfRings
namespace Projective.GeometricCohomology

private theorem projectiveIntegralDeRhamCoefficient_isIso
    (S : Type) [CommRing S] (n m : Nat) : IsIso (betaDR_alg ℤ S n m) := by
  letI := ProjectiveIntegralHomologyBaseChange.preservesLeftHomology S
    (ambientStandardCechTotalComplex ℤ n 0)
    (projectiveIntegralCechTotal_term_torsionFree n 0)
    (projectiveIntegralCechTotal_homology_torsionFree n) m
  exact ProjectiveUniversalCoefficientHomology.map_isIso_of_preservesLeftHomology
    (algebraMap ℤ S) (ambientStandardCechTotalComplex ℤ n 0)
    (ambientStandardCechTotalComplex S n 0) (projectiveTotalCoefficientIso ℤ S n) m

private theorem projectiveIntegralHodgeCoefficient_isIso
    (S : Type) [CommRing S] (n q a : Nat) : IsIso (betaH_alg ℤ S n q a) := by
  letI := ProjectiveIntegralHomologyBaseChange.preservesLeftHomology S
    (ambientStandardCechComplex ℤ n q)
    (projectiveIntegralCech_term_torsionFree n q)
    (projectiveIntegralCech_homology_torsionFree n q) a
  exact ProjectiveUniversalCoefficientHomology.map_isIso_of_preservesLeftHomology
    (algebraMap ℤ S) (ambientStandardCechComplex ℤ n q)
    (ambientStandardCechComplex S n q) (projectiveCechCoefficientIso ℤ S n q) a

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

instance betaDR_alg_isIso (m : Nat) : IsIso (betaDR_alg R S n m) := by
  letI := projectiveIntegralDeRhamCoefficient_isIso R n m
  letI := projectiveIntegralDeRhamCoefficient_isIso S n m
  apply ProjectiveCoefficientTransitivity.isIso_of_composite
    (algebraMap ℤ R) (algebraMap R S) (algebraMap ℤ S)
    (RingHom.ext_int _ _) ((ambientStandardCechTotalComplex ℤ n 0).homology m)
    ((ambientStandardCechTotalComplex R n 0).homology m)
    ((ambientStandardCechTotalComplex S n 0).homology m)
    (betaDR_alg ℤ R n m) (betaDR_alg R S n m) (betaDR_alg ℤ S n m)
  intro x
  rw [betaDR_alg_one, betaDR_alg_one, betaDR_alg_one]
  exact projectiveTotalCoefficientHomology_composition ℤ R S n m x

instance betaH_alg_isIso (q a : Nat) : IsIso (betaH_alg R S n q a) := by
  letI := projectiveIntegralHodgeCoefficient_isIso R n q a
  letI := projectiveIntegralHodgeCoefficient_isIso S n q a
  apply ProjectiveCoefficientTransitivity.isIso_of_composite
    (algebraMap ℤ R) (algebraMap R S) (algebraMap ℤ S)
    (RingHom.ext_int _ _) ((ambientStandardCechComplex ℤ n q).homology a)
    ((ambientStandardCechComplex R n q).homology a)
    ((ambientStandardCechComplex S n q).homology a)
    (betaH_alg ℤ R n q a) (betaH_alg R S n q a) (betaH_alg ℤ S n q a)
  intro x
  rw [betaH_alg_one, betaH_alg_one, betaH_alg_one]
  exact projectiveCechCoefficientHomology_composition ℤ R S n q a x

instance betaDR_geom_isIso (m : Nat) : IsIso (betaDR_geom R S n m) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveDeRhamComparison R n m)
  have he : betaDR_geom R S n m = e.inv ≫ betaDR_alg R S n m ≫
      (projectiveDeRhamComparison S n m).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveDeRhamCoefficient_square R S n m).symm
  rw [he]
  infer_instance

instance betaH_geom_isIso (q a : Nat) : IsIso (betaH_geom R S n q a) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveHodgeComparison R n q a)
  have he : betaH_geom R S n q a = e.inv ≫ betaH_alg R S n q a ≫
      (projectiveHodgeComparison S n q a).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveHodgeCoefficient_square R S n q a).symm
  rw [he]
  infer_instance

end Projective.GeometricCohomology
end
