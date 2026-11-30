import PoleReduction.Projective.StandardIntersectionLaurentForms
import PoleReduction.Projective.UnitLogarithmicForms

/-!
# Actual chart coordinates in the common homogeneous Laurent algebra

The original ratio x_j/x_i and its Kaehler differential are identified
inside the common Laurent ring, for every standard intersection containing i.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
open MvPolynomial HomogeneousLocalization KaehlerDifferential
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- Restriction from a chart retains its original homogeneous Laurent fraction. -/
theorem standardIntersectionToLaurent_chartTo
    (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∈ I) (x : ChartRing R n i) :
    standardIntersectionToLaurent R n I (chartToStandardIntersection R n I i hi x) =
      coordinateLocalizationToLaurent R i x.val := by
  let hunit : IsUnit (algebraMap (Coordinates R n)
      (Localization.Away (intersectionMonomial R n I)) (X i)) :=
    isUnit_of_dvd_unit (map_dvd _ ⟨intersectionMonomial R n (I.erase i),
      intersectionMonomial_erase R n I i hi⟩) (IsLocalization.Away.algebraMap_isUnit _)
  let hmap := Localization.awayLift
    (algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n I))) (X i) hunit
  have hc : (intersectionConeToLaurent R n I).toRingHom.comp hmap =
      (coordinateLocalizationToLaurent R i).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X i : Coordinates R n))
    apply RingHom.ext
    intro b
    change intersectionConeToLaurent R n I
        (hmap (algebraMap (Coordinates R n) (Localization.Away (X i : Coordinates R n)) b)) =
      coordinateLocalizationToLaurent R i
        (algebraMap (Coordinates R n) (Localization.Away (X i : Coordinates R n)) b)
    rw [show hmap (algebraMap (Coordinates R n) (Localization.Away (X i : Coordinates R n)) b) =
      algebraMap (Coordinates R n) (Localization.Away (intersectionMonomial R n I)) b from
        IsLocalization.Away.lift_eq _ hunit b]
    rw [intersectionConeToLaurent_base, coordinateLocalizationToLaurent_base]
  change intersectionConeToLaurent R n I (chartToStandardIntersection R n I i hi x).val = _
  have hv : (chartToStandardIntersection R n I i hi x).val = hmap x.val :=
    val_awayMap (grading R n) (intersectionMonomial_homogeneous R n (I.erase i))
      (intersectionMonomial_erase R n I i hi) x
  rw [hv]
  exact RingHom.congr_fun hc x.val

/-- Every actual chart coordinate is its literal homogeneous Laurent ratio. -/
theorem standardIntersectionToLaurent_ratio
    (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∈ I) (j : Fin (n + 1)) :
    standardIntersectionToLaurent R n I (intersectionRatio R n I i hi j) =
      (CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
        (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) := by
  rw [intersectionRatio, standardIntersectionToLaurent_chartTo]
  change coordinateLocalizationToLaurent R i
    (Localization.mk (X j) ⟨(X i : Coordinates R n) ^ 1, 1, rfl⟩) = _
  have h := Localization.awayLift_mk (CHK.polynomialToLaurent R).toRingHom (X i)
    (X j) (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R)
    (by
      change CHK.polynomialToLaurent R (X i) *
        (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) = 1
      rw [CHK.polynomialToLaurent_X]
      exact Units.mul_inv _) 1
  change coordinateLocalizationToLaurent R i
      (Localization.mk (X j) ⟨(X i : Coordinates R n) ^ 1, 1, rfl⟩) =
    CHK.polynomialToLaurent R (X j) *
      (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) ^ 1 at h
  simpa only [pow_one, CHK.polynomialToLaurent_X] using h

/-- The actual chart-coordinate derivative is the difference of logarithmic basis vectors. -/
theorem standardLaurent_derivative_ratio (i j : Fin (n + 1)) :
    D R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        ((CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
          (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R)) =
      ((CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
          (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R)) •
        (standardLaurentLogarithmicBasis R n j - standardLaurentLogarithmicBasis R n i) := by
  rw [Derivation.leibniz, standardLaurentLogarithmicBasis_apply,
    standardLaurentLogarithmicBasis_apply, smul_sub, smul_smul, smul_smul]
  have hinv := (D R (CHK.LaurentRing (ι := Fin (n + 1)) R)).leibniz_of_mul_eq_one
    (show (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) *
      ↑(CHK.laurentCoordinateUnit R i) = 1 from (CHK.laurentCoordinateUnit R i).inv_val)
  rw [hinv, smul_smul]
  have hj : (CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
      ↑(CHK.laurentCoordinateUnit R i)⁻¹ * ↑(CHK.laurentCoordinateUnit R j)⁻¹ =
      (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) := by
    rw [mul_right_comm, Units.mul_inv, one_mul]
  rw [hj]
  have hi : (CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
      -(↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) ^ 2 =
      -((CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
        ↑(CHK.laurentCoordinateUnit R i)⁻¹ * ↑(CHK.laurentCoordinateUnit R i)⁻¹) := by ring
  rw [hi, neg_smul]
  abel

/-- The actual one-form of a chart coordinate pulls back to its literal logarithmic expression. -/
theorem standardIntersectionFormToLaurent_coordinate
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val)
    (j : Fin (n + 1)) :
    standardIntersectionFormToLaurent R n I 1
        ((exteriorPower.oneEquiv (StandardIntersectionRing R n I.val)
          (KaehlerDifferential R (StandardIntersectionRing R n I.val))).symm
            (D R (StandardIntersectionRing R n I.val) (intersectionRatio R n I.val i hi j))) =
      ((CHK.laurentCoordinateUnit R j : CHK.LaurentRing (ι := Fin (n + 1)) R) *
          (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R)) •
        (exteriorPower.oneEquiv (CHK.LaurentRing (ι := Fin (n + 1)) R)
          (KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R))).symm
            (standardLaurentLogarithmicBasis R n j - standardLaurentLogarithmicBasis R n i) := by
  rw [standardIntersectionFormToLaurent, exteriorPower.oneEquiv_symm_apply,
    formMapOfHom_exact_wedge, standardIntersectionToLaurent_ratio,
    ← exteriorPower.oneEquiv_symm_apply, standardLaurent_derivative_ratio, map_smul]

/-- The stored polynomial coordinates are the actual ratios to the chosen anchor. -/
theorem standardIntersectionPolynomial_coordinate (I : StandardIntersectionIndex n)
    (j : Fin n) :
    algebraMap (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) (X j) =
      intersectionRatio R n I.val I.anchor I.anchor_mem (I.anchor.succAbove j) := by
  change chartToStandardIntersection R n I.val I.anchor I.anchor_mem
      ((chartAlgEquivFin R n I.anchor).symm (X j)) = _
  rw [chartAlgEquivFin_symm_X]
  rfl

end Projective.Hypersurface

