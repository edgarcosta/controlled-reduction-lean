import PoleReduction.Projective.StandardIntersectionLaurentCoordinates
import PoleReduction.Projective.StandardLaurentZeroWeightForms
import PoleReduction.Projective.ExteriorAnchorIntegralCoefficients

/-!
# Actual logarithmic wedges of invertible chart ratios

Every ratio between two charts present on an intersection is an actual unit.
Its logarithmic differential pulls back to the difference of the two
homogeneous logarithmic coordinate vectors, with no denominators in the base.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial KaehlerDifferential

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Pullback of an actual wedge with scalar multiples applies the coefficient homomorphism. -/
theorem formMapOfHom_smul_exact_wedge (h : A →ₐ[R] B) (q : Nat) (a t : Fin q → A) :
    formMapOfHom R A B h q (exteriorPower.ιMulti A q (fun k => a k • D R A (t k))) =
      exteriorPower.ιMulti B q (fun k => h (a k) • D R B (h (t k))) := by
  rw [AlternatingMap.map_smul_univ, formMapOfHom_smul,
    formMapOfHom_exact_wedge, AlternatingMap.map_smul_univ, map_prod]

end Projective.DifferentialForms

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- A wedge of actual logarithmic unit ratios on the original intersection. -/
def standardIntersectionLogarithmicRatioWedge (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) (q : Nat)
    (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I.val) :
    Forms R (StandardIntersectionRing R n I.val) q :=
  exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q (fun k =>
    (↑(standardIntersectionCoordinateUnit R n I i (v k) hi (hv k))⁻¹ :
      StandardIntersectionRing R n I.val) •
        D R (StandardIntersectionRing R n I.val)
          (standardIntersectionCoordinateUnit R n I i (v k) hi (hv k) :
            StandardIntersectionRing R n I.val))

/-- These actual integral ratio wedges have their literal logarithmic difference image. -/
theorem standardIntersectionLogarithmicRatioWedge_toLaurent
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val) (q : Nat)
    (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I.val) :
    standardIntersectionFormToLaurent R n I q
        (standardIntersectionLogarithmicRatioWedge R n I i hi q v hv) =
      exteriorPower.ιMulti (CHK.LaurentRing (ι := Fin (n + 1)) R) q
        (fun k => standardLaurentLogarithmicBasis R n (v k) -
          standardLaurentLogarithmicBasis R n i) := by
  rw [standardIntersectionFormToLaurent, standardIntersectionLogarithmicRatioWedge,
    formMapOfHom_smul_exact_wedge]
  congr 1
  funext k
  change standardIntersectionToLaurent R n I.val (intersectionRatio R n I.val (v k) (hv k) i) •
    D R _ (standardIntersectionToLaurent R n I.val (intersectionRatio R n I.val i hi (v k))) = _
  rw [standardIntersectionToLaurent_ratio, standardIntersectionToLaurent_ratio,
    standardLaurent_derivative_ratio, smul_smul]
  have hu : ((CHK.laurentCoordinateUnit R i : CHK.LaurentRing (ι := Fin (n + 1)) R) *
      ↑(CHK.laurentCoordinateUnit R (v k))⁻¹) *
      (↑(CHK.laurentCoordinateUnit R (v k)) * ↑(CHK.laurentCoordinateUnit R i)⁻¹) = 1 := by
    calc
      _ = (↑(CHK.laurentCoordinateUnit R (v k))⁻¹ *
          (CHK.laurentCoordinateUnit R (v k) : CHK.LaurentRing (ι := Fin (n + 1)) R)) *
          (↑(CHK.laurentCoordinateUnit R i) * ↑(CHK.laurentCoordinateUnit R i)⁻¹) := by ring
      _ = 1 := by rw [Units.inv_mul, Units.mul_inv, one_mul]
  rw [hu, one_smul]

/-- Actual integral ratio wedges are closed over the original coefficient ring. -/
theorem standardIntersectionLogarithmicRatioWedge_closed
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val) (q : Nat)
    (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I.val) :
    exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) q
      (standardIntersectionLogarithmicRatioWedge R n I i hi q v hv) = 0 :=
  exteriorDerivative_unitLogarithmic_wedge R _ (standardIntersectionPolynomial R n I) q _

end Projective.Hypersurface
