import PoleReduction.Projective.StandardIntersectionLaurentRegularity
import PoleReduction.DifferentialForms.LocalizedDifferentialBasis
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Actual differential coordinates on the full homogeneous Laurent torus

The common Laurent ring is the literal localization of the homogeneous
polynomial algebra at the full coordinate product. Its Kaehler forms
therefore carry the original localized coordinate basis, and rescaling by
coordinate inverses gives the actual logarithmic basis.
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

/-- Ordinary product-denominator fractions have their literal Laurent values. -/
theorem intersectionConeToLaurent_mk (I : Finset (Fin (n + 1)))
    (m : Nat) (b : Coordinates R n) :
    intersectionConeToLaurent R n I
        (Localization.mk b ⟨intersectionMonomial R n I ^ m, m, rfl⟩) =
      CHK.polynomialToLaurent R b *
        (↑(intersectionLaurentUnit R n I)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) ^ m := by
  exact Localization.awayLift_mk (CHK.polynomialToLaurent R).toRingHom
    (intersectionMonomial R n I) b ↑(intersectionLaurentUnit R n I)⁻¹
    (by
      change CHK.polynomialToLaurent R (intersectionMonomial R n I) *
        (↑(intersectionLaurentUnit R n I)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) = 1
      rw [polynomialToLaurent_intersectionMonomial]
      exact Units.mul_inv _) m

/-- Inverting all homogeneous coordinates gives every Laurent function. -/
theorem intersectionConeToLaurent_univ_surjective :
    Function.Surjective (intersectionConeToLaurent R n Finset.univ) := by
  intro h
  obtain ⟨m, b, hb⟩ := exists_intersectionLaurentClearing R n Finset.univ h
    (by intro v hv j hj; exact (hj (Finset.mem_univ j)).elim)
  refine ⟨Localization.mk b ⟨intersectionMonomial R n Finset.univ ^ m, m, rfl⟩, ?_⟩
  rw [intersectionConeToLaurent_mk, ← hb, ← intersectionLaurentUnit_pow]
  calc
    _ = h * ((intersectionLaurentUnit R n Finset.univ :
        CHK.LaurentRing (ι := Fin (n + 1)) R) *
        ↑(intersectionLaurentUnit R n Finset.univ)⁻¹) ^ m := by
          rw [mul_pow]
          ring
    _ = h := by rw [Units.mul_inv, one_pow, mul_one]

/-- The actual polynomial localization is the full homogeneous Laurent algebra. -/
def intersectionConeLaurentEquiv :
    Localization.Away (intersectionMonomial R n Finset.univ) ≃ₐ[R]
      CHK.LaurentRing (ι := Fin (n + 1)) R :=
  AlgEquiv.ofBijective (intersectionConeToLaurent R n Finset.univ)
    ⟨intersectionConeToLaurent_injective R n Finset.univ,
      intersectionConeToLaurent_univ_surjective R n⟩

/-- The natural homogeneous polynomial algebra structure on the actual Laurent ring. -/
instance standardLaurentPolynomialAlgebra :
    Algebra (Coordinates R n) (CHK.LaurentRing (ι := Fin (n + 1)) R) :=
  (CHK.polynomialToLaurent R).toAlgebra

/-- This polynomial action retains the original base coefficients. -/
instance standardLaurentPolynomialTower :
    IsScalarTower R (Coordinates R n) (CHK.LaurentRing (ι := Fin (n + 1)) R) :=
  IsScalarTower.of_algHom (CHK.polynomialToLaurent R)

/-- The localization comparison also respects the actual homogeneous polynomial ring. -/
def intersectionConeLaurentPolynomialEquiv :
    Localization.Away (intersectionMonomial R n Finset.univ) ≃ₐ[Coordinates R n]
      CHK.LaurentRing (ι := Fin (n + 1)) R where
  __ := (intersectionConeLaurentEquiv R n).toRingEquiv
  commutes' := intersectionConeToLaurent_base R n Finset.univ

/-- The full Laurent algebra is the literal coordinate-product polynomial localization. -/
instance standardLaurentPolynomialAway :
    IsLocalization.Away (intersectionMonomial R n Finset.univ)
      (CHK.LaurentRing (ι := Fin (n + 1)) R) :=
  IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (intersectionMonomial R n Finset.univ))
    (intersectionConeLaurentPolynomialEquiv R n)

/-- The actual logarithmic Kaehler basis on the common homogeneous Laurent torus. -/
def standardLaurentLogarithmicBasis :
    Module.Basis (Fin (n + 1)) (CHK.LaurentRing (ι := Fin (n + 1)) R)
      (KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R)) :=
  (localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (intersectionMonomial R n Finset.univ)).unitsSMul
      (fun i => (CHK.laurentCoordinateUnit R i)⁻¹)

/-- Every logarithmic coordinate is the literal unit inverse times its Kaehler derivative. -/
theorem standardLaurentLogarithmicBasis_apply (i : Fin (n + 1)) :
    standardLaurentLogarithmicBasis R n i =
      (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) •
        D R (CHK.LaurentRing (ι := Fin (n + 1)) R)
          (CHK.laurentCoordinateUnit R i : CHK.LaurentRing (ι := Fin (n + 1)) R) := by
  rw [standardLaurentLogarithmicBasis, Module.Basis.unitsSMul_apply,
    localizedCoordinateBasis_apply]
  change (↑(CHK.laurentCoordinateUnit R i)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) •
    D R (CHK.LaurentRing (ι := Fin (n + 1)) R) (CHK.polynomialToLaurent R (X i)) = _
  rw [CHK.polynomialToLaurent_X]

end Projective.Hypersurface
