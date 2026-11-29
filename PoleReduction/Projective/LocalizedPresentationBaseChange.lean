import PoleReduction.Projective.LocalParameterBaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension retains an ordered polynomial-localization presentation

The target algebra is the actual tensor product of the original localization.
Its polynomial algebra structure comes from the canonical polynomial tensor
equivalence, so every coordinate and the displayed denominator are retained.
-/

noncomputable section
open scoped TensorProduct

namespace Projective.LocalizedPresentationBaseChange

universe u v
variable (R S P : Type u) [CommRing R] [CommRing S] [CommRing P]
  [Algebra R S] [Algebra R P]
  (σ : Type v) [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower

/-- The polynomial presentation map on the actual tensor product localization. -/
def polynomialMap : MvPolynomial σ S →ₐ[S] S ⊗[R] P :=
  (IsScalarTower.toAlgHom S (S ⊗[R] MvPolynomial σ R) (S ⊗[R] P)).comp
    (MvPolynomial.algebraTensorAlgEquiv R S).symm.toAlgHom

/-- The target polynomial action is induced by the original ordered coordinates. -/
local instance polynomialAlgebra : Algebra (MvPolynomial σ S) (S ⊗[R] P) :=
  (polynomialMap R S P σ).toAlgebra

/-- The scalar-extended polynomial presentation agrees with the target base action. -/
local instance polynomialScalarTower :
    IsScalarTower S (MvPolynomial σ S) (S ⊗[R] P) :=
  IsScalarTower.of_algebraMap_eq fun s => (polynomialMap R S P σ).commutes s |>.symm

/-- Extending a polynomial's coefficients preserves its original value. -/
@[simp]
theorem algebraMap_map (p : MvPolynomial σ R) :
    algebraMap (MvPolynomial σ S) (S ⊗[R] P)
        (MvPolynomial.map (algebraMap R S) p) =
      (1 : S) ⊗ₜ[R] algebraMap (MvPolynomial σ R) P p := by
  change algebraMap (S ⊗[R] MvPolynomial σ R) (S ⊗[R] P)
      ((MvPolynomial.algebraTensorAlgEquiv R S).symm
        (MvPolynomial.map (algebraMap R S) p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_symm_map]
  rfl

/-- Each displayed coordinate is the scalar extension of the same coordinate. -/
@[simp]
theorem algebraMap_X (i : σ) :
    algebraMap (MvPolynomial σ S) (S ⊗[R] P) (MvPolynomial.X i) =
      (1 : S) ⊗ₜ[R] algebraMap (MvPolynomial σ R) P (MvPolynomial.X i) := by
  simpa only [MvPolynomial.map_X] using algebraMap_map R S P σ (MvPolynomial.X i)

/-- Localizing a polynomial presentation commutes with coefficient extension. -/
theorem isLocalization (f : MvPolynomial σ R) [IsLocalization.Away f P] :
    IsLocalization.Away (MvPolynomial.map (algebraMap R S) f) (S ⊗[R] P) := by
  let : IsLocalization.Away (LocalParameterBaseChange.parameter R S (MvPolynomial σ R) f)
      (S ⊗[R] P) :=
    LocalParameterBaseChange.complement_isLocalization R S (MvPolynomial σ R) P f
  apply IsLocalization.of_ringEquiv_left
    (MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S).symm.toRingEquiv
    (M₁ := Submonoid.powers (LocalParameterBaseChange.parameter R S (MvPolynomial σ R) f))
  · rw [Submonoid.map_powers]
    congr 1
    exact MvPolynomial.algebraTensorAlgEquiv_symm_map R S f
  · intro x
    rfl

end Projective.LocalizedPresentationBaseChange
