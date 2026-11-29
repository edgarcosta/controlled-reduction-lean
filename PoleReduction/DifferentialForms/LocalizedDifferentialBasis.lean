import PoleReduction.DifferentialForms.EulerWeights
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Derivation.Lie

/-! # Coordinate differentials and commuting derivations on a localization

The coordinate differentials form an actual basis after localization. The
dual derivations extend the polynomial partial derivatives and commute.
-/

noncomputable section
open scoped BigOperators TensorProduct
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {σ : Type*} [Algebra (MvPolynomial σ R) A]
  [IsScalarTower R (MvPolynomial σ R) A]
variable (f : MvPolynomial σ R) [IsLocalization.Away f A]

/-- The coordinate basis of the actual differential module of a localization. -/
def localizedCoordinateBasis : Module.Basis σ A Ω[A⁄R] := by
  letI : Algebra.FormallyEtale (MvPolynomial σ R) A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (.powers f)
  exact ((mvPolynomialBasis R σ).baseChange A).map
    (tensorKaehlerEquivOfFormallyEtale R (MvPolynomial σ R) A)

theorem localizedCoordinateBasis_apply (i : σ) :
    localizedCoordinateBasis R A f i =
      D R A (algebraMap (MvPolynomial σ R) A (X i)) := by
  simp [localizedCoordinateBasis, Module.Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]

/-- The partial derivative on the localization, dual to dx_i. -/
def localizedPartial (i : σ) : Derivation R A A :=
  ((localizedCoordinateBasis R A f).coord i).compDer (D R A)

theorem localizedPartial_coordinate [DecidableEq σ] (i j : σ) :
    localizedPartial R A f i (algebraMap (MvPolynomial σ R) A (X j)) =
      if i = j then 1 else 0 := by
  change (localizedCoordinateBasis R A f).coord i
    (D R A (algebraMap (MvPolynomial σ R) A (X j))) = _
  rw [← localizedCoordinateBasis_apply R A f]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

include f in
/-- A derivation on the localization is determined by its values on the coordinates. -/
theorem derivation_ext_coordinates (d e : Derivation R A A)
    (h : ∀ i, d (algebraMap (MvPolynomial σ R) A (X i)) =
      e (algebraMap (MvPolynomial σ R) A (X i))) : d = e := by
  have hl : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
    apply (localizedCoordinateBasis R A f).ext
    intro i
    rw [localizedCoordinateBasis_apply R A f, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  ext a
  simpa only [Derivation.liftKaehlerDifferential_comp_D] using
    congrArg (fun l : Ω[A⁄R] →ₗ[A] A => l (D R A a)) hl

/-- The dual coordinate derivations commute, including in positive characteristic. -/
theorem localizedPartial_commute (i j : σ) (a : A) :
    localizedPartial R A f i (localizedPartial R A f j a) =
      localizedPartial R A f j (localizedPartial R A f i a) := by
  classical
  have hz : ⁅localizedPartial R A f i, localizedPartial R A f j⁆ = 0 := by
    apply derivation_ext_coordinates R A f
    intro t
    simp only [Derivation.commutator_apply, localizedPartial_coordinate,
      Derivation.zero_apply]
    split_ifs <;> simp
  have h := congrArg (fun d : Derivation R A A => d a) hz
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using h

end Projective.DifferentialForms
