import PoleReduction.DifferentialForms.LocalizedPrincipalParts
import PoleReduction.DifferentialForms.JetExteriorDerivative

/-!
# Corrected differentials on regular pole numerators

The numerator of the differential of `w / t^m` is
`t * d(w) - m * dt wedge w`.  This is an actual operator on regular
Kaehler exterior powers.  It sends multiples of `t^m` to multiples of
`t^(m+1)`, so it descends to the existing numerator module quotients.
The construction works in every characteristic and exterior degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

-- Quotient restriction uses the module projection defining the exterior differential.
local instance (priority := 2100) numeratorCoefficientTower (q : Nat) :
    @IsScalarTower R P (Forms R P q) _
      (inferInstance :
        Module P (Forms R P q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule R P q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul :=
  coefficientScalarTower R P q

/-- The regular numerator of a differentiated pole form. -/
def poleNumeratorDifferential (t : P) (q m : ℕ) :
    Forms R P q →ₗ[R] Forms R P (q + 1) :=
  t • exteriorDerivative R P f q - m • wedgeLeftBase R P q (D R P t)

@[simp]
theorem poleNumeratorDifferential_apply (t : P) (q m : ℕ) (w : Forms R P q) :
    poleNumeratorDifferential R P f t q m w =
      t • exteriorDerivative R P f q w - m • wedgeLeft R P q (D R P t) w := rfl

/-- At pole zero the correction vanishes; the displayed extra denominator cancels. -/
theorem poleNumeratorDifferential_zero (t : P) (q : ℕ) (w : Forms R P q) :
    poleNumeratorDifferential R P f t q 0 w = t • exteriorDerivative R P f q w := by
  simp only [poleNumeratorDifferential_apply, zero_smul, sub_zero]

/-- Changing a pole numerator by its denominator changes its differential by
the next denominator times the ordinary differential. -/
theorem poleNumeratorDifferential_parameter_pow_smul (t : P) (q m : ℕ)
    (w : Forms R P q) :
    poleNumeratorDifferential R P f t q m (t ^ m • w) =
      t ^ (m + 1) • exteriorDerivative R P f q w := by
  cases m with
  | zero => simp
  | succ m =>
    rw [poleNumeratorDifferential_apply,
      exteriorDerivative_parameter_pow_smul R P f t q m]
    simp only [map_smul, smul_add, smul_smul, pow_succ]
    module

/-- The numerator operator preserves representatives in the required shifted quotients. -/
theorem poleNumeratorDifferential_maps_multiples (t : P) (q m : ℕ) :
    (poleNumeratorMultiples R P t q m).restrictScalars R ≤
      ((poleNumeratorMultiples R P t (q + 1) (m + 1)).restrictScalars R).comap
        (poleNumeratorDifferential R P f t q m) := by
  rintro w ⟨v, rfl⟩
  refine ⟨exteriorDerivative R P f q v, ?_⟩
  exact (poleNumeratorDifferential_parameter_pow_smul R P f t q m v).symm

/-- The corrected numerator differential on the preexisting finite numerator jets. -/
def poleNumeratorJetDifferential (t : P) (q m : ℕ) :
    PoleNumeratorJet R P t q m →ₗ[R] PoleNumeratorJet R P t (q + 1) (m + 1) := by
  let J := poleNumeratorMultiples R P t q m
  let K := poleNumeratorMultiples R P t (q + 1) (m + 1)
  let F : (Forms R P q ⧸ J.restrictScalars R) →ₗ[R]
      Forms R P (q + 1) ⧸ K.restrictScalars R :=
    (J.restrictScalars R).mapQ (K.restrictScalars R)
      (poleNumeratorDifferential R P f t q m)
      (poleNumeratorDifferential_maps_multiples R P f t q m)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp]
theorem poleNumeratorJetDifferential_mk (t : P) (q m : ℕ) (w : Forms R P q) :
    poleNumeratorJetDifferential R P f t q m
      ((poleNumeratorMultiples R P t q m).mkQ w) =
      (poleNumeratorMultiples R P t (q + 1) (m + 1)).mkQ
        (poleNumeratorDifferential R P f t q m w) := rfl

/-- Consecutive corrected numerator differentials square to zero before quotienting. -/
theorem poleNumeratorDifferential_sq (t : P) (q m : ℕ) (w : Forms R P q) :
    poleNumeratorDifferential R P f t (q + 1) (m + 1)
      (poleNumeratorDifferential R P f t q m w) = 0 := by
  simp only [poleNumeratorDifferential_apply, map_sub, map_nsmul,
    exteriorDerivative_smul, exteriorDerivative_sq, smul_zero, add_zero,
    exteriorDerivative_wedge_D, map_smul, wedgeLeft_self, sub_zero, smul_neg,
    sub_neg_eq_add]
  module

/-- The finite numerator quotients form a differential system with increasing pole order. -/
theorem poleNumeratorJetDifferential_sq (t : P) (q m : ℕ)
    (w : PoleNumeratorJet R P t q m) :
    poleNumeratorJetDifferential R P f t (q + 1) (m + 1)
      (poleNumeratorJetDifferential R P f t q m w) = 0 := by
  obtain ⟨v, rfl⟩ := (poleNumeratorMultiples R P t q m).mkQ_surjective w
  rw [poleNumeratorJetDifferential_mk, poleNumeratorJetDifferential_mk,
    poleNumeratorDifferential_sq, map_zero]

/-- Raising the displayed pole order commutes with its corrected numerator differential. -/
theorem poleNumeratorDifferential_raise (t : P) (q m : ℕ) (w : Forms R P q) :
    poleNumeratorDifferential R P f t q (m + 1) (t • w) =
      t • poleNumeratorDifferential R P f t q m w := by
  simp only [poleNumeratorDifferential_apply, exteriorDerivative_smul, map_smul]
  module

/-- The same compatibility for an arbitrary finite increase of displayed pole order. -/
theorem poleNumeratorDifferential_raise_pow (t : P) (q m k : ℕ) (w : Forms R P q) :
    poleNumeratorDifferential R P f t q (m + k) (t ^ k • w) =
      t ^ k • poleNumeratorDifferential R P f t q m w := by
  induction k with
  | zero => simp only [Nat.add_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [Nat.add_succ m k, pow_succ', mul_smul, poleNumeratorDifferential_raise, ih, mul_smul]

/-- Corrected numerator differentiation commutes with arbitrary comparable pole bounds. -/
theorem poleNumeratorDifferential_raise_le (t : P) (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : Forms R P q) :
    poleNumeratorDifferential R P f t q n (t ^ (n - m) • w) =
      t ^ (n - m) • poleNumeratorDifferential R P f t q m w := by
  simpa only [Nat.add_sub_of_le h] using
    poleNumeratorDifferential_raise_pow R P f t q m (n - m) w

end Projective.DifferentialForms
