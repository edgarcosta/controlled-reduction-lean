import PoleReduction.Projective.ChartNormalJets
import PoleReduction.DifferentialForms.NormalJetCoordinates
import PoleReduction.DifferentialForms.ProjectiveJacobian

/-!
# Finite normal coordinates on the actual ambient projective charts

A nonzero homogeneous equation over a domain is a nonzerodivisor in every
ambient chart. Combined with the jet sections supplied by actual divisor
smoothness, this gives finite normal coordinates before inverting the equation.
No degree, characteristic, or prime-to-degree restriction is used.
-/

noncomputable section

open AlgebraicGeometry

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra divisorChart_formallySmooth

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1))

omit [Smooth (divisorToBase R n f hf)] in
include hf0 in
/-- Chart equation regularity is derived using the actual polynomial chart
equivalence, not imposed as an additional hypothesis. -/
theorem chartEquation_mul_injective :
    Function.Injective (chartEquation R n f hf i * ·) := by
  intro a b h
  apply (chartEquivSlice R n i).injective
  change dehomChart R n i a = dehomChart R n i b
  apply mul_left_cancel₀ (dehomogenize_ne_zero R n f hf hf0 i)
  simpa only [map_mul, dehomChart_equation] using congrArg (dehomChart R n i) h

/-- The truncated normal polynomial ring with the actual divisor-chart coefficients. -/
abbrev ChartNormalPolynomialJet (s : ℕ) :=
  NormalJets.NormalPolynomialJet (chartEquation R n f hf i) s

/-- Finite normal coordinates for the actual chart, derived from actual divisor
smoothness and the nonzero homogeneous equation over a domain. -/
def chartNormalCoordinateEquiv (s : ℕ) :
    ChartNormalPolynomialJet R n f hf i s ≃ₐ[R] ChartJetRing R n f hf i s :=
  NormalJets.normalCoordinateEquiv R (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) s

@[simp]
theorem chartNormalCoordinateEquiv_mk (s : ℕ) (P : Polynomial (DivisorChartRing R n f hf i)) :
    chartNormalCoordinateEquiv R n f hf hf0 i s (Ideal.Quotient.mk _ P) =
      NormalCoordinates.evaluation (chartJetSection R n f hf i s)
        (Ideal.Quotient.mk _ (chartEquation R n f hf i)) P :=
  NormalJets.normalCoordinateEquiv_mk R (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) s P

/-- The coordinate variable maps to the original chart equation. -/
@[simp]
theorem chartNormalCoordinateEquiv_X (s : ℕ) :
    chartNormalCoordinateEquiv R n f hf hf0 i s (Ideal.Quotient.mk _ Polynomial.X) =
      Ideal.Quotient.mk _ (chartEquation R n f hf i) := by
  rw [chartNormalCoordinateEquiv_mk, NormalCoordinates.evaluation_X]

/-- Constant coefficients map by the previously constructed chart section. -/
@[simp]
theorem chartNormalCoordinateEquiv_C (s : ℕ) (b : DivisorChartRing R n f hf i) :
    chartNormalCoordinateEquiv R n f hf hf0 i s (Ideal.Quotient.mk _ (Polynomial.C b)) =
      chartJetSection R n f hf i s b := by
  rw [chartNormalCoordinateEquiv_mk, NormalCoordinates.evaluation_C]

end Projective.Hypersurface
