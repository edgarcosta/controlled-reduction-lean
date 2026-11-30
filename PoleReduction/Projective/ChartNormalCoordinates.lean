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
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual equation is nonzero in every ambient projective chart. -/
theorem chartEquation_ne_zero {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i : Fin (n + 1)) :
    chartEquation R n f hf i ≠ 0 := by
  intro h
  apply dehomogenize_ne_zero R n f hf hf0 i
  rw [← dehomChart_equation R n f hf i, h, map_zero]

/-- Chart equation regularity is derived using the actual polynomial chart
equivalence, not imposed as an additional hypothesis. -/
theorem chartEquation_mul_injective {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i : Fin (n + 1)) :
    Function.Injective (chartEquation R n f hf i * ·) := by
  intro a b h
  apply (chartEquivSlice R n i).injective
  change dehomChart R n i a = dehomChart R n i b
  apply mul_left_cancel₀ (dehomogenize_ne_zero R n f hf hf0 i)
  simpa only [map_mul, dehomChart_equation] using congrArg (dehomChart R n i) h

/-- The truncated normal polynomial ring with the actual divisor-chart coefficients. -/
abbrev ChartNormalPolynomialJet {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (s : ℕ) :=
  NormalJets.NormalPolynomialJet (chartEquation R n f hf i) s

/-- Finite normal coordinates for the actual chart, derived from actual divisor
smoothness and the nonzero homogeneous equation over a domain. -/
def chartNormalCoordinateEquiv {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) :
    ChartNormalPolynomialJet R n f hf i s ≃ₐ[R] ChartJetRing R n f hf i s := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.normalCoordinateEquiv R (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) s

@[simp]
theorem chartNormalCoordinateEquiv_mk {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) (P : Polynomial (DivisorChartRing R n f hf i)) :
    chartNormalCoordinateEquiv R n f hf hf0 i s (Ideal.Quotient.mk _ P) =
      NormalCoordinates.evaluation (chartJetSection R n f hf i s)
        (Ideal.Quotient.mk _ (chartEquation R n f hf i)) P := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.normalCoordinateEquiv_mk R (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) s P

/-- The coordinate variable maps to the original chart equation. -/
@[simp]
theorem chartNormalCoordinateEquiv_X {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) :
    chartNormalCoordinateEquiv R n f hf hf0 i s (Ideal.Quotient.mk _ Polynomial.X) =
      Ideal.Quotient.mk _ (chartEquation R n f hf i) := by
  rw [chartNormalCoordinateEquiv_mk, NormalCoordinates.evaluation_X]

/-- Constant coefficients map by the previously constructed chart section. -/
@[simp]
theorem chartNormalCoordinateEquiv_C {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) (b : DivisorChartRing R n f hf i) :
    chartNormalCoordinateEquiv R n f hf hf0 i s (Ideal.Quotient.mk _ (Polynomial.C b)) =
      chartJetSection R n f hf i s b := by
  rw [chartNormalCoordinateEquiv_mk, NormalCoordinates.evaluation_C]

/-- The actual chart normal-coordinate isomorphisms commute with every finite
truncation. No agreement of choices across distinct charts is asserted. -/
theorem chartNormalCoordinateEquiv_truncate {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) {s t : ℕ} (h : s ≤ t) :
    (chartJetTruncate R n f hf i h).comp
        (chartNormalCoordinateEquiv R n f hf hf0 i t).toAlgHom =
      (chartNormalCoordinateEquiv R n f hf hf0 i s).toAlgHom.comp
        (NormalJets.truncate R
          (Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))}) h) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.normalCoordinateEquiv_truncate R (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) h

end Projective.Hypersurface
