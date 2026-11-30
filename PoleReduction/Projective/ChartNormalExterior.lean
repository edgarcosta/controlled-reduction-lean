import PoleReduction.Projective.ChartNormalCoordinates
import PoleReduction.DifferentialForms.NormalJetExterior

/-!
# Compatible exterior normal coordinates on the actual projective charts

The original ambient chart, its original equation, and its actual divisor
coefficient ring are retained.  Actual smoothness and the proved regularity
of the chart equation give normal coordinates in every exterior degree and
at every finite module order, without a degree or characteristic restriction.
-/

noncomputable section

open AlgebraicGeometry

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra divisorChart_formallySmooth

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1))
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

local instance (priority := 2100) exteriorChartCoefficientSMul (i : Fin (n + 1)) :
    SMul R (ChartRing R n i) := (chartAlgebra R n i).toSMul

/-- Scalar jets of the original ambient-chart exterior forms. -/
abbrev ChartExteriorJet (q m : ℕ) :=
  FiniteJetExterior.RegularJet R (ChartRing R n i) (chartEquation R n f hf i) q m

/-- Normal-polynomial exterior jets with the actual divisor-chart coefficient ring. -/
abbrev ChartNormalExteriorJet (q m : ℕ) :=
  FiniteJetExterior.RegularJet R (Polynomial (DivisorChartRing R n f hf i)) Polynomial.X q m

/-- Actual finite normal coordinates in every exterior degree, including degree zero. -/
def chartNormalExteriorEquiv (q m : ℕ) :
    ChartExteriorJet R n f hf i q m ≃ₗ[R] ChartNormalExteriorJet R n f hf i q m :=
  NormalJetExterior.normalExteriorEquiv R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q m

/-- Truncation of the original ambient-chart exterior modules. -/
abbrev chartExteriorTruncate (q : ℕ) {m k : ℕ} (h : m ≤ k) :
    ChartExteriorJet R n f hf i q k →ₗ[R] ChartExteriorJet R n f hf i q m :=
  NormalJetExterior.truncate R (ChartRing R n i) (chartEquation R n f hf i) q h

end Projective.Hypersurface
