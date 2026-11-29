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
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

local instance (priority := 2100) exteriorChartCoefficientSMul (i : Fin (n + 1)) :
    SMul R (ChartRing R n i) := (chartAlgebra R n i).toSMul

/-- Scalar jets of the original ambient-chart exterior forms. -/
abbrev ChartExteriorJet {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (q m : ℕ) :=
  FiniteJetExterior.RegularJet R (ChartRing R n i) (chartEquation R n f hf i) q m

/-- Normal-polynomial exterior jets with the actual divisor-chart coefficient ring. -/
abbrev ChartNormalExteriorJet {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (q m : ℕ) :=
  FiniteJetExterior.RegularJet R (Polynomial (DivisorChartRing R n f hf i)) Polynomial.X q m

/-- Actual finite normal coordinates in every exterior degree, including degree zero. -/
def chartNormalExteriorEquiv {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q m : ℕ) :
    ChartExteriorJet R n f hf i q m ≃ₗ[R] ChartNormalExteriorJet R n f hf i q m := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.normalExteriorEquiv R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q m

/-- Truncation of the original ambient-chart exterior modules. -/
abbrev chartExteriorTruncate {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (q : ℕ) {m k : ℕ} (h : m ≤ k) :
    ChartExteriorJet R n f hf i q k →ₗ[R] ChartExteriorJet R n f hf i q m :=
  NormalJetExterior.truncate R (ChartRing R n i) (chartEquation R n f hf i) q h

/-- The actual chart exterior normal coordinates commute with every truncation. -/
theorem chartNormalExteriorEquiv_truncate {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) {m k : ℕ} (h : m ≤ k)
    (x : ChartExteriorJet R n f hf i q k) :
    NormalJetExterior.truncate R (Polynomial (DivisorChartRing R n f hf i)) Polynomial.X q h
        (chartNormalExteriorEquiv R n f hf hf0 i q k x) =
      chartNormalExteriorEquiv R n f hf hf0 i q m (chartExteriorTruncate R n f hf i q h x) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.normalExteriorEquiv_truncate_apply R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q h x

/-- Original chart coefficients and exact wedges are represented by the chosen
normal function lifts at one extra function order. -/
theorem chartNormalExteriorEquiv_weighted_exact_wedge_of_lifts {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) (q m : ℕ)
    (a : ChartRing R n i) (v : Fin q → ChartRing R n i)
    (u : Polynomial (DivisorChartRing R n f hf i))
    (w : Fin q → Polynomial (DivisorChartRing R n f hf i))
    (ha : chartNormalCoordinateEquiv R n f hf hf0 i m (Ideal.Quotient.mk _ u) =
      Ideal.Quotient.mk _ a)
    (hv : ∀ j, chartNormalCoordinateEquiv R n f hf hf0 i m (Ideal.Quotient.mk _ (w j)) =
      Ideal.Quotient.mk _ (v j)) :
    chartNormalExteriorEquiv R n f hf hf0 i q m
      (Submodule.Quotient.mk
        (a • exteriorPower.ιMulti (ChartRing R n i) q
          (fun j => KaehlerDifferential.D R (ChartRing R n i) (v j)))) =
      Submodule.Quotient.mk
        (u • exteriorPower.ιMulti (Polynomial (DivisorChartRing R n f hf i)) q
          (fun j => KaehlerDifferential.D R (Polynomial (DivisorChartRing R n f hf i)) (w j))) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.normalExteriorEquiv_weighted_exact_wedge_of_lifts R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q m a v u w ha hv

end Projective.Hypersurface
