import PoleReduction.Projective.ChartNormalExterior
import PoleReduction.DifferentialForms.CompletedNormalExterior

/-!
# Completed exterior normal coordinates on the actual projective charts

The compatible finite exterior coordinates identify completions of the
original chart form modules in every degree. Evaluation at every finite
order and the full adic filtration are retained. The construction concerns
completed original forms, not ordinary differentials of a completed ring.
-/

noncomputable section

open AlgebraicGeometry
open scoped Pointwise

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] DifferentialForms.formsScalarModule
  DifferentialForms.formsScalarTower DifferentialForms.formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

local instance (priority := 2100) completedExteriorChartCoefficientSMul
    (i : Fin (n + 1)) : SMul R (ChartRing R n i) := (chartAlgebra R n i).toSMul

/-- The completion of the original ambient-chart exterior forms. -/
abbrev CompletedChartExterior {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q : ℕ) :=
  AdicCompletion (Ideal.span {chartEquation R n f hf i})
    (DifferentialForms.Forms R (ChartRing R n i) q)

/-- Completed normal polynomial forms with the actual divisor-chart coefficients. -/
abbrev CompletedChartNormalExterior {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q : ℕ) :=
  AdicCompletion (Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))})
    (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q)

/-- The finite exterior chart coordinates in the standard adic quotient convention. -/
def chartAdicNormalExteriorEquiv {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q m : ℕ) :
    (DifferentialForms.Forms R (ChartRing R n i) q ⧸
      ((Ideal.span {chartEquation R n f hf i}) ^ m •
        (⊤ : Submodule (ChartRing R n i) (DifferentialForms.Forms R (ChartRing R n i) q)))) ≃ₗ[R]
    (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q ⧸
      ((Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))}) ^ m •
        (⊤ : Submodule (Polynomial (DivisorChartRing R n f hf i))
          (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q)))) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.adicNormalExteriorEquiv R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q m

/-- Completed normal coordinates in every exterior degree on each actual chart. -/
def chartCompletedNormalExteriorEquiv {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q : ℕ) :
    CompletedChartExterior R n f hf i q ≃ₗ[R] CompletedChartNormalExterior R n f hf i q := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.completedNormalExteriorEquiv R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q

/-- Evaluation of the completed chart map is the same finite exterior comparison. -/
theorem chartCompletedNormalExteriorEquiv_eval {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (q m : ℕ) (x : CompletedChartExterior R n f hf i q) :
    AdicCompletion.eval
        (Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))})
        (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q) m
        (chartCompletedNormalExteriorEquiv R n f hf hf0 i q x) =
      chartAdicNormalExteriorEquiv R n f hf hf0 i q m
        (AdicCompletion.eval (Ideal.span {chartEquation R n f hf i})
          (DifferentialForms.Forms R (ChartRing R n i) q) m x) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.completedNormalExteriorEquiv_eval R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q m x

/-- Every completed chart order is preserved and reflected, including order zero. -/
theorem chartCompletedNormalExteriorEquiv_mem_idealPower_iff {d : ℕ}
    (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) (q m : ℕ)
    (x : CompletedChartExterior R n f hf i q) :
    chartCompletedNormalExteriorEquiv R n f hf hf0 i q x ∈
        (Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))}) ^ m •
          (⊤ : Submodule (Polynomial (DivisorChartRing R n f hf i))
            (CompletedChartNormalExterior R n f hf i q)) ↔
      x ∈ (Ideal.span {chartEquation R n f hf i}) ^ m •
        (⊤ : Submodule (ChartRing R n i) (CompletedChartExterior R n f hf i q)) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJetExterior.completedNormalExteriorEquiv_mem_idealPower_iff
    R (ChartRing R n i) (chartEquation R n f hf i)
    (chartEquation_mul_injective R n f hf hf0 i) q m x

end Projective.Hypersurface
