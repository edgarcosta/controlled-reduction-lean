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
attribute [local instance] MvPolynomial.gradedAlgebra divisorChart_formallySmooth

variable {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1))
attribute [local instance 100] DifferentialForms.formsScalarModule
  DifferentialForms.formsScalarTower DifferentialForms.formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

local instance (priority := 2100) completedExteriorChartCoefficientSMul
    (i : Fin (n + 1)) : SMul R (ChartRing R n i) := (chartAlgebra R n i).toSMul

/-- The completion of the original ambient-chart exterior forms. -/
abbrev CompletedChartExterior (q : ℕ) :=
  AdicCompletion (Ideal.span {chartEquation R n f hf i})
    (DifferentialForms.Forms R (ChartRing R n i) q)

/-- Completed normal polynomial forms with the actual divisor-chart coefficients. -/
abbrev CompletedChartNormalExterior (q : ℕ) :=
  AdicCompletion (Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))})
    (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q)

/-- The finite exterior chart coordinates in the standard adic quotient convention. -/
def chartAdicNormalExteriorEquiv (q m : ℕ) :
    (DifferentialForms.Forms R (ChartRing R n i) q ⧸
      ((Ideal.span {chartEquation R n f hf i}) ^ m •
        (⊤ : Submodule (ChartRing R n i) (DifferentialForms.Forms R (ChartRing R n i) q)))) ≃ₗ[R]
    (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q ⧸
      ((Ideal.span {(Polynomial.X : Polynomial (DivisorChartRing R n f hf i))}) ^ m •
        (⊤ : Submodule (Polynomial (DivisorChartRing R n f hf i))
          (DifferentialForms.Forms R (Polynomial (DivisorChartRing R n f hf i)) q)))) :=
  NormalJetExterior.adicNormalExteriorEquiv R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q m

/-- Completed normal coordinates in every exterior degree on each actual chart. -/
def chartCompletedNormalExteriorEquiv (q : ℕ) :
    CompletedChartExterior R n f hf i q ≃ₗ[R] CompletedChartNormalExterior R n f hf i q :=
  NormalJetExterior.completedNormalExteriorEquiv R (ChartRing R n i)
    (chartEquation R n f hf i) (chartEquation_mul_injective R n f hf hf0 i) q

end Projective.Hypersurface
