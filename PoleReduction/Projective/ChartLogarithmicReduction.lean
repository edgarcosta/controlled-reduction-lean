import PoleReduction.Projective.ChartPolarPrincipalParts
import PoleReduction.DifferentialForms.GeometricLogarithmicReduction

/-!
# Logarithmic principal parts on the original projective charts

The logarithmic submodule is the image of regular forms wedged with the
original `dt/t`, modulo regular forms.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

namespace Projective.Hypersurface

open DifferentialForms

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- Actual logarithmic forms modulo regular forms on the original complement chart. -/
def chartLogarithmicPrincipalParts {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i : Fin (n + 1)) (q : ℕ) :
    Submodule (ChartRing R n i) (ChartPrincipalParts R n f hf i q) :=
  LogarithmicPrincipalParts.logarithmicPrincipalParts R (ChartRing R n i)
    (ComplementChartRing R n f hf i) (chartEquation R n f hf i) q

end Projective.Hypersurface
