import PoleReduction.DifferentialForms.NormalJets
import PoleReduction.DifferentialForms.ChartGeometry

/-!
# Compatible normal jets on the actual projective charts

Smoothness of the constructed projective divisor gives compatible sections of
its coordinate ring into every finite normal thickening in the original
ambient chart. These quotients are taken before inverting the divisor equation.
Compatibility is in the jet order on each fixed chart. The chosen sections on
different charts need not agree on overlaps.
-/

noncomputable section

open AlgebraicGeometry

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Finite normal jets in the actual ambient projective chart. -/
abbrev ChartJetRing {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (s : ℕ) :=
  NormalJets.Jet (ChartRing R n i) (Ideal.span {chartEquation R n f hf i}) s

/-- The specified reduction from chart jets to the divisor chart. -/
abbrev chartJetReduction {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (s : ℕ) :
    ChartJetRing R n f hf i s →ₐ[R] DivisorChartRing R n f hf i :=
  NormalJets.reduction R (Ideal.span {chartEquation R n f hf i}) s

/-- The specified successive transition between ambient chart jets. -/
abbrev chartJetTransition {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) (s : ℕ) :
    ChartJetRing R n f hf i (s + 1) →ₐ[R] ChartJetRing R n f hf i s :=
  NormalJets.transition R (Ideal.span {chartEquation R n f hf i}) s

/-- Truncation between any two finite orders on the fixed ambient chart. -/
abbrev chartJetTruncate {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (i : Fin (n + 1)) {s t : ℕ} (h : s ≤ t) :
    ChartJetRing R n f hf i t →ₐ[R] ChartJetRing R n f hf i s :=
  NormalJets.truncate R (Ideal.span {chartEquation R n f hf i}) h

/-- Actual smooth projective divisor geometry supplies sections compatible
under truncation on every fixed ambient chart. -/
theorem exists_compatible_chart_jet_sections {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) :
    ∃ σ : (s : ℕ) → DivisorChartRing R n f hf i →ₐ[R] ChartJetRing R n f hf i s,
      (∀ s, (chartJetReduction R n f hf i s).comp (σ s) =
        AlgHom.id R (DivisorChartRing R n f hf i)) ∧
      (∀ s, (chartJetTransition R n f hf i s).comp (σ (s + 1)) = σ s) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.exists_compatible_sections R (Ideal.span {chartEquation R n f hf i})

/-- A chosen compatible section on each actual projective chart. -/
def chartJetSection {d : ℕ} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    [Smooth (divisorToBase R n f hf)] (i : Fin (n + 1)) (s : ℕ) :
    DivisorChartRing R n f hf i →ₐ[R] ChartJetRing R n f hf i s := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.sections R (Ideal.span {chartEquation R n f hf i}) s

@[simp]
theorem chartJetReduction_comp_section {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) :
    (chartJetReduction R n f hf i s).comp (chartJetSection R n f hf i s) =
      AlgHom.id R (DivisorChartRing R n f hf i) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.reduction_comp_sections R (Ideal.span {chartEquation R n f hf i}) s

@[simp]
theorem chartJetTransition_comp_section {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) :
    (chartJetTransition R n f hf i s).comp (chartJetSection R n f hf i (s + 1)) =
      chartJetSection R n f hf i s := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.transition_comp_sections R (Ideal.span {chartEquation R n f hf i}) s

@[simp]
theorem chartJetTruncate_comp_section {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) {s t : ℕ} (h : s ≤ t) :
    (chartJetTruncate R n f hf i h).comp (chartJetSection R n f hf i t) =
      chartJetSection R n f hf i s := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.truncate_comp_sections R (Ideal.span {chartEquation R n f hf i}) h

theorem chartJetSection_injective {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (i : Fin (n + 1)) (s : ℕ) :
    Function.Injective (chartJetSection R n f hf i s) := by
  have := divisorChart_formallySmooth R n f hf i
  exact NormalJets.sections_injective R (Ideal.span {chartEquation R n f hf i}) s

end Projective.Hypersurface
