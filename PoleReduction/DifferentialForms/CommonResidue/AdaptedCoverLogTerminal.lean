import PoleReduction.DifferentialForms.CommonResidue.LogTerminalRegularity
import PoleReduction.DifferentialForms.CommonResidue.LogChartModel

/-! # Terminal regularity from logarithmic chart models

Chart equivalences transport function regularity to each intersection
meeting the divisor. On intersections missing it, every form is logarithmic.
-/

noncomputable section
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue.AdaptedCover

universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  [Module.Flat R K] [CharZero K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

/-- Logarithmic chart models give terminal function regularity on an adapted cover. -/
theorem terminalRegularity_of_logChartModels (hC : C.IsAdapted)
    (models : ∀ V, ¬ C.missesDivisor V → Nonempty (LogChartModel C V)) :
    C.TerminalRegularity := by
  intro V x hd
  by_cases hV : C.missesDivisor V
  · exact hC.log_of_missesDivisor V hV 0 x
  · obtain ⟨M⟩ := models V hV
    apply (M.log_iff 0 x).mpr
    have hd' := (M.log_iff 1 _).mp hd
    rw [M.d_compat] at hd'
    exact log_terminal_regularity R K M.P M.A M.y M.t M.f M.g M.e M.eA M.hy M.hyA
      M.hyS M.ht (M.genEquiv 0 x) hd'

end Projective.CommonResidue.AdaptedCover
