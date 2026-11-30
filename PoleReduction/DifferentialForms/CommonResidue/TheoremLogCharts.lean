import PoleReduction.DifferentialForms.CommonResidue.Theorem
import PoleReduction.DifferentialForms.CommonResidue.AdaptedCoverLogCharts
import PoleReduction.DifferentialForms.CommonResidue.AdaptedCoverLogTerminal

/-! # The common residue theorem from logarithmic chart models

On an adapted cover with logarithmic chart models, mixed-denominator
reduction and terminal regularity give the common integral residue bound.
The first primitive vanishes on every chart missing the divisor.
-/

noncomputable section
namespace Projective.CommonResidue.AdaptedCover
open FiniteOrderedCech
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] [Module.Flat R K]
  {ι : Type v} [LinearOrder ι]

/-- Logarithmic chart models give a logarithmic cocycle and an integral residue cocycle
with the common pole exponent. On charts missing the divisor, the first primitive is zero. -/
theorem commonResidue_of_logChartModels (C : AdaptedCover.{u, v, w} R K ι) (hC : C.IsAdapted)
    (models : ∀ V, ¬ C.missesDivisor V → Nonempty (LogChartModel C V)) [CharZero K]
    (p : ℕ) [Fact p.Prime] (hunit : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : R))
    (n m : ℕ) (hm : 1 ≤ m)
    (omega : Cochains (fun σ => C.Int σ (n + 1)) 0)
    (homega : ∀ I, omega I ∈ C.pole I.val (n + 1) m)
    (hdelta : C.genDelta 0 (n + 1) (fun I => C.toGen I.val (n + 1) (omega I)) = 0)
    (hd : ∀ I, C.d I.val (n + 1) (C.toGen I.val (n + 1) (omega I)) = 0) :
    ∃ rho : C.GenTotal 0 (n + 1), ∃ tau : C.GenTotal 0 n,
      C.TotalLogarithmic 0 (n + 1) rho ∧
      C.genDifferential 0 (n + 1) rho = 0 ∧
      rho = C.genHead 0 (n + 1) (fun I => C.toGen I.val (n + 1) (omega I)) -
        C.genDifferential 0 n tau ∧
      (∃ z : C.DivTotal 0 n,
        C.divTotalToK 0 n z =
          (p : K)^poleExponent p (n + 1) m • C.signedResidue 0 n rho ∧
        C.divDifferential 0 n z = 0) ∧
      (∀ w : ι, C.missesDivisor (Index.singleton w).val →
        C.genFirst 0 n tau (Index.singleton w) = 0 ∧
        rho.1 (Index.singleton w) =
          C.toGen (Index.singleton w).val (n + 1) (omega (Index.singleton w))) := by
  exact C.commonResidue hC
    (C.mixedDenominatorReduction_of_logChartModels hC models)
    (C.terminalRegularity_of_logChartModels hC models)
    p hunit n m hm omega homega hdelta hd

end Projective.CommonResidue.AdaptedCover
