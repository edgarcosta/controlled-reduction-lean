import PoleReduction.DifferentialForms.CommonResidue.IntegralResidues

/-!
# The common integral residue theorem

Mixed-denominator reduction and terminal regularity on an adapted cover
produce a logarithmic total cocycle cohomologous to the input. The common
pole exponent clears its signed residues into an integral divisor cocycle.
-/

noncomputable section
namespace Projective.CommonResidue.AdaptedCover
open FiniteOrderedCech
universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι]

/-- The common residue bound follows from local reduction and terminal regularity.
On a chart missing the divisor, the first primitive is zero and the input is retained. -/
theorem commonResidue (C : AdaptedCover.{u, v, w} R K ι) (hC : C.IsAdapted)
    (hred : C.MixedDenominatorReduction) (hterm : C.TerminalRegularity) [CharZero K]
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
  let x : RecordedCochain C 1 m 0 0 (n + 1) :=
    fun I => RecordedForm.initial 1 m (omega I) (homega I)
  have hx : x.value = fun I => C.toGen I.val (n + 1) (omega I) := by
    funext I
    simp [x, RecordedCochain.value]
  have hdx : C.genDerivative 0 (n + 1) x.value = 0 := by
    rw [hx]
    funext I
    exact hd I
  obtain ⟨rho, tau, hlog, hres, hclosed, heq, hmiss⟩ :=
    C.recordedDescent_cocycle hC hred hterm 1 m (by simp) hm 0 (n + 1) x
      (by rw [hx]; exact hdelta) hdx
  refine ⟨rho, tau, hlog, hclosed, ?_, ?_, ?_⟩
  · simpa only [genPrimitiveDifferential, CechTotal.primitiveDifferential, hx] using heq
  · exact C.integralResidue_cocycle p hunit hC (n + 1) m 0 n rho hlog hres
      (by omega) hclosed
  · intro w hw
    have h := hmiss (Index.singleton w) hw
    exact ⟨h.2, (h.1.trans (congrFun hx (Index.singleton w)))⟩

end Projective.CommonResidue.AdaptedCover
