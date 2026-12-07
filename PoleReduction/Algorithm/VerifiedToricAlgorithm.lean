import PoleReduction.Algorithm.VerifiedToricPolynomial
import PoleReduction.Algorithm.ToricZetaFactors

/-!
# The compact toric zeta algorithm

Exact coefficient recovery gives the primitive determinant Q. The supplied smooth
normal fan determines the inherited factor A_(P,X). The cited compact comparison
then gives Z(X,t) = A_(P,X)(t) * Q(t)^((-1)^N).
The end-to-end theorem derives the finite rank check from the cited Koszul
exactness and terminal vanishing; every finite algorithmic datum is constructed.
-/

noncomputable section

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

variable {C : CoefficientInput} (I : ToricInput C)

local notation "K" => FractionRing (WittVector C.p C.k)

variable (hcomp : ToricFilteredComparison I) (hint : CompactInteriorComparison I)
  (T : ToricOutputContract I) (P : CompactPResidueComparison I T)
  (hiterate : ∀ x : compactInteriorSpace I,
    toricNormalizedFrobenius I T.openFrobenius T.interior_preserved
      (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I) x) =
    LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I)
      (((compactNormalizedPFrobenius I T P)^[C.a]) x))
  (F : ToricZetaFan I) (hfan : ToricFanCohomology I T F)

include hiterate hfan

/-- For the supplied smooth normal fan and cited comparisons, the inherited
factor times the recovered primitive determinant to (-1)^N is the zeta function. -/
theorem toricAlgorithm_zeta (hcheck : toricRankCheck I = true) :
    T.comparison.zeta = toricRemainingFactors I F *
      (algebraMap (Polynomial K) (RatFunc K)
        ((toricAlgorithm I hcheck hcomp hint T P).map (Int.castRingHom K))) ^
          ((-1 : Int) ^ I.N) := by
  let := T.finite
  rw [toricRemainingFactors_spec I T F hfan,
    toricAlgorithm_correct I hcheck hcomp hint T P hiterate]
  by_cases h : Even I.N <;>
    simpa [neg_one_pow_eq_ite, h] using T.zeta_identification

/-- Valid Laurent input, a smooth normal fan, and the cited geometric hypotheses
give the constructed polynomial and a rational function counting compact points. -/
theorem toricAlgorithm_endToEnd
    (hres : ToricKoszulExactness I I.equation) (hmac : ToricMacaulayVanishing I) :
    letI := T.finite
    let hcheck := toricRankCheck_complete I hres hmac
    let Q := toricAlgorithm I hcheck hcomp hint T P
    let Z := toricRemainingFactors I F *
      (algebraMap (Polynomial K) (RatFunc K) (Q.map (Int.castRingHom K))) ^
        ((-1 : Int) ^ I.N)
    Q.map (Int.castRingHom K) = toricReciprocalDeterminant
      (toricNormalizedFrobenius I T.openFrobenius T.interior_preserved) ∧
    Q.natDegree <= compactRank I ∧ Q.coeff 0 = 1 ∧
    (compactRank I = 0 -> Q = 1) ∧ T.comparison.zeta = Z ∧ ToricZetaFunction I Z := by
  let hcheck := toricRankCheck_complete I hres hmac
  have hdegree := toricAlgorithm_degree I hcheck hcomp hint T P
  have hzeta := toricAlgorithm_zeta I hcomp hint T P hiterate F hfan hcheck
  refine ⟨toricAlgorithm_correct I hcheck hcomp hint T P hiterate,
    hdegree.1, hdegree.2.1, hdegree.2.2, hzeta, ?_⟩
  rw [← hzeta]
  exact T.comparison.zeta_point_counts

/-- For a returned polynomial, the compact comparison and smooth normal fan
identify the computed rational function with the compact point-count zeta function. -/
theorem checkedToricAlgorithm_zeta {result : Polynomial Int}
    (hout : checkedToricAlgorithm I hcomp hint (compactLaurentComparison I T P) =
      some result) :
    let Z := toricRemainingFactors I F *
      (algebraMap (Polynomial K) (RatFunc K) (result.map (Int.castRingHom K))) ^
        ((-1 : Int) ^ I.N)
    T.comparison.zeta = Z ∧ ToricZetaFunction I Z := by
  have hcheck := checkedToricAlgorithm_some_check I hcomp hint
    (compactLaurentComparison I T P) hout
  have heq : result = toricAlgorithm I hcheck hcomp hint T P :=
    checkedToricAlgorithm_some_eq I hcomp hint (compactLaurentComparison I T P) hout
  have hzeta := toricAlgorithm_zeta I hcomp hint T P hiterate F hfan hcheck
  rw [heq]
  refine ⟨hzeta, ?_⟩
  rw [← hzeta]
  exact T.comparison.zeta_point_counts

end Projective.VerifiedAlgorithm
