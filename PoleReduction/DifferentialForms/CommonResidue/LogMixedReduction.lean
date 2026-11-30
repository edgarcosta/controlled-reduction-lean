import PoleReduction.DifferentialForms.CommonResidue.LogMixedPrimitives
import PoleReduction.DifferentialForms.CommonResidue.LogScalarResidue
import PoleReduction.DifferentialForms.CommonResidue.LogScalarDifferential

/-! # Mixed denominators for logarithmic forms

Only the differential of the total incoming sum is assumed logarithmic.
Finite coordinates give integral primitive numerators at their native pole
bounds, and residue retains only the incoming scalar denominators.
-/

noncomputable section
open scoped TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [Field K] [CharZero K]
  [CommRing P] [CommRing A] [Algebra R K] [Module.Flat R K] [Algebra R P] [Algebra R A]
  [Algebra P A] [IsScalarTower R P A]
  {I σ τ : Type*} [Finite I] [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  (y : I → P)
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (e : I ↪ σ) (eA : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (hyA : ∀ i, algebraMap P A (y i) =
    algebraMap (MvPolynomial τ R) A (MvPolynomial.X (eA i)))
  (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "E" => fun q => (LogForms R A (fun i => algebraMap P A (y i)) q : Type _)
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "HK" => H R K P y t
local notation "coordinates" => coord R P y hyS t ht A f e hy
local notation "coordinatesK" => coordK R K P A y t hyS ht f e hy
local notation "d" => dC R P y f e hy t hyS ht
local notation "dgen" => dK R K P A y g eA hyA
local notation "bd" => boundedDK R K P A y f g e eA hy hyA t

/-- Mixed local reduction with the original scalar and strict pole denominators. -/
theorem log_mixed_reduction {J : Type*} [Fintype J] (q : ℕ)
    (s : J → ℕ) (c : J → R) (_hc : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J → E (q + 1)) (hp : ∀ j, eta j ∈ pole R P A y t (q + 1) (s j))
    (hd : dgen (q + 1) (mixedInput R K P A y (q + 1) c eta) ∈ LK R K P A y t (q + 2)) :
    ∃ beta : (j : J) → Fin (s j - 1) → E q, ∃ z : J → G q,
      (∀ j k, beta j k ∈ pole R P A y t q (k.val + 1)) ∧
      ∃ hl : mixedInput R K P A y (q + 1) c eta -
          dgen q (mixedPrimitive R K P A y q s c beta) ∈ LK R K P A y t (q + 1),
        resK R K P A y t hyS ht f e hy q ⟨_, hl⟩ =
          ∑ j, (algebraMap R K (c j))⁻¹ • divToK R K P y t q (z j) := by
  classical
  let m : J → ℕ := fun j => s j - 1
  let M := Finset.univ.sup m
  have hm (j : J) : m j ≤ M := Finset.le_sup (Finset.mem_univ j)
  have hp' (j : J) : eta j ∈ pole R P A y t (q + 1) (m j + 1) :=
    pole_mono R P A y t (q + 1) (by dsimp [m]; omega) (hp j)
  let x (j : J) := poleClass R P A y t (q + 1) (m j + 1) (eta j) (hp' j)
  let a (j : J) := coordinates q (m j + 1) (x j)
  let b (j : J) := (a j).2
  let X := mixedSourceClass R K P A y t q m M hm c x
  let B := mixedPrimitiveClass R K P A y t hyS ht f e hy q m M hm c b
  let beta (j : J) (k : Fin (s j - 1)) :=
    primitiveLift R P A y t hyS ht f e hy q (m j) (b j) k
  let T := FinitePolarMixedDenominators.mixedTotal R K G HK (divToK R K P y t) q m M hm c a
  have hX : classK R K P A y (q + 1) (mixedInput R K P A y (q + 1) c eta) =
      ppKMap R K P A y t (q + 1) (M + 1) X :=
    mixedSourceClass_class R K P A y t q m M hm c eta hp'
  have hB : classK R K P A y q (mixedPrimitive R K P A y q s c beta) =
      ppKMap R K P A y t q M B :=
    mixedPrimitiveClass_class R K P A y t hyS ht f e hy q s M hm c b
  have hXT : coordinatesK q (M + 1) X = T :=
    coordK_mixedSourceClass R K P A y t hyS ht f e hy q m M hm c x
  have hDX : classK R K P A y (q + 2) (dgen (q + 1) (mixedInput R K P A y (q + 1) c eta)) =
      ppKMap R K P A y t (q + 2) (M + 1 + 1) (bd (q + 1) (M + 1) X) := by
    rw [classK_dK R K P A y f g e eA hy hyA, hX, ppKMap_boundedDK]
  have hlog := (mem_LK_iff_coordK R K P A y t hyS ht f e hy (q + 1) (M + 1) _ _ hDX).mp hd
  have hDT : PolarCoefficientComplex.positive K HK (fun q => (d q).baseChange K) (M + 1) q T =
      FinitePolarLogReduction.logarithmicPart K HK (M + 1) (q + 1)
        (PolarCoefficientComplex.positive K HK (fun q => (d q).baseChange K) (M + 1) q T) := by
    rw [coordK_d R K P A y f g e eA hy hyA t hyS ht, hXT] at hlog
    exact hlog
  have hred : coordinatesK q (M + 1) (bd q M B) =
      T - FinitePolarLogReduction.logarithmicPart K HK M q T := by
    cases q with
    | zero =>
      rw [coordZeroK_d R K P A y f g e eA hy hyA t hyS ht,
        show coordZeroK R K P A y t hyS ht f e hy M B =
          FinitePolarMixedDenominators.mixedCorrection R K (G 0) (HK 0)
            (divToK R K P y t 0) m M hm c b from
          coordZeroK_mixedPrimitiveClass R K P A y t hyS ht f e hy m M hm c b]
      exact FinitePolarMixedDenominators.mixed_reductionDegreeOne R K G HK
        (divToK R K P y t) (fun q => (d q).baseChange K) m M hm c a hDT
    | succ q =>
      rw [coordK_d R K P A y f g e eA hy hyA t hyS ht,
        show coordinatesK q M B =
          (FinitePolarMixedDenominators.mixedCorrection R K (G (q + 1)) (HK (q + 1))
            (divToK R K P y t (q + 1)) m M hm c b, (0 : Fin M → HK q)) from
          coordK_mixedPrimitiveClass R K P A y t hyS ht f e hy q m M hm c b]
      exact FinitePolarMixedDenominators.mixed_reductionPositive R K G HK
        (divToK R K P y t) (fun q => (d q).baseChange K) q m M hm c a hDT
  let Z := X - bd q M B
  have hZ : classK R K P A y (q + 1) (mixedInput R K P A y (q + 1) c eta -
      dgen q (mixedPrimitive R K P A y q s c beta)) =
      ppKMap R K P A y t (q + 1) (M + 1) Z := by
    rw [map_sub, hX, classK_dK R K P A y f g e eA hy hyA, hB, ← ppKMap_boundedDK, ← map_sub]
  have hZT : coordinatesK q (M + 1) Z = FinitePolarLogReduction.logarithmicPart K HK M q T := by
    change coordinatesK q (M + 1) (X - bd q M B) = _
    rw [map_sub, hXT, hred]
    abel
  have hl : mixedInput R K P A y (q + 1) c eta - dgen q (mixedPrimitive R K P A y q s c beta) ∈
      LK R K P A y t (q + 1) := by
    apply (mem_LK_iff_coordK R K P A y t hyS ht f e hy q M _ Z hZ).mpr
    exact hZT.trans ((FinitePolarLogReduction.logarithmicPart_idem K HK M q T).symm.trans
      (congrArg (FinitePolarLogReduction.logarithmicPart K HK M q) hZT.symm))
  refine ⟨beta, fun j => b j 0, fun j k => primitiveLift_mem R P A y t hyS ht f e hy q (m j) (b j) k,
    hl, ?_⟩
  calc
    _ = PolarCoefficientComplex.residue K HK M q (coordinatesK q (M + 1) Z) :=
      resK_eq_coefficient R K P A y t hyS ht f e hy q M _ Z hZ
    _ = PolarCoefficientComplex.residue K HK M q
        (FinitePolarLogReduction.logarithmicPart K HK M q T) :=
      congrArg (PolarCoefficientComplex.residue K HK M q) hZT
    _ = PolarCoefficientComplex.residue K HK M q T :=
      FinitePolarLogReduction.residue_residueSection K HK M q _
    _ = _ := FinitePolarMixedDenominators.residue_mixedTotal R K G HK
      (divToK R K P y t) q m M hm c a

end Projective.CommonResidue
