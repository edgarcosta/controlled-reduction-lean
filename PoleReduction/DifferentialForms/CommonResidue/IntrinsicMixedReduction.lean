import PoleReduction.DifferentialForms.CommonResidue.IntrinsicMixedPrimitives
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarResidue
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarDifferential

/-! Mixed reduction removes negative normal weights and preserves scalar residue denominators. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R K P A : Type*) [CommRing R] [Field K] [CharZero K]
  [CommRing P] [CommRing A] [Algebra R K] [Module.Flat R K] [Algebra R P] [Algebra R A]
  [Algebra P A] [IsScalarTower R P A]
  {I : Type*} [Finite I]
  (y : I → P)
  (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "E" => fun q => (LogForms R A (fun i => algebraMap P A (y i)) q : Type _)
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "HK" => H R K P y t
local notation "coordinates" => coord R P y hyS t ht A
local notation "coordinatesK" => coordK R K P A y t hyS ht
local notation "d" => dC R P y t
local notation "dgen" => dK R K P A y
local notation "bd" => boundedDK R K P A y t

private theorem classK_sub_dK (q s : ℕ)
    (w : EK R K P A y (q + 1)) (v : EK R K P A y q)
    (x : PPK R K P A y t (q + 1) (s + 1)) (b : PPK R K P A y t q s)
    (hx : classK R K P A y (q + 1) w = ppKMap R K P A y t (q + 1) (s + 1) x)
    (hb : classK R K P A y q v = ppKMap R K P A y t q s b) :
    classK R K P A y (q + 1) (w - dgen q v) =
      ppKMap R K P A y t (q + 1) (s + 1) (x - bd q s b) := by
  have hd := (classK_dK R K P A y q v).trans
    ((congrArg (quotientDK R K P A y q) hb).trans
      (ppKMap_boundedDK R K P A y t q s b).symm)
  refine (map_sub (classK R K P A y (q + 1)) w (dgen q v)).trans ?_
  refine (congrArg₂ (fun a b : K ⊗[R] Q R P A y (q + 1) => a - b) hx hd).trans ?_
  exact (map_sub (ppKMap R K P A y t (q + 1) (s + 1)) x (bd q s b)).symm

theorem log_mixed_reduction {J : Type*} [Fintype J] (q : ℕ)
    (s : J → ℕ) (c : J → R) (_hc : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J → E (q + 1)) (hp : ∀ j, eta j ∈ pole R P A y t (q + 1) (s j))
    (hd : dgen (q + 1) (mixedInput R K P A y (q + 1) c eta) ∈ LK R K P A y t (q + 2)) :
    ∃ beta : (j : J) → Fin (s j - 1) → E q, ∃ z : J → G q,
      (∀ j k, beta j k ∈ pole R P A y t q (k.val + 1)) ∧
      ∃ hl : mixedInput R K P A y (q + 1) c eta -
          dgen q (mixedPrimitive R K P A y q s c beta) ∈ LK R K P A y t (q + 1),
        resK R K P A y t hyS ht q ⟨_, hl⟩ =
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
  let B := mixedPrimitiveClass R K P A y t hyS ht q m M hm c b
  let beta (j : J) (k : Fin (s j - 1)) :=
    primitiveLift R P A y t hyS ht q (m j) (b j) k
  let T := FinitePolarMixedDenominators.mixedTotal R K G HK (divToK R K P y t) q m M hm c a
  have hX : classK R K P A y (q + 1) (mixedInput R K P A y (q + 1) c eta) =
      ppKMap R K P A y t (q + 1) (M + 1) X :=
    mixedSourceClass_class R K P A y t q m M hm c eta hp'
  have hB : classK R K P A y q (mixedPrimitive R K P A y q s c beta) =
      ppKMap R K P A y t q M B :=
    mixedPrimitiveClass_class R K P A y t hyS ht q s M hm c b
  have hXT : coordinatesK q (M + 1) X = T :=
    coordK_mixedSourceClass R K P A y t hyS ht q m M hm c x
  have hDX : classK R K P A y (q + 2) (dgen (q + 1) (mixedInput R K P A y (q + 1) c eta)) =
      ppKMap R K P A y t (q + 2) (M + 1 + 1) (bd (q + 1) (M + 1) X) := by
    rw [classK_dK R K P A y, hX, ppKMap_boundedDK]
  have hlog := (mem_LK_iff_coordK R K P A y t hyS ht (q + 1) (M + 1) _ _ hDX).mp hd
  have hDT : PolarCoefficientComplex.positive K HK (fun q => (d q).baseChange K) (M + 1) q T =
      FinitePolarLogReduction.logarithmicPart K HK (M + 1) (q + 1)
        (PolarCoefficientComplex.positive K HK (fun q => (d q).baseChange K) (M + 1) q T) := by
    have hcoord := (coordK_d R K P A y t hyS ht q (M + 1) X).trans
      (congrArg
        (PolarCoefficientComplex.positive K HK (fun q => (d q).baseChange K) (M + 1) q) hXT)
    exact hcoord.symm.trans (hlog.trans
      (congrArg (FinitePolarLogReduction.logarithmicPart K HK (M + 1) (q + 1)) hcoord))
  have hred : coordinatesK q (M + 1) (bd q M B) =
      T - FinitePolarLogReduction.logarithmicPart K HK M q T := by
    cases q with
    | zero =>
      refine (coordZeroK_d R K P A y t hyS ht M B).trans ?_
      refine (congrArg
        (PolarCoefficientComplex.degreeZero K HK (fun q => (d q).baseChange K) M)
        (coordZeroK_mixedPrimitiveClass R K P A y t hyS ht m M hm c b)).trans ?_
      exact FinitePolarMixedDenominators.mixed_reductionDegreeOne R K G HK
        (divToK R K P y t) (fun q => (d q).baseChange K) m M hm c a hDT
    | succ q =>
      refine (coordK_d R K P A y t hyS ht q M B).trans ?_
      refine (congrArg
        (PolarCoefficientComplex.positive K HK (fun q => (d q).baseChange K) M q)
        (coordK_mixedPrimitiveClass R K P A y t hyS ht q m M hm c b)).trans ?_
      exact FinitePolarMixedDenominators.mixed_reductionPositive R K G HK
        (divToK R K P y t) (fun q => (d q).baseChange K) q m M hm c a hDT
  let Z := X - bd q M B
  have hZ : classK R K P A y (q + 1) (mixedInput R K P A y (q + 1) c eta -
      dgen q (mixedPrimitive R K P A y q s c beta)) =
      ppKMap R K P A y t (q + 1) (M + 1) Z :=
    classK_sub_dK R K P A y t q M _ _ X B hX hB
  have hZT : coordinatesK q (M + 1) Z = FinitePolarLogReduction.logarithmicPart K HK M q T := by
    change coordinatesK q (M + 1) (X - bd q M B) = _
    refine (map_sub (coordinatesK q (M + 1)) X (bd q M B)).trans ?_
    refine (congrArg₂ (fun a b => a - b) hXT hred).trans ?_
    abel
  have hl : mixedInput R K P A y (q + 1) c eta - dgen q (mixedPrimitive R K P A y q s c beta) ∈
      LK R K P A y t (q + 1) := by
    apply (mem_LK_iff_coordK R K P A y t hyS ht q M _ Z hZ).mpr
    exact hZT.trans ((FinitePolarLogReduction.logarithmicPart_idem K HK M q T).symm.trans
      (congrArg (FinitePolarLogReduction.logarithmicPart K HK M q) hZT.symm))
  refine ⟨beta, fun j => b j 0, fun j k => primitiveLift_mem R P A y t hyS ht q (m j) (b j) k,
    hl, ?_⟩
  calc
    _ = PolarCoefficientComplex.residue K HK M q (coordinatesK q (M + 1) Z) :=
      resK_eq_coefficient R K P A y t hyS ht q M _ Z hZ
    _ = PolarCoefficientComplex.residue K HK M q
        (FinitePolarLogReduction.logarithmicPart K HK M q T) :=
      congrArg (PolarCoefficientComplex.residue K HK M q) hZT
    _ = PolarCoefficientComplex.residue K HK M q T :=
      FinitePolarLogReduction.residue_residueSection K HK M q _
    _ = _ := FinitePolarMixedDenominators.residue_mixedTotal R K G HK
      (divToK R K P y t) q m M hm c a

end Projective.CommonResidue.Intrinsic
