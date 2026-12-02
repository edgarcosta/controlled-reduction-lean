import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarExtension
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicPrincipalPartDifferentialCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogScalarDifferential

/-! The generic differential extends the intrinsic integral differential and its finite coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Module.Flat R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} [Finite I]
  (y : I → P)
def dK (q : ℕ) : EK R K P A y q →ₗ[K] EK R K P A y (q + 1) :=
  (dP R A (fun i => algebraMap P A (y i)) q).baseChange K

def quotientDK (q : ℕ) : (K ⊗[R] Q R P A y q) →ₗ[K] K ⊗[R] Q R P A y (q + 1) :=
  (quotientD R P A y q).baseChange K

omit [Module.Flat R K] in
theorem classK_dK (q : ℕ) (w : EK R K P A y q) :
    classK R K P A y (q + 1) (dK R K P A y q w) =
      quotientDK R K P A y q (classK R K P A y q w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a w => rfl
  | add x z hx hz => simp only [map_add, hx, hz]

variable (t : P) [IsLocalization.Away t A]
def boundedDK (q s : ℕ) : PPK R K P A y t q s →ₗ[K] PPK R K P A y t (q + 1) (s + 1) :=
  (boundedD R P A y t q s).baseChange K

omit [Module.Flat R K] in
theorem ppKMap_boundedDK (q s : ℕ) (x : PPK R K P A y t q s) :
    ppKMap R K P A y t (q + 1) (s + 1) (boundedDK R K P A y t q s x) =
      quotientDK R K P A y q (ppKMap R K P A y t q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x z hx hz => simp only [map_add, hx, hz]

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "d" => dC R P y t
local notation "coordinatesK" => coordK R K P A y t hyS ht

theorem coordK_d (q s : ℕ) (x : PPK R K P A y t (q + 1) s) :
    coordinatesK (q + 1) (s + 1) (boundedDK R K P A y t (q + 1) s x) =
      PolarCoefficientComplex.positive K (H R K P y t) (fun q => (d q).baseChange K) s q
        (coordinatesK q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change coordinatesK (q + 1) (s + 1) (a ⊗ₜ[R] boundedD R P A y t _ _ x) = _
    refine (coordK_tmul R K P A y t hyS ht (q + 1) (s + 1) a
      (boundedD R P A y t (q + 1) s x)).trans ?_
    refine (congrArg (coefficientTensorMap R K P y t (q + 1) (s + 1) a)
      (coord_d R P y t hyS ht A q s x)).trans ?_
    refine (FinitePolarScalarExtension.positive_natural R K G d q s
      (a ⊗ₜ[R] coord R P y hyS t ht A q s x)).trans ?_
    exact congrArg
      (PolarCoefficientComplex.positive K (H R K P y t) (fun q => (d q).baseChange K) s q)
      (coordK_tmul R K P A y t hyS ht q s a x).symm
  | add x z hx hz => simp only [map_add, hx, hz]

theorem coordZeroK_d (s : ℕ) (x : PPK R K P A y t 0 s) :
    coordinatesK 0 (s + 1) (boundedDK R K P A y t 0 s x) =
      PolarCoefficientComplex.degreeZero K (H R K P y t) (fun q => (d q).baseChange K) s
        (coordZeroK R K P A y t hyS ht s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change coordinatesK 0 (s + 1) (a ⊗ₜ[R] boundedD R P A y t 0 s x) = _
    rw [coordK_tmul, coordZero_d R P y t hyS ht A]
    exact FinitePolarScalarExtension.degreeZero_natural R K G d s
      (a ⊗ₜ[R] coordZero R P y hyS t ht A s x)
  | add x z hx hz => simp only [map_add, hx, hz]

variable (dgen : (q : ℕ) → EK R K P A y q →ₗ[K] EK R K P A y (q + 1))
  (hgen : ∀ q a v, dgen q
  (toK R K P A y q (weightedLogWedge R A (fun i => algebraMap P A (y i)) q a v)) =
  toK R K P A y (q + 1)
  (weightedLogWedge R A (fun i => algebraMap P A (y i)) (q + 1) 1
  (Fin.cons (Sum.inl a) v)))
include hgen in
theorem dK_eq : dgen = dK R K P A y := by
  have h (q : ℕ) (w : LogForms R A (fun i => algebraMap P A (y i)) q) :
      dgen q (toK R K P A y q w) =
        toK R K P A y (q + 1) (dP R A (fun i => algebraMap P A (y i)) q w) := by
    induction w using logForms_induction R A (fun i => algebraMap P A (y i)) q with
    | hz => simp
    | ha w z hw hz => simp only [map_add, hw, hz]
    | hv a v => rw [hgen, dP_generator]
  funext q
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    have htensor : a ⊗ₜ[R] w = a • toK R K P A y q w := by
      change a ⊗ₜ[R] w = a • ((1 : K) ⊗ₜ[R] w)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htensor, map_smul, map_smul, h]
    rfl
  | add x z hx hz => simp only [map_add, hx, hz]

end Projective.CommonResidue.Intrinsic
