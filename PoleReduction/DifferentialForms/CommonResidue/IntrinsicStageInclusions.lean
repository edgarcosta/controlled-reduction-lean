import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarExtension
import PoleReduction.DifferentialForms.CommonResidue.LogStageInclusions

/-! Raising pole bounds appends zero coefficients before and after scalar extension. -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]
variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "coordinates" => coord R P y hyS t ht A
local notation "coordinatesZero" => coordZero R P y hyS t ht A

theorem coord_incLE (q : ℕ) {s n : ℕ} (h : s ≤ n) (x : PP R P A y t (q + 1) s) :
    coordinates q n (incLE R P A y t (q + 1) h x) =
      PolarStageInclusions.includePositiveLE R G h q (coordinates q s x) := by
  induction n, h using Nat.le_induction with
  | base =>
    change coordinates q s x = _
    apply Prod.ext
    · exact (PolarStageInclusions.extendLE_refl R (G (q + 1)) s _).symm
    · exact (PolarStageInclusions.extendLE_refl R (G q) s _).symm
  | succ n h ih =>
    have he : incLE R P A y t (q + 1) (h.trans (Nat.le_succ n)) x =
        inc R P A y t (incLE R P A y t (q + 1) h x) := Subtype.ext rfl
    calc
      _ = PolarCoefficientComplex.includePositive R G n q
          (coordinates q n (incLE R P A y t (q + 1) h x)) :=
        congrArg (coordinates q (n + 1)) he |>.trans
          (coord_inc R P y hyS t ht A q n _)
      _ = PolarCoefficientComplex.includePositive R G n q
          (PolarStageInclusions.includePositiveLE R G h q (coordinates q s x)) :=
        congrArg (PolarCoefficientComplex.includePositive R G n q) ih
      _ = _ := by
        apply Prod.ext
        · exact PolarStageInclusions.extend_extendLE R (G (q + 1)) h (coordinates q s x).1
        · exact PolarStageInclusions.extend_extendLE R (G q) h (coordinates q s x).2

set_option maxHeartbeats 800000 in
-- Comparing the stage inclusion coordinates exceeds the default heartbeat budget.
theorem coordZero_incLE {s n : ℕ} (h : s ≤ n) (x : PP R P A y t 0 s) :
    coordinatesZero n (incLE R P A y t 0 h x) =
      PolarStageInclusions.extendLE R (G 0) h (coordinatesZero s x) := by
  induction n, h using Nat.le_induction with
  | base => exact (PolarStageInclusions.extendLE_refl R (G 0) s _).symm
  | succ n h ih =>
    have he : incLE R P A y t 0 (h.trans (Nat.le_succ n)) x =
        inc R P A y t (incLE R P A y t 0 h x) := Subtype.ext rfl
    rw [he, coordZero_inc R P y hyS t ht A n, ih]
    exact PolarStageInclusions.extend_extendLE R (G 0) h _

variable [Module.Flat R K]
set_option maxHeartbeats 800000 in
-- Comparing the stage inclusion coordinates exceeds the default heartbeat budget.
omit [Module.Flat R K] in
theorem coordK_incLE (q : ℕ) {s n : ℕ} (h : s ≤ n) (x : PPK R K P A y t (q + 1) s) :
    coordK R K P A y t hyS ht q n (incKLE R K P A y t (q + 1) h x) =
      PolarStageInclusions.includePositiveLE K (H R K P y t) h q
        (coordK R K P A y t hyS ht q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change coordK R K P A y t hyS ht q n (a ⊗ₜ[R] incLE R P A y t _ h x) = _
    rw [coordK_tmul R K P A y t hyS ht q n a,
      coordK_tmul R K P A y t hyS ht q s a]
    exact (congrArg (coefficientTensorMap R K P y t q n a)
      (coord_incLE R P A y t hyS ht q h x)).trans
      (FinitePolarScalarExtension.includePositiveLE_tmul R K G q h a _).symm
  | add x z hx hz => simp only [map_add, hx, hz]

omit [Module.Flat R K] in
theorem coordZeroK_incLE {s n : ℕ} (h : s ≤ n) (x : PPK R K P A y t 0 s) :
    coordZeroK R K P A y t hyS ht n (incKLE R K P A y t 0 h x) =
      PolarStageInclusions.extendLE K (H R K P y t 0) h
        (coordZeroK R K P A y t hyS ht s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change (fun i => a ⊗ₜ[R] coordinatesZero n (incLE R P A y t 0 h x) i) = _
    rw [coordZero_incLE]
    exact (FinitePolarScalarExtension.extendLE_tmul R K (G 0) h a _).symm
  | add x z hx hz => simp only [map_add, hx, hz]

end Projective.CommonResidue.Intrinsic
