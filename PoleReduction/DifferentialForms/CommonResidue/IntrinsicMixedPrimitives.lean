import PoleReduction.DifferentialForms.CommonResidue.IntrinsicStageInclusions
import PoleReduction.DifferentialForms.CommonResidue.LogMixedPrimitives

/-! Integral primitive numerators retain their individual pole bounds. -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R K P A : Type*) [CommRing R] [Field K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P)
variable (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "coordinates" => coord R P y hyS t ht A
local notation "coordinatesZero" => coordZero R P y hyS t ht A
local notation "coordinatesK" => coordK R K P A y t hyS ht

def primitiveClass (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    PP R P A y t q (k.val + 1) := by
  classical
  cases q with
  | zero => exact (coordinatesZero (k.val + 1)).symm (Pi.single (Fin.last k.val) (-b k.succ))
  | succ q =>
    exact (coordinates q (k.val + 1)).symm (Pi.single (Fin.last k.val) (-b k.succ), 0)

def primitiveLift (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    LogForms R A (fun i => algebraMap P A (y i)) q :=
  Classical.choose (exists_pole_lift R P A y t q (k.val + 1)
    (primitiveClass R P A y t hyS ht q m b k))

theorem primitiveLift_mem (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    primitiveLift R P A y t hyS ht q m b k ∈ pole R P A y t q (k.val + 1) :=
  (Classical.choose_spec (exists_pole_lift R P A y t q (k.val + 1)
    (primitiveClass R P A y t hyS ht q m b k))).1

theorem primitiveLift_class (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    classOf R P A y q (primitiveLift R P A y t hyS ht q m b k) =
      (primitiveClass R P A y t hyS ht q m b k).val :=
  (Classical.choose_spec (exists_pole_lift R P A y t q (k.val + 1)
    (primitiveClass R P A y t hyS ht q m b k))).2

variable {J : Type*} [Fintype J]
private theorem coordK_sourceTerm (q s n : ℕ) (h : s ≤ n)
    (x : PP R P A y t (q + 1) s) :
    coordinatesK q n (incKLE R K P A y t (q + 1) h (1 ⊗ₜ[R] x)) =
      PolarStageInclusions.includePositiveLE K (H R K P y t) h q
        (FinitePolarMixedDenominators.positiveImage R G (H R K P y t)
          (divToK R K P y t) q s (coordinates q s x)) := by
  exact (coordK_incLE R K P A y t hyS ht q h (1 ⊗ₜ[R] x)).trans
    (congrArg (PolarStageInclusions.includePositiveLE K (H R K P y t) h q)
      (coordK_tmul R K P A y t hyS ht q s 1 x))

theorem coordK_mixedSourceClass (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : (j : J) → PP R P A y t (q + 1) (m j + 1)) :
    coordinatesK q (M + 1) (mixedSourceClass R K P A y t q m M h c x) =
      FinitePolarMixedDenominators.mixedTotal R K G (H R K P y t)
        (divToK R K P y t) q m M h c (fun j => coordinates q (m j + 1) (x j)) := by
  classical
  simp only [mixedSourceClass, map_sum, map_smul, coordK_sourceTerm,
    FinitePolarMixedDenominators.mixedTotal]

def mixedPrimitiveClass (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (b : (j : J) → Fin (m j + 1) → G q) : PPK R K P A y t q M :=
  ∑ j, ∑ k : Fin (m j), (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
    incKLE R K P A y t q ((Nat.succ_le_of_lt k.isLt).trans (h j))
      (1 ⊗ₜ[R] primitiveClass R P A y t hyS ht q (m j) (b j) k)

set_option maxHeartbeats 800000 in
-- Comparing the mixed primitive coordinates exceeds the default heartbeat budget.
theorem mixedPrimitiveClass_class (q : ℕ) (s : J → ℕ) (M : ℕ)
    (h : ∀ j, s j - 1 ≤ M) (c : J → R) (b : (j : J) → Fin (s j - 1 + 1) → G q) :
    classK R K P A y q (mixedPrimitive R K P A y q s c
      (fun j k => primitiveLift R P A y t hyS ht q (s j - 1) (b j) k)) =
      ppKMap R K P A y t q M
        (mixedPrimitiveClass R K P A y t hyS ht q (fun j => s j - 1) M h c b) := by
  classical
  rw [mixedPrimitive, mixedPrimitiveClass, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_smul, ppKMap_incKLE]
  exact congrArg (fun z => (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
    (1 ⊗ₜ[R] z)) (primitiveLift_class R P A y t hyS ht q (s j - 1) (b j) k)

set_option maxHeartbeats 800000 in
-- The zero-degree comparison exceeds the default heartbeat budget.
set_option maxRecDepth 2048 in
-- The zero-degree comparison exceeds the default recursion depth.
theorem coordZeroK_mixedPrimitiveClass (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (b : (j : J) → Fin (m j + 1) → G 0) :
    coordZeroK R K P A y t hyS ht M
        (mixedPrimitiveClass R K P A y t hyS ht 0 m M h c b) =
      FinitePolarMixedDenominators.mixedCorrection R K (G 0) (H R K P y t 0)
        (divToK R K P y t 0) m M h c b := by
  classical
  rw [mixedPrimitiveClass, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, coordZeroK_incLE R K P A y t hyS ht]
  change _ • PolarStageInclusions.extendLE K (H R K P y t 0) _
    (fun i => 1 ⊗ₜ[R] coordinatesZero (k.val + 1)
      ((coordinatesZero (k.val + 1)).symm (Pi.single (Fin.last k.val) (-b j k.succ))) i) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 800000 in
-- Comparing the mixed primitive coordinates exceeds the default heartbeat budget.
theorem coordK_mixedPrimitiveClass (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (b : (j : J) → Fin (m j + 1) → G (q + 1)) :
    coordinatesK q M (mixedPrimitiveClass R K P A y t hyS ht (q + 1) m M h c b) =
      (FinitePolarMixedDenominators.mixedCorrection R K (G (q + 1)) (H R K P y t (q + 1))
        (divToK R K P y t (q + 1)) m M h c b, (0 : Fin M → H R K P y t q)) := by
  classical
  rw [mixedPrimitiveClass, map_sum]
  change (∑ j, _) = _
  have hterm (j : J) (k : Fin (m j)) : coordinatesK q M
      ((algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
        incKLE R K P A y t (q + 1) ((Nat.succ_le_of_lt k.isLt).trans (h j))
          (1 ⊗ₜ[R] primitiveClass R P A y t hyS ht (q + 1) (m j) (b j) k)) =
      ((algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
        PolarStageInclusions.extendLE K (H R K P y t (q + 1))
          ((Nat.succ_le_of_lt k.isLt).trans (h j))
          (FinitePolarMixedDenominators.singleWeightImage R (G (q + 1)) (H R K P y t (q + 1))
            (divToK R K P y t (q + 1)) (m j) k (b j)), 0) := by
    rw [map_smul, coordK_incLE R K P A y t hyS ht, coordK_tmul]
    simp only [primitiveClass, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · ext i
      simp [PolarStageInclusions.includePositiveLE_apply, coefficientTensorMap,
        PolarStageInclusions.extendLE_apply, Pi.smul_apply]
  simp only [map_sum, hterm]
  apply Prod.ext
  · simp only [Prod.fst_sum]
    rfl
  · simp only [Prod.snd_sum, Finset.sum_const_zero]

end Projective.CommonResidue.Intrinsic
