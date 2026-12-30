import PoleReduction.DifferentialForms.CommonResidue.LogStageInclusions
import PoleReduction.DifferentialForms.FinitePolarMixedDenominators

/-! # Integral lifts of the mixed logarithmic primitive

Each negative normal coefficient is lifted at its own pole bound.
The scalar denominators enter only when these integral lifts are summed.
-/

noncomputable section
open scoped TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [Field K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P)

/-- The incoming sum with its original scalar denominators. -/
def mixedInput {J : Type*} [Fintype J] (q : ℕ) (c : J → R)
    (eta : J → LogForms R A (fun i => algebraMap P A (y i)) q) : EK R K P A y q :=
  ∑ j, (algebraMap R K (c j))⁻¹ • toK R K P A y q (eta j)

/-- The sum of integral primitive numerators with denominators `c_j*(k+1)`. -/
def mixedPrimitive {J : Type*} [Fintype J] (q : ℕ) (s : J → ℕ) (c : J → R)
    (beta : (j : J) → Fin (s j - 1) → LogForms R A (fun i => algebraMap P A (y i)) q) :
    EK R K P A y q :=
  ∑ j, ∑ k : Fin (s j - 1),
    (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ • toK R K P A y q (beta j k)

variable (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
  {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))

local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "coordinates" => coord R P y hyS t ht A f e hy
local notation "coordinatesZero" => coordZero R P y hyS t ht A f e hy
local notation "coordinatesK" => coordK R K P A y t hyS ht f e hy

/-- The single tangential coefficient at its native pole bound. -/
def primitiveClass (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    PP R P A y t q (k.val + 1) := by
  classical
  cases q with
  | zero => exact (coordinatesZero (k.val + 1)).symm (Pi.single (Fin.last k.val) (-b k.succ))
  | succ q =>
    exact (coordinates q (k.val + 1)).symm (Pi.single (Fin.last k.val) (-b k.succ), 0)

/-- Each single coefficient has an integral algebraic representative. -/
def primitiveLift (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    LogForms R A (fun i => algebraMap P A (y i)) q :=
  Classical.choose (exists_pole_lift R P A y t q (k.val + 1)
    (primitiveClass R P A y t hyS ht f e hy q m b k))

/-- The representative has the required ordinary pole bound. -/
theorem primitiveLift_mem (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    primitiveLift R P A y t hyS ht f e hy q m b k ∈ pole R P A y t q (k.val + 1) :=
  (Classical.choose_spec (exists_pole_lift R P A y t q (k.val + 1)
    (primitiveClass R P A y t hyS ht f e hy q m b k))).1

/-- The representative retains its selected single coefficient modulo regular forms. -/
theorem primitiveLift_class (q m : ℕ) (b : Fin (m + 1) → G q) (k : Fin m) :
    classOf R P A y q (primitiveLift R P A y t hyS ht f e hy q m b k) =
      (primitiveClass R P A y t hyS ht f e hy q m b k).val :=
  (Classical.choose_spec (exists_pole_lift R P A y t q (k.val + 1)
    (primitiveClass R P A y t hyS ht f e hy q m b k))).2

variable {J : Type*} [Fintype J]

/-- The finite class of the incoming mixed sum at a common pole bound. -/
def mixedSourceClass (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (x : (j : J) → PP R P A y t (q + 1) (m j + 1)) :
    PPK R K P A y t (q + 1) (M + 1) :=
  ∑ j, (algebraMap R K (c j))⁻¹ •
    incKLE R K P A y t (q + 1) (Nat.succ_le_succ (h j)) (1 ⊗ₜ[R] x j)

/-- Coordinates of the mixed source are the existing finite coefficient total. -/
theorem coordK_mixedSourceClass (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : (j : J) → PP R P A y t (q + 1) (m j + 1)) :
    coordinatesK q (M + 1) (mixedSourceClass R K P A y t q m M h c x) =
      FinitePolarMixedDenominators.mixedTotal R K G (H R K P y t)
        (divToK R K P y t) q m M h c (fun j => coordinates q (m j + 1) (x j)) := by
  classical
  simp only [mixedSourceClass, map_sum, map_smul,
    coordK_incLE R K P A y t hyS ht f e hy, coordK_tmul]
  rfl

/-- The finite source class is the class of the actual incoming mixed form. -/
theorem mixedSourceClass_class (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (eta : J → LogForms R A (fun i => algebraMap P A (y i)) (q + 1))
    (heta : ∀ j, eta j ∈ pole R P A y t (q + 1) (m j + 1)) :
    classK R K P A y (q + 1) (mixedInput R K P A y (q + 1) c eta) =
      ppKMap R K P A y t (q + 1) (M + 1)
        (mixedSourceClass R K P A y t q m M h c
          (fun j => poleClass R P A y t _ _ (eta j) (heta j))) := by
  classical
  simp only [mixedInput, mixedSourceClass, map_sum, map_smul, ppKMap_incKLE]
  rfl

/-- The finite class of the primitive retains each input's strict weight range. -/
def mixedPrimitiveClass (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (b : (j : J) → Fin (m j + 1) → G q) : PPK R K P A y t q M :=
  ∑ j, ∑ k : Fin (m j), (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
    incKLE R K P A y t q ((Nat.succ_le_of_lt k.isLt).trans (h j))
      (1 ⊗ₜ[R] primitiveClass R P A y t hyS ht f e hy q (m j) (b j) k)

set_option maxHeartbeats 1100000 in
-- Rewriting the nested sums unfolds the maps on both pole quotients.
/-- The actual primitive and its assembled finite class have the same principal part. -/
theorem mixedPrimitiveClass_class (q : ℕ) (s : J → ℕ) (M : ℕ)
    (h : ∀ j, s j - 1 ≤ M) (c : J → R) (b : (j : J) → Fin (s j - 1 + 1) → G q) :
    classK R K P A y q (mixedPrimitive R K P A y q s c
      (fun j k => primitiveLift R P A y t hyS ht f e hy q (s j - 1) (b j) k)) =
      ppKMap R K P A y t q M
        (mixedPrimitiveClass R K P A y t hyS ht f e hy q (fun j => s j - 1) M h c b) := by
  classical
  rw [mixedPrimitive, mixedPrimitiveClass, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_smul, ppKMap_incKLE]
  exact congrArg (fun z => (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
    (1 ⊗ₜ[R] z)) (primitiveLift_class R P A y t hyS ht f e hy q (s j - 1) (b j) k)

set_option maxHeartbeats 700000 in
-- The coordinate rewrite unfolds the inclusion on function pole quotients.
/-- The function primitive has exactly the existing mixed correction array. -/
theorem coordZeroK_mixedPrimitiveClass (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (b : (j : J) → Fin (m j + 1) → G 0) :
    coordZeroK R K P A y t hyS ht f e hy M
        (mixedPrimitiveClass R K P A y t hyS ht f e hy 0 m M h c b) =
      FinitePolarMixedDenominators.mixedCorrection R K (G 0) (H R K P y t 0)
        (divToK R K P y t 0) m M h c b := by
  classical
  rw [mixedPrimitiveClass, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, coordZeroK_incLE R K P A y t hyS ht f e hy]
  change _ • PolarStageInclusions.extendLE K (H R K P y t 0) _
    (fun i => 1 ⊗ₜ[R] coordinatesZero (k.val + 1)
      ((coordinatesZero (k.val + 1)).symm (Pi.single (Fin.last k.val) (-b j k.succ))) i) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 750000 in
-- The summand calculation expands the tensor and positive pole-stage maps.
/-- A higher primitive has the same mixed tangential array and zero normal array. -/
theorem coordK_mixedPrimitiveClass (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (b : (j : J) → Fin (m j + 1) → G (q + 1)) :
    coordinatesK q M (mixedPrimitiveClass R K P A y t hyS ht f e hy (q + 1) m M h c b) =
      (FinitePolarMixedDenominators.mixedCorrection R K (G (q + 1)) (H R K P y t (q + 1))
        (divToK R K P y t (q + 1)) m M h c b, (0 : Fin M → H R K P y t q)) := by
  classical
  rw [mixedPrimitiveClass, map_sum]
  change (∑ j, _) = _
  have hterm (j : J) (k : Fin (m j)) : coordinatesK q M
      ((algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
        incKLE R K P A y t (q + 1) ((Nat.succ_le_of_lt k.isLt).trans (h j))
          (1 ⊗ₜ[R] primitiveClass R P A y t hyS ht f e hy (q + 1) (m j) (b j) k)) =
      ((algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ •
        PolarStageInclusions.extendLE K (H R K P y t (q + 1))
          ((Nat.succ_le_of_lt k.isLt).trans (h j))
          (FinitePolarMixedDenominators.singleWeightImage R (G (q + 1)) (H R K P y t (q + 1))
            (divToK R K P y t (q + 1)) (m j) k (b j)), 0) := by
    rw [map_smul, coordK_incLE R K P A y t hyS ht f e hy, coordK_tmul]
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

end Projective.CommonResidue
