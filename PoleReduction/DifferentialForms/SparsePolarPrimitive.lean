import PoleReduction.DifferentialForms.SingleWeightPrincipalParts
import PoleReduction.DifferentialForms.GeometricLogarithmicReduction

/-! # Finite polar primitives at increasing pole bounds -/

noncomputable section
set_option maxSynthPendingDepth 8
-- The actual sparse maps preserve the original normal-coordinate scalar actions.
set_option maxRecDepth 2048

namespace Projective.SparsePolarPrimitive

open scoped BigOperators

section Coefficients

variable (R : Type*) [CommRing R]
variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]

/-- Taking the weighted normal tail commutes with arbitrary zero-padding. -/
theorem weightedTail_extendLE (N : Type*) [AddCommGroup N] [Module R N]
    {m n : ℕ} (h : m ≤ n) (c : Fin (n + 1) → R) (b : Fin (m + 1) → N) :
    (fun i : Fin n => c i.castSucc •
      (-PolarStageInclusions.extendLE R N (Nat.succ_le_succ h) b i.succ)) =
      PolarStageInclusions.extendLE R N h (fun i : Fin m =>
        c (Fin.castLE (Nat.succ_le_succ h) i.castSucc) • (-b i.succ)) := by
  funext i
  by_cases hi : i.val < m
  · have hs : i.val + 1 < m.succ := Nat.succ_lt_succ hi
    simp only [PolarStageInclusions.extendLE_apply, Fin.val_succ, hi, hs, dite_true]
    rfl
  · have hs : ¬i.val + 1 < m.succ := by omega
    simp only [PolarStageInclusions.extendLE_apply, Fin.val_succ, hi, hs, dite_false,
      neg_zero, smul_zero]

/-- The finite function primitive preserves arbitrary increases of the input pole bound. -/
theorem primitiveDegreeOne_includeLE {m n : ℕ} (h : m ≤ n) (c : Fin (n + 1) → R)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0)) :
    FinitePolarPrimitive.primitiveDegreeOne R G n c
        (PolarStageInclusions.includePositiveLE R G (Nat.succ_le_succ h) 0 x) =
      PolarStageInclusions.extendLE R (G 0) h
        (FinitePolarPrimitive.primitiveDegreeOne R G m
          (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) x) :=
  weightedTail_extendLE R (G 0) h c x.2

/-- Higher finite primitives preserve the same zero-padding of pole bounds. -/
theorem primitivePositive_includeLE (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (c : Fin (n + 1) → R)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1))) :
    FinitePolarPrimitive.primitivePositive R G n q c
        (PolarStageInclusions.includePositiveLE R G (Nat.succ_le_succ h) (q + 1) x) =
      PolarStageInclusions.includePositiveLE R G h q
        (FinitePolarPrimitive.primitivePositive R G m q
          (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) x) := by
  apply Prod.ext
  · exact weightedTail_extendLE R (G (q + 1)) h c x.2
  · exact (map_zero (PolarStageInclusions.extendLE R (G q) h)).symm

/-- The function primitive is the sum of its individual tangential weights. -/
theorem primitiveDegreeOne_eq_sum (m : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G 1) × (Fin (m + 1) → G 0)) :
    FinitePolarPrimitive.primitiveDegreeOne R G m c x =
      ∑ i : Fin m, c i.castSucc • Pi.single i (-x.2 i.succ) := by
  calc
    _ = ∑ i : Fin m, Pi.single i
        (FinitePolarPrimitive.primitiveDegreeOne R G m c x i) :=
      (LinearMap.sum_single_apply (fun _ : Fin m => G 0) _).symm
    _ = _ := by simp only [FinitePolarPrimitive.primitiveDegreeOne_apply, Pi.single_smul]

end Coefficients

end Projective.SparsePolarPrimitive
