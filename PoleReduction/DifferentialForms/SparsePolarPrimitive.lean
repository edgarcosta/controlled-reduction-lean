import PoleReduction.DifferentialForms.SingleWeightPrincipalParts
import PoleReduction.DifferentialForms.GeometricLogarithmicReduction

/-!
# Unconditional sparse assembly of the integral polar primitive

The existing primitive is a sum of single-weight corrections, each included
from its own pole stage. The identity is linear and imposes no condition on
the differential of the input or of any summand. Scalar-extension and
mixed-denominator reduction are separate comparisons.
-/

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

/-- The higher primitive is a sparse tangential sum with zero normal component. -/
theorem primitivePositive_eq_sum (q m : ℕ) (c : Fin (m + 1) → R)
    (x : (Fin (m + 1) → G (q + 2)) × (Fin (m + 1) → G (q + 1))) :
    FinitePolarPrimitive.primitivePositive R G m q c x =
      ∑ i : Fin m, c i.castSucc •
        (Pi.single i (-x.2 i.succ), (0 : Fin m → G q)) := by
  let L := LinearMap.inl R (Fin m → G (q + 1)) (Fin m → G q)
  have hs : (fun i : Fin m => c i.castSucc • (-x.2 i.succ)) =
      ∑ i : Fin m, c i.castSucc • Pi.single i (-x.2 i.succ) := by
    calc
      _ = ∑ i : Fin m, Pi.single i (c i.castSucc • (-x.2 i.succ)) :=
        (LinearMap.sum_single_apply (fun _ : Fin m => G (q + 1)) _).symm
      _ = _ := by simp only [Pi.single_smul]
  change L (fun i : Fin m => c i.castSucc • (-x.2 i.succ)) = _
  rw [hs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end Coefficients

section Actual

open DifferentialForms
open PolynomialCoefficientSequences (BaseForms)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordZero" => NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
  R P t ht A

/-- The actual function primitive is unchanged by passing to a larger common pole bound. -/
theorem actual_primitiveDegreeOne_includeLE {m n : ℕ} (h : m ≤ n)
    (c : Fin (n + 1) → R) (x : polePrincipalParts R P A t 1 (m + 1)) :
    PrincipalPartPolarCalculus.primitiveDegreeOne R P A t ht hinj n c
        (polePrincipalPartsInclusion R P A t 1 (Nat.succ_le_succ h) x) =
      polePrincipalPartsInclusion R P A t 0 h
        (PrincipalPartPolarCalculus.primitiveDegreeOne R P A t ht hinj m
          (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) x) := by
  apply (coordZero n (hinj 0)).injective
  rw [PrincipalPartPolarCalculus.primitiveDegreeOne_coordinates,
    PolarStageInclusions.finitePrincipalPartCoordinates_inclusion_le,
    PolarStageInclusions.finiteZeroPrincipalPartCoordinates_inclusion_le,
    PrincipalPartPolarCalculus.primitiveDegreeOne_coordinates]
  exact primitiveDegreeOne_includeLE R G h c _

/-- Higher actual primitives also preserve arbitrary common pole bounds. -/
theorem actual_primitivePositive_includeLE (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (c : Fin (n + 1) → R) (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    PrincipalPartPolarCalculus.primitivePositive R P A t ht hinj q n c
        (polePrincipalPartsInclusion R P A t (q + 2) (Nat.succ_le_succ h) x) =
      polePrincipalPartsInclusion R P A t (q + 1) h
        (PrincipalPartPolarCalculus.primitivePositive R P A t ht hinj q m
          (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) x) := by
  apply (coord q n (hinj (q + 1))).injective
  rw [PrincipalPartPolarCalculus.primitivePositive_coordinates,
    PolarStageInclusions.finitePrincipalPartCoordinates_inclusion_le,
    PolarStageInclusions.finitePrincipalPartCoordinates_inclusion_le,
    PrincipalPartPolarCalculus.primitivePositive_coordinates]
  exact primitivePositive_includeLE R G q h c _

/-- Common-stage compatibility includes the function correction boundary. -/
theorem actual_primitive_includeLE (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (c : Fin (n + 1) → R) (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    GeometricLogarithmicReduction.primitive R P A t ht hinj q n c
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.succ_le_succ h) x) =
      polePrincipalPartsInclusion R P A t q h
        (GeometricLogarithmicReduction.primitive R P A t ht hinj q m
          (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) x) := by
  cases q with
  | zero => exact actual_primitiveDegreeOne_includeLE R P A t ht hinj h c x
  | succ q => exact actual_primitivePositive_includeLE R P A t ht hinj q h c x

/-- The actual function primitive is assembled from integral own-pole corrections. -/
theorem actual_primitiveDegreeOne_eq_sum (m : ℕ) (c : Fin (m + 1) → R)
    (x : polePrincipalParts R P A t 1 (m + 1)) :
    PrincipalPartPolarCalculus.primitiveDegreeOne R P A t ht hinj m c x =
      ∑ i : Fin m, c i.castSucc •
        polePrincipalPartsInclusion R P A t 0 (Nat.succ_le_of_lt i.isLt)
          (SingleWeightPrincipalParts.correctionDegreeOne R P A t ht hinj m i x) := by
  apply (coordZero m (hinj 0)).injective
  rw [PrincipalPartPolarCalculus.primitiveDegreeOne_coordinates, map_sum,
    primitiveDegreeOne_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, SingleWeightPrincipalParts.correctionDegreeOne_inclusion_coordinates]
  have hi : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  rw [hi]
  rfl

/-- The actual higher primitive is assembled from the same sparse own-pole corrections. -/
theorem actual_primitivePositive_eq_sum (q m : ℕ) (c : Fin (m + 1) → R)
    (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    PrincipalPartPolarCalculus.primitivePositive R P A t ht hinj q m c x =
      ∑ i : Fin m, c i.castSucc •
        polePrincipalPartsInclusion R P A t (q + 1) (Nat.succ_le_of_lt i.isLt)
          (SingleWeightPrincipalParts.correctionPositive R P A t ht hinj q m i x) := by
  apply (coord q m (hinj (q + 1))).injective
  rw [PrincipalPartPolarCalculus.primitivePositive_coordinates, map_sum,
    primitivePositive_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, SingleWeightPrincipalParts.correctionPositive_inclusion_coordinates]
  have hi : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  rw [hi]
  rfl

/-- Sparse assembly holds in every positive input degree without a differential hypothesis. -/
theorem actual_primitive_eq_sum (q m : ℕ) (c : Fin (m + 1) → R)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    GeometricLogarithmicReduction.primitive R P A t ht hinj q m c x =
      ∑ i : Fin m, c i.castSucc •
        polePrincipalPartsInclusion R P A t q (Nat.succ_le_of_lt i.isLt)
          (SingleWeightPrincipalParts.correction R P A t ht hinj q m i x) := by
  cases q with
  | zero => exact actual_primitiveDegreeOne_eq_sum R P A t ht hinj m c x
  | succ q => exact actual_primitivePositive_eq_sum R P A t ht hinj q m c x

/-- At a common bound, sparse assembly still uses each input's original strict index range. -/
theorem actual_primitive_inclusion_eq_sum (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (c : Fin (n + 1) → R) (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    GeometricLogarithmicReduction.primitive R P A t ht hinj q n c
        (polePrincipalPartsInclusion R P A t (q + 1) (Nat.succ_le_succ h) x) =
      ∑ i : Fin m, c (Fin.castLE (Nat.succ_le_succ h) i.castSucc) •
        polePrincipalPartsInclusion R P A t q ((Nat.succ_le_of_lt i.isLt).trans h)
          (SingleWeightPrincipalParts.correction R P A t ht hinj q m i x) := by
  rw [actual_primitive_includeLE R P A t ht hinj q h c x,
    actual_primitive_eq_sum R P A t ht hinj q m
      (fun j => c (Fin.castLE (Nat.succ_le_succ h) j)) x]
  let I := (polePrincipalPartsInclusion R P A t q h).restrictScalars R
  change I (∑ i : Fin m, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (fun z : polePrincipalParts R P A t q n =>
      c (Fin.castLE (Nat.succ_le_succ h) i.castSucc) • z)
    (LinearMap.congr_fun
      (polePrincipalPartsInclusion_comp R P A t q (Nat.succ_le_of_lt i.isLt) h) _)

end Actual

end Projective.SparsePolarPrimitive
