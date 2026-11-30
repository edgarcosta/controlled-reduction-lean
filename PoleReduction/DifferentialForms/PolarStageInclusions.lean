import PoleReduction.DifferentialForms.NormalPolarPrincipalPartCoordinates

/-!
# Polar coordinates under arbitrary increases of pole bound

The actual pole-stage inclusion is zero-padding in increasing polar order.
The two arrays retain their different weights: tangent index `i` has weight
`i+1`, and normal index `i` has weight `i`. No adic truncation or scalar
extension is used.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Actual form modules retain the scalar actions of the chosen normal coordinates.
set_option maxRecDepth 2048

namespace Projective.PolarStageInclusions

section Arrays

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Append zero coefficients when an arbitrary finite pole bound is increased. -/
def extendLE {m n : ℕ} (_h : m ≤ n) : (Fin m → M) →ₗ[R] (Fin n → M) where
  toFun a j := if hj : j.val < m then a ⟨j.val, hj⟩ else 0
  map_add' a b := by
    funext j
    by_cases hj : j.val < m <;> simp [hj]
  map_smul' c a := by
    funext j
    by_cases hj : j.val < m <;> simp [hj]

theorem extendLE_apply {m n : ℕ} (h : m ≤ n) (a : Fin m → M) (j : Fin n) :
    extendLE R M h a j = if hj : j.val < m then a ⟨j.val, hj⟩ else 0 := rfl

@[simp]
theorem extendLE_castLE {m n : ℕ} (h : m ≤ n) (a : Fin m → M) (i : Fin m) :
    extendLE R M h a (Fin.castLE h i) = a i := by
  simp [extendLE]

/-- Every coefficient outside the original support is zero. -/
theorem extendLE_eq_zero {m n : ℕ} (h : m ≤ n) (a : Fin m → M) (j : Fin n)
    (hj : m ≤ j.val) : extendLE R M h a j = 0 := by
  simp [extendLE, Nat.not_lt.mpr hj]

@[simp]
theorem extendLE_refl (m : ℕ) (a : Fin m → M) :
    extendLE R M (le_refl m) a = a := by
  funext i
  simp [extendLE]

/-- Zero-padding is compatible with composition of pole inclusions. -/
theorem extendLE_trans {m n l : ℕ} (hmn : m ≤ n) (hnl : n ≤ l) (a : Fin m → M) :
    extendLE R M hnl (extendLE R M hmn a) = extendLE R M (hmn.trans hnl) a := by
  funext j
  by_cases hm : j.val < m
  · have hn : j.val < n := lt_of_lt_of_le hm hmn
    simp [extendLE, hm, hn]
  · by_cases hn : j.val < n <;> simp [extendLE, hm, hn]

/-- At a successor bound this is the existing finite polar inclusion. -/
theorem extendLE_succ (m : ℕ) (a : Fin m → M) :
    extendLE R M (Nat.le_succ m) a = PolarCoefficientComplex.extend R M m a := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [extendLE]
  | cast i => simp [extendLE, i.isLt]

theorem extend_extendLE {m n : ℕ} (h : m ≤ n) (a : Fin m → M) :
    PolarCoefficientComplex.extend R M n (extendLE R M h a) =
      extendLE R M (h.trans (Nat.le_succ n)) a := by
  rw [← extendLE_succ]
  exact extendLE_trans R M h (Nat.le_succ n) a

/-- A sparse coefficient keeps its weight when the pole bound is increased. -/
theorem extendLE_single {m n : ℕ} (h : m ≤ n) (i : Fin m) (v : M) :
    extendLE R M h (Pi.single i v) = Pi.single (Fin.castLE h i) v := by
  funext j
  by_cases hj : j.val < m
  · simp [extendLE, hj, Pi.single_apply, Fin.ext_iff]
  · have hne : i.val ≠ j.val := by
      intro he
      exact hj (he ▸ i.isLt)
    simp [extendLE, hj, Fin.ext_iff, hne]

end Arrays

variable (R : Type*) [CommRing R]
variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]

/-- Increase an arbitrary finite positive-degree polar bound by zero-padding both arrays. -/
def includePositiveLE {m n : ℕ} (h : m ≤ n) (q : ℕ) :
    ((Fin m → G (q + 1)) × (Fin m → G q)) →ₗ[R]
      (Fin n → G (q + 1)) × (Fin n → G q) :=
  (extendLE R (G (q + 1)) h).prodMap (extendLE R (G q) h)

@[simp]
theorem includePositiveLE_apply {m n : ℕ} (h : m ≤ n) (q : ℕ)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    includePositiveLE R G h q x =
      (extendLE R (G (q + 1)) h x.1, extendLE R (G q) h x.2) := rfl

section Actual

open DifferentialForms
open PolynomialCoefficientSequences (BaseForms)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P : Type v) [CommRing R] [CommRing P] [Algebra R P]
variable (t : P) [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
variable (A : Type v) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A] [IsLocalization.Away t A]

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordZero" => NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
  R P t ht A

set_option maxHeartbeats 1000000 in
-- Induction compares the original quotient actions with the chosen coefficient actions.
/-- Actual positive-degree pole inclusions append all the required zero coefficients. -/
theorem finitePrincipalPartCoordinates_inclusion_le (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) m) :
    coord q n hinj (polePrincipalPartsInclusion R P A t (q + 1) h x) =
      includePositiveLE R (fun j => ↥(BaseForms R B j)) h q (coord q m hinj x) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [polePrincipalPartsInclusion_refl, LinearMap.id_apply, includePositiveLE_apply]
    simp only [extendLE_refl, Prod.mk.eta]
  | succ n h ih =>
    rw [← polePrincipalPartsInclusion_comp R P A t (q + 1) h (Nat.le_succ n),
      LinearMap.comp_apply,
      NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates_inclusion, ih]
    change (PolarCoefficientComplex.extend R (BaseForms R B (q + 1)) n
        (extendLE R (BaseForms R B (q + 1)) h (coord q m hinj x).1),
      PolarCoefficientComplex.extend R (BaseForms R B q) n
        (extendLE R (BaseForms R B q) h (coord q m hinj x).2)) = _
    rw [extend_extendLE, extend_extendLE]
    rfl

set_option maxHeartbeats 1000000 in
-- The degree-zero quotient uses the same original scalar-action comparison at every stage.
/-- The one-array function coordinates satisfy the same arbitrary-stage inclusion rule. -/
theorem finiteZeroPrincipalPartCoordinates_inclusion_le {m n : ℕ} (h : m ≤ n)
    (hinj : Function.Injective (formMapAlgebraLinear R P A 0))
    (x : polePrincipalParts R P A t 0 m) :
    coordZero n hinj (polePrincipalPartsInclusion R P A t 0 h x) =
      extendLE R (BaseForms R B 0) h (coordZero m hinj x) := by
  induction n, h using Nat.le_induction with
  | base => rw [polePrincipalPartsInclusion_refl, LinearMap.id_apply, extendLE_refl]
  | succ n h ih =>
    rw [← polePrincipalPartsInclusion_comp R P A t 0 h (Nat.le_succ n),
      LinearMap.comp_apply,
      NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates_inclusion, ih,
      extend_extendLE]

/-- A normal coefficient of weight at least the original bound vanishes after inclusion. -/
theorem normal_inclusion_eq_zero (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) m) (j : Fin n) (hj : m ≤ j.val) :
    (coord q n hinj (polePrincipalPartsInclusion R P A t (q + 1) h x)).2 j = 0 := by
  rw [finitePrincipalPartCoordinates_inclusion_le]
  exact extendLE_eq_zero R (BaseForms R B q) h _ j hj

/-- Tangential index `j` has weight `j+1`, so its excluded weights are strictly above `m`. -/
theorem tangent_inclusion_eq_zero (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (hinj : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (x : polePrincipalParts R P A t (q + 1) m) (j : Fin n) (hj : m < j.val + 1) :
    (coord q n hinj (polePrincipalPartsInclusion R P A t (q + 1) h x)).1 j = 0 := by
  rw [finitePrincipalPartCoordinates_inclusion_le]
  exact extendLE_eq_zero R (BaseForms R B (q + 1)) h _ j (by omega)

end Actual

end Projective.PolarStageInclusions
