import PoleReduction.Projective.ScalarExtendedPrincipalPartCoordinates

/-!
# Lower-pole primitives in the extended integral coordinates

The scalar coefficients of the primitive may lie in the extended base ring.
The construction still uses the original integral finite normal coordinates,
including the function boundary and every increasing common pole bound.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct

namespace Projective.ScalarExtendedPolarPrimitive

open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u
variable (R S P A PS AS : Type u)
  [CommRing R] [CommRing S] [CommRing P] [CommRing A] [CommRing PS] [CommRing AS]
  [Algebra R S] [Algebra R P] [Algebra R A] [Algebra R PS] [Algebra R AS]
  [Algebra P A] [Algebra P PS] [Algebra A AS] [Algebra S PS] [Algebra S AS]
  [Algebra PS AS]
  [IsScalarTower R P A] [IsScalarTower R P PS] [IsScalarTower R A AS]
  [IsScalarTower R S PS] [IsScalarTower R S AS] [IsScalarTower S PS AS]
  [IsScalarTower R PS AS]
  [SMulCommClass S P PS] [SMulCommClass S A AS]
  [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]
  [Module.Flat R S]
  (hcomm : ∀ p : P, algebraMap PS AS (algebraMap P PS p) =
    algebraMap A AS (algebraMap P A p))
  (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PS t) AS]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => S ⊗[R] (Forms R B q : Type _)
local notation "C" => ScalarExtendedPrincipalPartCoordinates.positive
  R S P A PS AS hcomm t ht hinj
local notation "C0" => ScalarExtendedPrincipalPartCoordinates.degreeZero
  R S P A PS AS hcomm t ht hinj

/-- The degree-one input has an actual lower-pole function correction. -/
def primitiveDegreeOne (m : ℕ) (c : Fin (m + 1) → S) :
    polePrincipalParts S PS AS (algebraMap P PS t) 1 (m + 1) →ₗ[S]
      polePrincipalParts S PS AS (algebraMap P PS t) 0 m :=
  (C0 m).symm.toLinearMap.comp
    ((FinitePolarPrimitive.primitiveDegreeOne S G m c).comp (C 0 (m + 1)).toLinearMap)

/-- Higher-degree inputs use the same lower-pole tangential correction. -/
def primitivePositive (q m : ℕ) (c : Fin (m + 1) → S) :
    polePrincipalParts S PS AS (algebraMap P PS t) (q + 2) (m + 1) →ₗ[S]
      polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) m :=
  (C q m).symm.toLinearMap.comp
    ((FinitePolarPrimitive.primitivePositive S G m q c).comp (C (q + 1) (m + 1)).toLinearMap)

/-- The correction lowers both the form degree and ordinary pole bound by one. -/
def primitive (q m : ℕ) (c : Fin (m + 1) → S) :
    polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1) →ₗ[S]
      polePrincipalParts S PS AS (algebraMap P PS t) q m :=
  match q with
  | 0 => primitiveDegreeOne R S P A PS AS hcomm t ht hinj m c
  | q + 1 => primitivePositive R S P A PS AS hcomm t ht hinj q m c

@[simp]
theorem primitiveDegreeOne_coordinates (m : ℕ) (c : Fin (m + 1) → S)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) 1 (m + 1)) :
    C0 m (primitiveDegreeOne R S P A PS AS hcomm t ht hinj m c x) =
      FinitePolarPrimitive.primitiveDegreeOne S G m c (C 0 (m + 1) x) := by
  simp only [primitiveDegreeOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

@[simp]
theorem primitivePositive_coordinates (q m : ℕ) (c : Fin (m + 1) → S)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 2) (m + 1)) :
    C q m (primitivePositive R S P A PS AS hcomm t ht hinj q m c x) =
      FinitePolarPrimitive.primitivePositive S G m q c (C (q + 1) (m + 1) x) := by
  simp only [primitivePositive, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
-- The inclusion comparison retains the actual finite tensor-module structures.
/-- The function correction retains its meaning at every larger common pole bound. -/
theorem primitiveDegreeOne_includeLE {m n : ℕ} (h : m ≤ n) (c : Fin (n + 1) → S)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) 1 (m + 1)) :
    primitiveDegreeOne R S P A PS AS hcomm t ht hinj n c
        (polePrincipalPartsInclusion S PS AS (algebraMap P PS t) 1
          (Nat.succ_le_succ h) x) =
      polePrincipalPartsInclusion S PS AS (algebraMap P PS t) 0 h
        (primitiveDegreeOne R S P A PS AS hcomm t ht hinj m
          (fun i => c (Fin.castLE (Nat.succ_le_succ h) i)) x) := by
  apply (C0 n).injective
  rw [primitiveDegreeOne_coordinates,
    ScalarExtendedPrincipalPartCoordinates.positive_inclusion R S P A PS AS hcomm t ht hinj,
    ScalarExtendedPrincipalPartCoordinates.degreeZero_inclusion R S P A PS AS hcomm t ht hinj,
    primitiveDegreeOne_coordinates]
  exact SparsePolarPrimitive.primitiveDegreeOne_includeLE S G h c _

set_option maxHeartbeats 1000000 in
-- Positive degrees keep the same nested target form-module actions.
/-- Higher corrections retain the same coordinates at every larger common pole bound. -/
theorem primitivePositive_includeLE (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (c : Fin (n + 1) → S)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 2) (m + 1)) :
    primitivePositive R S P A PS AS hcomm t ht hinj q n c
        (polePrincipalPartsInclusion S PS AS (algebraMap P PS t) (q + 2)
          (Nat.succ_le_succ h) x) =
      polePrincipalPartsInclusion S PS AS (algebraMap P PS t) (q + 1) h
        (primitivePositive R S P A PS AS hcomm t ht hinj q m
          (fun i => c (Fin.castLE (Nat.succ_le_succ h) i)) x) := by
  apply (C q n).injective
  rw [primitivePositive_coordinates,
    ScalarExtendedPrincipalPartCoordinates.positive_inclusion R S P A PS AS hcomm t ht hinj,
    ScalarExtendedPrincipalPartCoordinates.positive_inclusion R S P A PS AS hcomm t ht hinj,
    primitivePositive_coordinates]
  exact SparsePolarPrimitive.primitivePositive_includeLE S G q h c _

end Projective.ScalarExtendedPolarPrimitive
