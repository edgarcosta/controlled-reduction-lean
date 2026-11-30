import PoleReduction.DifferentialForms.PolynomialModuleDifferential
import PoleReduction.DifferentialForms.PolynomialModuleJets

/-!
# Shifted finite coefficient operators

The coefficientwise operator and the normal derivative descend from source
order `m+1` to target order `m`. The coordinate definitions are identified
with the quotients of the original polynomial-module operators on every
representative, and commute with further truncation.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped TensorProduct Pointwise
open Polynomial
open Projective.PolynomialModuleCoordinates

namespace Projective.PolynomialModuleDifferential

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
variable (M N : Type*) [AddCommGroup M] [AddCommGroup N]
  [Module B M] [Module B N] [Module R M] [Module R N]
  [IsScalarTower R B M] [IsScalarTower R B N]

/-- Apply a base-linear map to a finite coefficient prefix. -/
def coefficientPrefixMap (d : M →ₗ[R] N) (m : ℕ) :
    (Fin (m + 1) → M) →ₗ[R] (Fin m → N) where
  toFun x i := d (x i.castSucc)
  map_add' x y := by funext i; exact d.map_add _ _
  map_smul' r x := by funext i; exact d.map_smul r _

/-- The normal derivative on a finite prefix uses one additional coefficient. -/
def normalPrefixMap (m : ℕ) : (Fin (m + 1) → M) →ₗ[R] (Fin m → M) where
  toFun x i := (i.val + 1) • x i.succ
  map_add' x y := by funext i; exact nsmul_add _ _ _
  map_smul' r x := by funext i; exact smul_comm (i.val + 1) r (x i.succ)

/-- The finite coefficientwise map on the original tensor quotient. -/
def tensorJetCoefficientMap (d : M →ₗ[R] N) (m : ℕ) :
    TensorJet B M (m + 1) →ₗ[R] TensorJet B N m :=
  let eM := tensorJetEquiv B M (m + 1)
  let eN := tensorJetEquiv B N m
  (eN.symm.toLinearMap.restrictScalars R).comp
    ((coefficientPrefixMap R M N d m).comp (eM.toLinearMap.restrictScalars R))

/-- The finite normal derivative on the original tensor quotient. -/
def tensorJetNormalDerivative (m : ℕ) :
    TensorJet B M (m + 1) →ₗ[R] TensorJet B M m :=
  let eM := tensorJetEquiv B M (m + 1)
  let eN := tensorJetEquiv B M m
  (eN.symm.toLinearMap.restrictScalars R).comp
    ((normalPrefixMap R M m).comp (eM.toLinearMap.restrictScalars R))

@[simp]
theorem tensorJetCoefficientMap_apply (d : M →ₗ[R] N) (m : ℕ)
    (x : TensorJet B M (m + 1)) (i : Fin m) :
    tensorJetEquiv B N m (tensorJetCoefficientMap R B M N d m x) i =
      d (tensorJetEquiv B M (m + 1) x i.castSucc) := by
  simp [tensorJetCoefficientMap, coefficientPrefixMap]

@[simp]
theorem tensorJetNormalDerivative_apply (m : ℕ)
    (x : TensorJet B M (m + 1)) (i : Fin m) :
    tensorJetEquiv B M m (tensorJetNormalDerivative R B M m x) i =
      (i.val + 1) • tensorJetEquiv B M (m + 1) x i.succ := by
  simp [tensorJetNormalDerivative, normalPrefixMap]

/-- The finite coefficient map is the quotient of the actual coefficientwise
operator, not merely an unrelated map of coordinate functions. -/
@[simp]
theorem tensorJetCoefficientMap_mk (d : M →ₗ[R] N) (m : ℕ) (p : B[X] ⊗[B] M) :
    tensorJetCoefficientMap R B M N d m (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (tensorCoefficientMap R B M N d p) := by
  apply (tensorJetEquiv B N m).injective
  funext i
  rw [tensorJetCoefficientMap_apply, tensorJetEquiv_mk, tensorJetEquiv_mk]
  simp only [tensorCoefficientMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, coefficientMap_coeff, Fin.val_castSucc]

/-- The finite normal map is the quotient of formal polynomial differentiation. -/
@[simp]
theorem tensorJetNormalDerivative_mk (m : ℕ) (p : B[X] ⊗[B] M) :
    tensorJetNormalDerivative R B M m (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (tensorNormalDerivative B M p) := by
  apply (tensorJetEquiv B M m).injective
  funext i
  rw [tensorJetNormalDerivative_apply, tensorJetEquiv_mk, tensorJetEquiv_mk]
  simp only [tensorNormalDerivative, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, normalDerivative_coeff, Fin.val_succ]

/-- All further truncations commute with the coefficientwise map. -/
theorem tensorJetCoefficientMap_compatible (d : M →ₗ[R] N) {m n : ℕ} (h : m ≤ n) :
    (LinearMap.restrictScalars R
      (AdicCompletion.transitionMap (parameterIdeal B) (B[X] ⊗[B] N) h)).comp
        (tensorJetCoefficientMap R B M N d n) =
    (tensorJetCoefficientMap R B M N d m).comp
      ((AdicCompletion.transitionMap (parameterIdeal B) (B[X] ⊗[B] M)
        (Nat.add_le_add_right h 1)).restrictScalars R) := by
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    tensorJetCoefficientMap_mk]
  change Submodule.Quotient.mk (tensorCoefficientMap R B M N d p) =
    tensorJetCoefficientMap R B M N d m (Submodule.Quotient.mk p)
  rw [tensorJetCoefficientMap_mk]

/-- All further truncations commute with normal differentiation. -/
theorem tensorJetNormalDerivative_compatible {m n : ℕ} (h : m ≤ n) :
    (LinearMap.restrictScalars R
      (AdicCompletion.transitionMap (parameterIdeal B) (B[X] ⊗[B] M) h)).comp
        (tensorJetNormalDerivative R B M n) =
    (tensorJetNormalDerivative R B M m).comp
      ((AdicCompletion.transitionMap (parameterIdeal B) (B[X] ⊗[B] M)
        (Nat.add_le_add_right h 1)).restrictScalars R) := by
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    tensorJetNormalDerivative_mk]
  change Submodule.Quotient.mk (tensorNormalDerivative B M p) =
    tensorJetNormalDerivative R B M m (Submodule.Quotient.mk p)
  rw [tensorJetNormalDerivative_mk]

end Projective.PolynomialModuleDifferential
