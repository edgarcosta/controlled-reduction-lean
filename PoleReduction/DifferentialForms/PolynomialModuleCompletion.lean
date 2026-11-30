import PoleReduction.DifferentialForms.PolynomialModuleJets
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Actual polynomial-module completions as coefficient sequences

The inverse limit of the original `X`-power quotients of `M[X]` is the
module of all sequences in `M`.  Finite evaluation is the corresponding
coefficient prefix, and the actual adic filtration is initial-coefficient
vanishing.  The result applies to arbitrary modules, including modules
with torsion.  It does not identify completion with an uncompleted tensor
product with a power-series ring.
-/

noncomputable section

open scoped Pointwise TensorProduct
open Polynomial

namespace Projective.PolynomialModuleCoordinates

variable (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M]

/-- The actual parameter-adic completion of the polynomial module. -/
abbrev Completed := AdicCompletion (parameterIdeal B) (PolynomialModule B M)

/-- The `n`th coefficient is read from the jet of order `n+1`. -/
def toSequence : Completed B M →ₗ[B] (ℕ → M) where
  toFun x n := jetEquiv B M (n + 1) (x.val (n + 1)) ⟨n, Nat.lt_succ_self n⟩
  map_add' x y := by
    funext n
    change jetEquiv B M (n + 1) (x.val (n + 1) + y.val (n + 1)) _ = _
    rw [map_add]
    rfl
  map_smul' b x := by
    funext n
    change jetEquiv B M (n + 1) (b • x.val (n + 1)) _ = _
    rw [map_smul]
    rfl

@[simp]
theorem toSequence_apply (x : Completed B M) (n : ℕ) :
    toSequence B M x n =
      jetEquiv B M (n + 1) (x.val (n + 1)) ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- Reading a coefficient is independent of which sufficiently high jet is used. -/
theorem toSequence_eq_coefficient (x : Completed B M) (m : ℕ) (i : Fin m) :
    toSequence B M x i.val = jetEquiv B M m (x.val m) i := by
  have h := jetEquiv_truncate B M (Nat.succ_le_of_lt i.isLt) (x.val m)
    (⟨i.val, Nat.lt_succ_self i.val⟩ : Fin (i.val + 1))
  rw [x.property (Nat.succ_le_of_lt i.isLt)] at h
  exact h

/-- The compatible family of finite prefixes associated to an arbitrary sequence. -/
def fromSequence : (ℕ → M) →ₗ[B] Completed B M where
  toFun c := ⟨fun m => (jetEquiv B M m).symm (fun i => c i.val), by
    intro m n h
    apply (jetEquiv B M m).injective
    funext i
    rw [jetEquiv_truncate, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  map_add' c d := by
    apply AdicCompletion.ext
    intro m
    change (jetEquiv B M m).symm (fun i => (c + d) i.val) =
      (jetEquiv B M m).symm (fun i => c i.val) +
        (jetEquiv B M m).symm (fun i => d i.val)
    exact map_add (jetEquiv B M m).symm _ _
  map_smul' b c := by
    apply AdicCompletion.ext
    intro m
    change (jetEquiv B M m).symm (fun i => (b • c) i.val) =
      b • (jetEquiv B M m).symm (fun i => c i.val)
    exact map_smul (jetEquiv B M m).symm b _

@[simp]
theorem fromSequence_val (c : ℕ → M) (m : ℕ) :
    (fromSequence B M c).val m =
      (jetEquiv B M m).symm (fun i => c i.val) := rfl

theorem fromSequence_toSequence (x : Completed B M) :
    fromSequence B M (toSequence B M x) = x := by
  apply AdicCompletion.ext
  intro m
  apply (jetEquiv B M m).injective
  rw [fromSequence_val, LinearEquiv.apply_symm_apply]
  funext i
  exact toSequence_eq_coefficient B M x m i

theorem toSequence_fromSequence (c : ℕ → M) :
    toSequence B M (fromSequence B M c) = c := by
  funext n
  rw [toSequence_apply, fromSequence_val, LinearEquiv.apply_symm_apply]

/-- Actual completed polynomial-module elements are arbitrary coefficient sequences. -/
def completedEquiv : Completed B M ≃ₗ[B] (ℕ → M) where
  __ := toSequence B M
  invFun := fromSequence B M
  left_inv := fromSequence_toSequence B M
  right_inv := toSequence_fromSequence B M

@[simp]
theorem completedEquiv_apply (x : Completed B M) (n : ℕ) :
    completedEquiv B M x n =
      jetEquiv B M (n + 1) (x.val (n + 1)) ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- Evaluating at finite order is exactly taking the coefficient prefix. -/
theorem completedEquiv_eval (m : ℕ) (x : Completed B M) :
    jetEquiv B M m (AdicCompletion.eval (parameterIdeal B) (PolynomialModule B M) m x) =
      fun i => completedEquiv B M x i.val := by
  funext i
  exact (toSequence_eq_coefficient B M x m i).symm

/-- Reconstruction from a sequence has the prescribed finite prefixes. -/
theorem completedEquiv_symm_eval (m : ℕ) (c : ℕ → M) :
    AdicCompletion.eval (parameterIdeal B) (PolynomialModule B M) m
        ((completedEquiv B M).symm c) =
      Submodule.Quotient.mk (prefixPolynomial B M m (fun i => c i.val)) := by
  change (jetEquiv B M m).symm (fun i => c i.val) = _
  exact jetEquiv_symm_apply B M m _

@[simp]
theorem completedEquiv_of (p : PolynomialModule B M) (n : ℕ) :
    completedEquiv B M
        (AdicCompletion.of (parameterIdeal B) (PolynomialModule B M) p) n =
      p.coeff n := rfl

/-- Completion does not identify distinct polynomial-module elements. -/
theorem completion_of_injective :
    Function.Injective (AdicCompletion.of (parameterIdeal B) (PolynomialModule B M)) := by
  intro p q h
  apply PolynomialModule.ext
  ext n
  exact congrArg (fun x => completedEquiv B M x n) h

/-- The actual adic stage is exactly vanishing of its initial coefficients. -/
theorem mem_completed_idealPower_iff (m : ℕ) (x : Completed B M) :
    x ∈ (parameterIdeal B) ^ m • (⊤ : Submodule B[X] (Completed B M)) ↔
      ∀ n < m, completedEquiv B M x n = 0 := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := parameterIdeal B)
    (M := PolynomialModule B M) (n := m)
    (Submodule.fg_span_singleton (X : B[X])), LinearMap.mem_ker,
    jet_eq_zero_iff_coefficients B M m, completedEquiv_eval]
  constructor
  · intro h n hn
    exact h ⟨n, hn⟩
  · intro h i
    exact h i.val i.isLt

/-- Completion of the original polynomial tensor product. -/
abbrev CompletedTensor := AdicCompletion (parameterIdeal B) (B[X] ⊗[B] M)

/-- The tensor-product presentation gives the same actual completed module. -/
def completedTensorToPolynomial : CompletedTensor B M ≃ₗ[B] Completed B M :=
  ((AdicCompletion.congr (parameterIdeal B)
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M)).restrictScalars
      B[X]).restrictScalars B

theorem completedTensorToPolynomial_eval (m : ℕ) (x : CompletedTensor B M) :
    AdicCompletion.eval (parameterIdeal B) (PolynomialModule B M) m
        (completedTensorToPolynomial B M x) =
      tensorJetToPolynomial B M m
        (AdicCompletion.eval (parameterIdeal B) (B[X] ⊗[B] M) m x) := rfl

/-- Sequence coordinates on the completion of the actual tensor-product module. -/
def completedTensorEquiv : CompletedTensor B M ≃ₗ[B] (ℕ → M) :=
  (completedTensorToPolynomial B M).trans (completedEquiv B M)

theorem completedTensorEquiv_eval (m : ℕ) (x : CompletedTensor B M) :
    tensorJetEquiv B M m
        (AdicCompletion.eval (parameterIdeal B) (B[X] ⊗[B] M) m x) =
      fun i => completedTensorEquiv B M x i.val := by
  exact completedEquiv_eval B M m (completedTensorToPolynomial B M x)

@[simp]
theorem completedTensorEquiv_of (p : B[X] ⊗[B] M) (n : ℕ) :
    completedTensorEquiv B M (AdicCompletion.of (parameterIdeal B) (B[X] ⊗[B] M) p) n =
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M p).coeff n := rfl

@[simp]
theorem completedTensorEquiv_of_tmul (p : B[X]) (w : M) (n : ℕ) :
    completedTensorEquiv B M
        (AdicCompletion.of (parameterIdeal B) (B[X] ⊗[B] M) (p ⊗ₜ[B] w)) n =
      p.coeff n • w := polynomialTensorEquiv_tmul_coeff B M p w n

/-- The inverse sequence map is the compatible system of finite tensor sums. -/
theorem completedTensorEquiv_symm_eval (m : ℕ) (c : ℕ → M) :
    AdicCompletion.eval (parameterIdeal B) (B[X] ⊗[B] M) m
        ((completedTensorEquiv B M).symm c) =
      Submodule.Quotient.mk
        (∑ i : Fin m, (X ^ i.val : B[X]) ⊗ₜ[B] c i.val) := by
  rw [← tensorJetEquiv_symm_apply]
  apply (tensorJetEquiv B M m).injective
  rw [completedTensorEquiv_eval, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Initial-coefficient vanishing for the completed original tensor product. -/
theorem mem_completedTensor_idealPower_iff (m : ℕ) (x : CompletedTensor B M) :
    x ∈ (parameterIdeal B) ^ m • (⊤ : Submodule B[X] (CompletedTensor B M)) ↔
      ∀ n < m, completedTensorEquiv B M x n = 0 := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := parameterIdeal B)
    (M := B[X] ⊗[B] M) (n := m)
    (Submodule.fg_span_singleton (X : B[X])), LinearMap.mem_ker,
    ← (tensorJetEquiv B M m).map_eq_zero_iff, completedTensorEquiv_eval]
  constructor
  · intro h n hn
    exact congrFun h ⟨n, hn⟩
  · intro h
    funext i
    exact h i.val i.isLt

end Projective.PolynomialModuleCoordinates
