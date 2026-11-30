import PoleReduction.DifferentialForms.SparsePolarPrimitive
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Scalar extension of finite polar coefficient arrays

Only finite arrays and binary products are extended. The equivalences keep
each Laurent weight, the integer normal operator, and the selected normal
weight-zero logarithmic projection.
-/

noncomputable section
open scoped TensorProduct

namespace Projective.FinitePolarScalarExtension

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

section Arrays

variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Coefficient extension of a finite array at its original pole bound. -/
def arrayEquiv (m : ℕ) :
    S ⊗[R] (Fin m → M) ≃ₗ[S] (Fin m → S ⊗[R] M) :=
  TensorProduct.piRight R S S (fun _ : Fin m => M)

@[simp]
theorem arrayEquiv_tmul (m : ℕ) (s : S) (a : Fin m → M) :
    arrayEquiv R S M m (s ⊗ₜ[R] a) = fun i => s ⊗ₜ[R] a i := rfl

/-- The integral normal weights keep their values under coefficient extension. -/
theorem normalWeight_tmul (m : ℕ) (s : S) (a : Fin m → M) :
    PolarCoefficientComplex.normalWeight S (S ⊗[R] M) m (fun i => s ⊗ₜ[R] a i) =
      fun i => s ⊗ₜ[R] PolarCoefficientComplex.normalWeight R M m a i := by
  funext i
  cases i using Fin.cases <;>
    simp [PolarCoefficientComplex.normalWeight, TensorProduct.tmul_neg,
      ← TensorProduct.tmul_smul]

/-- Arbitrary increases of a finite pole bound retain the same scalar-extended entries. -/
theorem extendLE_tmul {m n : ℕ} (h : m ≤ n) (s : S) (a : Fin m → M) :
    PolarStageInclusions.extendLE S (S ⊗[R] M) h (fun i => s ⊗ₜ[R] a i) =
      fun i => s ⊗ₜ[R] PolarStageInclusions.extendLE R M h a i := by
  funext i
  by_cases hi : i.val < m <;> simp [PolarStageInclusions.extendLE_apply, hi]

end Arrays

variable (G : ℕ → Type*) [∀ q, AddCommGroup (G q)] [∀ q, Module R (G q)]

/-- Tangential and normal finite arrays extend as their original ordered pair. -/
def positiveEquiv (q m : ℕ) :
    S ⊗[R] ((Fin m → G (q + 1)) × (Fin m → G q)) ≃ₗ[S]
      (Fin m → S ⊗[R] G (q + 1)) × (Fin m → S ⊗[R] G q) :=
  (TensorProduct.prodRight R S S (Fin m → G (q + 1)) (Fin m → G q)).trans
    ((arrayEquiv R S (G (q + 1)) m).prodCongr (arrayEquiv R S (G q) m))

@[simp]
theorem positiveEquiv_tmul (q m : ℕ) (s : S)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    positiveEquiv R S G q m (s ⊗ₜ[R] x) =
      ((fun i => s ⊗ₜ[R] x.1 i), fun i => s ⊗ₜ[R] x.2 i) := rfl

/-- The scalar-extended positive arrays keep every original pole-stage inclusion. -/
theorem includePositiveLE_tmul (q : ℕ) {m n : ℕ} (h : m ≤ n) (s : S)
    (x : (Fin m → G (q + 1)) × (Fin m → G q)) :
    PolarStageInclusions.includePositiveLE S (fun j => S ⊗[R] G j) h q
        ((fun i => s ⊗ₜ[R] x.1 i), fun i => s ⊗ₜ[R] x.2 i) =
      ((fun i => s ⊗ₜ[R] (PolarStageInclusions.includePositiveLE R G h q x).1 i),
        fun i => s ⊗ₜ[R] (PolarStageInclusions.includePositiveLE R G h q x).2 i) := by
  apply Prod.ext <;> exact extendLE_tmul R S _ h s _

variable (d : ∀ q, G q →ₗ[R] G (q + 1))

/-- The coefficient derivative extends without changing its finite support. -/
theorem tangential_tmul (q m : ℕ) (s : S) (a : Fin m → G q) :
    PolarCoefficientComplex.tangential S (fun j => S ⊗[R] G j)
        (fun j => (d j).baseChange S) m q (fun i => s ⊗ₜ[R] a i) =
      fun i => s ⊗ₜ[R] PolarCoefficientComplex.tangential R G d m q a i := by
  funext i
  cases i using Fin.lastCases <;>
    simp [PolarCoefficientComplex.tangential_apply, LinearMap.baseChange_tmul]

/-- The degree-zero finite differential is the scalar extension of the original one. -/
theorem degreeZero_natural (m : ℕ) (z : S ⊗[R] (Fin m → G 0)) :
    positiveEquiv R S G 0 (m + 1)
        ((PolarCoefficientComplex.degreeZero R G d m).baseChange S z) =
      PolarCoefficientComplex.degreeZero S (fun j => S ⊗[R] G j)
        (fun j => (d j).baseChange S) m (arrayEquiv R S (G 0) m z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    rw [LinearMap.baseChange_tmul, positiveEquiv_tmul, arrayEquiv_tmul]
    simp only [PolarCoefficientComplex.degreeZero_apply]
    rw [tangential_tmul, normalWeight_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The positive-degree finite differential retains its normal-first sign. -/
theorem positive_natural (q m : ℕ)
    (z : S ⊗[R] ((Fin m → G (q + 1)) × (Fin m → G q))) :
    positiveEquiv R S G (q + 1) (m + 1)
        ((PolarCoefficientComplex.positive R G d m q).baseChange S z) =
      PolarCoefficientComplex.positive S (fun j => S ⊗[R] G j)
        (fun j => (d j).baseChange S) m q (positiveEquiv R S G q m z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    rw [LinearMap.baseChange_tmul, positiveEquiv_tmul, positiveEquiv_tmul]
    simp only [PolarCoefficientComplex.positive_apply]
    rw [tangential_tmul, tangential_tmul, normalWeight_tmul]
    apply Prod.ext
    · rfl
    · funext i
      exact TensorProduct.tmul_sub s _ _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The selected logarithmic projection extends weight by weight. -/
theorem logarithmicPart_natural (q m : ℕ)
    (z : S ⊗[R] ((Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q))) :
    positiveEquiv R S G q (m + 1)
        ((FinitePolarLogReduction.logarithmicPart R G m q).baseChange S z) =
      FinitePolarLogReduction.logarithmicPart S (fun j => S ⊗[R] G j) m q
        (positiveEquiv R S G q (m + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    rw [LinearMap.baseChange_tmul, positiveEquiv_tmul, positiveEquiv_tmul]
    apply Prod.ext
    · funext i
      simp [FinitePolarLogReduction.logarithmicPart_apply,
        FinitePolarLogReduction.residueSection_apply]
    · funext i
      cases i using Fin.cases <;>
        simp [FinitePolarLogReduction.logarithmicPart_apply,
          FinitePolarLogReduction.residueSection_apply, PolarCoefficientComplex.residue_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end Projective.FinitePolarScalarExtension
