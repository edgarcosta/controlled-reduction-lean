import PoleReduction.DifferentialForms.PolynomialCotangentJets
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Finite coefficient coordinates for arbitrary polynomial modules

For any module `M` over a commutative ring `B`, the quotient of `M[X]` by
`X^m M[X]` is the module of its first `m` coefficients.  No freeness,
flatness, finiteness, or torsion hypothesis on `M` is used.  The order-zero
quotient is included.
-/

noncomputable section

open scoped Pointwise TensorProduct
open Polynomial

namespace Projective.PolynomialModuleCoordinates

variable (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M]

/-- The existing normal polynomial ideal. -/
abbrev parameterIdeal : Ideal B[X] := PolynomialCotangent.parameterIdeal B

/-- The actual ideal-power quotient of the polynomial module. -/
abbrev Jet (m : ℕ) := PolynomialCotangent.Jet B (PolynomialModule B M) m

/-- The first `m` coefficients, as a linear map over the coefficient ring. -/
def coefficients (m : ℕ) : PolynomialModule B M →ₗ[B] (Fin m → M) where
  toFun p i := p.coeff i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coefficients_apply (m : ℕ) (p : PolynomialModule B M) (i : Fin m) :
    coefficients B M m p i = p.coeff i.val := rfl

/-- The polynomial with a prescribed finite prefix and zero later coefficients. -/
def prefixPolynomial (m : ℕ) (c : Fin m → M) : PolynomialModule B M :=
  PolynomialModule.ofCoeff B <| Finsupp.onFinset (Finset.range m)
    (fun n => if h : n < m then c ⟨n, h⟩ else 0) (by
      intro n hn
      simp only [Finset.mem_range]
      by_contra h
      exact hn (dite_eq_right h))

@[simp]
theorem prefixPolynomial_coeff (m : ℕ) (c : Fin m → M) (n : ℕ) :
    (prefixPolynomial B M m c).coeff n =
      if h : n < m then c ⟨n, h⟩ else 0 := rfl

@[simp]
theorem coefficients_prefixPolynomial (m : ℕ) (c : Fin m → M) :
    coefficients B M m (prefixPolynomial B M m c) = c := by
  funext i
  rw [coefficients_apply, prefixPolynomial_coeff, dite_eq_left i.isLt]

/-- The inverse finite polynomial is the finite sum of its coefficient monomials. -/
theorem prefixPolynomial_eq_sum (m : ℕ) (c : Fin m → M) :
    prefixPolynomial B M m c =
      ∑ i : Fin m, PolynomialModule.single B i.val (c i) := by
  apply PolynomialModule.ext
  ext n
  simp only [prefixPolynomial_coeff, PolynomialModule.coeff_sum,
    Finsupp.finsetSum_apply, PolynomialModule.coeff_single, Finsupp.single_apply]
  by_cases hn : n < m
  · rw [dite_eq_left hn]
    symm
    rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
    · simp
    · intro i _ hi
      rw [ite_eq_right]
      exact fun h => hi (Fin.ext h)
    · simp
  · rw [dite_eq_right hn]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    exact fun h => hn (h ▸ i.isLt)

/-- Removing the first `m` coefficients preserves finite support. -/
def tailPolynomial (m : ℕ) (p : PolynomialModule B M) : PolynomialModule B M :=
  PolynomialModule.ofCoeff B <| p.coeff.comapDomain (fun n => m + n)
    (by intro a _ b _ h; exact Nat.add_left_cancel h)

@[simp]
theorem tailPolynomial_coeff (m : ℕ) (p : PolynomialModule B M) (n : ℕ) :
    (tailPolynomial B M m p).coeff n = p.coeff (m + n) := rfl

/-- Multiplication by a power of the parameter shifts coefficients without
any assumption on the coefficient module. -/
theorem X_pow_smul_coeff (m : ℕ) (p : PolynomialModule B M) (n : ℕ) :
    ((X ^ m : B[X]) • p).coeff n = if m ≤ n then p.coeff (n - m) else 0 := by
  rw [← monomial_one_right_eq_X_pow, PolynomialModule.monomial_smul_apply]
  simp

/-- A polynomial with zero initial coefficients is its shifted tail. -/
theorem X_pow_smul_tailPolynomial (m : ℕ) (p : PolynomialModule B M)
    (h : ∀ n < m, p.coeff n = 0) :
    (X ^ m : B[X]) • tailPolynomial B M m p = p := by
  apply PolynomialModule.ext
  ext n
  rw [X_pow_smul_coeff]
  split_ifs with hm
  · simp [Nat.add_sub_of_le hm]
  · exact (h n (Nat.lt_of_not_ge hm)).symm

/-- Exact coefficient criterion for the original parameter-power submodule. -/
theorem mem_idealPower_iff_coefficients (m : ℕ) (p : PolynomialModule B M) :
    p ∈ (parameterIdeal B) ^ m • (⊤ : Submodule B[X] (PolynomialModule B M)) ↔
      ∀ n < m, p.coeff n = 0 := by
  rw [PolynomialCotangent.idealPower_smul_top_eq]
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨q, rfl⟩ n hn
    rw [X_pow_smul_coeff, ite_eq_right (Nat.not_le_of_lt hn)]
  · intro h
    exact ⟨tailPolynomial B M m p, X_pow_smul_tailPolynomial B M m p h⟩

theorem coefficients_ker (m : ℕ) :
    LinearMap.ker (coefficients B M m) =
      ((parameterIdeal B) ^ m •
        (⊤ : Submodule B[X] (PolynomialModule B M))).restrictScalars B := by
  ext p
  rw [LinearMap.mem_ker]
  change coefficients B M m p = 0 ↔
    p ∈ (parameterIdeal B) ^ m • (⊤ : Submodule B[X] (PolynomialModule B M))
  rw [mem_idealPower_iff_coefficients]
  constructor
  · intro h n hn
    exact congrFun h ⟨n, hn⟩
  · intro h
    funext i
    exact h i.val i.isLt

theorem coefficients_surjective (m : ℕ) : Function.Surjective (coefficients B M m) :=
  fun c => ⟨prefixPolynomial B M m c, coefficients_prefixPolynomial B M m c⟩

/-- A finite jet is exactly its first `m` coefficients. -/
def jetEquiv (m : ℕ) : Jet B M m ≃ₗ[B] (Fin m → M) :=
  (Submodule.Quotient.restrictScalarsEquiv B _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (coefficients_ker B M m).symm).trans <|
      (coefficients B M m).quotKerEquivOfSurjective (coefficients_surjective B M m)

@[simp]
theorem jetEquiv_mk (m : ℕ) (p : PolynomialModule B M) (i : Fin m) :
    jetEquiv B M m (Submodule.Quotient.mk p) i = p.coeff i.val := rfl

/-- The inverse finite coordinate map is represented by the finite monomial sum. -/
theorem jetEquiv_symm_apply (m : ℕ) (c : Fin m → M) :
    (jetEquiv B M m).symm c = Submodule.Quotient.mk (prefixPolynomial B M m c) := by
  apply (jetEquiv B M m).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  simp

/-- All finite coordinate maps commute with truncation, including order zero. -/
theorem jetEquiv_truncate {m n : ℕ} (h : m ≤ n) (x : Jet B M n) (i : Fin m) :
    jetEquiv B M m
        (AdicCompletion.transitionMap (parameterIdeal B) (PolynomialModule B M) h x) i =
      jetEquiv B M n x ⟨i.val, lt_of_lt_of_le i.isLt h⟩ := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem jet_eq_zero_iff_coefficients (m : ℕ) (x : Jet B M m) :
    x = 0 ↔ ∀ i : Fin m, jetEquiv B M m x i = 0 := by
  rw [← (jetEquiv B M m).map_eq_zero_iff]
  exact funext_iff

/-- Finite tensor-product jets, with the original tensor product retained. -/
abbrev TensorJet (m : ℕ) := PolynomialCotangent.Jet B (B[X] ⊗[B] M) m

/-- Reduction of the standard polynomial tensor-product equivalence. -/
def tensorJetToPolynomial (m : ℕ) : TensorJet B M m ≃ₗ[B] Jet B M m := by
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M
  let f := e.toLinearMap.reduceModIdeal ((parameterIdeal B) ^ m)
  let g := e.symm.toLinearMap.reduceModIdeal ((parameterIdeal B) ^ m)
  exact
    { __ := f.restrictScalars B
      invFun := g
      left_inv := by
        intro x
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (e.symm (e w)) = _
        rw [LinearEquiv.symm_apply_apply]
      right_inv := by
        intro x
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (e (e.symm w)) = _
        rw [LinearEquiv.apply_symm_apply] }

@[simp]
theorem tensorJetToPolynomial_mk (m : ℕ) (p : B[X] ⊗[B] M) :
    tensorJetToPolynomial B M m (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk
        (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M p) := rfl

/-- Finite coefficient coordinates on the actual polynomial tensor product. -/
def tensorJetEquiv (m : ℕ) : TensorJet B M m ≃ₗ[B] (Fin m → M) :=
  (tensorJetToPolynomial B M m).trans (jetEquiv B M m)

@[simp]
theorem tensorJetEquiv_mk (m : ℕ) (p : B[X] ⊗[B] M) (i : Fin m) :
    tensorJetEquiv B M m (Submodule.Quotient.mk p) i =
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M p).coeff i.val := rfl

/-- Pure tensors have the usual scalar-times-module coefficients. -/
theorem polynomialTensorEquiv_tmul_coeff (p : B[X]) (w : M) (n : ℕ) :
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M
      (p ⊗ₜ[B] w)).coeff n = p.coeff n • w := by
  change (p • PolynomialModule.lsingle B 0 w).coeff n = _
  change (p • PolynomialModule.single B 0 w).coeff n = _
  simp [PolynomialModule.smul_single_apply]

@[simp]
theorem tensorJetEquiv_tmul (m : ℕ) (p : B[X]) (w : M) (i : Fin m) :
    tensorJetEquiv B M m (Submodule.Quotient.mk (p ⊗ₜ[B] w)) i =
      p.coeff i.val • w := polynomialTensorEquiv_tmul_coeff B M p w i.val

theorem polynomialTensorEquiv_symm_single (n : ℕ) (w : M) :
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M).symm
        (PolynomialModule.single B n w) = (X ^ n : B[X]) ⊗ₜ[B] w := by
  apply (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M).injective
  rw [LinearEquiv.apply_symm_apply]
  change PolynomialModule.single B n w = (X ^ n : B[X]) • PolynomialModule.lsingle B 0 w
  rw [← monomial_one_right_eq_X_pow, PolynomialModule.monomial_smul_lsingle]
  simp only [add_zero, one_smul]
  rfl

/-- Explicit tensor-product reconstruction from the finite coefficient prefix. -/
theorem tensorJetEquiv_symm_apply (m : ℕ) (c : Fin m → M) :
    (tensorJetEquiv B M m).symm c =
      Submodule.Quotient.mk (∑ i : Fin m, (X ^ i.val : B[X]) ⊗ₜ[B] c i) := by
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M
  have hs : e.symm (prefixPolynomial B M m c) =
      ∑ i : Fin m, (X ^ i.val : B[X]) ⊗ₜ[B] c i := by
    rw [prefixPolynomial_eq_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact polynomialTensorEquiv_symm_single B M i.val (c i)
  rw [← hs]
  apply (tensorJetEquiv B M m).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [tensorJetEquiv_mk]
  change c i = (e (e.symm (prefixPolynomial B M m c))).coeff i.val
  rw [LinearEquiv.apply_symm_apply, prefixPolynomial_coeff, dite_eq_left i.isLt]

theorem tensorJetEquiv_truncate {m n : ℕ} (h : m ≤ n) (x : TensorJet B M n)
    (i : Fin m) :
    tensorJetEquiv B M m
        (AdicCompletion.transitionMap (parameterIdeal B) (B[X] ⊗[B] M) h x) i =
      tensorJetEquiv B M n x ⟨i.val, lt_of_lt_of_le i.isLt h⟩ := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Projective.PolynomialModuleCoordinates
