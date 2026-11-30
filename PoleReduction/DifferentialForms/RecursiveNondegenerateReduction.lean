import PoleReduction.Projective.IntegralQuotientComplements
import PoleReduction.DifferentialForms.ComplementNumeratorBaseChange
import PoleReduction.DifferentialForms.ComplementNumeratorReduction
import PoleReduction.DifferentialForms.GradedMonomialBasis
import PoleReduction.DifferentialForms.PolynomialPoleReduction
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Recursive nondegenerate reduction

Successive affine lowerings and remainder projections define reduction on integral
quotient complements. Multiplying their polynomial matrices bounds each block's degree.
The actual de Rham class is preserved after multiplying level `l` by `(m + l - 1)!`.
-/

noncomputable section
open MvPolynomial Module AlgebraicGeometry
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface Koszul
universe u
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

variable {R : Type u} [CommRing R] {n d r : ℕ}

theorem recursive_weight_eq_degree {σ : Type*} (u : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℤ) u = (u.degree : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum]

theorem recursive_monomial_homogeneous (u : Fin (n + 2) →₀ ℕ) :
    (monomial u 1 : MvPolynomial (Fin (n + 2)) R).IsWeightedHomogeneous
      (1 : Fin (n + 2) → ℤ) (u.degree : ℤ) :=
  isWeightedHomogeneous_monomial _ _ _ (recursive_weight_eq_degree u)

theorem recursive_log_divergence_term (u : Fin (n + 2) →₀ ℕ)
    (g : MvPolynomial (Fin (n + 2)) R) (i : Fin (n + 2)) :
    pderiv i (monomial u 1 * X i * g) =
      monomial u 1 * (((u i : R) + 1) • g + X i * pderiv i g) := by
  rw [pderiv_mul, pderiv_mul, pderiv_X_self, mul_one]
  have h := X_mul_pderiv_monomial (R := R) (i := i) (m := u) (r := 1)
  rw [mul_comm (pderiv i (monomial u 1)) (X i), h]
  simp only [add_mul, mul_add, add_smul, one_smul]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_natCast]
  ring

abbrev RecursivePiece (R : Type u) [CommRing R] (n d r l : ℕ) :=
  coefficientSpace R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)

def logJacobianGenerator (f : MvPolynomial (Fin (n + 2)) R) (i : Fin (n + 2)) :=
  X i * pderiv i f

abbrev RecursiveSplittings (f : MvPolynomial (Fin (n + 2)) R) (d r : ℕ) :=
  (l : ℕ) → RemainderSplitting (logJacobianGenerator f) d ((d * l + r : ℕ) : ℤ)

/-- One reduction step is affine in the exponent parameters. -/
def recursiveLowerPolynomial {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l : ℕ) :
    RecursivePiece R n d r (l + 1) →ₗ[R] MvPolynomial (Fin (n + 2)) R :=
  ∑ i, (((c i + 1) • LinearMap.id +
    (LinearMap.mulLeft R (X i)).comp (pderiv i).toLinearMap).comp
      ((coefficientSpace R (Fin (n + 2))
        (((d * (l + 1) + r : ℕ) : ℤ) - (d : ℤ))).subtype.comp ((s (l + 1)).coeff i)))

theorem recursiveLowerPolynomial_homogeneous {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l : ℕ)
    (h : RecursivePiece R n d r (l + 1)) :
    recursiveLowerPolynomial s c l h ∈ coefficientSpace R (Fin (n + 2))
      ((d * l + r : ℕ) : ℤ) := by
  classical
  simp only [recursiveLowerPolynomial, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change (∑ i, ((c i + 1) • ((s (l + 1)).coeff i h).val +
    X i * pderiv i ((s (l + 1)).coeff i h).val)) ∈
      coefficientSpace R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)
  apply Submodule.sum_mem
  intro i hi
  have hg := ((s (l + 1)).coeff i h).property
  have he : (((d * (l + 1) + r : ℕ) : ℤ) - (d : ℤ)) =
      ((d * l + r : ℕ) : ℤ) := by push_cast; ring
  have hg' : ((s (l + 1)).coeff i h).val ∈
      coefficientSpace R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ) := by
    simpa only [he] using hg
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ hg'
  · change (X i * pderiv i ((s (l + 1)).coeff i h).val).IsWeightedHomogeneous
      (1 : Fin (n + 2) → ℤ) _
    have hp := (isWeightedHomogeneous_X (R := R) (1 : Fin (n + 2) → ℤ) i).mul
      (pderiv_weighted_homogeneous R hg' i)
    simpa using hp

def recursiveLower {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l : ℕ) :
    RecursivePiece R n d r (l + 1) →ₗ[R] RecursivePiece R n d r l :=
  (recursiveLowerPolynomial s c l).codRestrict _ (recursiveLowerPolynomial_homogeneous s c l)

/-- Successive lowerings followed by the remainder projection in the output degree. -/
def recursiveBlock {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l j : ℕ) :
    RecursivePiece R n d r l →ₗ[R] RecursivePiece R n d r j := by
  induction l generalizing j with
  | zero =>
      by_cases hj : j = 0
      · subst j
        exact (s 0).remainder
      · exact 0
  | succ l ih =>
      by_cases hj : j = l + 1
      · subst j
        exact (s (l + 1)).remainder
      · exact (ih j).comp (recursiveLower s c l)

theorem recursiveBlock_diagonal {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l : ℕ) :
    recursiveBlock s c l l = (s l).remainder := by
  cases l <;> simp [recursiveBlock]

theorem recursiveBlock_above {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l j : ℕ) (h : l < j) :
    recursiveBlock s c l j = 0 := by
  induction l with
  | zero => simp [recursiveBlock, Nat.ne_of_gt h]
  | succ l ih =>
      have hj : j ≠ l + 1 := by omega
      have he : recursiveBlock s c (l + 1) j =
          (recursiveBlock s c l j).comp (recursiveLower s c l) := by
        simp [recursiveBlock, hj]
      rw [he, ih (by omega)]
      rfl

theorem recursiveBlock_step {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l j : ℕ) (h : j ≤ l) :
    recursiveBlock s c (l + 1) j = (recursiveBlock s c l j).comp (recursiveLower s c l) := by
  have hj : j ≠ l + 1 := by omega
  simp [recursiveBlock, hj]

theorem recursive_monomials_finite (σ : Type*) [Finite σ] (q : ℕ) :
    Finite (degreeMonomials σ (q : ℤ)) := by
  let : Finite {a : σ →₀ ℕ // a.degree = q} :=
    (Finsupp.finite_of_degree_eq (σ := σ) q).to_subtype
  exact Finite.of_injective
    (fun a : degreeMonomials σ (q : ℤ) =>
      (⟨a.val, by
        have ha := a.property
        rw [recursive_weight_eq_degree] at ha
        exact_mod_cast ha⟩ : {a : σ →₀ ℕ // a.degree = q}))
    (by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : {a : σ →₀ ℕ // a.degree = q} => z.val) hab))

private theorem recursive_totalDegree_X_le {R : Type*} [CommRing R]
    {σ : Type*} (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := h
    have hz : (X i : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
    simp [hz]
  | inr h =>
    let := h
    simp

private theorem recursive_matrix_product_degree
    {R : Type*} [CommRing R] {σ α β γ : Type*} [Fintype β]
    (A : Matrix α β (MvPolynomial σ R)) (D : Matrix β γ (MvPolynomial σ R))
    (a b : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ a)
    (hD : ∀ i j, (D i j).totalDegree ≤ b) :
    ∀ i j, ((A * D) i j).totalDegree ≤ a + b := by
  classical
  intro i j
  apply totalDegree_finsetSum_le
  intro k hk
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hA i k) (hD k j))

private theorem recursive_matrix_product_eval
    {R : Type*} [CommRing R] {σ α β γ : Type*} [Fintype β]
    {M N O : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
    [Module R M] [Module R N] [Module R O]
    (BM : Basis γ R M) (BN : Basis β R N) (BO : Basis α R O)
    (f : N →ₗ[R] O) (g : M →ₗ[R] N)
    (A : Matrix α β (MvPolynomial σ R)) (D : Matrix β γ (MvPolynomial σ R))
    (c : σ → R)
    (hA : ∀ i j, BO.repr (f (BN j)) i = eval c (A i j))
    (hD : ∀ i j, BN.repr (g (BM j)) i = eval c (D i j)) :
    ∀ i j, BO.repr (f (g (BM j))) i = eval c ((A * D) i j) := by
  intro i j
  rw [← BN.sum_repr (g (BM j))]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Matrix.mul_apply, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hA, hD]
  exact mul_comm _ _


private def recursiveLowerCoefficient {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (l : ℕ) (i : Fin (n + 2)) :
    RecursivePiece R n d r (l + 1) →ₗ[R] RecursivePiece R n d r l :=
  (((coefficientSpace R (Fin (n + 2))
      (((d * (l + 1) + r : ℕ) : ℤ) - (d : ℤ))).subtype).comp
      ((s (l + 1)).coeff i)).codRestrict _ (by
    intro h
    have he : (((d * (l + 1) + r : ℕ) : ℤ) - (d : ℤ)) =
        ((d * l + r : ℕ) : ℤ) := by push_cast; ring
    change ((s (l + 1)).coeff i h).val ∈
      coefficientSpace R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)
    rw [← he]
    exact ((s (l + 1)).coeff i h).property)

private theorem recursiveLower_affine {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l : ℕ)
    (h : RecursivePiece R n d r (l + 1)) :
    recursiveLower s c l h = recursiveLower s (fun _ => 0) l h +
      ∑ i, c i • recursiveLowerCoefficient s l i h := by
  classical
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    recursiveLower, LinearMap.codRestrict_apply, recursiveLowerPolynomial,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, recursiveLowerCoefficient]
  change (∑ i, ((c i + 1) • ((s (l + 1)).coeff i h).val +
      X i * pderiv i ((s (l + 1)).coeff i h).val)) =
    (∑ i, ((0 + 1 : R) • ((s (l + 1)).coeff i h).val +
      X i * pderiv i ((s (l + 1)).coeff i h).val)) +
      ∑ i, c i • ((s (l + 1)).coeff i h).val
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [add_smul, zero_add, one_smul]
  abel

private theorem recursiveLower_matrixPolynomial
    {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (l : ℕ) :
    ∃ Q : Matrix
      (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ))
      (degreeMonomials (Fin (n + 2)) ((d * (l + 1) + r : ℕ) : ℤ))
      (MvPolynomial (Fin (n + 2)) R),
      (∀ b a, (Q b a).totalDegree ≤ 1) ∧
      ∀ c b a,
        (homogeneousMonomialBasis R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)).repr
          (recursiveLower s c l
            (homogeneousMonomialBasis R (Fin (n + 2))
              ((d * (l + 1) + r : ℕ) : ℤ) a)) b = eval c (Q b a) := by
  classical
  let B := homogeneousMonomialBasis R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)
  let D := homogeneousMonomialBasis R (Fin (n + 2)) ((d * (l + 1) + r : ℕ) : ℤ)
  let Q := fun b a => C (B.repr (recursiveLower s (fun _ => 0) l (D a)) b) +
    ∑ i, X i * C (B.repr (recursiveLowerCoefficient s l i (D a)) b)
  refine ⟨Q, ?_, ?_⟩
  · intro b a
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply totalDegree_finsetSum_le
      intro i hi
      exact (totalDegree_mul _ _).trans (by
        simpa only [totalDegree_C, Nat.add_zero] using
          (recursive_totalDegree_X_le (R := R) i))
  · intro c b a
    rw [recursiveLower_affine]
    simp [Q, B, D, map_sum]

theorem recursiveBlock_matrixPolynomial
    {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (l j : ℕ) :
    ∃ P : Matrix
      (degreeMonomials (Fin (n + 2)) ((d * j + r : ℕ) : ℤ))
      (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ))
      (MvPolynomial (Fin (n + 2)) R),
      (∀ b a, (P b a).totalDegree ≤ l - j) ∧
      ∀ c b a,
        (homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)).repr
          (recursiveBlock s c l j
            (homogeneousMonomialBasis R (Fin (n + 2))
              ((d * l + r : ℕ) : ℤ) a)) b = eval c (P b a) := by
  classical
  induction l generalizing j with
  | zero =>
    cases j with
    | zero =>
      refine ⟨fun b a => C ((homogeneousMonomialBasis R (Fin (n + 2))
        ((d * 0 + r : ℕ) : ℤ)).repr ((s 0).remainder
          (homogeneousMonomialBasis R (Fin (n + 2))
            ((d * 0 + r : ℕ) : ℤ) a)) b), ?_, ?_⟩
      · simp
      · intro c b a
        simp [recursiveBlock_diagonal]
    | succ j =>
      refine ⟨0, ?_, ?_⟩
      · simp
      · intro c b a
        rw [recursiveBlock_above s c 0 (j + 1) (by omega)]
        simp
  | succ l ih =>
    by_cases hj : j = l + 1
    · subst j
      refine ⟨fun b a => C ((homogeneousMonomialBasis R (Fin (n + 2))
        ((d * (l + 1) + r : ℕ) : ℤ)).repr ((s (l + 1)).remainder
          (homogeneousMonomialBasis R (Fin (n + 2))
            ((d * (l + 1) + r : ℕ) : ℤ) a)) b), ?_, ?_⟩
      · simp
      · intro c b a
        simp [recursiveBlock_diagonal]
    · by_cases hjl : j ≤ l
      · let : Finite (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)) :=
          recursive_monomials_finite _ _
        let : Fintype (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)) :=
          Fintype.ofFinite _
        obtain ⟨A, hA, hAe⟩ := ih j
        obtain ⟨Q, hQ, hQe⟩ := recursiveLower_matrixPolynomial s l
        refine ⟨A * Q, ?_, ?_⟩
        · intro b a
          have hdeg := recursive_matrix_product_degree A Q (l - j) 1 hA hQ b a
          exact hdeg.trans (by omega)
        · intro c b a
          rw [recursiveBlock_step s c l j hjl, LinearMap.comp_apply]
          exact recursive_matrix_product_eval
            (homogeneousMonomialBasis R (Fin (n + 2)) ((d * (l + 1) + r : ℕ) : ℤ))
            (homogeneousMonomialBasis R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ))
            (homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ))
            (recursiveBlock s c l j) (recursiveLower s c l) A Q c (hAe c) (hQe c) b a
      · refine ⟨0, ?_, ?_⟩
        · simp
        · intro c b a
          rw [recursiveBlock_above s c (l + 1) j (by omega)]
          simp

/-- Each matrix entry is one polynomial, uniformly for all exponent parameters. -/
theorem recursiveBlock_polynomial {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (l j : ℕ)
    (a : degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ))
    (b : degreeMonomials (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)) :
    ∃ P : MvPolynomial (Fin (n + 2)) R, P.totalDegree ≤ l - j ∧
      ∀ c : Fin (n + 2) → R,
        (homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)).repr
          (recursiveBlock s c l j (homogeneousMonomial R (Fin (n + 2)) _ a)) b = eval c P := by
  obtain ⟨P, hP, hPe⟩ := recursiveBlock_matrixPolynomial s l j
  exact ⟨P b a, hP b a, by simpa only [homogeneousMonomialBasis_apply] using
    (fun c => hPe c b a)⟩

def recursiveShift (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d) (i : ℕ) :
    RecursivePiece R n d r i →ₗ[R] RecursivePiece R n d r (i + 1) := by
  refine ((LinearMap.mulLeft R (monomial v 1)).comp
    (coefficientSpace R (Fin (n + 2)) ((d * i + r : ℕ) : ℤ)).subtype).codRestrict _ ?_
  intro a
  change (monomial v 1 * a.val).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) _
  have hh := (recursive_monomial_homogeneous (R := R) v).mul a.property
  convert hh using 1
  rw [hv]
  push_cast
  ring

theorem recursiveShift_val (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d) (i : ℕ)
    (a : RecursivePiece R n d r i) :
    (recursiveShift (r := r) v hv i a).val = monomial v 1 * a.val := by
  rfl

abbrev RecursiveComplement {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (i : ℕ) := LinearMap.range (s i).remainder

theorem recursiveBlock_mem_range {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l j : ℕ)
    (h : RecursivePiece R n d r l) :
    recursiveBlock s c l j h ∈ RecursiveComplement s j := by
  induction l with
  | zero =>
      by_cases hj : j = 0
      · subst j
        rw [recursiveBlock_diagonal]
        exact ⟨h, rfl⟩
      · rw [recursiveBlock_above s c 0 j (by omega)]
        exact Submodule.zero_mem _
  | succ l ih =>
      rcases lt_trichotomy j (l + 1) with hj | hj | hj
      · rw [recursiveBlock_step s c l j (by omega), LinearMap.comp_apply]
        exact ih _
      · subst j
        rw [recursiveBlock_diagonal]
        exact ⟨h, rfl⟩
      · rw [recursiveBlock_above s c (l + 1) j hj]
        exact Submodule.zero_mem _

theorem recursiveBlock_remainder {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (c : Fin (n + 2) → R) (l j : ℕ)
    (h : RecursivePiece R n d r l) :
    (s j).remainder (recursiveBlock s c l j h) = recursiveBlock s c l j h := by
  obtain ⟨h', hh'⟩ := recursiveBlock_mem_range s c l j h
  rw [← hh']
  exact (s j).idempotent h'

def recursiveReduction {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (c : Fin (n + 2) → R) (L : ℕ) :
    ((i : Fin (L + 1)) → RecursiveComplement s i.val) →ₗ[R]
      ((j : Fin (L + 1)) → RecursiveComplement s j.val) := by
  classical
  refine LinearMap.pi fun j =>
    (∑ i : Fin (L + 1), (recursiveBlock s c (i.val + 1) j.val).comp
      ((recursiveShift v hv i.val).comp
        ((RecursiveComplement s i.val).subtype.comp (LinearMap.proj i)))).codRestrict _ ?_
  intro a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  change (∑ i : Fin (L + 1), recursiveBlock s c (i.val + 1) j.val
    (recursiveShift v hv i.val (a i).val)) ∈ RecursiveComplement s j.val
  exact Submodule.sum_mem _ fun i _ => recursiveBlock_mem_range s c _ _ _

theorem recursiveReduction_apply {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (c : Fin (n + 2) → R) (L : ℕ)
    (a : (i : Fin (L + 1)) → RecursiveComplement s i.val) (j : Fin (L + 1)) :
    (recursiveReduction s v hv c L a j).val =
      ∑ i : Fin (L + 1), recursiveBlock s c (i.val + 1) j.val
        (recursiveShift v hv i.val (a i).val) := by
  simp [recursiveReduction]

theorem recursiveBlock_polynomial_apply {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (l j : ℕ)
    (h : RecursivePiece R n d r l)
    (b : degreeMonomials (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)) :
    ∃ P : MvPolynomial (Fin (n + 2)) R, P.totalDegree ≤ l - j ∧
      ∀ c : Fin (n + 2) → R,
        (homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)).repr
          (recursiveBlock s c l j h) b = eval c P := by
  classical
  let : Finite (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)) :=
    recursive_monomials_finite _ _
  let : Fintype (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)) :=
    Fintype.ofFinite _
  let B := homogeneousMonomialBasis R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)
  let D := homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)
  obtain ⟨P, hP, hPe⟩ := recursiveBlock_matrixPolynomial s l j
  refine ⟨∑ a, C (B.repr h a) * P b a, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro a ha
    exact (totalDegree_mul _ _).trans (by simpa using hP b a)
  · intro c
    change D.repr (recursiveBlock s c l j h) b = _
    calc
      D.repr (recursiveBlock s c l j h) b =
          ∑ a, B.repr h a * D.repr (recursiveBlock s c l j (B a)) b := by
        conv_lhs => rw [← B.sum_repr h]
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          smul_eq_mul]
      _ = eval c (∑ a, C (B.repr h a) * P b a) := by
        simp only [map_sum, map_mul, eval_C]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hPe]

/-- The matrix's first subdiagonal is constant; entries below it vanish. -/
theorem recursiveReduction_block_polynomial {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (i j : ℕ) (a : RecursiveComplement s i)
    (b : degreeMonomials (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)) :
    ∃ P : MvPolynomial (Fin (n + 2)) R,
      P.totalDegree ≤ i + 1 - j ∧ (i + 1 < j → P = 0) ∧
      ∀ c : Fin (n + 2) → R,
        (homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)).repr
          (recursiveBlock s c (i + 1) j (recursiveShift v hv i a.val)) b = eval c P := by
  by_cases hij : i + 1 < j
  · refine ⟨0, by simp, fun _ => rfl, ?_⟩
    intro c
    rw [recursiveBlock_above s c (i + 1) j hij]
    simp
  · obtain ⟨P, hP, hPe⟩ := recursiveBlock_polynomial_apply s (i + 1) j
      (recursiveShift v hv i a.val) b
    exact ⟨P, hP, fun h => (hij h).elim, hPe⟩

private theorem recursive_polynomial_functional
    {R : Type*} [CommRing R] {sigma alpha beta : Type*}
    [Finite alpha] [Finite beta]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (BM : Basis alpha R M) (BN : Basis beta R N)
    (T : (sigma → R) → M →ₗ[R] N)
    (P : Matrix beta alpha (MvPolynomial sigma R)) (D : ℕ)
    (hdeg : ∀ b a, (P b a).totalDegree ≤ D)
    (heval : ∀ c b a, BN.repr (T c (BM a)) b = eval c (P b a))
    (h : M) (phi : N →ₗ[R] R) :
    ∃ Q : MvPolynomial sigma R, Q.totalDegree ≤ D ∧
      ∀ c, phi (T c h) = eval c Q := by
  classical
  let : Fintype alpha := Fintype.ofFinite _
  let : Fintype beta := Fintype.ofFinite _
  refine ⟨∑ a, ∑ b, C (BM.repr h a * phi (BN b)) * P b a, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro a ha
    apply totalDegree_finsetSum_le
    intro b hb
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, Nat.zero_add] using hdeg b a)
  · intro c
    conv_lhs => rw [← BM.sum_repr h]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul, eval_C]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← BN.sum_repr (T c (BM a))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [heval]
    ring

private theorem recursiveBlock_polynomial_functional
    {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (l j : ℕ)
    (h : RecursivePiece R n d r l) (phi : RecursivePiece R n d r j →ₗ[R] R) :
    ∃ P : MvPolynomial (Fin (n + 2)) R, P.totalDegree ≤ l - j ∧
      ∀ c, phi (recursiveBlock s c l j h) = eval c P := by
  classical
  let : Finite (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)) :=
    recursive_monomials_finite _ _
  let : Finite (degreeMonomials (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)) :=
    recursive_monomials_finite _ _
  let : Fintype (degreeMonomials (Fin (n + 2)) ((d * l + r : ℕ) : ℤ)) :=
    Fintype.ofFinite _
  let : Fintype (degreeMonomials (Fin (n + 2)) ((d * j + r : ℕ) : ℤ)) :=
    Fintype.ofFinite _
  obtain ⟨P, hP, hPe⟩ := recursiveBlock_matrixPolynomial s l j
  exact recursive_polynomial_functional
    (homogeneousMonomialBasis R (Fin (n + 2)) ((d * l + r : ℕ) : ℤ))
    (homogeneousMonomialBasis R (Fin (n + 2)) ((d * j + r : ℕ) : ℤ))
    (fun c => recursiveBlock s c l j) P (l - j) hP hPe h phi

/-- Any fixed integral basis gives a polynomial matrix of degree at most L+1. -/
theorem recursiveReduction_matrix {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (L : ℕ) {β : Type*} [Fintype β]
    (B : Basis β R ((i : Fin (L + 1)) → RecursiveComplement s i.val)) :
    ∃ P : Matrix β β (MvPolynomial (Fin (n + 2)) R),
      (∀ a b, (P a b).totalDegree ≤ L + 1) ∧
      ∀ c a b, B.repr (recursiveReduction s v hv c L (B b)) a = eval c (P a b) := by
  classical
  let phi (a : β) (j : Fin (L + 1)) : RecursivePiece R n d r j.val →ₗ[R] R :=
    (B.coord a).comp ((LinearMap.single R
      (fun j : Fin (L + 1) => RecursiveComplement s j.val) j).comp
      (s j.val).remainder.rangeRestrict)
  have hex : ∀ (a b : β) (i j : Fin (L + 1)),
      ∃ P : MvPolynomial (Fin (n + 2)) R, P.totalDegree ≤ L + 1 ∧
        ∀ c, phi a j (recursiveBlock s c (i.val + 1) j.val
          (recursiveShift v hv i.val (B b i).val)) = eval c P := by
    intro a b i j
    obtain ⟨P, hP, hPe⟩ := recursiveBlock_polynomial_functional s (i.val + 1) j.val
      (recursiveShift v hv i.val (B b i).val) (phi a j)
    refine ⟨P, hP.trans ?_, hPe⟩
    have hi := i.isLt
    omega
  choose P hP hPe using hex
  refine ⟨fun a b => ∑ j : Fin (L + 1), ∑ i : Fin (L + 1), P a b i j, ?_, ?_⟩
  · intro a b
    apply totalDegree_finsetSum_le
    intro j hj
    apply totalDegree_finsetSum_le
    intro i hi
    exact hP a b i j
  · intro c a b
    have hcomp (j : Fin (L + 1)) :
        recursiveReduction s v hv c L (B b) j =
          ∑ i : Fin (L + 1), (s j.val).remainder.rangeRestrict
            (recursiveBlock s c (i.val + 1) j.val
              (recursiveShift v hv i.val (B b i).val)) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      rw [recursiveReduction_apply]
      apply Finset.sum_congr rfl
      intro i hi
      exact (recursiveBlock_remainder s c (i.val + 1) j.val
        (recursiveShift v hv i.val (B b i).val)).symm
    calc
      B.repr (recursiveReduction s v hv c L (B b)) a =
          ∑ j : Fin (L + 1), (B.coord a) (LinearMap.single R
            (fun j : Fin (L + 1) => RecursiveComplement s j.val) j
            (recursiveReduction s v hv c L (B b) j)) := by
        change (B.coord a) _ = _
        conv_lhs => rw [← Finset.univ_sum_single
          (recursiveReduction s v hv c L (B b))]
        simp only [map_sum, LinearMap.single_apply]
      _ = ∑ j : Fin (L + 1), ∑ i : Fin (L + 1),
          phi a j (recursiveBlock s c (i.val + 1) j.val
            (recursiveShift v hv i.val (B b i).val)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcomp]
        simp only [map_sum, phi, LinearMap.comp_apply]
      _ = eval c (∑ j : Fin (L + 1), ∑ i : Fin (L + 1), P a b i j) := by
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        exact hPe a b i j c

universe v w
theorem recursive_factorial_step {H : Type v} [AddCommMonoid H]
    (m l : ℕ) (hm : 1 ≤ m) (x y z : H)
    (h : (m + l) • x = (m + l) • y + z) :
    (m + (l + 1) - 1).factorial • x =
      (m + (l + 1) - 1).factorial • y + (m + l - 1).factorial • z := by
  have hk : m + l - 1 + 1 = m + l := by omega
  have ht : m + (l + 1) - 1 = m + l := by omega
  have hf : (m + l - 1).factorial * (m + l) = (m + l).factorial := by
    calc
      (m + l - 1).factorial * (m + l) =
          (m + l - 1 + 1) * (m + l - 1).factorial := by rw [hk, mul_comm]
      _ = (m + l - 1 + 1).factorial := (Nat.factorial_succ _).symm
      _ = (m + l).factorial := congrArg Nat.factorial hk
  have hh := congrArg (fun t : H => (m + l - 1).factorial • t) h
  simpa only [smul_add, smul_smul, hf, ht] using hh

theorem recursive_telescope_linear
    {V : ℕ → Type v} [∀ l, AddCommMonoid (V l)] [∀ l, Module R (V l)]
    {H : Type w} [AddCommMonoid H] [Module R H]
    (rem : ∀ l, V l →ₗ[R] V l)
    (lower : ∀ l, V (l + 1) →ₗ[R] V l)
    (block : ∀ l j, V l →ₗ[R] V j)
    (hdiag : ∀ l, block l l = rem l)
    (hstep : ∀ l j, j ≤ l → block (l + 1) j = (block l j).comp (lower l))
    (F : ∀ l, V l →ₗ[R] H)
    (hzero : ∀ h, F 0 h = F 0 (rem 0 h))
    (hrec : ∀ l h, F (l + 1) h = F (l + 1) (rem (l + 1) h) + F l (lower l h))
    (l : ℕ) (h : V l) :
    F l h = ∑ j : Fin (l + 1), F j.val (block l j.val h) := by
  induction l with
  | zero => simpa [hdiag] using hzero h
  | succ l ih =>
      rw [hrec, ih]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hdiag]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hstep l j.val (Nat.le_of_lt_succ j.isLt)]
      rfl

/-- The degree condition makes the product an actual projective numerator. -/
def recursiveNumerator (u : Fin (n + 2) →₀ ℕ) (m : ℕ)
    (hu : u.degree + r + (n + 2) = m * d) (l : ℕ)
    (h : RecursivePiece R n d r l) : complementNumeratorSpace R n d (m + l) := by
  refine ⟨monomial u 1 * h.val, ?_⟩
  change (monomial u 1 * h.val).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) _
  have hdeg : (u.degree : ℤ) + r + (n + 2 : ℕ) = (m : ℤ) * d := by
    exact_mod_cast hu
  have hh := (recursive_monomial_homogeneous (R := R) u).mul h.property
  convert hh using 1
  push_cast at *
  nlinarith

def recursiveNumeratorMap (u : Fin (n + 2) →₀ ℕ) (m : ℕ)
    (hu : u.degree + r + (n + 2) = m * d) (l : ℕ) :
    RecursivePiece R n d r l →ₗ[R] complementNumeratorSpace R n d (m + l) where
  toFun := recursiveNumerator u m hu l
  map_add' a b := by ext; simp [recursiveNumerator, mul_add]
  map_smul' c a := by ext; simp [recursiveNumerator]

theorem recursive_coefficient_eq_zero_of_neg {q : ℤ} (hq : q < 0)
    (h : coefficientSpace R (Fin (n + 2)) q) : h = 0 := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro t
  by_contra ht
  have hne : h.val.coeff t ≠ 0 := by simpa using ht
  have hw := h.property hne
  rw [recursive_weight_eq_degree] at hw
  omega

theorem recursive_remainder_zero_degree {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (hr : r < d) (h : RecursivePiece R n d r 0) :
    (s 0).remainder h = h := by
  apply Subtype.ext
  have he := (s 0).equation h
  have hg (i : Fin (n + 2)) : (s 0).coeff i h = 0 :=
    recursive_coefficient_eq_zero_of_neg (by push_cast; omega) _
  simpa [hg] using he

theorem recursive_jacobian_coefficient_homogeneous
    {f : MvPolynomial (Fin (n + 2)) R} (s : RecursiveSplittings f d r)
    (u : Fin (n + 2) →₀ ℕ) (m : ℕ)
    (hu : u.degree + r + (n + 2) = m * d) (l : ℕ)
    (h : RecursivePiece R n d r (l + 1)) (i : Fin (n + 2)) :
    (monomial u 1 * X i * ((s (l + 1)).coeff i h).val).IsWeightedHomogeneous
      (1 : Fin (n + 2) → ℤ)
      (((m + l : ℕ) : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
  have hdeg : (u.degree : ℤ) + r + (n + 2 : ℕ) = (m : ℤ) * d := by
    exact_mod_cast hu
  have hh := ((recursive_monomial_homogeneous (R := R) u).mul
    (isWeightedHomogeneous_X (R := R) (1 : Fin (n + 2) → ℤ) i)).mul
      ((s (l + 1)).coeff i h).property
  convert hh using 1
  change _ = (u.degree : ℤ) + 1 + _
  push_cast at *
  nlinarith

theorem recursive_divergence_eq
    {f : MvPolynomial (Fin (n + 2)) R} (s : RecursiveSplittings f d r)
    (u : Fin (n + 2) →₀ ℕ) (m : ℕ)
    (hu : u.degree + r + (n + 2) = m * d) (l : ℕ)
    (h : RecursivePiece R n d r (l + 1)) :
    complementNumeratorDivergence R (m + l)
      (fun i => monomial u 1 * X i * ((s (l + 1)).coeff i h).val)
      (recursive_jacobian_coefficient_homogeneous s u m hu l h) =
      recursiveNumerator u m hu l (recursiveLower s (fun i => (u i : R)) l h) := by
  apply Subtype.ext
  change (∑ i, pderiv i (monomial u 1 * X i * ((s (l + 1)).coeff i h).val)) = _
  simp only [recursive_log_divergence_term, recursiveNumerator, recursiveLower,
    LinearMap.codRestrict_apply, recursiveLowerPolynomial, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.subtype_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Finset.mul_sum]

variable (S : Type u) [CommRing S] [Algebra R S]

theorem recursive_reduction_one_step (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d)
    (s : RecursiveSplittings f d r) (u : Fin (n + 2) →₀ ℕ) (m : ℕ)
    (hu : u.degree + r + (n + 2) = m * d) (l : ℕ)
    (h : RecursivePiece R n d r (l + 1)) :
    (m + l) • complementNumeratorClass R S f hf hd (m + (l + 1))
      (recursiveNumerator u m hu (l + 1) h) =
    (m + l) • complementNumeratorClass R S f hf hd (m + (l + 1))
      (recursiveNumerator u m hu (l + 1) ((s (l + 1)).remainder h)) +
    complementNumeratorClass R S f hf hd (m + l)
      (recursiveNumerator u m hu l (recursiveLower s (fun i => (u i : R)) l h)) := by
  have hsum : (recursiveNumerator u m hu (l + 1) ((s (l + 1)).remainder h)).val +
      ∑ i, (monomial u 1 * X i * ((s (l + 1)).coeff i h).val) * pderiv i f =
      (recursiveNumerator u m hu (l + 1) h).val := by
    simpa [recursiveNumerator, logJacobianGenerator, mul_add, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun p => monomial u 1 * p) ((s (l + 1)).equation h)
  have hh := complementNumeratorClass_remainder_reduction R S f hf hd (m + l)
    (recursiveNumerator u m hu (l + 1) h)
    (recursiveNumerator u m hu (l + 1) ((s (l + 1)).remainder h))
    (fun i => monomial u 1 * X i * ((s (l + 1)).coeff i h).val)
    (recursive_jacobian_coefficient_homogeneous s u m hu l h) hsum
  rw [recursive_divergence_eq s u m hu l h] at hh
  exact hh


/-- The recursion preserves the actual de Rham class with its factorial normalization. -/
theorem recursive_reduction_identity (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (hr : r < d)
    (s : RecursiveSplittings f d r) (u : Fin (n + 2) →₀ ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hu : u.degree + r + (n + 2) = m * d) (l : ℕ) (h : RecursivePiece R n d r l) :
    (m + l - 1).factorial • complementNumeratorClass R S f hf hd (m + l)
      (recursiveNumerator u m hu l h) =
    ∑ j : Fin (l + 1), (m + j.val - 1).factorial •
      complementNumeratorClass R S f hf hd (m + j.val)
        (recursiveNumerator u m hu j.val (recursiveBlock s (fun i => (u i : R)) l j.val h)) := by
  let F (j : ℕ) := (m + j - 1).factorial •
    (complementNumeratorClass R S f hf hd (m + j)).comp (recursiveNumeratorMap u m hu j)
  have hz (h : RecursivePiece R n d r 0) : F 0 h = F 0 ((s 0).remainder h) := by
    rw [recursive_remainder_zero_degree s hr h]
  have hs (j : ℕ) (h : RecursivePiece R n d r (j + 1)) :
      F (j + 1) h = F (j + 1) ((s (j + 1)).remainder h) +
        F j (recursiveLower s (fun i => (u i : R)) j h) := by
    exact recursive_factorial_step m j hm _ _ _
      (recursive_reduction_one_step S f hf hd s u m hu j h)
  exact recursive_telescope_linear (fun j => (s j).remainder)
    (recursiveLower s (fun i => (u i : R)))
    (recursiveBlock s (fun i => (u i : R)))
    (recursiveBlock_diagonal s (fun i => (u i : R)))
    (recursiveBlock_step s (fun i => (u i : R))) F hz hs l h

/-- Proposition 1.18 in projective dimension n+1, allowing the shifted grading. -/
theorem recursiveReduction_class (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (hr : r < d)
    (s : RecursiveSplittings f d r) (L : ℕ) (htop : (s (L + 1)).remainder = 0)
    (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (u : Fin (n + 2) →₀ ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hu : u.degree + r + (n + 2) = m * d)
    (a : (i : Fin (L + 1)) → RecursiveComplement s i.val) :
    (∑ i : Fin (L + 1), (m + i.val).factorial •
      complementNumeratorClass R S f hf hd (m + (i.val + 1))
        (recursiveNumerator u m hu (i.val + 1) (recursiveShift v hv i.val (a i).val))) =
    ∑ j : Fin (L + 1), (m + j.val - 1).factorial •
      complementNumeratorClass R S f hf hd (m + j.val)
        (recursiveNumerator u m hu j.val
          (recursiveReduction s v hv (fun i => (u i : R)) L a j).val) := by
  classical
  let F (j : ℕ) := (m + j - 1).factorial •
    (complementNumeratorClass R S f hf hd (m + j)).comp (recursiveNumeratorMap u m hu j)
  have htopblock (i : Fin (L + 1)) :
      recursiveBlock s (fun t => (u t : R)) (i.val + 1) (L + 1) = 0 := by
    rcases lt_or_eq_of_le (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) with hi | hi
    · exact recursiveBlock_above _ _ _ _ hi
    · change i.val + 1 = L + 1 at hi
      rw [hi, recursiveBlock_diagonal, htop]
  have heach (i : Fin (L + 1)) :
      (m + i.val).factorial • complementNumeratorClass R S f hf hd (m + (i.val + 1))
        (recursiveNumerator u m hu (i.val + 1) (recursiveShift v hv i.val (a i).val)) =
      ∑ j : Fin (L + 1), F j.val
        (recursiveBlock s (fun t => (u t : R)) (i.val + 1) j.val
          (recursiveShift v hv i.val (a i).val)) := by
    have hh := recursive_reduction_identity S f hf hd hr s u m hm hu (i.val + 1)
      (recursiveShift v hv i.val (a i).val)
    have he : m + (i.val + 1) - 1 = m + i.val := by omega
    rw [he] at hh
    change _ = ∑ j : Fin (i.val + 1 + 1), F j.val
      (recursiveBlock s (fun t => (u t : R)) (i.val + 1) j.val
        (recursiveShift v hv i.val (a i).val)) at hh
    rw [hh]
    let q (j : ℕ) := F j
      (recursiveBlock s (fun t => (u t : R)) (i.val + 1) j
        (recursiveShift v hv i.val (a i).val))
    change (∑ j : Fin (i.val + 1 + 1), q j.val) = ∑ j : Fin (L + 1), q j.val
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
    have hext : (∑ j ∈ Finset.range (i.val + 1 + 1), q j) =
        ∑ j ∈ Finset.range (L + 1 + 1), q j := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hnot
      have hj' : i.val + 1 < j := by
        simp only [Finset.mem_range] at hnot
        omega
      simp [q, recursiveBlock_above s (fun t => (u t : R)) _ _ hj']
    rw [hext, Finset.sum_range_succ]
    simp [q, htopblock i]
  calc
    _ = ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), F j.val
        (recursiveBlock s (fun t => (u t : R)) (i.val + 1) j.val
          (recursiveShift v hv i.val (a i).val)) := by
            exact Finset.sum_congr rfl (fun i _ => heach i)
    _ = ∑ j : Fin (L + 1), ∑ i : Fin (L + 1), F j.val
        (recursiveBlock s (fun t => (u t : R)) (i.val + 1) j.val
          (recursiveShift v hv i.val (a i).val)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      change (∑ i : Fin (L + 1), F j.val
        (recursiveBlock s (fun t => (u t : R)) (i.val + 1) j.val
          (recursiveShift v hv i.val (a i).val))) =
        F j.val ((recursiveReduction s v hv (fun t => (u t : R)) L a j).val)
      rw [recursiveReduction_apply, map_sum]

private def recursiveDropLastEquiv
    {T : Type*} [CommRing T] {N : ℕ}
    (M : Fin (N + 1) → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module T (M i)]
    [Subsingleton (M (Fin.last N))] :
    ((i : Fin (N + 1)) → M i) ≃ₗ[T] ((i : Fin N) → M i.castSucc) where
  toFun a i := a i.castSucc
  invFun a := Fin.lastCases 0 a
  left_inv a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Subsingleton.elim _ _
    · simp
  right_inv a := by
    funext i
    simp
  map_add' a b := rfl
  map_smul' c a := rfl

/-- Residue nondegeneracy supplies integral complements of the claimed rank and cutoff. -/
theorem witt_recursiveSplittings {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    (f : MvPolynomial (Fin (n + 2)) (WittVector p k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (hr : r < d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ residueIdeal (logJacobianGenerator f)) :
    ∃ s : RecursiveSplittings f d r,
      (s (n + 2)).remainder = 0 ∧
      Module.Free (WittVector p k)
        ((i : Fin (n + 2)) → RecursiveComplement s i.val) ∧
      Module.finrank (WittVector p k)
        ((i : Fin (n + 2)) → RecursiveComplement s i.val) = d ^ (n + 1) ∧
      (d < r + (n + 2) → (s (n + 1)).remainder = 0 ∧
        Module.Free (WittVector p k)
          ((i : Fin (n + 1)) → RecursiveComplement s i.val) ∧
        Module.finrank (WittVector p k)
          ((i : Fin (n + 1)) → RecursiveComplement s i.val) = d ^ (n + 1)) := by
  classical
  have hg : ∀ i, (logJacobianGenerator f i).IsHomogeneous d := by
    intro i
    change (X i * pderiv i f).IsHomogeneous d
    convert (isHomogeneous_X (WittVector p k) i).mul (hf.pderiv (i := i)) using 1
    omega
  choose s hs using fun l : ℕ =>
    remainderSplitting_nonempty (logJacobianGenerator f) d hd hg hpowers
      ((d * l + r : ℕ) : ℤ)
  have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have htop : (s (n + 2)).remainder = 0 := by
    apply remainder_eq_zero_above (logJacobianGenerator f) d hd hg hpowers
    have h : (n + 2) * (d - 1) < d * (n + 2) + r := by nlinarith
    exact_mod_cast h
  obtain ⟨hfree, hrank⟩ :=
    witt_stride_quotient_free_finrank (n := n + 1)
      (logJacobianGenerator f) hd hg hpowers r hr
  let e : ((i : Fin (n + 2)) → RecursiveComplement s i.val) ≃ₗ[WittVector p k]
      ((i : Fin (n + 2)) →
        quotientPiece (Ideal.span (Set.range (logJacobianGenerator f)))
          ((d * i.val + r : ℕ) : ℤ)) :=
    LinearEquiv.piCongrRight fun i => (s i.val).quotientEquiv
  let := hfree
  have hfree' : Module.Free (WittVector p k)
      ((i : Fin (n + 2)) → RecursiveComplement s i.val) :=
    Module.Free.of_equiv e.symm
  have hrank' : Module.finrank (WittVector p k)
      ((i : Fin (n + 2)) → RecursiveComplement s i.val) = d ^ (n + 1) :=
    e.finrank_eq.trans hrank
  refine ⟨s, htop, hfree', hrank', ?_⟩
  intro hshift
  have htop' : (s (n + 1)).remainder = 0 := by
    apply remainder_eq_zero_above (logJacobianGenerator f) d hd hg hpowers
    have h : (n + 2) * (d - 1) < d * (n + 1) + r := by nlinarith
    exact_mod_cast h
  have hz : ∀ a : RecursiveComplement s (n + 1), a = 0 := by
    intro a
    apply Subtype.ext
    rcases a.property with ⟨b, hb⟩
    simpa only [htop', LinearMap.zero_apply, Submodule.coe_zero] using hb.symm
  let : Subsingleton (RecursiveComplement s (Fin.last (n + 1)).val) := by
    simpa only [Fin.val_last] using
      (show Subsingleton (RecursiveComplement s (n + 1)) from
        ⟨fun a b => (hz a).trans (hz b).symm⟩)
  let e' : ((i : Fin (n + 2)) → RecursiveComplement s i.val) ≃ₗ[WittVector p k]
      ((i : Fin (n + 1)) → RecursiveComplement s i.val) :=
    recursiveDropLastEquiv (T := WittVector p k) (N := n + 1)
      (fun i : Fin (n + 2) => RecursiveComplement s i.val)
  let := hfree'
  exact ⟨htop', Module.Free.of_equiv e', e'.finrank_eq.symm.trans hrank'⟩

end Projective.DifferentialForms
