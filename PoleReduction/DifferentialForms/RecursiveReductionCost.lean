import PoleReduction.Arithmetic.CountedRing
import PoleReduction.DifferentialForms.RecursiveNondegenerateReduction
import PoleReduction.DifferentialForms.KoszulResidueDimensions
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open MvPolynomial Module
open scoped BigOperators

namespace Projective.OperationCount
open Projective.DifferentialForms Projective.Koszul

universe u
variable {R : Type u} [CommRing R] {n d r : ℕ}

private theorem affine_substitution_degree {σ : Type*} (P : MvPolynomial σ R)
    (c w : σ → R) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (c i) + Polynomial.X * Polynomial.C (w i)) P).natDegree ≤
        P.totalDegree := by
  classical
  have hlin (i : σ) :
      (Polynomial.C (c i) + Polynomial.X * Polynomial.C (w i)).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_mul_C_le _ _).trans Polynomial.natDegree_X_le)
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply le_trans _ (MvPolynomial.le_totalDegree hu)
  change (∏ i ∈ u.support,
      (Polynomial.C (c i) + Polynomial.X * Polynomial.C (w i)) ^ u i).natDegree ≤
    ∑ i ∈ u.support, u i
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le (u i) (hlin i)

private theorem affine_substitution_eval {σ : Type*} (P : MvPolynomial σ R)
    (c w : σ → R) (x : R) :
    Polynomial.eval x (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (c i) + Polynomial.X * Polynomial.C (w i)) P) =
      MvPolynomial.eval (fun i => c i + x * w i) P := by
  change (Polynomial.evalRingHom x) (MvPolynomial.eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  have h : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id R := by
    ext a
    simp [Polynomial.coe_evalRingHom]
  rw [h]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  rfl

theorem recursive_line_coefficients {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (L slen : ℕ)
    (b : Basis (Fin slen) R ((i : Fin (L + 1)) → RecursiveComplement s i.val))
    (c w : Fin (n + 2) → R) :
    ∃ C : Fin (L + 2) → Matrix (Fin slen) (Fin slen) R,
      ∀ x : R, polynomialMatrix C x =
        LinearMap.toMatrix b b (recursiveReduction s v hv (fun i => c i + x * w i) L) :=
  by
    classical
    obtain ⟨P, hdeg, hP⟩ := recursiveReduction_matrix s v hv L b
    let Q (i j : Fin slen) : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C
      (fun z => Polynomial.C (c z) + Polynomial.X * Polynomial.C (w z)) (P i j)
    refine ⟨fun k i j => (Q i j).coeff k.val, ?_⟩
    intro x
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (∑ k : Fin (L + 2), (Q i j).coeff k.val * x ^ k.val) =
      b.repr (recursiveReduction s v hv (fun z => c z + x * w z) L (b j)) i
    rw [hP]
    have hQ : (Q i j).natDegree < L + 2 :=
      lt_of_le_of_lt ((affine_substitution_degree (P i j) c w).trans (hdeg i j))
        (by omega)
    exact (Fin.sum_univ_eq_sum_range
      (fun k => (Q i j).coeff k * x ^ k) (L + 2)).trans
        ((Polynomial.eval_eq_sum_range' hQ x).symm.trans
          (affine_substitution_eval (P i j) c w x))

theorem counted_recursive_step {f : MvPolynomial (Fin (n + 2)) R}
    (s : RecursiveSplittings f d r) (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
    (L slen : ℕ)
    (b : Basis (Fin slen) R ((i : Fin (L + 1)) → RecursiveComplement s i.val))
    (c w : Fin (n + 2) → R) :
    ∃ C : Fin (L + 2) → Matrix (Fin slen) (Fin slen) R,
      ∀ (x : R) (g : (i : Fin (L + 1)) → RecursiveComplement s i.val),
        (polynomialStep C x (fun i => b.repr g i)).value =
          (fun i => b.repr (recursiveReduction s v hv (fun j => c j + x * w j) L g) i) ∧
        (polynomialStep C x (fun i => b.repr g i)).cost =
          2 * (L + 3) * slen ^ 2 := by
  obtain ⟨C, hC⟩ := recursive_line_coefficients s v hv L slen b c w
  refine ⟨C, fun x g => ⟨?_, ?_⟩⟩
  · rw [polynomialStep_value, hC]
    exact LinearMap.toMatrix_mulVec_repr b b _ g
  · exact polynomialStep_cost C x (fun i => b.repr g i)

theorem witt_counted_recursive_model {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    (f : MvPolynomial (Fin (n + 2)) (WittVector p k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (hr : r < d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ residueIdeal (logJacobianGenerator f)) :
    ∃ (s : RecursiveSplittings f d r)
      (b : Basis (Fin (d ^ (n + 1))) (WittVector p k)
        ((i : Fin (n + 2)) → RecursiveComplement s i.val)),
      (s (n + 2)).remainder = 0 ∧
      ∀ (v : Fin (n + 2) →₀ ℕ) (hv : v.degree = d)
        (c w : Fin (n + 2) → WittVector p k),
        ∃ C : Fin (n + 3) → Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) (WittVector p k),
          ∀ (x : WittVector p k) (g : (i : Fin (n + 2)) → RecursiveComplement s i.val),
            (polynomialStep C x (fun i => b.repr g i)).value =
              (fun i => b.repr
                (recursiveReduction s v hv (fun j => c j + x * w j) (n + 1) g) i) ∧
            (polynomialStep C x (fun i => b.repr g i)).cost =
              2 * (n + 4) * d ^ (2 * (n + 1)) := by
  classical
  obtain ⟨s, htop, hfree, hrank, _⟩ := witt_recursiveSplittings f hf hd hr hpowers
  let := hfree
  let (i : Fin (n + 2)) : Module.Finite (WittVector p k) (RecursiveComplement s i.val) :=
    Module.Finite.range (s i.val).remainder
  let b := Module.finBasisOfFinrankEq (WittVector p k)
    ((i : Fin (n + 2)) → RecursiveComplement s i.val) hrank
  refine ⟨s, b, htop, ?_⟩
  intro v hv c w
  obtain ⟨C, hC⟩ := counted_recursive_step s v hv (n + 1) (d ^ (n + 1)) b c w
  refine ⟨C, fun x g => ⟨(hC x g).1, ?_⟩⟩
  rw [(hC x g).2]
  simp only [← pow_mul]
  congr 2
  omega

end Projective.OperationCount
