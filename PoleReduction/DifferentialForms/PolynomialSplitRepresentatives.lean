import PoleReduction.DifferentialForms.PolynomialCoefficientExterior
import PoleReduction.DifferentialForms.PolynomialModuleDifferential
import PoleReduction.DifferentialForms.ExteriorConsIdentities

/-!
# Polynomial exterior splitting on differential representatives

These identities retain the actual original-base coefficient differentials.
They provide the representative calculation used to identify the finite
normal differential in tangential and normal-first coordinates.
-/

noncomputable section

open scoped TensorProduct
open KaehlerDifferential Polynomial

namespace Projective.PolynomialSplitRepresentatives

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

private theorem iota_cons_add (q : ℕ) (v : Fin q → Ω[B[X]⁄R])
    (a b : Ω[B[X]⁄R]) :
    exteriorPower.ιMulti B[X] (q + 1) (Fin.cons (a + b) v) =
      exteriorPower.ιMulti B[X] (q + 1) (Fin.cons a v) +
        exteriorPower.ιMulti B[X] (q + 1) (Fin.cons b v) := by
  simpa only [Matrix.vecCons] using
    (exteriorPower.ιMulti B[X] (q + 1)).map_vecCons_add v a b

private theorem iota_cons_smul (q : ℕ) (v : Fin q → Ω[B[X]⁄R])
    (p : B[X]) (a : Ω[B[X]⁄R]) :
    exteriorPower.ιMulti B[X] (q + 1) (Fin.cons (p • a) v) =
      p • exteriorPower.ιMulti B[X] (q + 1) (Fin.cons a v) := by
  simpa only [Matrix.vecCons] using
    (exteriorPower.ιMulti B[X] (q + 1)).map_vecCons_smul v p a

/-- The actual differential of a monomial has its coefficient and normal parts. -/
theorem D_monomial (n : ℕ) (b : B) :
    D R B[X] (monomial n b) =
      (X ^ n : B[X]) • D R B[X] (C b) +
        monomial (n - 1) (b * n) • D R B[X] X := by
  apply (PolynomialCotangent.equiv R B).injective
  rw [PolynomialCotangent.equiv_D_monomial, map_add, map_smul, map_smul,
    PolynomialCotangent.equiv_D_C, PolynomialCotangent.equiv_D_X]
  simp only [Prod.smul_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    smul_zero, mul_zero, Prod.mk_add_mk, add_zero, zero_add]

/-- Tangential monomial exact wedges differentiate into the two actual
coefficient-form summands. This includes exterior degree zero. -/
theorem tangential_monomial_wedge (q n : ℕ) (b : B) (w : Fin q → B) :
    exteriorPower.ιMulti B[X] (q + 1)
        (Fin.cons (D R B[X] (monomial n b)) (fun i => D R B[X] (C (w i)))) =
      PolynomialCoefficientExterior.tangentialInclusion R B (q + 1)
        ((X ^ n : B[X]) ⊗ₜ[B] exteriorPower.ιMulti B (q + 1)
          (Fin.cons (D R B b) (fun i => D R B (w i)))) +
      PolynomialCoefficientExterior.normalInclusion R B q
        ((monomial (n - 1) (b * n) : B[X]) ⊗ₜ[B]
          exteriorPower.ιMulti B q (fun i => D R B (w i))) := by
  rw [D_monomial, iota_cons_add, iota_cons_smul, iota_cons_smul,
    PolynomialCoefficientExterior.tangentialInclusion_tmul_ιMulti,
    PolynomialCoefficientExterior.normalInclusion_tmul_ιMulti]
  congr 2
  · congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Fin.cons_zero, Fin.cons_succ, map_D, Polynomial.algebraMap_eq]
  · congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Fin.cons_zero, Fin.cons_succ, map_D, Polynomial.algebraMap_eq]

/-- Differentiating a normal-first monomial exact wedge gives the negative
coefficient differential. The apparent second normal term vanishes by
alternation, without an assumption on two in the coefficient ring. -/
theorem normal_monomial_wedge (q n : ℕ) (b : B) (w : Fin q → B) :
    exteriorPower.ιMulti B[X] (q + 2)
        (Fin.cons (D R B[X] (monomial n b))
          (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (w i))))) =
      -PolynomialCoefficientExterior.normalInclusion R B (q + 1)
        ((X ^ n : B[X]) ⊗ₜ[B] exteriorPower.ιMulti B (q + 1)
          (Fin.cons (D R B b) (fun i => D R B (w i)))) := by
  rw [D_monomial, iota_cons_add, iota_cons_smul, iota_cons_smul,
    ExteriorCons.iotaMulti_cons_cons_self, smul_zero, add_zero,
    ExteriorCons.iotaMulti_cons_cons_swap, smul_neg,
    PolynomialCoefficientExterior.normalInclusion_tmul_ιMulti]
  congr 3
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp only [Fin.cons_zero, Fin.cons_succ, map_D, Polynomial.algebraMap_eq]

end Projective.PolynomialSplitRepresentatives
