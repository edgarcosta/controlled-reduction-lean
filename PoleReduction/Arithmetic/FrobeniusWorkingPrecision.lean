import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Lean.Elab.Tactic.Omega

/-!
# The common arithmetic working precision

This file contains Costa's Section 1.5.1 working modulus and its elementary lower bound.
The parameter `n` is one less than the projective dimension. Keeping these declarations
in `Arithmetic` lets numerical certificates use them without importing differential forms.
Their namespace and statements are unchanged from `FrobeniusColumnPrecision`.
-/

namespace Projective.FrobeniusColumn

open scoped BigOperators

private theorem factorialVal_ge_pred {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    s - 1 ≤ padicValNat p (p * s - 1).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : (p * s - 1) / p = s - 1 := by
    simpa using Nat.mul_sub_div 0 p s (Nat.mul_pos hp.pos hs)
  have hval := padicValNat_mul_div_factorial (p := p) (p * s - 1)
  rw [hdiv, padicValNat_factorial_mul] at hval
  omega

/-- For a positive cutoff and basis pole order, the natural-number working-precision
summand is exactly the integer expression in Costa, Section 1.5.1. No subtraction
is clipped: the factorial valuation is at least `k + m - 2`, hence at least `m - 1`. -/
theorem workingPrecision_summand_cast {p k m r : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((r + padicValNat p (p * (k + m - 1) - 1).factorial + 1 - m : ℕ) : ℤ) =
      (r : ℤ) + (padicValNat p (p * (k + m - 1) - 1).factorial : ℤ) - (m : ℤ) + 1 := by
  have hval := factorialVal_ge_pred (s := k + m - 1) hp (by omega)
  omega

/-- The common modulus from Costa, Section 1.5.1, maximized over basis pole orders.
The expression `r m + v + 1 - m` uses natural subtraction only after adding one;
for positive cutoffs, `workingPrecision_summand_cast` identifies it with the integer
`r m + v - m + 1`, with no clipping.
The cutoff determines `s_m = cutoff m + m - 1` and `v = v_p((p * s_m - 1)!)`. -/
def workingPrecision (p n : ℕ) (r cutoff : ℕ → ℕ) : ℕ :=
  (Finset.Icc 1 (n + 1)).sup fun m =>
    r m + padicValNat p (p * (cutoff m + m - 1) - 1).factorial + 1 - m

/-- The common working precision satisfies the required bound for each basis pole order. -/
theorem le_workingPrecision {p n m : ℕ} (r cutoff : ℕ → ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) :
    r m + padicValNat p (p * (cutoff m + m - 1) - 1).factorial + 1 - m ≤
      workingPrecision p n r cutoff := by
  unfold workingPrecision
  exact Finset.le_sup
    (f := fun j : ℕ =>
      r j + padicValNat p (p * (cutoff j + j - 1) - 1).factorial + 1 - j)
    (Finset.mem_Icc.mpr ⟨hm, hmn⟩)

end Projective.FrobeniusColumn
