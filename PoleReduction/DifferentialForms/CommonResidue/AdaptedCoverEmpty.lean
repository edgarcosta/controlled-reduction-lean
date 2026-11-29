import PoleReduction.DifferentialForms.CommonResidue.AdaptedCover

/-! # Mixed reduction on intersections missing the divisor

Every generic form on such an intersection is logarithmic and has zero
residue. Zero primitive and residue numerators give the local reduction.
-/

noncomputable section
open scoped BigOperators

namespace Projective.CommonResidue.AdaptedCover

open FiniteOrderedCech

universe u v w
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

/-- An intersection missing the divisor needs no primitive or residue numerator. -/
theorem mixedDenominatorReduction_of_missesDivisor (hC : C.IsAdapted)
    (σ : NonemptySet ι) (hσ : C.missesDivisor σ) (q : ℕ)
    {J : Type*} [Fintype J] (c : J → R) (s : J → ℕ) (eta : J → C.Int σ (q + 1)) :
    ∃ beta : (j : J) → Fin (s j - 1) → C.Int σ q, ∃ z : J → C.Div σ q,
      beta = 0 ∧ z = 0 ∧ (∀ j k, beta j k ∈ C.pole σ q (k.val + 1)) ∧
      ∃ hlog : (∑ j, (algebraMap R K (c j))⁻¹ • C.toGen σ (q + 1) (eta j)) -
          C.d σ q (∑ j, ∑ k : Fin (s j - 1),
            (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ • C.toGen σ q (beta j k)) ∈
          C.log σ (q + 1),
        C.res σ q ⟨_, hlog⟩ = ∑ j, (algebraMap R K (c j))⁻¹ • C.divToK σ q (z j) := by
  refine ⟨0, 0, rfl, rfl, fun j k => (C.pole σ q (k.val + 1)).zero_mem,
    hC.log_of_missesDivisor σ hσ (q + 1) _, ?_⟩
  rw [hC.res_of_missesDivisor σ hσ]
  simp only [Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]

end Projective.CommonResidue.AdaptedCover
