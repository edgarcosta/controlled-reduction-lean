import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Finite quotients of completed modules

For a finitely generated ideal, evaluation from an adic completion is
surjective and its kernel is exactly the corresponding ideal power times
the completed module. Thus passing to a finite quotient commutes with adic
completion, without a noetherian or finite-module hypothesis.
-/

noncomputable section

namespace Projective

variable (R : Type*) [CommRing R] (I : Ideal R)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Finite quotients of the completion agree with the original finite quotients. -/
def adicCompletionQuotientEquiv (hI : I.FG) (m : ℕ) :
    (AdicCompletion I M ⧸ (I ^ m • ⊤ : Submodule R (AdicCompletion I M))) ≃ₗ[R]
      M ⧸ (I ^ m • ⊤ : Submodule R M) :=
  (Submodule.quotEquivOfEq _ _ (AdicCompletion.pow_smul_top_eq_ker_eval
    (M := M) (n := m) hI)).trans
    ((AdicCompletion.eval I M m).quotKerEquivOfSurjective
      (AdicCompletion.eval_surjective I M m))

@[simp]
theorem adicCompletionQuotientEquiv_mk (hI : I.FG) (m : ℕ) (x : AdicCompletion I M) :
    adicCompletionQuotientEquiv R I M hI m
      ((I ^ m • (⊤ : Submodule R (AdicCompletion I M))).mkQ x) =
      AdicCompletion.eval I M m x := rfl

/-- On original elements the comparison is the original quotient map. -/
@[simp]
theorem adicCompletionQuotientEquiv_mk_of (hI : I.FG) (m : ℕ) (x : M) :
    adicCompletionQuotientEquiv R I M hI m
      ((I ^ m • (⊤ : Submodule R (AdicCompletion I M))).mkQ
        (AdicCompletion.of I M x)) =
      (I ^ m • (⊤ : Submodule R M)).mkQ x := rfl

/-- A completed element has an algebraic representative modulo each fixed
ideal power, before any scalar denominator is introduced. -/
theorem exists_algebraic_lift_mod_idealPower (hI : I.FG) (m : ℕ)
    (x : AdicCompletion I M) :
    ∃ w : M, x - AdicCompletion.of I M w ∈
      I ^ m • (⊤ : Submodule R (AdicCompletion I M)) := by
  obtain ⟨w, hw⟩ := (I ^ m • (⊤ : Submodule R M)).mkQ_surjective
    (AdicCompletion.eval I M m x)
  refine ⟨w, ?_⟩
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker,
    map_sub, AdicCompletion.eval_of, hw, sub_self]

/-- Completion detects congruence of original elements modulo a fixed ideal power. -/
theorem completion_congruent_iff (hI : I.FG) (m : ℕ) (w z : M) :
    AdicCompletion.of I M w - AdicCompletion.of I M z ∈
        I ^ m • (⊤ : Submodule R (AdicCompletion I M)) ↔
      w - z ∈ I ^ m • (⊤ : Submodule R M) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker,
    map_sub, AdicCompletion.eval_of, AdicCompletion.eval_of, ← map_sub]
  exact Submodule.Quotient.mk_eq_zero _

end Projective
