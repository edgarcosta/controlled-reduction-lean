import Mathlib.RingTheory.AdicCompletion.Basic

/-! # Completion of modules with nilpotent ideal action

If one ideal power acts by zero on a module, its adic filtration terminates.
Every Cauchy sequence is eventually constant, so the canonical map to adic
completion is a linear equivalence. No noetherian or finiteness hypothesis is
needed. This statement concerns completion of the module itself.
-/

noncomputable section

namespace Projective

variable (R : Type*) [CommRing R] (I : Ideal R)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- A terminating adic filtration is separated and complete. -/
theorem isAdicComplete_of_pow_smul_eq_bot (n : ℕ)
    (hn : I ^ n • (⊤ : Submodule R M) = ⊥) : IsAdicComplete I M where
  haus' x hx := by
    simpa only [hn, SModEq.bot] using hx n
  prec' f hf := by
    refine ⟨f n, fun m => ?_⟩
    by_cases hmn : m ≤ n
    · exact hf hmn
    · have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmn)
      have he : f n = f m := by
        simpa only [hn, SModEq.bot] using hf hnm
      rw [he]

/-- The canonical map is an equivalence when an ideal power annihilates the module. -/
def nilpotentModuleCompletionEquiv (n : ℕ)
    (hn : I ^ n • (⊤ : Submodule R M) = ⊥) : M ≃ₗ[R] AdicCompletion I M := by
  letI := isAdicComplete_of_pow_smul_eq_bot R I M n hn
  exact AdicCompletion.ofLinearEquiv I M

@[simp]
theorem nilpotentModuleCompletionEquiv_apply (n : ℕ)
    (hn : I ^ n • (⊤ : Submodule R M) = ⊥) (x : M) :
    nilpotentModuleCompletionEquiv R I M n hn x = AdicCompletion.of I M x := rfl

/-- An element-power annihilator gives a terminating principal-ideal filtration. -/
theorem span_singleton_pow_smul_top_eq_bot (f : R) (n : ℕ)
    (hn : ∀ x : M, f ^ n • x = 0) :
    (Ideal.span {f}) ^ n • (⊤ : Submodule R M) = ⊥ := by
  rw [Ideal.span_singleton_pow]
  apply le_antisymm ?_ bot_le
  apply Submodule.smul_le.mpr
  intro r hr x _
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
  change (f ^ n * a) • x = 0
  rw [mul_comm, mul_smul, hn, smul_zero]

/-- Completion along one element is unchanged on a module killed by its power. -/
def principalNilpotentModuleCompletionEquiv (f : R) (n : ℕ)
    (hn : ∀ x : M, f ^ n • x = 0) :
    M ≃ₗ[R] AdicCompletion (Ideal.span {f}) M :=
  nilpotentModuleCompletionEquiv R (Ideal.span {f}) M n
    (span_singleton_pow_smul_top_eq_bot R M f n hn)

@[simp]
theorem principalNilpotentModuleCompletionEquiv_apply (f : R) (n : ℕ)
    (hn : ∀ x : M, f ^ n • x = 0) (x : M) :
    principalNilpotentModuleCompletionEquiv R M f n hn x =
      AdicCompletion.of (Ideal.span {f}) M x := rfl

end Projective
