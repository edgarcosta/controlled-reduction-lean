import PoleReduction.DifferentialForms.CompletedJetMaps

/-!
# Completion equivalences from compatible finite coordinates

The coefficient rings and defining ideals may differ. A compatible family
of base-linear equivalences between the original finite module quotients
gives an actual equivalence of their adic completions. No finiteness or
completeness assumption is needed for this construction. Finite generation
of the ideals is used only to identify the completed ideal-power filtrations.
-/

noncomputable section

namespace Projective.AdicMaps

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  (I : Ideal A) (J : Ideal B)
  (M N : Type*) [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module B N] [Module R M] [Module R N]
  [IsScalarTower R A M] [IsScalarTower R B N]

/-- Compatible finite equivalences give an equivalence of the actual
completions, even when their coefficient rings and ideals differ. -/
def completedEquivOfFinite
    (F : ∀ m : ℕ, (M ⧸ (I ^ m • (⊤ : Submodule A M))) ≃ₗ[R]
      N ⧸ (J ^ m • (⊤ : Submodule B N)))
    (hF : ∀ {m n : ℕ} (h : m ≤ n) (x : M ⧸ (I ^ n • (⊤ : Submodule A M))),
      AdicCompletion.transitionMap J N h (F n x) =
        F m (AdicCompletion.transitionMap I M h x)) :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J N where
  toFun x := ⟨fun m => F m (x.val m), by
    intro m n h
    rw [hF h, x.property h]⟩
  invFun y := ⟨fun m => (F m).symm (y.val m), by
    intro m n h
    apply (F m).injective
    rw [← hF h, LinearEquiv.apply_symm_apply, y.property h,
      LinearEquiv.apply_symm_apply]⟩
  left_inv x := by
    apply AdicCompletion.ext
    intro m
    exact (F m).symm_apply_apply (x.val m)
  right_inv y := by
    apply AdicCompletion.ext
    intro m
    exact (F m).apply_symm_apply (y.val m)
  map_add' x y := by
    apply AdicCompletion.ext
    intro m
    exact (F m).map_add (x.val m) (y.val m)
  map_smul' r x := by
    apply AdicCompletion.ext
    intro m
    exact (F m).map_smul r (x.val m)

variable {R A B I J M N}
  (F : ∀ m : ℕ, (M ⧸ (I ^ m • (⊤ : Submodule A M))) ≃ₗ[R]
    N ⧸ (J ^ m • (⊤ : Submodule B N)))
  (hF : ∀ {m n : ℕ} (h : m ≤ n) (x : M ⧸ (I ^ n • (⊤ : Submodule A M))),
    AdicCompletion.transitionMap J N h (F n x) =
      F m (AdicCompletion.transitionMap I M h x))

/-- Evaluation is exactly the specified finite coordinate equivalence. -/
@[simp]
theorem completedEquivOfFinite_eval (m : ℕ) (x : AdicCompletion I M) :
    AdicCompletion.eval J N m (completedEquivOfFinite R A B I J M N F hF x) =
      F m (AdicCompletion.eval I M m x) := rfl

/-- The inverse has the corresponding finite inverse-coordinate formula. -/
@[simp]
theorem completedEquivOfFinite_symm_eval (m : ℕ) (y : AdicCompletion J N) :
    AdicCompletion.eval I M m
        ((completedEquivOfFinite R A B I J M N F hF).symm y) =
      (F m).symm (AdicCompletion.eval J N m y) := rfl

/-- Matching representatives at every finite order give matching completed
original elements. No map between the original modules is assumed. -/
theorem completedEquivOfFinite_of (x : M) (y : N)
    (hxy : ∀ m, F m ((I ^ m • (⊤ : Submodule A M)).mkQ x) =
      (J ^ m • (⊤ : Submodule B N)).mkQ y) :
    completedEquivOfFinite R A B I J M N F hF (AdicCompletion.of I M x) =
      AdicCompletion.of J N y := by
  apply AdicCompletion.ext
  intro m
  exact hxy m

/-- For finitely generated ideals the equivalence preserves and reflects
every completed ideal-power stage. -/
theorem completedEquivOfFinite_mem_idealPower_iff (hI : I.FG) (hJ : J.FG)
    (m : ℕ) (x : AdicCompletion I M) :
    completedEquivOfFinite R A B I J M N F hF x ∈
        J ^ m • (⊤ : Submodule B (AdicCompletion J N)) ↔
      x ∈ I ^ m • (⊤ : Submodule A (AdicCompletion I M)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hJ,
    AdicCompletion.pow_smul_top_eq_ker_eval hI,
    LinearMap.mem_ker, LinearMap.mem_ker, completedEquivOfFinite_eval]
  exact (F m).map_eq_zero_iff

end Projective.AdicMaps
