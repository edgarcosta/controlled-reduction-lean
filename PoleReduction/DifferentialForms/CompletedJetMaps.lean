import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Linear maps of adic completions with controlled loss of order

Compatible maps from source order `m+r` to target order `m` induce an actual
base-linear map of adic completions. The order loss is retained in the
coordinate formula and continuity estimate.
-/

noncomputable section

namespace Projective.AdicMaps

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  (I : Ideal A) (M N : Type*) [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N] [Module R M] [Module R N]
  [IsScalarTower R A M] [IsScalarTower R A N]

/-- A compatible family of finite maps with fixed loss of order induces a map
between the actual adic completions. -/
def completedMapOfFinite (r : ℕ)
    (F : ∀ m : ℕ, (M ⧸ (I ^ (m + r) • (⊤ : Submodule A M))) →ₗ[R]
      N ⧸ (I ^ m • (⊤ : Submodule A N)))
    (hF : ∀ {m n : ℕ} (h : m ≤ n),
      ((AdicCompletion.transitionMap I N h).restrictScalars R).comp (F n) =
        (F m).comp ((AdicCompletion.transitionMap I M
          (Nat.add_le_add_right h r)).restrictScalars R)) :
    AdicCompletion I M →ₗ[R] AdicCompletion I N where
  toFun x := ⟨fun m => F m (x.val (m + r)), by
    intro m n h
    have hc := LinearMap.congr_fun (hF h) (x.val (n + r))
    change AdicCompletion.transitionMap I N h (F n (x.val (n + r))) = _
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      x.property (Nat.add_le_add_right h r)] using hc⟩
  map_add' x y := AdicCompletion.ext fun m => (F m).map_add _ _
  map_smul' a x := AdicCompletion.ext fun m => (F m).map_smul a _

variable {R A I M N}
variable (r : ℕ)
  (F : ∀ m : ℕ, (M ⧸ (I ^ (m + r) • (⊤ : Submodule A M))) →ₗ[R]
    N ⧸ (I ^ m • (⊤ : Submodule A N)))
  (hF : ∀ {m n : ℕ} (h : m ≤ n),
    ((AdicCompletion.transitionMap I N h).restrictScalars R).comp (F n) =
      (F m).comp ((AdicCompletion.transitionMap I M
        (Nat.add_le_add_right h r)).restrictScalars R))

/-- The coordinate formula retains the exact loss of order. -/
@[simp]
theorem completedMapOfFinite_eval (m : ℕ) (x : AdicCompletion I M) :
    AdicCompletion.eval I N m (completedMapOfFinite R A I M N r F hF x) =
      F m (AdicCompletion.eval I M (m + r) x) := rfl

/-- The same order estimate holds on the completed modules themselves. -/
theorem completedMapOfFinite_maps_idealPower (hI : I.FG) (m : ℕ)
    (x : AdicCompletion I M)
    (hx : x ∈ I ^ (m + r) • (⊤ : Submodule A (AdicCompletion I M))) :
    completedMapOfFinite R A I M N r F hF x ∈
      I ^ m • (⊤ : Submodule A (AdicCompletion I N)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker] at hx ⊢
  rw [completedMapOfFinite_eval, hx, map_zero]

end Projective.AdicMaps
