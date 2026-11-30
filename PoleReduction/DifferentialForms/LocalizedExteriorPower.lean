import PoleReduction.DifferentialForms.LocalizedAlternating

/-! # Exterior powers commute with localization over an arbitrary commutative ring -/

noncomputable section

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable (S : Submonoid R) [IsLocalization S A]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [Module A N] [IsScalarTower R A N]
variable (f : M →ₗ[R] N) [IsLocalizedModule S f]

local instance (priority := low) localizedExteriorModule (q : ℕ) : Module R (⋀[A]^q N) :=
  Module.compHom _ (algebraMap R A)

local instance localizedExteriorTower (q : ℕ) : IsScalarTower R A (⋀[A]^q N) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The canonical map on exterior powers, with the change of scalar ring explicit. -/
def localizedExteriorMap (q : ℕ) : (⋀[R]^q M) →ₗ[R] (⋀[A]^q N) := by
  letI := localizedExteriorTower R A (N := N) q
  let e : N [⋀^Fin q]→ₗ[R] (⋀[A]^q N) :=
    { toMultilinearMap := (exteriorPower.ιMulti A q (M := N)).toMultilinearMap.restrictScalars R
      map_eq_zero_of_eq' := (exteriorPower.ιMulti A q (M := N)).map_eq_zero_of_eq }
  exact exteriorPower.alternatingMapLinearEquiv (e.compLinearMap f)

@[simp]
theorem localizedExteriorMap_ιMulti (q : ℕ) (v : Fin q → M) :
    localizedExteriorMap R A f q (exteriorPower.ιMulti R q v) =
      exteriorPower.ιMulti A q (fun i => f (v i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

include S in
/-- Exterior powers have the universal property of base change after localization. -/
theorem localizedExterior_isBaseChange (q : ℕ) :
    IsBaseChange A (localizedExteriorMap R A f q) := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
  obtain ⟨G, hG⟩ := exists_localizedAlternating R A S f Q q
    (g.compAlternatingMap (exteriorPower.ιMulti R q))
  refine ⟨exteriorPower.alternatingMapLinearEquiv G, ?_, ?_⟩
  · apply exteriorPower.linearMap_ext
    ext v
    change exteriorPower.alternatingMapLinearEquiv G
        (localizedExteriorMap R A f q (exteriorPower.ιMulti R q v)) =
      g (exteriorPower.ιMulti R q v)
    rw [localizedExteriorMap_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact hG v
  · intro l hl
    apply exteriorPower.linearMap_ext
    apply localizedAlternating_ext R A S f Q
    intro v
    change l (exteriorPower.ιMulti A q (fun i => f (v i))) =
      exteriorPower.alternatingMapLinearEquiv G
        (exteriorPower.ιMulti A q (fun i => f (v i)))
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have h := LinearMap.congr_fun hl (exteriorPower.ιMulti R q v)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      localizedExteriorMap_ιMulti] at h
    exact h.trans (hG v).symm

include S in
/-- The exterior-power restriction is itself a localization of modules, in every degree. -/
theorem localizedExterior_isLocalizedModule (q : ℕ) :
    IsLocalizedModule S (localizedExteriorMap R A f q) :=
  (isLocalizedModule_iff_isBaseChange S A _).mpr (localizedExterior_isBaseChange R A S f q)

end Projective.DifferentialForms
