import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.QuotSMulTop

/-!
# Exterior powers under a scalar quotient

Alternating maps descend across a surjection when they vanish on its kernel
in each argument.  This supplies exterior comparison after reduction by a
scalar, with the receiving quotient-ring scalars explicit, including degree
zero.  No flatness or invertibility assumption is used.
-/

noncomputable section

namespace Projective.QuotientExterior

open scoped Pointwise
open Function

section AlternatingDescent

variable {A M N P : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]
variable (f : M →ₗ[A] N) (hf : Function.Surjective f) {q : Nat}
  (F : M [⋀^Fin q]→ₗ[A] P)
  (hF : ∀ (v : Fin q → M) (i : Fin q), f (v i) = 0 → F v = 0)

include hF in
/-- Kernel vanishing in each argument makes an alternating map independent
of the chosen lifts of its arguments. -/
theorem alternating_congr_of_images (v w : Fin q → M)
    (hvw : ∀ i, f (v i) = f (w i)) : F v = F w := by
  classical
  apply sub_eq_zero.mp
  have h := F.toMultilinearMap.map_sub_map_piecewise v w Finset.univ
  simp only [Finset.piecewise_univ] at h
  change F.toMultilinearMap v - F.toMultilinearMap w = 0
  rw [h]
  apply Finset.sum_eq_zero
  intro i hi
  apply hF _ i
  simp [map_sub, hvw i]

private def descendFun (v : Fin q → N) : P := F (fun i => Function.surjInv hf (v i))

include hF in
private theorem descendFun_of_lift (v : Fin q → N) (w : Fin q → M)
    (hw : ∀ i, f (w i) = v i) : descendFun f hf F v = F w := by
  apply alternating_congr_of_images f F hF
  intro i
  exact (Function.surjInv_eq hf (v i)).trans (hw i).symm

/-- An alternating map with coordinatewise kernel vanishing descends through
a surjective linear map, in every degree. -/
def descendAlternating : N [⋀^Fin q]→ₗ[A] P where
  toFun := descendFun f hf F
  map_update_add' v i x y := by
    classical
    let w : Fin q → M := fun j => Function.surjInv hf (v j)
    let a : M := Function.surjInv hf x
    let b : M := Function.surjInv hf y
    have hw (j) : f (w j) = v j := Function.surjInv_eq hf _
    have ha : f a = x := Function.surjInv_eq hf _
    have hb : f b = y := Function.surjInv_eq hf _
    rw [descendFun_of_lift f hf F hF _ (Function.update w i (a + b))
      (by intro j; by_cases hj : j = i <;> simp [hj, hw, ha, hb]),
      descendFun_of_lift f hf F hF _ (Function.update w i a)
      (by intro j; by_cases hj : j = i <;> simp [hj, hw, ha]),
      descendFun_of_lift f hf F hF _ (Function.update w i b)
      (by intro j; by_cases hj : j = i <;> simp [hj, hw, hb])]
    exact F.map_update_add w i a b
  map_update_smul' v i a x := by
    classical
    let w : Fin q → M := fun j => Function.surjInv hf (v j)
    let b : M := Function.surjInv hf x
    have hw (j) : f (w j) = v j := Function.surjInv_eq hf _
    have hb : f b = x := Function.surjInv_eq hf _
    rw [descendFun_of_lift f hf F hF _ (Function.update w i (a • b))
      (by intro j; by_cases hj : j = i <;> simp [hj, hw, hb]),
      descendFun_of_lift f hf F hF _ (Function.update w i b)
      (by intro j; by_cases hj : j = i <;> simp [hj, hw, hb])]
    exact F.map_update_smul w i a b
  map_eq_zero_of_eq' v i j hij hne :=
    F.map_eq_zero_of_eq _ (congrArg (Function.surjInv hf) hij) hne

@[simp]
theorem descendAlternating_apply (v : Fin q → M) :
    descendAlternating f hf F hF (fun i => f (v i)) = F v :=
  descendFun_of_lift f hf F hF _ _ (fun _ => rfl)

end AlternatingDescent

section ScalarQuotient

variable (A : Type*) [CommRing A] (I : Ideal A)
variable {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N]

local instance exteriorScalarModule (q : Nat) : Module A (⋀[A ⧸ I]^q N) :=
  Module.compHom _ (algebraMap A (A ⧸ I))

local instance exteriorScalarTower (q : Nat) : IsScalarTower A (A ⧸ I) (⋀[A ⧸ I]^q N) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- The actual exterior map with the change of coefficient ring explicit. -/
def exteriorMap (f : M →ₗ[A] N) (q : Nat) : (⋀[A]^q M) →ₗ[A] (⋀[A ⧸ I]^q N) := by
  let F : N [⋀^Fin q]→ₗ[A] (⋀[A ⧸ I]^q N) :=
    { toFun := exteriorPower.ιMulti (A ⧸ I) q
      map_update_add' v i x y := (exteriorPower.ιMulti (A ⧸ I) q).map_update_add v i x y
      map_update_smul' v i a x := by
        change exteriorPower.ιMulti (A ⧸ I) q (Function.update v i (a • x)) =
          (algebraMap A (A ⧸ I) a) •
            exteriorPower.ιMulti (A ⧸ I) q (Function.update v i x)
        rw [← IsScalarTower.algebraMap_smul (A ⧸ I) a x]
        exact (exteriorPower.ιMulti (A ⧸ I) q).map_update_smul v i _ x
      map_eq_zero_of_eq' := (exteriorPower.ιMulti (A ⧸ I) q).map_eq_zero_of_eq }
  exact exteriorPower.alternatingMapLinearEquiv
    (F.compLinearMap f)

@[simp]
theorem exteriorMap_ιMulti (f : M →ₗ[A] N) (q : Nat) (v : Fin q → M) :
    exteriorMap A I f q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti (A ⧸ I) q (fun i => f (v i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem restricted_exterior_ext {P : Type*} [AddCommGroup P] [Module A P]
    (q : Nat) (F G : (⋀[A ⧸ I]^q N) →ₗ[A] P)
    (h : ∀ v, F (exteriorPower.ιMulti (A ⧸ I) q v) =
      G (exteriorPower.ιMulti (A ⧸ I) q v)) : F = G := by
  apply LinearMap.ext
  intro w
  have hw : w ∈ Submodule.span (A ⧸ I)
      (Set.range (exteriorPower.ιMulti (A ⧸ I) q (M := N))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨v, rfl⟩ := hw; exact h v
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul b w _ hw =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change F (a • w) = G (a • w)
    rw [map_smul, map_smul, hw]

/-- Reduction by a scalar carries the original exterior map to the finite quotients. -/
def comparison (r : A) (f : M →ₗ[A] N) (q : Nat) :
    QuotSMulTop r (⋀[A]^q M) →ₗ[A] QuotSMulTop r (⋀[A ⧸ I]^q N) :=
  QuotSMulTop.map r (exteriorMap A I f q)

@[simp]
theorem comparison_mk (r : A) (f : M →ₗ[A] N) (q : Nat) (w : ⋀[A]^q M) :
    comparison A I r f q (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (exteriorMap A I f q w) := rfl

private theorem quotientExterior_torsion (r : A) (hI : I ≤ Ideal.span {r}) (q : Nat) :
    Module.IsTorsionBySet A (QuotSMulTop r (⋀[A]^q M)) I := by
  apply (Module.isTorsionBySet_iff_subset_annihilator A _).mpr
  exact hI.trans ((Ideal.span_singleton_le_iff_mem _).mpr (QuotSMulTop.mem_annihilator _ r))

private def quotientWedge (r : A) (q : Nat) :
    M [⋀^Fin q]→ₗ[A] QuotSMulTop r (⋀[A]^q M) :=
  (r • (⊤ : Submodule A (⋀[A]^q M))).mkQ.compAlternatingMap (exteriorPower.ιMulti A q)

private theorem quotientWedge_kernel (r : A) (f : M →ₗ[A] N)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat)
    (v : Fin q → M) (i : Fin q) (hi : f (v i) = 0) : quotientWedge A r q v = 0 := by
  classical
  have hv : v i ∈ r • (⊤ : Submodule A M) := hker hi
  rw [Submodule.mem_smul_pointwise_iff_exists] at hv
  obtain ⟨w, _, hw⟩ := hv
  have he : v = Function.update v i (r • w) := by rw [hw]; simp
  rw [he, (quotientWedge A r q).map_update_smul]
  exact Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator _ r) _

private def extendAlternatingScalars {P : Type*} [AddCommGroup P] [Module A P]
    [Module (A ⧸ I) P] [IsScalarTower A (A ⧸ I) P] {q : Nat}
    (F : N [⋀^Fin q]→ₗ[A] P) : N [⋀^Fin q]→ₗ[A ⧸ I] P where
  toFun := F
  map_update_add' v i x y := F.map_update_add v i x y
  map_update_smul' v i b x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    simpa only [← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]
      using F.map_update_smul v i a x
  map_eq_zero_of_eq' := F.map_eq_zero_of_eq

/-- The inverse exterior map before quotienting its source.  The quotient-ring
action on its target is supplied by the proved annihilation of the equation ideal. -/
def inverseBeforeQuotient (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) :
    (⋀[A ⧸ I]^q N) →ₗ[A] QuotSMulTop r (⋀[A]^q M) := by
  let h := quotientExterior_torsion A I (M := M) r hI q
  letI := h.module
  letI : IsScalarTower A (A ⧸ I) (QuotSMulTop r (⋀[A]^q M)) := h.isScalarTower
  let F := descendAlternating f hf (quotientWedge A r q) (quotientWedge_kernel A r f hker q)
  let G := exteriorPower.alternatingMapLinearEquiv (extendAlternatingScalars A I F)
  exact
    { toFun := G
      map_add' := G.map_add
      map_smul' := fun a w => by
        change G ((Ideal.Quotient.mk I a) • w) = a • G w
        rw [map_smul]
        rfl }

@[simp]
theorem inverseBeforeQuotient_ιMulti (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) (v : Fin q → M) :
    inverseBeforeQuotient A I r hI f hf hker q
      (exteriorPower.ιMulti (A ⧸ I) q (fun i => f (v i))) =
      Submodule.Quotient.mk (exteriorPower.ιMulti A q v) := by
  simp only [inverseBeforeQuotient, LinearMap.coe_mk, AddHom.coe_mk,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact descendAlternating_apply f hf (quotientWedge A r q) (quotientWedge_kernel A r f hker q) v

/-- The descended inverse on finite exterior quotients. -/
def inverse (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) :
    QuotSMulTop r (⋀[A ⧸ I]^q N) →ₗ[A] QuotSMulTop r (⋀[A]^q M) :=
  (r • (⊤ : Submodule A (⋀[A ⧸ I]^q N))).liftQ
    (inverseBeforeQuotient A I r hI f hf hker q) (by
      intro w hw
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw
      obtain ⟨v, _, rfl⟩ := hw
      change inverseBeforeQuotient A I r hI f hf hker q (r • v) = 0
      rw [map_smul]
      exact Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator _ r) _)

@[simp]
theorem inverse_mk (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat)
    (w : ⋀[A ⧸ I]^q N) :
    inverse A I r hI f hf hker q (Submodule.Quotient.mk w) =
      inverseBeforeQuotient A I r hI f hf hker q w := rfl

theorem inverse_comp_comparison (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) :
    (inverse A I r hI f hf hker q).comp (comparison A I r f q) = LinearMap.id := by
  have h : (inverseBeforeQuotient A I r hI f hf hker q).comp (exteriorMap A I f q) =
      (r • (⊤ : Submodule A (⋀[A]^q M))).mkQ := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorMap_ιMulti, inverseBeforeQuotient_ιMulti, Submodule.mkQ_apply]
  apply Submodule.quot_hom_ext
  intro w
  exact LinearMap.congr_fun h w

theorem comparison_comp_inverse (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) :
    (comparison A I r f q).comp (inverse A I r hI f hf hker q) = LinearMap.id := by
  have h : (comparison A I r f q).comp (inverseBeforeQuotient A I r hI f hf hker q) =
      (r • (⊤ : Submodule A (⋀[A ⧸ I]^q N))).mkQ := by
    apply restricted_exterior_ext A I q
    intro v
    choose u hu using fun i => hf (v i)
    have hv : (fun i => f (u i)) = v := funext hu
    simp only [LinearMap.comp_apply, ← hv, inverseBeforeQuotient_ιMulti,
      comparison_mk, exteriorMap_ιMulti, Submodule.mkQ_apply]
  apply Submodule.quot_hom_ext
  intro w
  exact LinearMap.congr_fun h w

/-- Exterior powers of a surjection with kernel killed modulo `r` agree after
reduction by `r`, provided its quotient coefficient ideal is also killed.
This statement includes exterior degree zero. -/
def equiv (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) :
    QuotSMulTop r (⋀[A]^q M) ≃ₗ[A] QuotSMulTop r (⋀[A ⧸ I]^q N) :=
  LinearEquiv.ofLinearMap (comparison A I r f q) (inverse A I r hI f hf hker q)
    (comparison_comp_inverse A I r hI f hf hker q)
    (inverse_comp_comparison A I r hI f hf hker q)

@[simp]
theorem equiv_mk (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) (w : ⋀[A]^q M) :
    equiv A I r hI f hf hker q (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (exteriorMap A I f q w) := rfl

@[simp]
theorem equiv_ιMulti (r : A) (hI : I ≤ Ideal.span {r})
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ r • (⊤ : Submodule A M)) (q : Nat) (v : Fin q → M) :
    equiv A I r hI f hf hker q (Submodule.Quotient.mk (exteriorPower.ιMulti A q v)) =
      Submodule.Quotient.mk (exteriorPower.ιMulti (A ⧸ I) q (fun i => f (v i))) := by
  rw [equiv_mk, exteriorMap_ιMulti]

end ScalarQuotient

end Projective.QuotientExterior
