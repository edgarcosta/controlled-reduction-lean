import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.Localization.BaseChange

/-! # Alternating maps extend across localization

The construction uses the universal property of module localization and
clears denominators. It does not invert a factorial or assume 2 is a unit.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable (S : Submonoid R) [IsLocalization S A]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (f : M →ₗ[R] N) [IsLocalizedModule S f]
variable (Q : Type*) [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]

local instance localizedMultilinearTower (q : ℕ) :
    IsScalarTower R A (MultilinearMap R (fun _ : Fin q => N) Q) where
  smul_assoc r a F := by
    ext v
    exact smul_assoc r a (F v)

include A in
theorem localizedTargetUnits (s : S) :
    IsUnit (algebraMap R (Module.End R Q) (s : R)) := by
  rw [← (Algebra.lsmul R (A := A) R Q).commutes]
  exact (IsLocalization.map_units A s).map _

include A S in
/-- Equality of multilinear maps can be checked on numerators of localized vectors. -/
theorem localizedMultilinear_ext {q : ℕ}
    {F G : MultilinearMap R (fun _ : Fin q => N) Q}
    (h : ∀ v : Fin q → M, F (fun i => f (v i)) = G (fun i => f (v i))) : F = G := by
  classical
  choose x hx using fun y : N => IsLocalizedModule.surj S f y
  ext v
  let s : Fin q → S := fun i => (x (v i)).2
  have hu := localizedTargetUnits R A S Q (∏ i, s i)
  apply ((Module.End.isUnit_iff _).mp hu).injective
  simp only [Module.algebraMap_end_apply, Submonoid.coe_finsetProd]
  rw [← F.map_smul_univ, ← G.map_smul_univ]
  have he : (fun i => (s i : R) • v i) = fun i => f (x (v i)).1 := by
    funext i
    exact hx (v i)
  rw [he]
  exact h _

include A S in
/-- Multilinear maps into a localized module extend from all numerator vectors. -/
theorem exists_localizedMultilinear (q : ℕ)
    (F : MultilinearMap R (fun _ : Fin q => M) Q) :
    ∃ G : MultilinearMap R (fun _ : Fin q => N) Q,
      ∀ v : Fin q → M, G (fun i => f (v i)) = F v := by
  induction q with
  | zero =>
    refine ⟨MultilinearMap.constOfIsEmpty R _ (F 0), ?_⟩
    intro v
    change F 0 = F v
    congr 1
    exact Subsingleton.elim _ _
  | succ q ih =>
    choose G hG using fun x : M => ih (F.curryLeft x)
    let g : M →ₗ[R] MultilinearMap R (fun _ : Fin q => N) Q :=
      { toFun := G
        map_add' := fun x y => by
          apply localizedMultilinear_ext R A S f Q
          intro v
          change G (x + y) (fun i => f (v i)) =
            G x (fun i => f (v i)) + G y (fun i => f (v i))
          rw [hG, hG, hG]
          exact congrArg (fun H => H v) (F.curryLeft.map_add x y)
        map_smul' := fun r x => by
          apply localizedMultilinear_ext R A S f Q
          intro v
          change G (r • x) (fun i => f (v i)) = r • G x (fun i => f (v i))
          rw [hG, hG]
          exact congrArg (fun H => H v) (F.curryLeft.map_smul r x) }
    let g' := IsLocalizedModule.lift S f g
      (localizedTargetUnits R A S (MultilinearMap R (fun _ : Fin q => N) Q))
    refine ⟨g'.uncurryLeft, ?_⟩
    intro v
    change g' (f (v 0)) (fun i => f (v i.succ)) = F v
    rw [IsLocalizedModule.lift_apply]
    change G (v 0) (fun i => f (v i.succ)) = F v
    rw [hG, MultilinearMap.curryLeft_apply]
    exact congrArg F (Fin.cons_self_tail v)

variable [Module A N] [IsScalarTower R A N]

/-- A multilinear map between modules over a localization respects the localized scalars. -/
def localizedMultilinearScalars {q : ℕ} (F : MultilinearMap R (fun _ : Fin q => N) Q) :
    MultilinearMap A (fun _ : Fin q => N) Q where
  toFun := F
  map_update_add' := F.map_update_add
  map_update_smul' v i a x :=
    ((F.toLinearMap v i).extendScalarsOfIsLocalization S A).map_smul a x

include S in
/-- Alternating maps out of the localization are determined on numerator tuples. -/
theorem localizedAlternating_ext {q : ℕ} {F G : N [⋀^Fin q]→ₗ[A] Q}
    (h : ∀ v : Fin q → M, F (fun i => f (v i)) = G (fun i => f (v i))) : F = G := by
  have he := localizedMultilinear_ext R A S f Q
    (F := F.toMultilinearMap.restrictScalars R)
    (G := G.toMultilinearMap.restrictScalars R) h
  exact AlternatingMap.ext (fun v => congrArg (fun H => H v) he)

include A S in
/-- Alternating maps extend to localized vectors, including in characteristic two. -/
theorem exists_localizedAlternating (q : ℕ) (F : M [⋀^Fin q]→ₗ[R] Q) :
    ∃ G : N [⋀^Fin q]→ₗ[A] Q, ∀ v : Fin q → M, G (fun i => f (v i)) = F v := by
  classical
  obtain ⟨G, hG⟩ := exists_localizedMultilinear R A S f Q q F.toMultilinearMap
  choose x hx using fun y : N => IsLocalizedModule.surj S f y
  have hz (v : Fin q → N) (i j : Fin q) (he : v i = v j) (hne : i ≠ j) : G v = 0 := by
    let s : Fin q → S := fun l => (x (v l)).2
    have hu := localizedTargetUnits R A S Q (∏ l, s l)
    apply ((Module.End.isUnit_iff _).mp hu).injective
    simp only [Module.algebraMap_end_apply, Submonoid.coe_finsetProd, smul_zero]
    rw [← G.map_smul_univ]
    have ht : (fun l => (s l : R) • v l) = fun l => f (x (v l)).1 := by
      funext l
      exact hx (v l)
    rw [ht, hG]
    exact F.map_eq_zero_of_eq _ (congrArg (fun y => (x y).1) he) hne
  refine ⟨{ toMultilinearMap := localizedMultilinearScalars R A S Q G
            map_eq_zero_of_eq' := hz }, hG⟩

end Projective.DifferentialForms
