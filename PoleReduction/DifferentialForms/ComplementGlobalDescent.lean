import PoleReduction.DifferentialForms.ComplementGlobalForms

/-! # Descent of actual relative forms on the original projective complement cover -/

set_option backward.isDefEq.respectTransparency true

noncomputable section
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

/-- The existing left overlap map is linear over the global complement ring. -/
def complementOverlapFormsLeftGlobal (i j : Fin (n + 2)) (q : ℕ) :
    Forms R (ComplementChartRing R (n + 1) f hf i) q →ₗ[ComplementRing R (n + 1) f]
      Forms R (ComplementOverlapRing R (n + 1) f hf i j) q where
  toFun := formMapOfHom R _ _ (complementOverlapLeft R (n + 1) f hf i j) q
  map_add' := (formMapOfHom R _ _ (complementOverlapLeft R (n + 1) f hf i j) q).map_add
  map_smul' a w := formMapOfHom_smul R _ _ (complementOverlapLeft R (n + 1) f hf i j)
    q (complementRestriction R (n + 1) f hf i a) w

set_option maxHeartbeats 1600000 in
-- Compare the two global scalar actions through the actual overlap identity.
/-- The existing right overlap map uses the same global scalar action. -/
def complementOverlapFormsRightGlobal (i j : Fin (n + 2)) (q : ℕ) :
    Forms R (ComplementChartRing R (n + 1) f hf j) q →ₗ[ComplementRing R (n + 1) f]
      Forms R (ComplementOverlapRing R (n + 1) f hf i j) q where
  toFun := formMapOfHom R _ _ (complementOverlapRight R (n + 1) f hf i j) q
  map_add' := (formMapOfHom R _ _ (complementOverlapRight R (n + 1) f hf i j) q).map_add
  map_smul' a w := by
    have he := AlgHom.congr_fun (complementRestriction_overlap R (n + 1) f hf hd i j) a
    simp only [AlgHom.comp_apply] at he
    change formMapOfHom R _ _ (complementOverlapRight R (n + 1) f hf i j) q
        (complementRestriction R (n + 1) f hf j a • w) =
      complementOverlapLeft R (n + 1) f hf i j (complementRestriction R (n + 1) f hf i a) • _
    rw [formMapOfHom_smul, he]

/-- The two restrictions agree on each global form. -/
theorem complementGlobalForms_overlap (i j : Fin (n + 2)) (q : ℕ) :
    (complementOverlapFormsLeftGlobal R f hf i j q).comp
        (complementGlobalFormRestriction R f hf i q) =
      (complementOverlapFormsRightGlobal R f hf hd i j q).comp
        (complementGlobalFormRestriction R f hf j q) := by
  apply LinearMap.ext
  intro w
  exact (complementGlobalToCompatible R f hf hd q w).property i j

set_option maxHeartbeats 1600000 in
-- Restrict scalars through two homogeneous localization presentations.
/-- The right restriction of forms is localization at the left principal chart element. -/
theorem complementOverlapFormsRight_isLocalizedModule (i j : Fin (n + 2)) (q : ℕ) :
    IsLocalizedModule (.powers (complementChartElement R (n + 1) f hf i))
      (complementOverlapFormsRightGlobal R f hf hd i j q) := by
  let : Algebra (ComplementChartRing R (n + 1) f hf j)
      (ComplementOverlapRing R (n + 1) f hf i j) :=
    (complementOverlapRight R (n + 1) f hf i j).toAlgebra
  have : IsScalarTower R (ComplementChartRing R (n + 1) f hf j)
      (ComplementOverlapRing R (n + 1) f hf i j) :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      ((complementOverlapRight R (n + 1) f hf i j).commutes a).symm)
  have : IsScalarTower (ComplementRing R (n + 1) f)
      (ComplementChartRing R (n + 1) f hf j) (ComplementOverlapRing R (n + 1) f hf i j) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact AlgHom.congr_fun (complementRestriction_overlap R (n + 1) f hf hd i j) a
  have : IsScalarTower (ComplementRing R (n + 1) f)
      (ComplementChartRing R (n + 1) f hf j)
      (Forms R (ComplementOverlapRing R (n + 1) f hf i j) q) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a w
    change algebraMap (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (algebraMap (ComplementRing R (n + 1) f) (ComplementChartRing R (n + 1) f hf j) a) • w =
      algebraMap (ComplementRing R (n + 1) f) (ComplementOverlapRing R (n + 1) f hf i j) a • w
    rw [← IsScalarTower.algebraMap_apply (ComplementRing R (n + 1) f)
      (ComplementChartRing R (n + 1) f hf j) (ComplementOverlapRing R (n + 1) f hf i j)]
  let := complementOverlapRight_global_isLocalization R (n + 1) f hf hd i j
  let := formMap_isLocalizedModule R (ComplementChartRing R (n + 1) f hf j)
    (ComplementOverlapRing R (n + 1) f hf i j)
    (.powers (complementRestriction R (n + 1) f hf j
      (complementChartElement R (n + 1) f hf i))) q
  have h := IsLocalizedModule.restrictScalars_powers (complementChartElement R (n + 1) f hf i)
    (formMapAlgebraLinear R (ComplementChartRing R (n + 1) f hf j)
      (ComplementOverlapRing R (n + 1) f hf i j) q)
  exact h

set_option maxHeartbeats 1600000 in
-- Apply finite module descent to the dependent family of original chart and overlap rings.
/-- Every compatible family of actual chart forms has a global form as its source. -/
theorem complementGlobalToCompatible_surjective (q : ℕ) :
    Function.Surjective (complementGlobalToCompatible R f hf hd q) := by
  let (i : Fin (n + 2)) := complementGlobalForms_isLocalizedModule R f hf hd i q
  let (i j : Fin (n + 2)) := complementOverlapFormsRight_isLocalizedModule R f hf hd i j q
  intro w
  obtain ⟨m, hm, -⟩ := finiteLocalization_existsUnique (ComplementRing R (n + 1) f)
    (complementChartElement R (n + 1) f hf)
    (Forms R (ComplementRing R (n + 1) f) q)
    (fun i => Forms R (ComplementChartRing R (n + 1) f hf i) q)
    (fun i => complementGlobalFormRestriction R f hf i q)
    (fun i j => Forms R (ComplementOverlapRing R (n + 1) f hf i j) q)
    (fun i j => complementOverlapFormsLeftGlobal R f hf i j q)
    (fun i j => complementOverlapFormsRightGlobal R f hf hd i j q)
    (complementChartElements_span R (n + 1) f hf hd)
    (fun i j => complementGlobalForms_overlap R f hf hd i j q) w.val w.property
  exact ⟨m, Subtype.ext (funext hm)⟩

/-- Actual global forms are exactly the compatible chart families, in every degree. -/
def complementGlobalFormsEquiv (q : ℕ) :
    Forms R (ComplementRing R (n + 1) f) q ≃ₗ[R] complementCompatibleForms R f hf q :=
  LinearEquiv.ofBijective (complementGlobalToCompatible R f hf hd q)
    ⟨complementGlobalToCompatible_injective R f hf hd q,
      complementGlobalToCompatible_surjective R f hf hd q⟩

end Projective.DifferentialForms
