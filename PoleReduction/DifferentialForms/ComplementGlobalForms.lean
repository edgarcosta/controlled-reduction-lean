import PoleReduction.DifferentialForms.ComplementGlobalOverlap
import PoleReduction.DifferentialForms.ComplementCompatibleForms
import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.FiniteLocalizationDescent

/-! # Global forms and the original chart restrictions -/

set_option backward.isDefEq.respectTransparency true

noncomputable section
open KaehlerDifferential MvPolynomial

namespace Projective.Hypersurface

variable (R : Type*) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

instance complementOverlapGlobalAlgebra {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    Algebra (ComplementRing R n f) (ComplementOverlapRing R n f hf i j) :=
  ((complementOverlapLeft R n f hf i j).comp (complementRestriction R n f hf i)).toAlgebra

instance complementOverlapGlobalTower {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    @IsScalarTower R (ComplementRing R n f) (ComplementOverlapRing R n f hf i j)
      (complementAlgebra R n f).toSMul (complementOverlapGlobalAlgebra R n f hf i j).toSMul _ :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    (((complementOverlapLeft R n f hf i j).comp
      (complementRestriction R n f hf i)).commutes a).symm)

end Projective.Hypersurface

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Restriction of actual global forms to an original chart, linear over the global ring. -/
def complementGlobalFormRestriction (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (q : ℕ) :
    Forms R (ComplementRing R (n + 1) f) q →ₗ[ComplementRing R (n + 1) f]
      Forms R (ComplementChartRing R (n + 1) f hf i) q :=
  formMapAlgebraLinear R (ComplementRing R (n + 1) f)
    (ComplementChartRing R (n + 1) f hf i) q

@[simp]
theorem complementGlobalFormRestriction_apply (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (i : Fin (n + 2)) (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    complementGlobalFormRestriction R f hf i q w =
      formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w := rfl

/-- Every chart form module is the corresponding principal localization of global forms. -/
theorem complementGlobalForms_isLocalizedModule (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i : Fin (n + 2)) (q : ℕ) :
    IsLocalizedModule (.powers (complementChartElement R (n + 1) f hf i))
      (complementGlobalFormRestriction R f hf i q) := by
  let := complementChart_global_isLocalization R (n + 1) f hf hd i
  exact formMap_isLocalizedModule R (ComplementRing R (n + 1) f)
    (ComplementChartRing R (n + 1) f hf i) _ q

set_option maxHeartbeats 1600000 in
-- The scalar-compatible maps compare the original homogeneous localizations simultaneously.
/-- A global differential form restricts to a compatible family on the actual cover. -/
def complementGlobalToCompatible (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : ℕ) :
    Forms R (ComplementRing R (n + 1) f) q →ₗ[R] complementCompatibleForms R f hf q :=
  LinearMap.codRestrict (complementCompatibleForms R f hf q)
    (LinearMap.pi (fun i => formMapOfHom R (ComplementRing R (n + 1) f)
      (ComplementChartRing R (n + 1) f hf i) (complementRestriction R (n + 1) f hf i) q))
    (fun w i j => by
      have hL := LinearMap.congr_fun
        (formMapOfHom_comp_general R (ComplementRing R (n + 1) f)
          (ComplementChartRing R (n + 1) f hf i) (ComplementOverlapRing R (n + 1) f hf i j)
          (complementRestriction R (n + 1) f hf i)
          (complementOverlapLeft R (n + 1) f hf i j) q) w
      have hR := LinearMap.congr_fun
        (formMapOfHom_comp_general R (ComplementRing R (n + 1) f)
          (ComplementChartRing R (n + 1) f hf j) (ComplementOverlapRing R (n + 1) f hf i j)
          (complementRestriction R (n + 1) f hf j)
          (complementOverlapRight R (n + 1) f hf i j) q) w
      rw [complementRestriction_overlap R (n + 1) f hf hd i j] at hL
      simp only [LinearMap.comp_apply] at hL hR
      exact hL.trans hR.symm)

@[simp]
theorem complementGlobalToCompatible_apply (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : ℕ)
    (w : Forms R (ComplementRing R (n + 1) f) q) (i : Fin (n + 2)) :
    (complementGlobalToCompatible R f hf hd q w).val i =
      formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w := rfl

/-- The original charts detect equality of actual global forms in every degree. -/
theorem complementGlobalToCompatible_injective (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : ℕ) :
    Function.Injective (complementGlobalToCompatible R f hf hd q) := by
  let (i : Fin (n + 2)) := complementGlobalForms_isLocalizedModule R f hf hd i q
  intro x y h
  apply finiteLocalization_injective (ComplementRing R (n + 1) f)
    (complementChartElement R (n + 1) f hf) _ _
    (fun i => complementGlobalFormRestriction R f hf i q)
    (complementChartElements_span R (n + 1) f hf hd)
  exact congrArg Subtype.val h

end Projective.DifferentialForms
