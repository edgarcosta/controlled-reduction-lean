import PoleReduction.DifferentialForms.CommonResidue.LogCotangent
import PoleReduction.DifferentialForms.PolynomialCotangentSplitting
import PoleReduction.DifferentialForms.ExteriorRankOneSplitting

/-! # Polynomial splitting of logarithmic forms

For boundary equations in the coefficient ring, the logarithmic relations
are tangential. The polynomial cotangent splitting therefore descends to
logarithmic one-forms, and adjoining the free direction `dX` splits their
exterior powers.
-/

noncomputable section

open scoped TensorProduct
open KaehlerDifferential Polynomial

namespace Projective.CommonResidue

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
variable {I : Type*} (yC : I → C)

private abbrev Tangential := C[X] ⊗[C] LogCotangent R C yC

private def polynomialOrdinaryCoordinates :
    Ω[C[X]⁄R] →ₗ[C[X]] Tangential R C yC × C[X] :=
  (((LogCotangent.ofKaehler R C yC).baseChange C[X]).prodMap LinearMap.id).comp
    (PolynomialCotangent.equiv R C).toLinearMap

private theorem polynomialOrdinaryCoordinates_C (c : C) :
    polynomialOrdinaryCoordinates R C yC (D R C[X] (Polynomial.C c)) =
      ((1 : C[X]) ⊗ₜ[C] LogCotangent.d R C yC c, 0) := by
  simp [polynomialOrdinaryCoordinates, LogCotangent.d_apply]

private theorem polynomialOrdinaryCoordinates_X :
    polynomialOrdinaryCoordinates R C yC (D R C[X] X) = (0, 1) := by
  simp [polynomialOrdinaryCoordinates]

private def polynomialLogToCoordinates :
    LogCotangent R C[X] (fun i => Polynomial.C (yC i)) →ₗ[C[X]]
      Tangential R C yC × C[X] :=
  LogCotangent.liftLinear (polynomialOrdinaryCoordinates R C yC)
    (fun i => ((1 : C[X]) ⊗ₜ[C] LogCotangent.dlog R C yC i, 0)) (by
      intro i
      rw [polynomialOrdinaryCoordinates_C]
      apply Prod.ext
      · change Polynomial.C (yC i) • ((1 : C[X]) ⊗ₜ[C] _) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        change Polynomial.C (yC i) ⊗ₜ[C] _ = (1 : C[X]) ⊗ₜ[C] _
        rw [show Polynomial.C (yC i) = yC i • (1 : C[X]) by simp [Algebra.smul_def],
          TensorProduct.smul_tmul, LogCotangent.relation]
      · simp)

private def polynomialLogFromCoordinates :
    Tangential R C yC × C[X] →ₗ[C[X]]
      LogCotangent R C[X] (fun i => Polynomial.C (yC i)) :=
  (LinearMap.liftBaseChange C[X] (LogCotangent.restrictionLinear R C yC C[X])).coprod
    (LinearMap.toSpanSingleton C[X] _
      (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X))

private theorem polynomialLogTo_d_C (c : C) :
    polynomialLogToCoordinates R C yC
      (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) (Polynomial.C c)) =
      ((1 : C[X]) ⊗ₜ[C] LogCotangent.d R C yC c, 0) := by
  simp only [LogCotangent.d_apply, polynomialLogToCoordinates,
    LogCotangent.liftLinear_ofKaehler]
  exact polynomialOrdinaryCoordinates_C R C yC c

private theorem polynomialLogTo_d_X :
    polynomialLogToCoordinates R C yC
      (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X) = (0, 1) := by
  simp only [LogCotangent.d_apply, polynomialLogToCoordinates,
    LogCotangent.liftLinear_ofKaehler]
  exact polynomialOrdinaryCoordinates_X R C yC

private theorem polynomialLogTo_dlog (i : I) :
    polynomialLogToCoordinates R C yC
      (LogCotangent.dlog R C[X] (fun i => Polynomial.C (yC i)) i) =
      ((1 : C[X]) ⊗ₜ[C] LogCotangent.dlog R C yC i, 0) := by
  simp [polynomialLogToCoordinates]

private theorem polynomialLogFrom_tmul (p : C[X]) (w : LogCotangent R C yC) (a : C[X]) :
    polynomialLogFromCoordinates R C yC (p ⊗ₜ[C] w, a) =
      p • LogCotangent.restrictionLinear R C yC C[X] w +
        a • LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X := by
  simp [polynomialLogFromCoordinates]

private theorem polynomialLogTo_restriction (w : LogCotangent R C yC) :
    polynomialLogToCoordinates R C yC (LogCotangent.restrictionLinear R C yC C[X] w) =
      ((1 : C[X]) ⊗ₜ[C] w, 0) := by
  have h : ((polynomialLogToCoordinates R C yC).restrictScalars C).comp
      (LogCotangent.restrictionLinear R C yC C[X]) =
      (TensorProduct.mk C C[X] (LogCotangent R C yC) 1).prod
        (0 : LogCotangent R C yC →ₗ[C] C[X]) := by
    apply LogCotangent.linearMap_ext_d
    · intro c
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LogCotangent.restrictionLinear_d]
      simpa only [LinearMap.prod_apply, Function.prod_apply, LinearMap.zero_apply,
        TensorProduct.mk_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply] using
          polynomialLogTo_d_C R C yC c
    · intro i
      simpa [Polynomial.algebraMap_apply] using polynomialLogTo_dlog R C yC i
  exact LinearMap.congr_fun h w

private theorem polynomialLogFrom_to :
    (polynomialLogFromCoordinates R C yC).comp (polynomialLogToCoordinates R C yC) =
      LinearMap.id := by
  apply LogCotangent.linearMap_ext_d
  · have h : (polynomialLogFromCoordinates R C yC).compDer
        ((polynomialLogToCoordinates R C yC).compDer
          (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)))) =
        LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) := by
      apply PolynomialCotangent.derivation_ext_coefficients R C
      · intro c
        change polynomialLogFromCoordinates R C yC
          (polynomialLogToCoordinates R C yC (LogCotangent.d R C[X] _ (Polynomial.C c))) = _
        rw [polynomialLogTo_d_C, polynomialLogFrom_tmul]
        simp only [one_smul, zero_smul, add_zero, LogCotangent.restrictionLinear_d]
        rfl
      · change polynomialLogFromCoordinates R C yC
          (polynomialLogToCoordinates R C yC (LogCotangent.d R C[X] _ X)) = _
        rw [polynomialLogTo_d_X]
        simp [polynomialLogFromCoordinates]
    intro p
    exact congrArg (fun δ : Derivation R C[X] _ => δ p) h
  · intro i
    change polynomialLogFromCoordinates R C yC
      (polynomialLogToCoordinates R C yC (LogCotangent.dlog R C[X] _ i)) = _
    rw [polynomialLogTo_dlog, polynomialLogFrom_tmul]
    simp

private theorem polynomialLogTo_from :
    (polynomialLogToCoordinates R C yC).comp (polynomialLogFromCoordinates R C yC) =
      LinearMap.id := by
  apply LinearMap.prod_ext
  · apply LinearMap.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul p w =>
      change polynomialLogToCoordinates R C yC
        (polynomialLogFromCoordinates R C yC (p ⊗ₜ[C] w, 0)) = (p ⊗ₜ[C] w, 0)
      rw [polynomialLogFrom_tmul, zero_smul, add_zero, map_smul,
        polynomialLogTo_restriction]
      simp [TensorProduct.smul_tmul']
    | add u v hu hv => simpa only [map_add] using congrArg₂ (· + ·) hu hv
  · apply LinearMap.ext
    intro p
    change polynomialLogToCoordinates R C yC
      (polynomialLogFromCoordinates R C yC (0, p)) = (0, p)
    simp only [polynomialLogFromCoordinates, LinearMap.coprod_apply, map_zero,
      LinearMap.toSpanSingleton_apply, zero_add, map_smul, polynomialLogTo_d_X]
    simp

/-- Polynomial logarithmic one-forms split into coefficient forms and the `dX` direction. -/
def polynomialLogCotangentEquiv :
    LogCotangent R C[X] (fun i => Polynomial.C (yC i)) ≃ₗ[C[X]]
      (C[X] ⊗[C] LogCotangent R C yC) × C[X] :=
  LinearEquiv.ofLinearMap (polynomialLogToCoordinates R C yC)
    (polynomialLogFromCoordinates R C yC)
    (polynomialLogTo_from R C yC) (polynomialLogFrom_to R C yC)

@[simp] theorem polynomialLogCotangentEquiv_d_C (c : C) :
    polynomialLogCotangentEquiv R C yC
      (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) (Polynomial.C c)) =
      ((1 : C[X]) ⊗ₜ[C] LogCotangent.d R C yC c, 0) :=
  polynomialLogTo_d_C R C yC c

@[simp] theorem polynomialLogCotangentEquiv_d_X :
    polynomialLogCotangentEquiv R C yC
      (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X) = (0, 1) :=
  polynomialLogTo_d_X R C yC

@[simp] theorem polynomialLogCotangentEquiv_dlog (i : I) :
    polynomialLogCotangentEquiv R C yC
      (LogCotangent.dlog R C[X] (fun i => Polynomial.C (yC i)) i) =
      ((1 : C[X]) ⊗ₜ[C] LogCotangent.dlog R C yC i, 0) :=
  polynomialLogTo_dlog R C yC i

@[simp] theorem polynomialLogCotangentEquiv_restriction (w : LogCotangent R C yC) :
    polynomialLogCotangentEquiv R C yC (LogCotangent.restrictionLinear R C yC C[X] w) =
      ((1 : C[X]) ⊗ₜ[C] w, 0) :=
  polynomialLogTo_restriction R C yC w

@[simp] theorem polynomialLogCotangentEquiv_symm_tmul
    (p : C[X]) (w : LogCotangent R C yC) (a : C[X]) :
    (polynomialLogCotangentEquiv R C yC).symm (p ⊗ₜ[C] w, a) =
      p • LogCotangent.restrictionLinear R C yC C[X] w +
        a • LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X :=
  polynomialLogFrom_tmul R C yC p w a

/-- Exterior powers split with the normal direction placed first in the second summand. -/
def polynomialLogExteriorEquiv (q : ℕ) :
    LogForms R C[X] (fun i => Polynomial.C (yC i)) (q + 1) ≃ₗ[C[X]]
      (⋀[C[X]]^(q + 1) (C[X] ⊗[C] LogCotangent R C yC)) ×
        (⋀[C[X]]^q (C[X] ⊗[C] LogCotangent R C yC)) :=
  (exteriorEquiv C[X] (polynomialLogCotangentEquiv R C yC) (q + 1)).trans
    (ExteriorRankOne.equiv C[X] (C[X] ⊗[C] LogCotangent R C yC) q)

/-- The signed normal coefficient of an arbitrary logarithmic wedge. -/
theorem polynomialLogExteriorEquiv_ιMulti (q : ℕ)
    (v : Fin (q + 1) → LogCotangent R C[X] (fun i => Polynomial.C (yC i))) :
    polynomialLogExteriorEquiv R C yC q (exteriorPower.ιMulti C[X] (q + 1) v) =
      (exteriorPower.ιMulti C[X] (q + 1)
        (fun i => (polynomialLogCotangentEquiv R C yC (v i)).1),
       ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
         ((polynomialLogCotangentEquiv R C yC (v i)).2 •
           exteriorPower.ιMulti C[X] q
             (fun j => (polynomialLogCotangentEquiv R C yC (i.removeNth v j)).1))) := by
  change ExteriorRankOne.equiv _ _ q
    (exteriorPower.map (q + 1) (polynomialLogCotangentEquiv R C yC).toLinearMap
      (exteriorPower.ιMulti C[X] (q + 1) v)) = _
  rw [exteriorPower.map_apply_ιMulti, ExteriorRankOne.equiv_ιMulti]
  rfl

@[simp] theorem polynomialLogExteriorEquiv_tangential_generator (q : ℕ)
    (v : Fin (q + 1) → LogCotangent R C yC) :
    polynomialLogExteriorEquiv R C yC q
      (exteriorPower.ιMulti C[X] (q + 1)
        (fun i => LogCotangent.restrictionLinear R C yC C[X] (v i))) =
      (exteriorPower.ιMulti C[X] (q + 1) (fun i => (1 : C[X]) ⊗ₜ[C] v i), 0) := by
  change ExteriorRankOne.equiv _ _ q
    (exteriorPower.map (q + 1) (polynomialLogCotangentEquiv R C yC).toLinearMap _) = _
  rw [exteriorPower.map_apply_ιMulti]
  have h : (fun i => polynomialLogCotangentEquiv R C yC
      (LogCotangent.restrictionLinear R C yC C[X] (v i))) =
      (fun i => ((1 : C[X]) ⊗ₜ[C] v i, 0)) :=
    funext fun i => polynomialLogCotangentEquiv_restriction R C yC (v i)
  change ExteriorRankOne.equiv _ _ q (exteriorPower.ιMulti C[X] (q + 1) _) = _
  simp only [Function.comp_def, LinearEquiv.coe_coe]
  rw [h, ExteriorRankOne.equiv_tangential_generator]

@[simp] theorem polynomialLogExteriorEquiv_normal_generator (q : ℕ)
    (v : Fin q → LogCotangent R C yC) :
    polynomialLogExteriorEquiv R C yC q
      (exteriorPower.ιMulti C[X] (q + 1)
        (Fin.cons (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X)
          (fun i => LogCotangent.restrictionLinear R C yC C[X] (v i)))) =
      (0, exteriorPower.ιMulti C[X] q (fun i => (1 : C[X]) ⊗ₜ[C] v i)) := by
  change ExteriorRankOne.equiv _ _ q
    (exteriorPower.map (q + 1) (polynomialLogCotangentEquiv R C yC).toLinearMap _) = _
  rw [exteriorPower.map_apply_ιMulti]
  have h : (fun (i : Fin (q + 1)) => polynomialLogCotangentEquiv R C yC
      ((Fin.cons (LogCotangent.d R C[X] (fun i => Polynomial.C (yC i)) X)
        (fun j => LogCotangent.restrictionLinear R C yC C[X] (v j)) :
          Fin (q + 1) → LogCotangent R C[X] (fun i => Polynomial.C (yC i))) i)) =
      Fin.cons (ExteriorRankOne.normalVector C[X] (C[X] ⊗[C] LogCotangent R C yC))
        (fun i => ((1 : C[X]) ⊗ₜ[C] v i, 0)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact polynomialLogCotangentEquiv_d_X R C yC
    · simp only [Fin.cons_succ]
      exact polynomialLogCotangentEquiv_restriction R C yC (v _)
  change ExteriorRankOne.equiv _ _ q (exteriorPower.ιMulti C[X] (q + 1) _) = _
  simp only [Function.comp_def, LinearEquiv.coe_coe]
  rw [h, ExteriorRankOne.equiv_normal_generator]

@[simp] theorem polynomialLogExteriorEquiv_dlog_generator (q : ℕ) (v : Fin (q + 1) → I) :
    polynomialLogExteriorEquiv R C yC q
      (exteriorPower.ιMulti C[X] (q + 1)
        (fun i => LogCotangent.dlog R C[X] (fun j => Polynomial.C (yC j)) (v i))) =
      (exteriorPower.ιMulti C[X] (q + 1)
        (fun i => (1 : C[X]) ⊗ₜ[C] LogCotangent.dlog R C yC (v i)), 0) := by
  simpa only [LogCotangent.restrictionLinear_dlog, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self_apply] using
    polynomialLogExteriorEquiv_tangential_generator R C yC q
      (fun i => LogCotangent.dlog R C yC (v i))

/-- Degree zero is the scalar component of the polynomial logarithmic forms. -/
def polynomialLogExteriorZeroEquiv :
    LogForms R C[X] (fun i => Polynomial.C (yC i)) 0 ≃ₗ[C[X]] C[X] :=
  exteriorPower.zeroEquiv C[X] _

@[simp] theorem polynomialLogExteriorZeroEquiv_ιMulti
    (v : Fin 0 → LogCotangent R C[X] (fun i => Polynomial.C (yC i))) :
    polynomialLogExteriorZeroEquiv R C yC (exteriorPower.ιMulti C[X] 0 v) = 1 :=
  exteriorPower.zeroEquiv_ιMulti v

end Projective.CommonResidue
