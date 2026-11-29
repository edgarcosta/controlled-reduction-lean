import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartCoordinates
import PoleReduction.DifferentialForms.NormalJetDivisorEvaluation

/-! # Evaluation and normal multiplication for polynomial logarithmic forms

The tangential constant coefficient is restriction to `X = 0`.
Wedging with `dX` puts that coefficient in the normal component.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

open scoped TensorProduct Pointwise
open Polynomial

namespace Projective.CommonResidue

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
  {I : Type*} (y : I → B)

/-- Repeated left multiplication by the same one-form vanishes. -/
theorem logWedgeLeft_self (q : ℕ) (v : LogCotangent R B y) (w : LogForms R B y q) :
    logWedgeLeft R B y (q + 1) v (logWedgeLeft R B y q v w) = 0 := by
  have h : (logWedgeLeft R B y (q + 1) v).comp (logWedgeLeft R B y q v) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, logWedgeLeft_ιMulti,
      LinearMap.zero_apply]
    exact (exteriorPower.ιMulti B (q + 2)).map_eq_zero_of_eq _
      (i := (0 : Fin (q + 2))) (j := (1 : Fin (q + 2))) rfl (by
        intro h
        have := congrArg Fin.val h
        simp at this)
  exact LinearMap.congr_fun h w

namespace LogPolynomialResidue

local notation "Y" => fun i => C (y i)
local notation "M" => fun q => (LogForms R B y q : Type _)
local notation "E" => fun q => (LogForms R B[X] Y q : Type _)
local notation "T" => LogPolynomialCoordinates.Coeff R B y

/-- Polynomial coefficient forms included as tangential forms. -/
def tangential (q : ℕ) : T q →ₗ[B[X]] E q :=
  LinearMap.liftBaseChange B[X] (logFormMap R B y B[X] q)

@[simp] theorem tangential_tmul (q : ℕ) (p : B[X]) (w : M q) :
    tangential R B y q (p ⊗ₜ[B] w) = p • logFormMap R B y B[X] q w := by
  simp [tangential]

/-- Polynomial coefficient forms with the normal differential placed first. -/
def normal (q : ℕ) : T q →ₗ[B[X]] E (q + 1) :=
  (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X)).comp (tangential R B y q)

set_option maxHeartbeats 1000000 in
-- The coefficient actions require additional normalization.
@[simp] theorem split_tangential (q : ℕ) (a : T (q + 1)) :
    LogPolynomialCoordinates.split R B y q (tangential R B y (q + 1) a) = (a, 0) := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, Prod.mk_add_mk, add_zero]
  | tmul p w =>
    induction w using logForms_induction R B y (q + 1) with
    | hz => simp only [TensorProduct.tmul_zero, map_zero]; rfl
    | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, hw, hz, Prod.mk_add_mk, add_zero]
    | hv a v =>
      rw [tangential_tmul, map_smul]
      change p • ((ExteriorBaseChange.equiv B B[X] (LogCotangent R B y) (q + 1)).prodCongr
        (ExteriorBaseChange.equiv B B[X] (LogCotangent R B y) q))
        (polynomialLogExteriorEquiv R B y q (logFormMap R B y B[X] (q + 1)
          (weightedLogWedge R B y (q + 1) a v))) = _
      simp only [weightedLogWedge, map_smul, logFormMap_ιMulti]
      rw [← algebraMap_smul B[X] a, map_smul]
      erw [polynomialLogExteriorEquiv_tangential_generator R B y q
        (logDifferentialGenerator R B y ∘ v)]
      simp [LinearEquiv.prodCongr_apply, ExteriorBaseChange.equiv_ιMulti_one,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, Algebra.smul_def, mul_comm]
      rfl


set_option maxHeartbeats 1000000 in
-- The coefficient and quotient actions require additional normalization.
@[simp] theorem split_normal (q : ℕ) (a : T q) :
    LogPolynomialCoordinates.split R B y q (normal R B y q a) = (0, a) := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, Prod.mk_add_mk, add_zero]
  | tmul p w =>
    induction w using logForms_induction R B y q with
    | hz => simp only [TensorProduct.tmul_zero, map_zero]; rfl
    | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, hw, hz, Prod.mk_add_mk, add_zero]
    | hv a v =>
      change LogPolynomialCoordinates.split R B y q
        (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X)
          (tangential R B y q (p ⊗ₜ[B] weightedLogWedge R B y q a v))) = _
      rw [tangential_tmul, map_smul, map_smul]
      change p • ((ExteriorBaseChange.equiv B B[X] (LogCotangent R B y) (q + 1)).prodCongr
        (ExteriorBaseChange.equiv B B[X] (LogCotangent R B y) q))
        (polynomialLogExteriorEquiv R B y q
          (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X)
            (logFormMap R B y B[X] q (weightedLogWedge R B y q a v)))) = _
      simp only [weightedLogWedge, map_smul, logFormMap_ιMulti]
      rw [← algebraMap_smul B[X] a, map_smul, map_smul]
      erw [logWedgeLeft_ιMulti, polynomialLogExteriorEquiv_normal_generator R B y q
          (logDifferentialGenerator R B y ∘ v)]
      simp [LinearEquiv.prodCongr_apply, ExteriorBaseChange.equiv_ιMulti_one,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, Algebra.smul_def, mul_comm]
      rfl


@[simp] theorem splitZero_tangential (a : T 0) :
    LogPolynomialCoordinates.splitZero R B y (tangential R B y 0 a) = a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p w =>
    induction w using logForms_induction R B y 0 with
    | hz => simp
    | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, hw, hz]
    | hv a v =>
      simp only [tangential_tmul, weightedLogWedge, map_smul, logFormMap_ιMulti]
      rw [← algebraMap_smul B[X] a, map_smul]
      change p • (C a • ExteriorBaseChange.equiv B B[X] (LogCotangent R B y) 0
        ((exteriorPower.zeroEquiv B[X] (B[X] ⊗[B] LogCotangent R B y)).symm
          (polynomialLogExteriorZeroEquiv R B y (exteriorPower.ιMulti B[X] 0 _)))) = _
      rw [polynomialLogExteriorZeroEquiv_ιMulti]
      have he : (exteriorPower.zeroEquiv B[X] (B[X] ⊗[B] LogCotangent R B y)).symm 1 =
          exteriorPower.ιMulti B[X] 0
            (fun i => (1 : B[X]) ⊗ₜ[B] logDifferentialGenerator R B y (v i)) := by
        apply (exteriorPower.zeroEquiv B[X] _).injective
        simp
      rw [he, ExteriorBaseChange.equiv_ιMulti_one]
      change p • (C a • ((1 : B[X]) ⊗ₜ[B]
        exteriorPower.ιMulti B 0 (logDifferentialGenerator R B y ∘ v))) =
        p ⊗ₜ[B] (a • exteriorPower.ιMulti B 0 (logDifferentialGenerator R B y ∘ v))
      rw [TensorProduct.tmul_smul, ← algebraMap_smul B[X] a,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      rw [TensorProduct.smul_tmul']
      simp only [smul_eq_mul, one_mul, Polynomial.algebraMap_eq, mul_comm]

/-- Restriction of polynomial logarithmic forms to the zero section. -/
def evaluate (q : ℕ) : E q →ₗ[R] M q :=
  LogFormMaps.map R B[X] Y B y (CoefficientDeRham.evaluationHom R B)
    (fun i => by simp [CoefficientDeRham.evaluationHom]) q

@[simp] theorem evaluate_tangential (q : ℕ) (p : B[X]) (w : M q) :
    evaluate R B y q (tangential R B y q (p ⊗ₜ[B] w)) = p.coeff 0 • w := by
  induction w using logForms_induction R B y q with
  | hz => simp
  | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, smul_add, hw, hz]
  | hv a v =>
    rw [tangential_tmul]
    change LogFormMaps.map R B[X] Y B y (CoefficientDeRham.evaluationHom R B) _ q _ = _
    rw [LogFormMaps.map_smul, logFormMap_weightedLogWedge]
    simp only [Polynomial.algebraMap_eq]
    rw [LogFormMaps.map_weightedLogWedge]
    simp only [NormalJetDivisorEvaluation.evaluationHom_eq_coeff_zero]
    simp only [weightedLogWedge, Polynomial.coeff_C, ite_true, smul_smul]
    congr 2
    funext i
    cases hvi : v i <;> simp [Sum.map_map, Function.comp_def, hvi, CoefficientDeRham.evaluationHom]

/-- Evaluation removes any wedge with the normal polynomial differential. -/
theorem evaluate_wedge (q : ℕ) (w : E q) :
    evaluate R B y (q + 1)
      (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X) w) = 0 := by
  induction w using logForms_induction R B[X] Y q with
  | hz => simp
  | ha w z hw hz => simp only [map_add, hw, hz, add_zero]
  | hv a v =>
    have he : logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X)
        (weightedLogWedge R B[X] Y q a v) =
        weightedLogWedge R B[X] Y (q + 1) a (Fin.cons (Sum.inl X) v) := by
      simp only [weightedLogWedge, map_smul, logWedgeLeft_ιMulti]
      congr 2
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he]
    change LogFormMaps.map R B[X] Y B y (CoefficientDeRham.evaluationHom R B) _ (q + 1) _ = 0
    rw [LogFormMaps.map_weightedLogWedge]
    unfold weightedLogWedge
    have hz : (fun i => logDifferentialGenerator R B y
        (Sum.map (CoefficientDeRham.evaluationHom R B) id
          ((Fin.cons (Sum.inl X) v : Fin (q + 1) → Sum B[X] I) i))) 0 = 0 := by
      simp [logDifferentialGenerator]
    rw [(exteriorPower.ιMulti B (q + 1)).map_coord_zero 0 hz, smul_zero]

/-- Tangential polynomial tensors evaluate by their constant coefficient. -/
theorem evaluate_tangential_coeff (q : ℕ) (a : T q) :
    evaluate R B y q (tangential R B y q a) =
      LogPolynomialCoordinates.tensorCoefficients R B y q 1 (Submodule.Quotient.mk a) 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul p w =>
    rw [evaluate_tangential, LogPolynomialCoordinates.tensorCoefficients_mk]
    exact (PolynomialModuleCoordinates.polynomialTensorEquiv_tmul_coeff B _ p w 0).symm
  | add a b ha hb => simp only [map_add, Submodule.Quotient.mk_add, ha, hb, Pi.add_apply]

/-- Splitting reassembles a form from its tangential and normal-first tensors. -/
theorem reassemble (q : ℕ) (w : E (q + 1)) :
    w = tangential R B y (q + 1) (LogPolynomialCoordinates.split R B y q w).1 +
      normal R B y q (LogPolynomialCoordinates.split R B y q w).2 := by
  apply (LogPolynomialCoordinates.split R B y q).injective
  simp only [map_add, split_tangential, split_normal, Prod.mk_add_mk, add_zero, zero_add]

set_option maxHeartbeats 1000000 in
-- The coefficient and quotient actions require additional normalization.
/-- The finite coordinates of a normal-first tensor. -/
theorem finite_normal (q s : ℕ) (a : T q) :
    LogPolynomialCoordinates.finite R B y q s (Submodule.Quotient.mk (normal R B y q a)) =
      (0, LogPolynomialCoordinates.tensorCoefficients R B y q s (Submodule.Quotient.mk a)) := by
  rw [LogPolynomialCoordinates.finite_mk, split_normal]
  simp only [Submodule.Quotient.mk_zero, map_zero]

set_option maxHeartbeats 1000000 in
-- The coefficient and quotient actions require additional normalization.
/-- At pole one, a normal wedge has only its actual divisor restriction as residue. -/
theorem finite_one_wedge (q : ℕ) (w : E q) :
    LogPolynomialCoordinates.finite R B y q 1
      (Submodule.Quotient.mk
        (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X) w)) =
      (0, fun _ => evaluate R B y q w) := by
  cases q with
  | zero =>
    have hw : w = tangential R B y 0 (LogPolynomialCoordinates.splitZero R B y w) := by
      apply (LogPolynomialCoordinates.splitZero R B y).injective
      rw [splitZero_tangential]
    conv_lhs => rw [hw]
    change LogPolynomialCoordinates.finite R B y 0 1
      (Submodule.Quotient.mk (normal R B y 0 _)) = _
    rw [finite_normal]
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hw, evaluate_tangential_coeff, splitZero_tangential]
  | succ q =>
    let a := (LogPolynomialCoordinates.split R B y q w).1
    let b := (LogPolynomialCoordinates.split R B y q w).2
    have hw : w = tangential R B y (q + 1) a + normal R B y q b := reassemble R B y q w
    have hn : logWedgeLeft R B[X] Y (q + 1) (LogCotangent.d R B[X] Y X) w =
        normal R B y (q + 1) a := by
      rw [hw, map_add]
      change normal R B y (q + 1) a +
        logWedgeLeft R B[X] Y (q + 1) (LogCotangent.d R B[X] Y X)
          (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X) _) = _
      rw [logWedgeLeft_self, add_zero]
    rw [hn, finite_normal]
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hw, map_add, evaluate_tangential_coeff]
    change _ = _ + evaluate R B y (q + 1)
      (logWedgeLeft R B[X] Y q (LogCotangent.d R B[X] Y X) _)
    rw [evaluate_wedge, add_zero]

end LogPolynomialResidue
end Projective.CommonResidue
