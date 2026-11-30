import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialZeroCoordinates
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
      (i := (0 : Fin (q + 2))) (j := (1 : Fin (q + 2))) rfl (by simp)
  exact LinearMap.congr_fun h w

namespace LogPolynomialResidue

local notation "Y" => fun i => C (y i)
local notation "M" => fun q => (LogForms R B y q : Type _)
local notation "E" => fun q => (LogForms R B[X] Y q : Type _)
local notation "T" => LogPolynomialCoordinates.Coeff R B y

/-- Polynomial coefficient forms included as tangential forms. -/
def tangential (q : ℕ) : T q →ₗ[B[X]] E q :=
  LogPolynomialRepresentatives.tangential R B y q

/-- Polynomial coefficient forms with the normal differential placed first. -/
def normal (q : ℕ) : T q →ₗ[B[X]] E (q + 1) :=
  LogPolynomialRepresentatives.normal R B y q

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
    rw [tangential, LogPolynomialRepresentatives.tangential_tmul]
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
      exact (Fin.comp_cons (logDifferentialGenerator R B[X] Y) (Sum.inl X) v).symm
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
  simp only [tangential, normal, map_add, LogPolynomialRepresentatives.split_tangential,
    LogPolynomialRepresentatives.split_normal, Prod.mk_add_mk, add_zero, zero_add]

set_option maxHeartbeats 1000000 in
-- The coefficient and quotient actions require additional normalization.
/-- The finite coordinates of a normal-first tensor. -/
theorem finite_normal (q s : ℕ) (a : T q) :
    LogPolynomialCoordinates.finite R B y q s (Submodule.Quotient.mk (normal R B y q a)) =
      (0, LogPolynomialCoordinates.tensorCoefficients R B y q s (Submodule.Quotient.mk a)) := by
  rw [normal, LogPolynomialCoordinates.finite_mk, LogPolynomialRepresentatives.split_normal]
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
      exact (LogPolynomialRepresentatives.splitZero_tangential R B y _).symm
    conv_lhs => rw [hw]
    change LogPolynomialCoordinates.finite R B y 0 1
      (Submodule.Quotient.mk (normal R B y 0 _)) = _
    rw [finite_normal]
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hw, evaluate_tangential_coeff, tangential,
      LogPolynomialRepresentatives.splitZero_tangential]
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
