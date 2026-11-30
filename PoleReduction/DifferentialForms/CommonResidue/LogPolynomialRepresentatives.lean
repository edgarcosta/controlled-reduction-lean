import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogDifferentialIdentities
import PoleReduction.DifferentialForms.PolynomialSplitRepresentatives

/-! # Polynomial representatives of logarithmic coefficient forms

Coefficient forms include tangentially, and wedging dX first gives the normal
summand. Monomial representatives exhibit the negative normal-first sign.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped TensorProduct

namespace Projective.CommonResidue.LogPolynomialRepresentatives

open LogPolynomialCoordinates

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
  {I : Type*} (y : I → C)

local notation "yPoly" => fun i => Polynomial.C (y i)

/-- Extend the constant inclusion of logarithmic coefficient forms by polynomial scalars. -/
def tangential (q : ℕ) : Coeff R C y q →ₗ[Polynomial C] LogForms R (Polynomial C) yPoly q :=
  LinearMap.liftBaseChange (Polynomial C) (logFormMap R C y (Polynomial C) q)

@[simp] theorem tangential_tmul (q : ℕ) (p : Polynomial C) (w : LogForms R C y q) :
    tangential R C y q (p ⊗ₜ[C] w) = p • logFormMap R C y (Polynomial C) q w :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- Include the normal summand with dX first. -/
def normal (q : ℕ) : Coeff R C y q →ₗ[Polynomial C] LogForms R (Polynomial C) yPoly (q + 1) :=
  (logWedgeLeft R (Polynomial C) yPoly q (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)).comp
    (tangential R C y q)

@[simp] theorem tangential_tmul_ιMulti (q : ℕ) (p : Polynomial C)
    (v : Fin q → LogCotangent R C y) :
    tangential R C y q (p ⊗ₜ[C] exteriorPower.ιMulti C q v) =
      p • exteriorPower.ιMulti (Polynomial C) q
        (fun i => LogCotangent.restrictionLinear R C y (Polynomial C) (v i)) := by
  rw [tangential_tmul, logFormMap_ιMulti]

@[simp] theorem normal_tmul_ιMulti (q : ℕ) (p : Polynomial C)
    (v : Fin q → LogCotangent R C y) :
    normal R C y q (p ⊗ₜ[C] exteriorPower.ιMulti C q v) =
      p • exteriorPower.ιMulti (Polynomial C) (q + 1)
        (Fin.cons (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)
          (fun i => LogCotangent.restrictionLinear R C y (Polynomial C) (v i))) := by
  simp only [normal, LinearMap.comp_apply, tangential_tmul_ιMulti, map_smul, logWedgeLeft_ιMulti]

/-- The tangential inclusion is the first summand of the polynomial splitting. -/
@[simp] theorem split_tangential (q : ℕ) (a : Coeff R C y (q + 1)) :
    split R C y q (tangential R C y (q + 1) a) = (a, 0) := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, Prod.mk_add_mk, add_zero]
  | tmul p w =>
    have hw : ∀ w : LogForms R C y (q + 1),
        split R C y q (tangential R C y (q + 1) (p ⊗ₜ[C] w)) = (p ⊗ₜ[C] w, 0) := by
      intro w
      induction w using logForms_induction R C y (q + 1) with
      | hz => simp; rfl
      | hv a v =>
        simp only [weightedLogWedge, TensorProduct.tmul_smul, tangential_tmul_ιMulti, split,
          LinearEquiv.trans_apply, map_smul,
          polynomialLogExteriorEquiv_tangential_generator, LinearEquiv.prodCongr_apply,
          Prod.smul_mk, map_zero, ExteriorBaseChange.equiv_ιMulti_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero]
      | ha w z hw hz =>
        simp only [TensorProduct.tmul_add, map_add, hw, hz, Prod.mk_add_mk, add_zero]
    exact hw w

/-- The normal inclusion is the second summand of the polynomial splitting. -/
@[simp] theorem split_normal (q : ℕ) (b : Coeff R C y q) :
    split R C y q (normal R C y q b) = (0, b) := by
  induction b using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, Prod.mk_add_mk, add_zero]
  | tmul p w =>
    have hw : ∀ w : LogForms R C y q,
        split R C y q (normal R C y q (p ⊗ₜ[C] w)) = (0, p ⊗ₜ[C] w) := by
      intro w
      induction w using logForms_induction R C y q with
      | hz => simp; rfl
      | hv a v =>
        simp only [weightedLogWedge, TensorProduct.tmul_smul, normal_tmul_ιMulti, split,
          LinearEquiv.trans_apply, map_smul,
          polynomialLogExteriorEquiv_normal_generator, LinearEquiv.prodCongr_apply,
          Prod.smul_mk, map_zero, ExteriorBaseChange.equiv_ιMulti_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero]
      | ha w z hw hz =>
        simp only [TensorProduct.tmul_add, map_add, hw, hz, Prod.mk_add_mk, add_zero]
    exact hw w

/-- The inverse splitting reconstructs the two summands with dX first. -/
theorem split_symm (q : ℕ) (a : Coeff R C y (q + 1)) (b : Coeff R C y q) :
    (split R C y q).symm (a, b) = tangential R C y (q + 1) a + normal R C y q b := by
  apply (split R C y q).injective
  simp only [LinearEquiv.apply_symm_apply, map_add, split_tangential, split_normal,
    Prod.mk_add_mk, add_zero, zero_add]


/-- The logarithmic differential of a monomial has coefficient and normal parts. -/
theorem d_monomial (n : ℕ) (b : C) :
    LogCotangent.d R (Polynomial C) yPoly (Polynomial.monomial n b) =
      (Polynomial.X ^ n : Polynomial C) • LogCotangent.d R (Polynomial C) yPoly (Polynomial.C b) +
        Polynomial.monomial (n - 1) (b * n) •
          LogCotangent.d R (Polynomial C) yPoly Polynomial.X := by
  simpa only [LogCotangent.d_apply, map_add, map_smul] using
    congrArg (LogCotangent.ofKaehler R (Polynomial C) yPoly)
      (PolynomialSplitRepresentatives.D_monomial R C n b)

/-- Monomial mixed wedges differentiate into their tangential and normal contributions. -/
theorem tangential_monomial_wedge (q n : ℕ) (b : C) (v : Fin q → Sum C I) :
    weightedLogWedge R (Polynomial C) yPoly (q + 1) 1
      (Fin.cons (Sum.inl (Polynomial.monomial n b))
        (fun i => (v i).map Polynomial.C id)) =
      tangential R C y (q + 1)
        ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C]
          weightedLogWedge R C y (q + 1) 1 (Fin.cons (Sum.inl b) v)) +
      normal R C y q
        (Polynomial.monomial (n - 1) (b * n) ⊗ₜ[C] weightedLogWedge R C y q 1 v) := by
  simp only [weightedLogWedge, one_smul, Fin.comp_cons,
    tangential_tmul_ιMulti, normal_tmul_ιMulti]
  change exteriorPower.ιMulti (Polynomial C) (q + 1)
      (Fin.cons (LogCotangent.d R (Polynomial C) yPoly (Polynomial.monomial n b)) _) = _
  rw [d_monomial, ← logWedgeLeft_ιMulti]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, logWedgeLeft_ιMulti]
  congr 2
  · congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (LogCotangent.restrictionLinear_d R C y (Polynomial C) b).symm
    · exact (restrictionLinear_logDifferentialGenerator R C y (Polynomial C) (v j)).symm
  · congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact (restrictionLinear_logDifferentialGenerator R C y (Polynomial C) (v j)).symm

/-- A normal-first monomial wedge gives the negative coefficient differential. -/
theorem normal_monomial_wedge (q n : ℕ) (b : C) (v : Fin q → Sum C I) :
    weightedLogWedge R (Polynomial C) yPoly (q + 2) 1
      (Fin.cons (Sum.inl (Polynomial.monomial n b))
        (Fin.cons (Sum.inl Polynomial.X) (fun i => (v i).map Polynomial.C id))) =
      -normal R C y (q + 1)
        ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C]
          weightedLogWedge R C y (q + 1) 1 (Fin.cons (Sum.inl b) v)) := by
  simp only [weightedLogWedge, one_smul, Fin.comp_cons, normal_tmul_ιMulti]
  change exteriorPower.ιMulti (Polynomial C) (q + 2)
      (Fin.cons (LogCotangent.d R (Polynomial C) yPoly (Polynomial.monomial n b))
        (Fin.cons (LogCotangent.d R (Polynomial C) yPoly Polynomial.X) _)) = _
  rw [d_monomial, ← logWedgeLeft_ιMulti]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, logWedgeLeft_ιMulti]
  rw [Projective.ExteriorCons.iotaMulti_cons_cons_self, smul_zero, add_zero,
    Projective.ExteriorCons.iotaMulti_cons_cons_swap, smul_neg]
  congr 3
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (LogCotangent.restrictionLinear_d R C y (Polynomial C) b).symm
  · exact (restrictionLinear_logDifferentialGenerator R C y (Polynomial C) (v k)).symm

end Projective.CommonResidue.LogPolynomialRepresentatives
