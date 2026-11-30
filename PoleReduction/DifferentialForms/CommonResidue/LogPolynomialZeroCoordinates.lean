import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialRepresentatives

/-! # Degree-zero logarithmic polynomial coefficients -/

noncomputable section

open scoped TensorProduct

namespace Projective.CommonResidue.LogPolynomialRepresentatives

open LogPolynomialCoordinates

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
  {I : Type*} (y : I → C)

/-- In degree zero the polynomial coefficient splitting inverts tangential inclusion. -/
@[simp] theorem splitZero_tangential (a : Coeff R C y 0) :
    splitZero R C y (tangential R C y 0 a) = a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p w =>
    induction w using logForms_induction R C y 0 with
    | hz => simp
    | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, hw, hz]
    | hv b v =>
      simp only [weightedLogWedge, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      apply (splitZero R C y).symm.injective
      simp only [LinearEquiv.symm_apply_apply]
      simp only [splitZero, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
        ExteriorBaseChange.equiv_symm_tmul_ιMulti, LinearEquiv.symm_symm, map_smul,
        exteriorPower.zeroEquiv_ιMulti, tangential_tmul_ιMulti]
      apply (polynomialLogExteriorZeroEquiv R C y).injective
      simp only [LinearEquiv.apply_symm_apply, map_smul, polynomialLogExteriorZeroEquiv_ιMulti,
        smul_eq_mul, mul_one]

/-- Every degree-zero polynomial form is its tangential coefficient form. -/
theorem splitZero_symm (a : Coeff R C y 0) :
    (splitZero R C y).symm a = tangential R C y 0 a := by
  apply (splitZero R C y).injective
  rw [LinearEquiv.apply_symm_apply, splitZero_tangential]

end Projective.CommonResidue.LogPolynomialRepresentatives
