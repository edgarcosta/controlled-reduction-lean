import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialRepresentatives
import PoleReduction.DifferentialForms.PolynomialModuleJetDifferential

/-! # The differential in split polynomial logarithmic forms

The mixed-generator rules determine differentiation on the tangential and
normal tensor summands. The normal summand has the negative coefficient
differential because dX is placed first.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open scoped Pointwise TensorProduct

namespace Projective.CommonResidue.LogPolynomialSplitDifferential

open LogPolynomialCoordinates LogPolynomialRepresentatives PolynomialModuleDifferential

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
  {I : Type*} (y : I → C)

local notation "yPoly" => fun i => Polynomial.C (y i)
local notation "J" => fun q m : ℕ =>
  QuotSMulTop ((Polynomial.X : Polynomial C) ^ m) (LogForms R (Polynomial C) yPoly q)

private def tangentialJet (q m : ℕ) : Coeff R C y q →ₗ[R] J q m :=
  ((((Polynomial.X : Polynomial C) ^ m •
    (⊤ : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly q))).mkQ).restrictScalars R).comp
      ((tangential R C y q).restrictScalars R)

private def normalJet (q m : ℕ) : Coeff R C y q →ₗ[R] J (q + 1) m :=
  let K : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly (q + 1)) :=
    (Polynomial.X : Polynomial C) ^ m • ⊤
  (K.mkQ.restrictScalars R).comp ((normal R C y q).restrictScalars R)

variable (q m : ℕ) (dB : LogForms R C y q →ₗ[R] LogForms R C y (q + 1))
  (hB : ∀ (b : C) (v : Fin q → Sum C I), dB (weightedLogWedge R C y q b v) =
    weightedLogWedge R C y (q + 1) 1 (Fin.cons (Sum.inl b) v))

include hB
set_option maxHeartbeats 1000000 in
-- The tensor representative calculation crosses the scalar jet quotient.
/-- The mixed-generator rule forces the tangential two-part differential formula. -/
theorem tangential_differential
    (dN : J q (m + 1) →ₗ[R] J (q + 1) m)
    (hN : ∀ (p : Polynomial C) (v : Fin q → Sum (Polynomial C) I),
      dN (Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q p v)) =
        Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly (q + 1) 1
          (Fin.cons (Sum.inl p) v)))
    (a : Coeff R C y q) :
    dN (Submodule.Quotient.mk (tangential R C y q a)) =
      Submodule.Quotient.mk
        (tangential R C y (q + 1)
          (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) dB a) +
        normal R C y q (tensorNormalDerivative C (LogForms R C y q) a)) := by
  let F := dN.comp (tangentialJet R C y q (m + 1))
  let H := (tangentialJet R C y (q + 1) m).comp
      (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) dB) +
    (normalJet R C y q m).comp
      ((tensorNormalDerivative C (LogForms R C y q)).restrictScalars R)
  have hFH : F = H := by
    apply tensorLinearMap_ext R C (LogForms R C y q)
    intro n u
    induction u using logForms_induction R C y q with
    | hz => simp
    | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, hw, hz]
    | hv b v =>
      change dN (Submodule.Quotient.mk (tangential R C y q
          ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q b v))) =
        Submodule.Quotient.mk (tangential R C y (q + 1)
          (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) dB
            ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q b v))) +
        Submodule.Quotient.mk (normal R C y q
          (tensorNormalDerivative C (LogForms R C y q)
            ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q b v)))
      simp only [tensorCoefficientMap_X_pow_tmul, hB, tensorNormalDerivative_X_pow_tmul]
      have ht : (Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q b v =
          Polynomial.monomial n b ⊗ₜ[C] weightedLogWedge R C y q 1 v := by
        simp only [weightedLogWedge, one_smul, monomial_tmul]
      rw [ht]
      have hi : tangential R C y q
          (Polynomial.monomial n b ⊗ₜ[C] weightedLogWedge R C y q 1 v) =
          weightedLogWedge R (Polynomial C) yPoly q (Polynomial.monomial n b)
            (fun i => (v i).map Polynomial.C id) := by
        simp only [weightedLogWedge, one_smul, tangential_tmul_ιMulti]
        congr 2
        funext i
        exact restrictionLinear_logDifferentialGenerator R C y (Polynomial C) (v i)
      simp only [hi, hN, tangential_monomial_wedge, Submodule.Quotient.mk_add]
      congr 1
      rw [monomial_mul_nat_tmul]
      simp only [weightedLogWedge, one_smul, map_nsmul]
  exact (LinearMap.congr_fun hFH a).trans (Submodule.Quotient.mk_add _).symm

set_option maxHeartbeats 1000000 in
-- The tensor representative calculation crosses the scalar jet quotient.
/-- The normal-first summand contributes the negative coefficient differential. -/
theorem normal_differential
    (dN : J (q + 1) (m + 1) →ₗ[R] J (q + 2) m)
    (hN : ∀ (p : Polynomial C) (v : Fin (q + 1) → Sum (Polynomial C) I),
      dN (Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly (q + 1) p v)) =
        Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly (q + 2) 1
          (Fin.cons (Sum.inl p) v)))
    (b : Coeff R C y q) :
    dN (Submodule.Quotient.mk (normal R C y q b)) =
      Submodule.Quotient.mk (-normal R C y (q + 1)
        (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) dB b)) := by
  let F := dN.comp (normalJet R C y q (m + 1))
  let H := -((normalJet R C y (q + 1) m).comp
    (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) dB))
  have hFH : F = H := by
    apply tensorLinearMap_ext R C (LogForms R C y q)
    intro n u
    induction u using logForms_induction R C y q with
    | hz => simp
    | ha w z hw hz => simp only [TensorProduct.tmul_add, map_add, hw, hz]
    | hv a v =>
      change dN (Submodule.Quotient.mk (normal R C y q
          ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q a v))) =
        -Submodule.Quotient.mk (normal R C y (q + 1)
          (tensorCoefficientMap R C (LogForms R C y q) (LogForms R C y (q + 1)) dB
            ((Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q a v)))
      simp only [tensorCoefficientMap_X_pow_tmul, hB]
      have ht : (Polynomial.X ^ n : Polynomial C) ⊗ₜ[C] weightedLogWedge R C y q a v =
          Polynomial.monomial n a ⊗ₜ[C] weightedLogWedge R C y q 1 v := by
        simp only [weightedLogWedge, one_smul, monomial_tmul]
      rw [ht]
      have hi : normal R C y q
          (Polynomial.monomial n a ⊗ₜ[C] weightedLogWedge R C y q 1 v) =
          weightedLogWedge R (Polynomial C) yPoly (q + 1) (Polynomial.monomial n a)
            (Fin.cons (Sum.inl Polynomial.X) (fun i => (v i).map Polynomial.C id)) := by
        simp only [weightedLogWedge, one_smul, normal_tmul_ιMulti, Fin.comp_cons]
        congr 2
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        exact restrictionLinear_logDifferentialGenerator R C y (Polynomial C) (v j)
      simp only [hi, hN, normal_monomial_wedge, Submodule.Quotient.mk_neg]
  exact (LinearMap.congr_fun hFH b).trans (Submodule.Quotient.mk_neg _).symm

end Projective.CommonResidue.LogPolynomialSplitDifferential
