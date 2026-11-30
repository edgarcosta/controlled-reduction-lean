import PoleReduction.DifferentialForms.GeneralFormMaps
import PoleReduction.DifferentialForms.NormalJetExterior
import PoleReduction.DifferentialForms.PolynomialCoefficientExteriorJets
import PoleReduction.DifferentialForms.PolynomialSplitRepresentatives
import PoleReduction.DifferentialForms.PolynomialModuleJetDifferential
import PoleReduction.DifferentialForms.PolynomialFormSequences

/-!
# Identification of a relative polynomial differential in split coordinates

The weighted exact-wedge rules for a coefficient differential and a shifted
polynomial differential force the normal-first split formula. The proof uses
actual tensor coefficient forms and original form quotients. It applies to
any maps with the standard representative characterization and is specialized
to the already constructed intrinsic differential in `SplitNormalJetDeRham`.
-/

noncomputable section
set_option maxSynthPendingDepth 8

open scoped TensorProduct Pointwise
open KaehlerDifferential Polynomial

namespace Projective.PolynomialSplitDifferential

open DifferentialForms PolynomialCoefficientExterior PolynomialModuleDifferential

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

private def tangentialJet (q m : ℕ) : CoefficientForms R B q →ₗ[R] FormJet R B q m :=
  (((PolynomialCotangent.parameterIdeal B) ^ m •
    (⊤ : Submodule B[X] (PolynomialForms R B q))).mkQ.restrictScalars R).comp
      ((tangentialInclusion R B q).restrictScalars R)

private def normalJet (q m : ℕ) : CoefficientForms R B q →ₗ[R] FormJet R B (q + 1) m :=
  (((PolynomialCotangent.parameterIdeal B) ^ m •
    (⊤ : Submodule B[X] (PolynomialForms R B (q + 1)))).mkQ.restrictScalars R).comp
      ((normalInclusion R B q).restrictScalars R)

variable (q m : ℕ)
  (dB : Forms R B q →ₗ[R] Forms R B (q + 1))
  (hB : ∀ (b : B) (w : Fin q → B),
    dB (b • exteriorPower.ιMulti B q (fun i => D R B (w i))) =
      exteriorPower.ιMulti B (q + 1)
        (Fin.cons (D R B b) (fun i => D R B (w i))))

include hB

/-- The weighted exact-wedge characterization forces the two-part formula
on every tangential tensor coefficient form, including exterior degree zero. -/
theorem tangential
    (dP : FormJet R B q (m + 1) →ₗ[R] FormJet R B (q + 1) m)
    (hP : ∀ (p : B[X]) (w : Fin q → B[X]),
      dP (Submodule.Quotient.mk
        (p • exteriorPower.ιMulti B[X] q (fun i => D R B[X] (w i)))) =
      Submodule.Quotient.mk (exteriorPower.ιMulti B[X] (q + 1)
        (Fin.cons (D R B[X] p) (fun i => D R B[X] (w i)))))
    (a : CoefficientForms R B q) :
    dP (Submodule.Quotient.mk (tangentialInclusion R B q a)) =
      Submodule.Quotient.mk
        (tangentialInclusion R B (q + 1)
          (tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB a) +
        normalInclusion R B q (tensorNormalDerivative B (Forms R B q) a)) := by
  let F := dP.comp (tangentialJet R B q (m + 1))
  let G := (tangentialJet R B (q + 1) m).comp
      (tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB) +
    (normalJet R B q m).comp
      ((tensorNormalDerivative B (Forms R B q)).restrictScalars R)
  have hFG : F = G := by
    apply tensorLinearMap_ext R B (Forms R B q)
    intro n u
    let jn := ((TensorProduct.mk B B[X] (Forms R B q)) (X ^ n)).restrictScalars R
    have hn : F.comp jn = G.comp jn := by
      apply forms_linearMap_ext_general R B q
      intro b w
      change dP (Submodule.Quotient.mk (tangentialInclusion R B q
          ((X ^ n : B[X]) ⊗ₜ[B] (b • exteriorPower.ιMulti B q
            (fun i => D R B (w i)))))) =
        Submodule.Quotient.mk (tangentialInclusion R B (q + 1)
          (tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB
            ((X ^ n : B[X]) ⊗ₜ[B] (b • exteriorPower.ιMulti B q
              (fun i => D R B (w i)))))) +
        Submodule.Quotient.mk (normalInclusion R B q
          (tensorNormalDerivative B (Forms R B q)
            ((X ^ n : B[X]) ⊗ₜ[B] (b • exteriorPower.ιMulti B q
              (fun i => D R B (w i))))))
      rw [tensorCoefficientMap_X_pow_tmul, hB, tensorNormalDerivative_X_pow_tmul,
        ← monomial_tmul B (Forms R B q) n b,
        tangentialInclusion_tmul_ιMulti R B q (monomial n b) (fun i => D R B (w i))]
      simp only [map_D, Polynomial.algebraMap_eq]
      rw [hP, PolynomialSplitRepresentatives.tangential_monomial_wedge R B q n b w,
        Submodule.Quotient.mk_add, monomial_mul_nat_tmul]
    exact LinearMap.congr_fun hn u
  exact (LinearMap.congr_fun hFG a).trans (Submodule.Quotient.mk_add _).symm

/-- The weighted representative rules force the negative coefficient
differential on the normal-first tensor summand. -/
theorem normal
    (dP : FormJet R B (q + 1) (m + 1) →ₗ[R] FormJet R B (q + 2) m)
    (hP : ∀ (p : B[X]) (w : Fin (q + 1) → B[X]),
      dP (Submodule.Quotient.mk
        (p • exteriorPower.ιMulti B[X] (q + 1) (fun i => D R B[X] (w i)))) =
      Submodule.Quotient.mk (exteriorPower.ιMulti B[X] (q + 2)
        (Fin.cons (D R B[X] p) (fun i => D R B[X] (w i)))))
    (b : CoefficientForms R B q) :
    dP (Submodule.Quotient.mk (normalInclusion R B q b)) =
      Submodule.Quotient.mk
        (-normalInclusion R B (q + 1)
          (tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB b)) := by
  let F := dP.comp (normalJet R B q (m + 1))
  let G := -((normalJet R B (q + 1) m).comp
    (tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB))
  have hFG : F = G := by
    apply tensorLinearMap_ext R B (Forms R B q)
    intro n u
    let jn := ((TensorProduct.mk B B[X] (Forms R B q)) (X ^ n)).restrictScalars R
    have hn : F.comp jn = G.comp jn := by
      apply forms_linearMap_ext_general R B q
      intro a w
      change dP (Submodule.Quotient.mk (normalInclusion R B q
          ((X ^ n : B[X]) ⊗ₜ[B] (a • exteriorPower.ιMulti B q
            (fun i => D R B (w i)))))) =
        -Submodule.Quotient.mk (normalInclusion R B (q + 1)
          (tensorCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB
            ((X ^ n : B[X]) ⊗ₜ[B] (a • exteriorPower.ιMulti B q
              (fun i => D R B (w i))))))
      rw [tensorCoefficientMap_X_pow_tmul, hB,
        ← monomial_tmul B (Forms R B q) n a,
        normalInclusion_tmul_ιMulti R B q (monomial n a) (fun i => D R B (w i))]
      simp only [map_D, Polynomial.algebraMap_eq]
      have hw :
          (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (w i))) :
            Fin (q + 1) → Ω[B[X]⁄R]) =
          (fun i => D R B[X] ((Fin.cons X (fun j => C (w j)) :
            Fin (q + 1) → B[X]) i)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [hw, hP, ← hw, PolynomialSplitRepresentatives.normal_monomial_wedge R B q n a w,
        Submodule.Quotient.mk_neg]
    exact LinearMap.congr_fun hn u
  exact (LinearMap.congr_fun hFG b).trans (Submodule.Quotient.mk_neg _).symm

set_option maxHeartbeats 1000000 in
-- Both adjacent exterior degrees occur under finite scalar-quotient module towers.
/-- The representative rules identify the actual positive-degree finite
splitting with the explicit coefficient and normal derivative operators. -/
theorem split_pair
    (dB' : Forms R B (q + 1) →ₗ[R] Forms R B (q + 2))
    (hB' : ∀ (b : B) (w : Fin (q + 1) → B),
      dB' (b • exteriorPower.ιMulti B (q + 1) (fun i => D R B (w i))) =
        exteriorPower.ιMulti B (q + 2)
          (Fin.cons (D R B b) (fun i => D R B (w i))))
    (dP : FormJet R B (q + 1) (m + 1) →ₗ[R] FormJet R B (q + 2) m)
    (hP : ∀ (p : B[X]) (w : Fin (q + 1) → B[X]),
      dP (Submodule.Quotient.mk
        (p • exteriorPower.ιMulti B[X] (q + 1) (fun i => D R B[X] (w i)))) =
      Submodule.Quotient.mk (exteriorPower.ιMulti B[X] (q + 2)
        (Fin.cons (D R B[X] p) (fun i => D R B[X] (w i)))))
    (a : CoefficientJet R B (q + 1) (m + 1)) (b : CoefficientJet R B q (m + 1)) :
    jetEquiv R B (q + 1) m (dP ((jetEquiv R B q (m + 1)).symm (a, b))) =
      (tensorJetCoefficientMap R B (Forms R B (q + 1)) (Forms R B (q + 2)) dB' m a,
        tensorJetNormalDerivative R B (Forms R B (q + 1)) m a -
          tensorJetCoefficientMap R B (Forms R B q) (Forms R B (q + 1)) dB m b) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [jetEquiv_symm_mk, Submodule.Quotient.mk_add, map_add,
    tangential R B (q + 1) m dB' hB' dP hP a, normal R B q m dB hB dP hP b, map_add,
    jetEquiv_mk, jetEquiv_mk, tensorJetCoefficientMap_mk,
    tensorJetCoefficientMap_mk, tensorJetNormalDerivative_mk]
  simp only [map_add, map_neg, equiv_tangentialInclusion, equiv_normalInclusion,
    Prod.mk_add_mk, add_zero, zero_add, Prod.neg_mk, neg_zero,
    Submodule.Quotient.mk_neg, Submodule.Quotient.mk_zero,
    sub_eq_add_neg]

omit hB in
/-- The separate degree-zero finite splitting has two outputs and one input
coefficient sequence. -/
theorem zero_split_pair (m : ℕ)
    (dB : Forms R B 0 →ₗ[R] Forms R B 1)
    (hB : ∀ (b : B) (w : Fin 0 → B),
      dB (b • exteriorPower.ιMulti B 0 (fun i => D R B (w i))) =
        exteriorPower.ιMulti B 1
          (Fin.cons (D R B b) (fun i => D R B (w i))))
    (dP : FormJet R B 0 (m + 1) →ₗ[R] FormJet R B 1 m)
    (hP : ∀ (p : B[X]) (w : Fin 0 → B[X]),
      dP (Submodule.Quotient.mk
        (p • exteriorPower.ιMulti B[X] 0 (fun i => D R B[X] (w i)))) =
      Submodule.Quotient.mk (exteriorPower.ιMulti B[X] 1
        (Fin.cons (D R B[X] p) (fun i => D R B[X] (w i)))))
    (a : CoefficientJet R B 0 (m + 1)) :
    jetEquiv R B 0 m
      (dP ((PolynomialFormSequences.finiteZeroToCoefficients R B (m + 1)).symm a)) =
      (tensorJetCoefficientMap R B (Forms R B 0) (Forms R B 1) dB m a,
        tensorJetNormalDerivative R B (Forms R B 0) m a) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change jetEquiv R B 0 m
    (dP (Submodule.Quotient.mk
      ((PolynomialFormSequences.degreeZeroToCoefficients R B).symm a))) = _
  rw [PolynomialFormSequences.degreeZeroToCoefficients_symm_apply,
    tangential R B 0 m dB hB dP hP a, jetEquiv_mk,
    tensorJetCoefficientMap_mk, tensorJetNormalDerivative_mk]
  simp only [map_add, equiv_tangentialInclusion, equiv_normalInclusion,
    Prod.mk_add_mk, add_zero, zero_add]

end Projective.PolynomialSplitDifferential
