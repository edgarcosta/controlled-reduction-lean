import PoleReduction.DifferentialForms.PolynomialCoefficientSequences

/-! # Finite and completed coefficient sequences for polynomial forms -/

noncomputable section

open scoped Pointwise TensorProduct
open Polynomial KaehlerDifferential

namespace Projective.PolynomialFormSequences

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

open PolynomialCoefficientExterior
open PolynomialCoefficientSequences (BaseForms)

local notation "I" => PolynomialCotangent.parameterIdeal B

/-- Finite coefficient sequences in positive form degree, normal factor last. -/
def finiteEquiv (q m : ℕ) : FormJet R B (q + 1) m ≃ₗ[B]
    (Fin m → BaseForms R B (q + 1)) × (Fin m → BaseForms R B q) :=
  (((PolynomialCoefficientExterior.jetEquiv R B q m).restrictScalars B[X]).restrictScalars
    B).trans ((PolynomialCoefficientSequences.finiteEquiv R B (q + 1) m).prodCongr
      (PolynomialCoefficientSequences.finiteEquiv R B q m))

/-- Sequence coordinates on the actual completed positive-degree form module. -/
def completedEquiv (q : ℕ) : CompletedForms R B (q + 1) ≃ₗ[B]
    (ℕ → BaseForms R B (q + 1)) × (ℕ → BaseForms R B q) :=
  (((PolynomialCoefficientExterior.completedEquiv R B q).restrictScalars B[X]).restrictScalars
    B).trans ((PolynomialCoefficientSequences.completedEquiv R B (q + 1)).prodCongr
      (PolynomialCoefficientSequences.completedEquiv R B q))

/-- Finite evaluation takes the corresponding prefix of both sequences. -/
theorem completedEquiv_eval (q m : ℕ) (x : CompletedForms R B (q + 1)) :
    finiteEquiv R B q m
        (AdicCompletion.eval I (PolynomialForms R B (q + 1)) m x) =
      ((fun i => (completedEquiv R B q x).1 i.val),
        (fun i => (completedEquiv R B q x).2 i.val)) := by
  apply Prod.ext
  · exact PolynomialCoefficientSequences.completedEquiv_eval R B (q + 1) m
      (PolynomialCoefficientExterior.completedEquiv R B q x).1
  · exact PolynomialCoefficientSequences.completedEquiv_eval R B q m
      (PolynomialCoefficientExterior.completedEquiv R B q x).2

/-- Inverse sequence coordinates have the prescribed finite two-part prefix. -/
theorem completedEquiv_symm_eval (q m : ℕ)
    (c : (ℕ → BaseForms R B (q + 1)) × (ℕ → BaseForms R B q)) :
    AdicCompletion.eval I (PolynomialForms R B (q + 1)) m
        ((completedEquiv R B q).symm c) =
      (finiteEquiv R B q m).symm
        ((fun i => c.1 i.val), (fun i => c.2 i.val)) := by
  apply (finiteEquiv R B q m).injective
  rw [completedEquiv_eval, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Finite whole-form coordinates commute with lowering the jet order. -/
theorem finiteEquiv_truncate (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : FormJet R B (q + 1) n) :
    finiteEquiv R B q m
        (AdicCompletion.transitionMap I (PolynomialForms R B (q + 1)) h x) =
      ((fun i => (finiteEquiv R B q n x).1 ⟨i.val, lt_of_lt_of_le i.isLt h⟩),
        (fun i => (finiteEquiv R B q n x).2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩)) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The actual completed adic stage is simultaneous initial-coefficient vanishing. -/
theorem mem_idealPower_iff (q m : ℕ) (x : CompletedForms R B (q + 1)) :
    x ∈ I ^ m • (⊤ : Submodule B[X] (CompletedForms R B (q + 1))) ↔
      (∀ n < m, (completedEquiv R B q x).1 n = 0) ∧
        (∀ n < m, (completedEquiv R B q x).2 n = 0) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval («I» := I)
    (M := PolynomialForms R B (q + 1)) (n := m)
    (Submodule.fg_span_singleton (X : B[X])), LinearMap.mem_ker,
    ← (finiteEquiv R B q m).map_eq_zero_iff, completedEquiv_eval]
  change ((fun i : Fin m => (completedEquiv R B q x).1 i.val),
    (fun i : Fin m => (completedEquiv R B q x).2 i.val)) = (0, 0) ↔ _
  simp only [Prod.mk.injEq, funext_iff, Pi.zero_apply, Fin.forall_iff]

/-- Degree-zero original forms identified with degree-zero coefficient forms,
using only the canonical exterior degree-zero equivalences and base change. -/
def degreeZeroToCoefficients : PolynomialForms R B 0 ≃ₗ[B[X]] CoefficientForms R B 0 :=
  (degreeZeroEquiv R B).trans
    ((exteriorPower.zeroEquiv B[X] (PolynomialCotangent.CoefficientForms R B)).symm.trans
      (coefficientEquiv R B 0))

/-- In degree zero the inverse coefficient map is exactly the original
tangential inclusion, with no normal component. -/
theorem degreeZeroToCoefficients_symm_apply (w : CoefficientForms R B 0) :
    (degreeZeroToCoefficients R B).symm w = tangentialInclusion R B 0 w := by
  apply (degreeZeroEquiv R B).injective
  change degreeZeroEquiv R B
      ((degreeZeroEquiv R B).symm
        (exteriorPower.zeroEquiv B[X] (PolynomialCotangent.CoefficientForms R B)
          ((coefficientEquiv R B 0).symm w))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun
    (exteriorPower.zeroEquiv_naturality (mapBaseChange R B B[X]))
      ((coefficientEquiv R B 0).symm w)).symm

@[simp]
theorem degreeZeroToCoefficients_tangentialInclusion (w : CoefficientForms R B 0) :
    degreeZeroToCoefficients R B (tangentialInclusion R B 0 w) = w := by
  rw [← degreeZeroToCoefficients_symm_apply, LinearEquiv.apply_symm_apply]

private def reduceEquiv {S M N : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (J : Ideal S) (e : M ≃ₗ[S] N) :
    (M ⧸ (J • (⊤ : Submodule S M))) ≃ₗ[S ⧸ J]
      N ⧸ (J • (⊤ : Submodule S N)) where
  __ := e.toLinearMap.reduceModIdeal J
  invFun := e.symm.toLinearMap.reduceModIdeal J
  left_inv x := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (e.symm (e w)) = _
    rw [LinearEquiv.symm_apply_apply]
  right_inv x := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (e (e.symm w)) = _
    rw [LinearEquiv.apply_symm_apply]

/-- Degree-zero finite form jets as coefficient jets. -/
def finiteZeroToCoefficients (m : ℕ) :
    FormJet R B 0 m ≃ₗ[B[X] ⧸ I ^ m] CoefficientJet R B 0 m :=
  reduceEquiv (I ^ m) (degreeZeroToCoefficients R B)

/-- Degree-zero finite sequence coordinates, retaining the actual degree-zero exterior power. -/
def finiteZeroEquiv (m : ℕ) : FormJet R B 0 m ≃ₗ[B] (Fin m → BaseForms R B 0) :=
  (((finiteZeroToCoefficients R B m).restrictScalars B[X]).restrictScalars B).trans
    (PolynomialCoefficientSequences.finiteEquiv R B 0 m)

end Projective.PolynomialFormSequences
