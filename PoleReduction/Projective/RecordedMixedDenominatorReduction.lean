import PoleReduction.Projective.ActualMixedDenominatorResidue
import PoleReduction.DifferentialForms.DecreasingDenominatorRecords

/-!
# An actual local reduction appends one strict denominator weight

The input records carry the original scalar and all previous weights. The
actual mixed-form reduction constructs the next integral numerators. Their
denominators are the extended records, with exactly one new positive weight
strictly below the incoming own pole bound. Only the derivative of the total
input is assumed logarithmic.

The ambient localization, smooth quotient, and regular-form injectivity
hypotheses are those of the existing generic local reduction. Applications
to projective intersections must derive them from the original geometry.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped TensorProduct BigOperators

namespace Projective.RecordedMixedDenominatorReduction

open DifferentialForms DecreasingDenominatorRecords

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u

section Correction

variable (R K A AK : Type u) [CommRing R] [Field K] [CommRing A] [CommRing AK]
  [Algebra R K] [Algebra R A] [Algebra R AK] [Algebra K AK] [Algebra A AK]
  [IsScalarTower R A AK] [IsScalarTower R K AK] [SMulCommClass K A AK]
  {J : Type*} [Fintype J] {source current : J → ℕ}

/-- Each actual numerator is divided by its original scalar and the full extended path. -/
def correctionForm (q : ℕ) (records : ∀ j, Record R (source j) (current j))
    (gamma : ∀ j, Fin (current j - 1) → Forms R A q) : Forms K AK q :=
  ∑ e : NextIndex current,
    (algebraMap R K (extendFamily records e).denominator)⁻¹ •
      relativeFormMap R K A AK q (gamma e.1 e.2)

/-- The recorded sum is the existing actual mixed correction, with no scalar clearing. -/
theorem correctionForm_eq_mixedForm (q : ℕ)
    (records : ∀ j, Record R (source j) (current j))
    (gamma : ∀ j, Fin (current j - 1) → Forms R A q) :
    correctionForm R K A AK q records gamma =
      ActualMixedDenominatorPrimitive.mixedForm R K A AK q
        (fun j => current j - 1) (fun j => (records j).denominator) gamma := by
  simp only [correctionForm, ActualMixedDenominatorPrimitive.mixedForm,
    Fintype.sum_sigma, extendFamily_denominator, map_mul, map_natCast]

end Correction

section Reduction

variable (R K P A PK AK : Type u)
  [CommRing R] [Field K] [CommRing P] [CommRing A] [CommRing PK] [CommRing AK]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra R PK] [Algebra R AK]
  [Algebra P A] [Algebra P PK] [Algebra A AK] [Algebra K PK] [Algebra K AK]
  [Algebra PK AK]
  [IsScalarTower R P A] [IsScalarTower R P PK] [IsScalarTower R A AK]
  [IsScalarTower R K PK] [IsScalarTower R K AK] [IsScalarTower K PK AK]
  [IsScalarTower R PK AK]
  [SMulCommClass K P PK] [SMulCommClass K A AK]
  (hcomm : ∀ p : P, algebraMap PK AK (algebraMap P PK p) =
    algebraMap A AK (algebraMap P A p))
  (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PK t) AK]
  [Algebra.IsPushout R K P PK] [Algebra.IsPushout R K A AK]
  [Module.Flat R K] [CharZero K]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))
  {σ τ σK τK : Type*}
  [Finite σ] [LinearOrder σ] [Finite τ] [LinearOrder τ]
  [Finite σK] [LinearOrder σK] [Fintype τK] [LinearOrder τK]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  [Algebra (MvPolynomial σK K) PK] [IsScalarTower K (MvPolynomial σK K) PK]
  [Algebra (MvPolynomial τK K) AK] [IsScalarTower K (MvPolynomial τK K) AK]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (fK : MvPolynomial σK K) [IsLocalization.Away fK PK]
  (gK : MvPolynomial τK K) [IsLocalization.Away gK AK]
  {J : Type*} [Fintype J]

include hcomm ht hinj f g fK in
/-- Actual local reduction appends one smaller positive weight to each incoming record. -/
theorem exists_recorded_reduction (q M : ℕ) (source current : J → ℕ)
    (hsource : ∀ j, 1 ≤ source j) (hbound : ∀ j, current j ≤ M + 1)
    (records : ∀ j, Record R (source j) (current j))
    (hden : ∀ j, algebraMap R K (records j).originalScalar ≠ 0)
    (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (current j))
    (hx : exteriorDerivative K AK gK (q + 1)
        (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
          (fun j => (records j).denominator) eta) ∈
      LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 2)) :
    ∃ gamma : ∀ j, Fin (current j - 1) → Forms R A q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      correctionForm R K A AK q records gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
          (fun j => (records j).denominator) eta -
          exteriorDerivative K AK gK q (correctionForm R K A AK q records gamma) ∈
        LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 1) := by
  have hcurrent (j : J) : 1 ≤ current j :=
    (records j).path.current_pos (hsource j)
  have hnative (j : J) : current j - 1 ≤ M :=
    Nat.sub_le_iff_le_add.mpr (hbound j)
  have hpole (j : J) : eta j ∈
      localizedPoleForms R P A t (q + 1) (current j - 1 + 1) := by
    simpa only [Nat.sub_add_cancel (hcurrent j)] using heta j
  obtain ⟨gamma, hgamma, hpole, hrem⟩ :=
    ActualMixedDenominatorForms.exists_mixedForm_reduction
      R K P A PK AK hcomm t ht hinj f g fK gK q
      (fun j => current j - 1) M hnative (fun j => (records j).denominator)
      (fun j => (records j).denominator_ne_zero (hden j)) eta hpole hx
  exact ⟨gamma, hgamma, by simpa only [correctionForm_eq_mixedForm] using hpole,
    by simpa only [correctionForm_eq_mixedForm] using hrem⟩

section IntrinsicResidue

variable [Algebra.FormallySmooth K (PK ⧸ Ideal.span {algebraMap P PK t})]
  (htK : Function.Injective ((algebraMap P PK t) * ·))
  (hinjK : ∀ q, Function.Injective (formMapAlgebraLinear K PK AK q))

include hcomm ht hinj f g fK in
/-- The correction appends a strict weight, while its intrinsic residue uses
only the incoming records. The residue numerators are actual restrictions
of integral regular forms on the ambient localization. -/
theorem exists_recorded_reduction_with_residue (q M : ℕ) (source current : J → ℕ)
    (hsource : ∀ j, 1 ≤ source j) (hbound : ∀ j, current j ≤ M + 1)
    (records : ∀ j, Record R (source j) (current j))
    (hden : ∀ j, algebraMap R K (records j).originalScalar ≠ 0)
    (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (current j))
    (hx : exteriorDerivative K AK gK (q + 1)
        (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
          (fun j => (records j).denominator) eta) ∈
      LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 2)) :
    ∃ gamma : ∀ j, Fin (current j - 1) → Forms R A q, ∃ w : J → Forms R P q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      correctionForm R K A AK q records gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      ∃ hlog : ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
            (fun j => (records j).denominator) eta -
          exteriorDerivative K AK gK q (correctionForm R K A AK q records gamma) ∈
            LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 1),
        IntrinsicLogarithmicResidue.residue K PK AK (algebraMap P PK t) htK hinjK q
            ⟨(regularLocalizedForms K PK AK (q + 1)).mkQ
              (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1)
                  (fun j => (records j).denominator) eta -
                exteriorDerivative K AK gK q (correctionForm R K A AK q records gamma)),
              hlog⟩ =
          ∑ j, (algebraMap R K (records j).denominator)⁻¹ •
            formMap K PK (PK ⧸ Ideal.span {algebraMap P PK t}) q
              (relativeFormMap R K P PK q (w j)) := by
  have hcurrent (j : J) : 1 ≤ current j :=
    (records j).path.current_pos (hsource j)
  have hnative (j : J) : current j - 1 ≤ M :=
    Nat.sub_le_iff_le_add.mpr (hbound j)
  have hpole (j : J) : eta j ∈
      localizedPoleForms R P A t (q + 1) (current j - 1 + 1) := by
    simpa only [Nat.sub_add_cancel (hcurrent j)] using heta j
  simpa only [correctionForm_eq_mixedForm] using
    ActualMixedDenominatorResidue.exists_mixedForm_reduction_with_residue
      R K P A PK AK hcomm t ht hinj f g fK gK htK hinjK q
      (fun j => current j - 1) M hnative (fun j => (records j).denominator)
      (fun j => (records j).denominator_ne_zero (hden j)) eta hpole hx

end IntrinsicResidue

end Reduction

end Projective.RecordedMixedDenominatorReduction
