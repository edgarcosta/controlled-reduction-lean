import PoleReduction.Projective.ActualMixedDenominatorForms
import PoleReduction.Projective.IntrinsicResidueDifferential

/-!
# The incoming denominators of the actual logarithmic remainder

The mixed correction keeps its literal denominators `c_j*k`. Its remainder
modulo regular forms is an actual logarithmic generator with regular integral
numerators and only the incoming denominators `c_j`. Applying intrinsic
residue gives the same denominator statement on actual divisor forms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct BigOperators

namespace Projective.ActualMixedDenominatorResidue

open DifferentialForms LogarithmicPrincipalParts ActualMixedDenominatorPrimitive
open ScalarExtendedLogarithmicCoordinates

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u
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
  {J : Type*} [Fintype J]

/-- The regular logarithmic numerator uses only the original scalar denominators. -/
def mixedRegularNumerator (q : ℕ) (c : J → R) (w : J → Forms R P q) :
    Forms K PK q :=
  ∑ j, (algebraMap R K (c j))⁻¹ • relativeFormMap R K P PK q (w j)

variable [Algebra.IsPushout R K P PK] [Algebra.IsPushout R K A AK]
  [Module.Flat R K]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "E" => finitePrincipalPartsBaseChangeEquiv R K P A PK AK hcomm t
local notation "LR" => PrincipalPartPolarCalculus.logarithmicPart R P A t ht hinj
local notation "L" => ScalarExtendedPrincipalPartCoordinates.logarithmicPart
  R K P A PK AK hcomm t ht hinj
local notation "Total" => mixedTotal R K P A PK AK hcomm t

set_option maxHeartbeats 1000000 in
-- The finite tensor, pole-stage, and actual logarithmic quotient maps retain their scalar towers.
/-- The transported logarithmic projection of a mixed total has integral
regular numerators and only the incoming scalar denominators. -/
theorem exists_logarithmicPart_numerators (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    ∃ w : J → Forms R P q,
      (L q M (Total q m M h c x) : LocalizedPrincipalParts K PK AK (q + 1)) =
        logarithmicMap K PK AK (algebraMap P PK t) q
          (mixedRegularNumerator R K P PK q c w) := by
  classical
  let y (j : J) : polePrincipalParts R P A t (q + 1) (M + 1) :=
    polePrincipalPartsInclusion R P A t (q + 1) (Nat.succ_le_succ (h j)) (x j)
  have hy (j : J) : (LR q M (y j) : LocalizedPrincipalParts R P A (q + 1)) ∈
      logarithmicPrincipalParts R P A t (q + 1) :=
    (mem_logarithmic_iff_eq_logarithmicPart R P A t ht hinj q M (LR q M (y j))).mpr
      (PrincipalPartPolarCalculus.logarithmicPart_idem R P A t ht hinj q M (y j)).symm
  choose w hw using hy
  refine ⟨w, ?_⟩
  have hstage (j : J) : LR q M (y j) = logarithmicStageMap R P A t q M (w j) :=
    Subtype.ext (hw j).symm
  have hL : L q M (Total q m M h c x) =
      ∑ j, (algebraMap R K (c j))⁻¹ •
        logarithmicStageMap K PK AK (algebraMap P PK t) q M
          (relativeFormMap R K P PK q (w j)) := by
    rw [mixedTotal, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    apply congrArg (fun z : polePrincipalParts K PK AK (algebraMap P PK t)
      (q + 1) (M + 1) => (algebraMap R K (c j))⁻¹ • z)
    rw [← finitePrincipalPartsBaseChangeEquiv_inclusion
      R K P A PK AK hcomm t (q + 1) (Nat.succ_le_succ (h j)),
      LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      ScalarExtendedPrincipalPartCoordinates.logarithmicPart_tmul]
    change E (q + 1) (M + 1) (1 ⊗ₜ[R] LR q M (y j)) = _
    rw [hstage,
      finitePrincipalPartsBaseChangeEquiv_tmul_logarithmicStageMap,
      formsBaseChangeEquiv_tmul]
    exact congrArg (logarithmicStageMap K PK AK (algebraMap P PK t) q M)
      (one_smul K (relativeFormMap R K P PK q (w j)))
  rw [hL]
  let I := (polePrincipalParts K PK AK (algebraMap P PK t) (q + 1) (M + 1)).subtype
    |>.restrictScalars K
  let F := (logarithmicMap K PK AK (algebraMap P PK t) q).restrictScalars K
  change I (∑ j, _) = F (∑ j, _)
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (I.map_smul ((algebraMap R K (c j))⁻¹)
    (logarithmicStageMap K PK AK (algebraMap P PK t) q M
      (relativeFormMap R K P PK q (w j)))).trans
    (F.map_smul ((algebraMap R K (c j))⁻¹) (relativeFormMap R K P PK q (w j))).symm

variable [CharZero K]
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

include hcomm ht hinj f g fK in
/-- Actual mixed local reduction with the precise logarithmic remainder:
the correction adds one strict positive weight, and the residue numerator
has only the incoming scalar denominators. -/
theorem exists_mixedForm_reduction_with_numerators (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R) (_hden : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (m j + 1))
    (hx : exteriorDerivative K AK gK (q + 1)
      (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta) ∈
        LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 2)) :
    ∃ gamma : ∀ j, Fin (m j) → Forms R A q, ∃ w : J → Forms R P q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      mixedForm R K A AK q m c gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      (regularLocalizedForms K PK AK (q + 1)).mkQ
          (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta -
            exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma)) =
        logarithmicMap K PK AK (algebraMap P PK t) q
          (mixedRegularNumerator R K P PK q c w) := by
  let := Fintype.ofFinite σK
  let x (j : J) := ActualMixedDenominatorForms.boundedSourceClass R P A t
    (q + 1) (m j + 1) (eta j) (heta j)
  let alpha := ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta
  have halpha : (regularLocalizedForms K PK AK (q + 1)).mkQ alpha =
      (Total q m M h c x : LocalizedPrincipalParts K PK AK (q + 1)) :=
    ActualMixedDenominatorForms.mixedInputForm_mk
      R K P A PK AK hcomm t q m M h c eta heta
  obtain ⟨gamma, hp, hbound, hclass⟩ :=
    exists_mixedForm R K P A PK AK hcomm t ht hinj q m M h c x
  obtain ⟨w, hw⟩ := exists_logarithmicPart_numerators
    R K P A PK AK hcomm t ht hinj q m M h c x
  refine ⟨gamma, w, hp, hbound, ?_⟩
  have hx' : (boundedPrincipalPartDifferential K PK AK fK gK (algebraMap P PK t)
      (q + 1) (M + 1) (Total q m M h c x) : LocalizedPrincipalParts K PK AK (q + 2)) ∈
        logarithmicPrincipalParts K PK AK (algebraMap P PK t) (q + 2) := by
    rw [boundedPrincipalPartDifferential_coe, ← halpha, principalPartDifferential_mk]
    exact hx
  have hd := ActualMixedDenominatorReduction.mixed_differential_identity
    R K P A PK AK hcomm t ht hinj f g fK gK q m M h c x hx'
  change (regularLocalizedForms K PK AK (q + 1)).mkQ
    (alpha - exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma)) = _
  rw [map_sub, ← principalPartDifferential_mk K PK AK fK gK q,
    hclass, halpha]
  have hd' := congrArg
    (fun z : polePrincipalParts K PK AK (algebraMap P PK t) (q + 1) (M + 1) =>
      (z : LocalizedPrincipalParts K PK AK (q + 1))) hd
  rw [boundedPrincipalPartDifferential_coe] at hd'
  rw [hd', Submodule.coe_sub, sub_sub_cancel]
  exact hw

section IntrinsicResidue

variable [Algebra.FormallySmooth K (PK ⧸ Ideal.span {algebraMap P PK t})]
  (htK : Function.Injective ((algebraMap P PK t) * ·))
  (hinjK : ∀ q, Function.Injective (formMapAlgebraLinear K PK AK q))

omit [Algebra R AK] [IsScalarTower R K AK] [IsScalarTower R PK AK]
  [Algebra.IsPushout R K P PK] [Module.Flat R K]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})] [CharZero K] in
/-- Intrinsic residue of a mixed logarithmic numerator uses precisely the
incoming scalar denominators and actual restriction to the divisor. -/
theorem residue_mixedRegularNumerator (q : ℕ) (c : J → R) (w : J → Forms R P q) :
    IntrinsicLogarithmicResidue.residue K PK AK (algebraMap P PK t) htK hinjK q
        (IntrinsicLogarithmicResidue.logarithmicGenerator K PK AK (algebraMap P PK t) q
          (mixedRegularNumerator R K P PK q c w)) =
      ∑ j, (algebraMap R K (c j))⁻¹ •
        formMap K PK (PK ⧸ Ideal.span {algebraMap P PK t}) q
          (relativeFormMap R K P PK q (w j)) := by
  rw [IntrinsicLogarithmicResidue.residue_generator, mixedRegularNumerator, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (formMap K PK (PK ⧸ Ideal.span {algebraMap P PK t}) q).map_smul _ _

include hcomm ht hinj f g fK in
/-- The actual mixed local correction has intrinsic residue with only its
incoming scalar denominators. All extra hypotheses are explicit local
regularity and smoothness hypotheses for the actual generic-fiber residue. -/
theorem exists_mixedForm_reduction_with_residue (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R) (hden : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (m j + 1))
    (hx : exteriorDerivative K AK gK (q + 1)
      (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta) ∈
        LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 2)) :
    ∃ gamma : ∀ j, Fin (m j) → Forms R A q, ∃ w : J → Forms R P q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      mixedForm R K A AK q m c gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      ∃ hlog : ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta -
          exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma) ∈
            LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 1),
        IntrinsicLogarithmicResidue.residue K PK AK (algebraMap P PK t) htK hinjK q
            ⟨(regularLocalizedForms K PK AK (q + 1)).mkQ
              (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta -
                exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma)), hlog⟩ =
          ∑ j, (algebraMap R K (c j))⁻¹ •
            formMap K PK (PK ⧸ Ideal.span {algebraMap P PK t}) q
              (relativeFormMap R K P PK q (w j)) := by
  obtain ⟨gamma, w, hp, hbound, heq⟩ := exists_mixedForm_reduction_with_numerators
    R K P A PK AK hcomm t ht hinj f g fK gK q m M h c hden eta heta hx
  have hlog : ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta -
      exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma) ∈
        LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 1) := by
    change (regularLocalizedForms K PK AK (q + 1)).mkQ _ ∈
      logarithmicPrincipalParts K PK AK (algebraMap P PK t) (q + 1)
    rw [heq]
    exact ⟨mixedRegularNumerator R K P PK q c w, rfl⟩
  refine ⟨gamma, w, hp, hbound, hlog, ?_⟩
  have hgen : (⟨(regularLocalizedForms K PK AK (q + 1)).mkQ
        (ActualMixedDenominatorForms.mixedInputForm R K A AK (q + 1) c eta -
          exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma)), hlog⟩ :
      logarithmicPrincipalParts K PK AK (algebraMap P PK t) (q + 1)) =
        IntrinsicLogarithmicResidue.logarithmicGenerator K PK AK (algebraMap P PK t) q
          (mixedRegularNumerator R K P PK q c w) := Subtype.ext heq
  rw [hgen]
  exact residue_mixedRegularNumerator R K P PK AK t htK hinjK q c w

end IntrinsicResidue

end Projective.ActualMixedDenominatorResidue
