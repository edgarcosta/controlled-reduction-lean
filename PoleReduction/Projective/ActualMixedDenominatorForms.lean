import PoleReduction.Projective.ActualMixedDenominatorReduction

/-!
# Local logarithmic reduction of an actual mixed sum of integral forms

The input is the literal sum of extended integral forms divided by their
original nonzero scalar denominators. Each integral input keeps its own pole
bound. Only the actual derivative of the total sum is assumed logarithmic.
The correction consists of integral forms of pole at most `k`, divided by
`c_j*k`, with `1 <= k < m_j+1` for the `j`th original input.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct BigOperators

namespace Projective.ActualMixedDenominatorForms

open DifferentialForms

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

/-- The literal scalar-denominator sum of the original actual integral forms. -/
def mixedInputForm (q : ℕ) (c : J → R) (eta : J → Forms R A q) : Forms K AK q :=
  ∑ j, (algebraMap R K (c j))⁻¹ • relativeFormMap R K A AK q (eta j)

/-- The bounded source class is represented by the specified actual integral form. -/
def boundedSourceClass (q m : ℕ) (eta : Forms R A q)
    (heta : eta ∈ localizedPoleForms R P A t q m) : polePrincipalParts R P A t q m :=
  ⟨(regularLocalizedForms R P A q).mkQ eta,
    (mem_polePrincipalParts_iff R P A t q m _).mpr ⟨eta, heta, rfl⟩⟩

@[simp]
theorem boundedSourceClass_coe (q m : ℕ) (eta : Forms R A q)
    (heta : eta ∈ localizedPoleForms R P A t q m) :
    (boundedSourceClass R P A t q m eta heta : LocalizedPrincipalParts R P A q) =
      (regularLocalizedForms R P A q).mkQ eta := rfl

include hcomm in
/-- The actual input sum has the chosen common ordinary pole bound. -/
theorem mixedInputForm_mem_pole (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R) (eta : J → Forms R A q)
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t q (m j + 1)) :
    mixedInputForm R K A AK q c eta ∈
      localizedPoleForms K PK AK (algebraMap P PK t) q (M + 1) := by
  unfold mixedInputForm
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  obtain ⟨w, hw⟩ := heta j
  rw [← hw, relativeFormMap_localizedPoleFormMap R K P A PK AK hcomm t q (m j + 1) w]
  exact localizedPoleForms_mono K PK AK (algebraMap P PK t) q
    (Nat.succ_le_succ (h j)) ⟨relativeFormMap R K P PK q w, rfl⟩

variable [Algebra.IsPushout R K P PK] [Algebra.IsPushout R K A AK]
  [Module.Flat R K]

local notation "E" => finitePrincipalPartsBaseChangeEquiv R K P A PK AK hcomm t

set_option maxHeartbeats 1000000 in
-- The actual quotient comparison retains the specified source form in every tensor summand.
/-- The literal mixed form represents the actual mixed principal-part total. -/
theorem mixedInputForm_mk (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (m j + 1)) :
    (regularLocalizedForms K PK AK (q + 1)).mkQ
        (mixedInputForm R K A AK (q + 1) c eta) =
      (ActualMixedDenominatorPrimitive.mixedTotal R K P A PK AK hcomm t q m M h c
        (fun j => boundedSourceClass R P A t (q + 1) (m j + 1) (eta j) (heta j)) :
          LocalizedPrincipalParts K PK AK (q + 1)) := by
  let Q := (regularLocalizedForms K PK AK (q + 1)).mkQ.restrictScalars K
  let I := (polePrincipalParts K PK AK (algebraMap P PK t) (q + 1) (M + 1)).subtype
    |>.restrictScalars K
  change Q (mixedInputForm R K A AK (q + 1) c eta) =
    I (ActualMixedDenominatorPrimitive.mixedTotal R K P A PK AK hcomm t q m M h c
      (fun j => boundedSourceClass R P A t (q + 1) (m j + 1) (eta j) (heta j)))
  rw [mixedInputForm, ActualMixedDenominatorPrimitive.mixedTotal]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul]
  apply congrArg (fun z : LocalizedPrincipalParts K PK AK (q + 1) =>
    (algebraMap R K (c j))⁻¹ • z)
  change Q (relativeFormMap R K A AK (q + 1) (eta j)) =
    (E (q + 1) (m j + 1)
      (1 ⊗ₜ[R] boundedSourceClass R P A t (q + 1) (m j + 1) (eta j) (heta j)) :
        LocalizedPrincipalParts K PK AK (q + 1))
  rw [finitePrincipalPartsBaseChangeEquiv_tmul_coe, boundedSourceClass_coe,
    principalPartsBaseChangeEquiv_tmul_mk]
  exact (congrArg ((regularLocalizedForms K PK AK (q + 1)).mkQ)
    (one_smul K (relativeFormMap R K A AK (q + 1) (eta j)))).symm

variable [CharZero K]

omit [Fintype J] [Module.Flat R K] in
/-- Every displayed scalar-and-weight denominator is nonzero in the target field. -/
theorem mixedDenominator_ne_zero (c : J → R) (hden : ∀ j, algebraMap R K (c j) ≠ 0)
    (m : J → ℕ) (j : J) (i : Fin (m j)) :
    algebraMap R K (c j) * ((i.val + 1 : ℕ) : K) ≠ 0 :=
  mul_ne_zero (hden j) (Nat.cast_ne_zero.mpr (by omega))

variable [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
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

include hcomm ht hinj f g fK in
/-- A total with logarithmic derivative admits the original strict mixed-denominator correction. -/
theorem exists_mixedForm_reduction (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R) (_hden : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J → Forms R A (q + 1))
    (heta : ∀ j, eta j ∈ localizedPoleForms R P A t (q + 1) (m j + 1))
    (hx : exteriorDerivative K AK gK (q + 1) (mixedInputForm R K A AK (q + 1) c eta) ∈
      LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 2)) :
    ∃ gamma : ∀ j, Fin (m j) → Forms R A q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      ActualMixedDenominatorPrimitive.mixedForm R K A AK q m c gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      mixedInputForm R K A AK (q + 1) c eta - exteriorDerivative K AK gK q
          (ActualMixedDenominatorPrimitive.mixedForm R K A AK q m c gamma) ∈
        LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 1) := by
  exact ActualMixedDenominatorReduction.exists_mixedForm_reduction
    R K P A PK AK hcomm t ht hinj f g fK gK q m M h c
      (fun j => boundedSourceClass R P A t (q + 1) (m j + 1) (eta j) (heta j))
      (mixedInputForm R K A AK (q + 1) c eta)
      (mixedInputForm_mk R K P A PK AK hcomm t q m M h c eta heta) hx

end Projective.ActualMixedDenominatorForms
