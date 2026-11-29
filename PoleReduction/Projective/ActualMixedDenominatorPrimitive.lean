import PoleReduction.Projective.ScalarExtendedPolarPrimitive
import PoleReduction.DifferentialForms.FinitePolarMixedDenominators

/-!
# Actual mixed-denominator primitives from the original integral corrections

Each term comes from an integral correction in its own pole stage, followed
by actual finite scalar extension and actual pole inclusion. The identities
are unconditional in the input derivatives. They retain the selected
integral coordinates and do not select independent generic-fiber sections.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The actual source and target principal-part modules retain their original scalar actions.
set_option maxRecDepth 2048
open scoped TensorProduct BigOperators

namespace Projective.ActualMixedDenominatorPrimitive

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
  [Algebra.IsPushout R K P PK] [Algebra.IsPushout R K A AK]
  [Module.Flat R K]
  (hcomm : ∀ p : P, algebraMap PK AK (algebraMap P PK p) =
    algebraMap A AK (algebraMap P A p))
  (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PK t) AK]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "H" => fun q : ℕ => K ⊗[R] G q
local notation "rho" => fun q : ℕ => TensorProduct.mk R K (G q) 1
local notation "E" => finitePrincipalPartsBaseChangeEquiv R K P A PK AK hcomm t
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordK" => ScalarExtendedPrincipalPartCoordinates.positive
  R K P A PK AK hcomm t ht hinj
local notation "coordKZero" => ScalarExtendedPrincipalPartCoordinates.degreeZero
  R K P A PK AK hcomm t ht hinj

variable {J : Type*} [Fintype J]

/-- The actual finite total, with scalar denominators kept separate from pole denominators. -/
def mixedTotal (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    polePrincipalParts K PK AK (algebraMap P PK t) (q + 1) (M + 1) :=
  ∑ j, (algebraMap R K (c j))⁻¹ •
    polePrincipalPartsInclusion K PK AK (algebraMap P PK t) (q + 1)
      (Nat.succ_le_succ (h j)) (E (q + 1) (m j + 1) (1 ⊗ₜ[R] x j))

/-- The actual correction retains every integral own-pole class and every denominator `c_j*k`. -/
def mixedCorrection (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    polePrincipalParts K PK AK (algebraMap P PK t) q M :=
  ∑ j, ∑ i : Fin (m j),
    (algebraMap R K (c j) * ((i.val + 1 : ℕ) : K))⁻¹ •
      polePrincipalPartsInclusion K PK AK (algebraMap P PK t) q
        ((Nat.succ_le_of_lt i.isLt).trans (h j))
        (E q (i.val + 1) (1 ⊗ₜ[R]
          SingleWeightPrincipalParts.correction R P A t ht hinj q (m j) i (x j)))

set_option maxHeartbeats 1000000 in
-- The finite sums compare the original quotient modules with their tensor-coordinate modules.
/-- Transported coordinates of the actual total are exactly the finite mixed coefficient sum. -/
theorem mixedTotal_coordinates (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    coordK q (M + 1) (mixedTotal R K P A PK AK hcomm t q m M h c x) =
      FinitePolarMixedDenominators.mixedTotal R K G H rho q m M h c
        (fun j => coord q (m j + 1) (hinj (q + 1)) (x j)) := by
  rw [mixedTotal, FinitePolarMixedDenominators.mixedTotal, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,
    ScalarExtendedPrincipalPartCoordinates.positive_inclusion R K P A PK AK hcomm t ht hinj
      q (Nat.succ_le_succ (h j)),
    ScalarExtendedPrincipalPartCoordinates.positive_tmul]
  rfl

/-- A scalar-extended integral function correction retains its own sparse coefficient array. -/
theorem correctionDegreeOne_coordinates (m : ℕ) (i : Fin m)
    (x : polePrincipalParts R P A t 1 (m + 1)) :
    coordKZero (i.val + 1)
        (E 0 (i.val + 1) (1 ⊗ₜ[R]
          SingleWeightPrincipalParts.correctionDegreeOne R P A t ht hinj m i x)) =
      FinitePolarMixedDenominators.singleWeightImage R (G 0) (H 0) (rho 0) m i
        (coord 0 (m + 1) (hinj 1) x).2 := by
  rw [ScalarExtendedPrincipalPartCoordinates.degreeZero_tmul,
    SingleWeightPrincipalParts.correctionDegreeOne_coordinates]
  rfl

/-- Higher integral corrections retain their sparse tangential array and zero normal array. -/
theorem correctionPositive_coordinates (q m : ℕ) (i : Fin m)
    (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    coordK q (i.val + 1)
        (E (q + 1) (i.val + 1) (1 ⊗ₜ[R]
          SingleWeightPrincipalParts.correctionPositive R P A t ht hinj q m i x)) =
      (FinitePolarMixedDenominators.singleWeightImage R (G (q + 1)) (H (q + 1))
        (rho (q + 1)) m i (coord (q + 1) (m + 1) (hinj (q + 2)) x).2,
        (0 : Fin (i.val + 1) → H q)) := by
  rw [ScalarExtendedPrincipalPartCoordinates.positive_tmul,
    SingleWeightPrincipalParts.correctionPositive_coordinates]
  apply Prod.ext
  · rfl
  · funext j
    simp

set_option maxHeartbeats 1000000 in
-- Function coordinates retain the nested actual scalar-extension and pole-module actions.
/-- The actual function correction has the original mixed sparse coordinates. -/
theorem mixedCorrection_degreeZero_coordinates (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t 1 (m j + 1)) :
    coordKZero M (mixedCorrection R K P A PK AK hcomm t ht hinj 0 m M h c x) =
      FinitePolarMixedDenominators.mixedCorrection R K (G 0) (H 0) (rho 0) m M h c
        (fun j => (coord 0 (m j + 1) (hinj 1) (x j)).2) := by
  rw [mixedCorrection, FinitePolarMixedDenominators.mixedCorrection, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,
    ScalarExtendedPrincipalPartCoordinates.degreeZero_inclusion R K P A PK AK hcomm t ht hinj
      ((Nat.succ_le_of_lt i.isLt).trans (h j))]
  change _ • PolarStageInclusions.extendLE K (H 0) _
    (coordKZero (i.val + 1) (E 0 (i.val + 1)
      (1 ⊗ₜ[R] SingleWeightPrincipalParts.correctionDegreeOne R P A t ht hinj
        (m j) i (x j)))) = _
  rw [correctionDegreeOne_coordinates]

set_option maxHeartbeats 1000000 in
-- Both coordinate arrays are compared through the original finite tensor-module structures.
/-- Higher actual corrections have the original mixed tangential sum and no normal component. -/
theorem mixedCorrection_positive_coordinates (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 2) (m j + 1)) :
    coordK q M (mixedCorrection R K P A PK AK hcomm t ht hinj (q + 1) m M h c x) =
      (FinitePolarMixedDenominators.mixedCorrection R K (G (q + 1)) (H (q + 1))
        (rho (q + 1)) m M h c
          (fun j => (coord (q + 1) (m j + 1) (hinj (q + 2)) (x j)).2),
        (0 : Fin M → H q)) := by
  let L := LinearMap.inl K (Fin M → H (q + 1)) (Fin M → H q)
  change coordK q M _ = L (FinitePolarMixedDenominators.mixedCorrection
    R K (G (q + 1)) (H (q + 1)) (rho (q + 1)) m M h c
      (fun j => (coord (q + 1) (m j + 1) (hinj (q + 2)) (x j)).2))
  rw [mixedCorrection, FinitePolarMixedDenominators.mixedCorrection]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  apply congrArg (fun z : (Fin M → H (q + 1)) × (Fin M → H q) =>
    (algebraMap R K (c j) * ((i.val + 1 : ℕ) : K))⁻¹ • z)
  rw [ScalarExtendedPrincipalPartCoordinates.positive_inclusion R K P A PK AK hcomm t ht hinj
    q ((Nat.succ_le_of_lt i.isLt).trans (h j))]
  change PolarStageInclusions.includePositiveLE K H _ q
    (coordK q (i.val + 1) (E (q + 1) (i.val + 1)
      (1 ⊗ₜ[R] SingleWeightPrincipalParts.correctionPositive R P A t ht hinj
        q (m j) i (x j)))) = _
  rw [correctionPositive_coordinates, PolarStageInclusions.includePositiveLE_apply, map_zero]
  rfl

set_option maxHeartbeats 1000000 in
-- The actual function primitive is recognized through its transported finite equivalence.
/-- The actual function primitive has exactly the original scalar and integer denominators. -/
theorem primitiveDegreeOne_mixedTotal (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, polePrincipalParts R P A t 1 (m j + 1)) :
    ScalarExtendedPolarPrimitive.primitiveDegreeOne R K P A PK AK hcomm t ht hinj M
        (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
        (mixedTotal R K P A PK AK hcomm t 0 m M h c x) =
      mixedCorrection R K P A PK AK hcomm t ht hinj 0 m M h c x := by
  apply (coordKZero M).injective
  rw [ScalarExtendedPolarPrimitive.primitiveDegreeOne_coordinates, mixedTotal_coordinates,
    FinitePolarMixedDenominators.primitiveDegreeOne_mixedTotal,
    mixedCorrection_degreeZero_coordinates]

set_option maxHeartbeats 1000000 in
-- Higher actual primitive coordinates retain the same integral source arrays and pole stages.
/-- Higher actual primitives retain every integral correction and its individual strict bound. -/
theorem primitivePositive_mixedTotal (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 2) (m j + 1)) :
    ScalarExtendedPolarPrimitive.primitivePositive R K P A PK AK hcomm t ht hinj q M
        (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
        (mixedTotal R K P A PK AK hcomm t (q + 1) m M h c x) =
      mixedCorrection R K P A PK AK hcomm t ht hinj (q + 1) m M h c x := by
  apply (coordK q M).injective
  rw [ScalarExtendedPolarPrimitive.primitivePositive_coordinates, mixedTotal_coordinates,
    FinitePolarMixedDenominators.primitivePositive_mixedTotal,
    mixedCorrection_positive_coordinates]

/-- The actual mixed-sum identity holds in every positive input degree without closedness. -/
theorem primitive_mixedTotal (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    ScalarExtendedPolarPrimitive.primitive R K P A PK AK hcomm t ht hinj q M
        (fun i => (((i.val + 1 : ℕ) : K))⁻¹)
        (mixedTotal R K P A PK AK hcomm t q m M h c x) =
      mixedCorrection R K P A PK AK hcomm t ht hinj q m M h c x := by
  cases q with
  | zero => exact primitiveDegreeOne_mixedTotal R K P A PK AK hcomm t ht hinj m M h c x
  | succ q => exact primitivePositive_mixedTotal R K P A PK AK hcomm t ht hinj q m M h c x

omit [Fintype J] in
/-- All integral corrections admit actual form representatives with their individual bounds. -/
theorem exists_integralRepresentatives (q : ℕ) (m : J → ℕ)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    ∃ gamma : ∀ j, Fin (m j) → Forms R A q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      ∀ j i, (regularLocalizedForms R P A q).mkQ (gamma j i) =
        (SingleWeightPrincipalParts.correction R P A t ht hinj q (m j) i (x j) :
          LocalizedPrincipalParts R P A q) := by
  classical
  choose gamma hp hc using fun j i =>
    SingleWeightPrincipalParts.exists_correction_representative R P A t ht hinj q (m j) i (x j)
  exact ⟨gamma, hp, hc⟩

/-- The literal finite sum of extended integral forms with denominators `c_j*k`. -/
def mixedForm (q : ℕ) (m : J → ℕ) (c : J → R)
    (gamma : ∀ j, Fin (m j) → Forms R A q) : Forms K AK q :=
  ∑ j, ∑ i : Fin (m j),
    (algebraMap R K (c j) * ((i.val + 1 : ℕ) : K))⁻¹ •
      relativeFormMap R K A AK q (gamma j i)

include hcomm in
omit [Algebra.IsPushout R K P PK] [Algebra.IsPushout R K A AK]
  [Module.Flat R K] [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})] in
/-- Individual pole bounds give the expected common bound for the literal form sum. -/
theorem mixedForm_mem_pole (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (gamma : ∀ j, Fin (m j) → Forms R A q)
    (hg : ∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) :
    mixedForm R K A AK q m c gamma ∈
      localizedPoleForms K PK AK (algebraMap P PK t) q M := by
  unfold mixedForm
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  obtain ⟨w, hw⟩ := hg j i
  rw [← hw, relativeFormMap_localizedPoleFormMap R K P A PK AK hcomm t q (i.val + 1) w]
  exact localizedPoleForms_mono K PK AK (algebraMap P PK t) q
    ((Nat.succ_le_of_lt i.isLt).trans (h j)) ⟨relativeFormMap R K P PK q w, rfl⟩

set_option maxHeartbeats 1000000 in
-- The literal form quotient and the included finite principal-part quotient retain their actions.
/-- Any chosen integral representatives reconstruct the actual mixed principal-part correction. -/
theorem mixedForm_mk (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1))
    (gamma : ∀ j, Fin (m j) → Forms R A q)
    (hg : ∀ j i, (regularLocalizedForms R P A q).mkQ (gamma j i) =
      (SingleWeightPrincipalParts.correction R P A t ht hinj q (m j) i (x j) :
        LocalizedPrincipalParts R P A q)) :
    (regularLocalizedForms K PK AK q).mkQ (mixedForm R K A AK q m c gamma) =
      (mixedCorrection R K P A PK AK hcomm t ht hinj q m M h c x :
        LocalizedPrincipalParts K PK AK q) := by
  let Q := (regularLocalizedForms K PK AK q).mkQ.restrictScalars K
  let I := (polePrincipalParts K PK AK (algebraMap P PK t) q M).subtype.restrictScalars K
  change Q (mixedForm R K A AK q m c gamma) =
    I (mixedCorrection R K P A PK AK hcomm t ht hinj q m M h c x)
  rw [mixedForm, mixedCorrection]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  apply congrArg (fun z : LocalizedPrincipalParts K PK AK q =>
    (algebraMap R K (c j) * ((i.val + 1 : ℕ) : K))⁻¹ • z)
  change Q (relativeFormMap R K A AK q (gamma j i)) =
    (E q (i.val + 1) (1 ⊗ₜ[R]
      SingleWeightPrincipalParts.correction R P A t ht hinj q (m j) i (x j)) :
        LocalizedPrincipalParts K PK AK q)
  rw [finitePrincipalPartsBaseChangeEquiv_tmul_coe, ← hg j i,
    principalPartsBaseChangeEquiv_tmul_mk]
  exact (congrArg ((regularLocalizedForms K PK AK q).mkQ)
    (one_smul K (relativeFormMap R K A AK q (gamma j i)))).symm

/-- The literal mixed correction has integral numerators with each individual strict pole bound. -/
theorem exists_mixedForm (q : ℕ) (m : J → ℕ) (M : ℕ) (h : ∀ j, m j ≤ M)
    (c : J → R) (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1)) :
    ∃ gamma : ∀ j, Fin (m j) → Forms R A q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      mixedForm R K A AK q m c gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      (regularLocalizedForms K PK AK q).mkQ (mixedForm R K A AK q m c gamma) =
        (mixedCorrection R K P A PK AK hcomm t ht hinj q m M h c x :
          LocalizedPrincipalParts K PK AK q) := by
  obtain ⟨gamma, hp, hc⟩ := exists_integralRepresentatives R P A t ht hinj q m x
  exact ⟨gamma, hp, mixedForm_mem_pole R K P A PK AK hcomm t q m M h c gamma hp,
    mixedForm_mk R K P A PK AK hcomm t ht hinj q m M h c x gamma hc⟩

end Projective.ActualMixedDenominatorPrimitive
