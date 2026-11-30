import PoleReduction.DifferentialForms.PolarStageInclusions

/-!
# Integral corrections in their individual pole stages

For input pole `m+1` and `i : Fin m`, the normal coefficient of weight
`i+1` gives a correction of pole at most `i+1`. The correction is defined
before dividing by any integer or scalar denominator. All constructions
are linear on the actual integral principal-part modules and require no
condition on the differential of the input.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The source and target actual form modules retain their selected coefficient actions.
set_option maxRecDepth 2048

namespace Projective.SingleWeightPrincipalParts

open DifferentialForms
open PolynomialCoefficientSequences (BaseForms)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordZero" => NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
  R P t ht A

/-- The weight-`i+1` correction for a degree-one input is an actual function principal part. -/
def correctionDegreeOne (m : ℕ) (i : Fin m) :
    polePrincipalParts R P A t 1 (m + 1) →ₗ[R]
      polePrincipalParts R P A t 0 (i.val + 1) :=
  (coordZero (i.val + 1) (hinj 0)).symm.toLinearMap.comp
    ((LinearMap.single R (fun _ : Fin (i.val + 1) => BaseForms R B 0) (Fin.last i.val)).comp
      ((-LinearMap.proj i.succ).comp
        ((LinearMap.snd R _ _).comp (coord 0 (m + 1) (hinj 1)).toLinearMap)))

/-- A higher-degree single-weight correction has one sparse tangential coefficient. -/
def correctionPositive (q m : ℕ) (i : Fin m) :
    polePrincipalParts R P A t (q + 2) (m + 1) →ₗ[R]
      polePrincipalParts R P A t (q + 1) (i.val + 1) :=
  (coord q (i.val + 1) (hinj (q + 1))).symm.toLinearMap.comp
    (((LinearMap.single R (fun _ : Fin (i.val + 1) => BaseForms R B (q + 1))
        (Fin.last i.val)).comp
      ((-LinearMap.proj i.succ).comp
        ((LinearMap.snd R _ _).comp (coord (q + 1) (m + 1) (hinj (q + 2))).toLinearMap))).prod 0)

@[simp]
theorem correctionDegreeOne_coordinates (m : ℕ) (i : Fin m)
    (x : polePrincipalParts R P A t 1 (m + 1)) :
    coordZero (i.val + 1) (hinj 0) (correctionDegreeOne R P A t ht hinj m i x) =
      Pi.single (Fin.last i.val) (-(coord 0 (m + 1) (hinj 1) x).2 i.succ) := by
  simp only [correctionDegreeOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.single_apply, LinearMap.neg_apply,
    LinearMap.proj_apply, LinearMap.snd_apply]

@[simp]
theorem correctionPositive_coordinates (q m : ℕ) (i : Fin m)
    (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    coord q (i.val + 1) (hinj (q + 1)) (correctionPositive R P A t ht hinj q m i x) =
      (Pi.single (Fin.last i.val) (-(coord (q + 1) (m + 1) (hinj (q + 2)) x).2 i.succ), 0) := by
  simp only [correctionPositive, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Increasing the correction's pole bound preserves its single tangential weight. -/
theorem correctionDegreeOne_inclusion_coordinates (m : ℕ) (i : Fin m) {n : ℕ}
    (h : i.val + 1 ≤ n) (x : polePrincipalParts R P A t 1 (m + 1)) :
    coordZero n (hinj 0)
        (polePrincipalPartsInclusion R P A t 0 h (correctionDegreeOne R P A t ht hinj m i x)) =
      Pi.single (Fin.castLE h (Fin.last i.val)) (-(coord 0 (m + 1) (hinj 1) x).2 i.succ) := by
  rw [PolarStageInclusions.finiteZeroPrincipalPartCoordinates_inclusion_le,
    correctionDegreeOne_coordinates, PolarStageInclusions.extendLE_single]

/-- The higher correction has the same sparse coordinates at every larger pole stage. -/
theorem correctionPositive_inclusion_coordinates (q m : ℕ) (i : Fin m) {n : ℕ}
    (h : i.val + 1 ≤ n) (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    coord q n (hinj (q + 1))
        (polePrincipalPartsInclusion R P A t (q + 1) h
          (correctionPositive R P A t ht hinj q m i x)) =
      (Pi.single (Fin.castLE h (Fin.last i.val))
        (-(coord (q + 1) (m + 1) (hinj (q + 2)) x).2 i.succ), 0) := by
  rw [PolarStageInclusions.finitePrincipalPartCoordinates_inclusion_le,
    correctionPositive_coordinates, PolarStageInclusions.includePositiveLE_apply,
    PolarStageInclusions.extendLE_single, map_zero]

/-- The selected residue of a positive-degree correction is zero. -/
theorem residue_correctionPositive (q m : ℕ) (i : Fin m)
    (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    NormalPolarPrincipalPartCoordinates.residueCandidate R P t ht A q i.val (hinj (q + 1))
      (correctionPositive R P A t ht hinj q m i x) = 0 := by
  rw [NormalPolarPrincipalPartCoordinates.residueCandidate_apply, correctionPositive_coordinates]
  rfl

/-- The integral own-pole correction in every positive input degree,
including functions as output. -/
def correction (q m : ℕ) (i : Fin m) :
    polePrincipalParts R P A t (q + 1) (m + 1) →ₗ[R]
      polePrincipalParts R P A t q (i.val + 1) :=
  match q with
  | 0 => correctionDegreeOne R P A t ht hinj m i
  | q + 1 => correctionPositive R P A t ht hinj q m i

/-- The correction index is positive and strictly below the original input pole bound. -/
theorem correction_weight_bounds (m : ℕ) (i : Fin m) :
    1 ≤ i.val + 1 ∧ i.val + 1 < m + 1 := by omega

/-- Every own-pole class has an actual integral representative with the same individual bound. -/
theorem exists_correction_representative (q m : ℕ) (i : Fin m)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    ∃ gamma : Forms R A q, gamma ∈ localizedPoleForms R P A t q (i.val + 1) ∧
      (regularLocalizedForms R P A q).mkQ gamma =
        (correction R P A t ht hinj q m i x : LocalizedPrincipalParts R P A q) :=
  (mem_polePrincipalParts_iff R P A t q (i.val + 1) _).mp
    (correction R P A t ht hinj q m i x).property

end Projective.SingleWeightPrincipalParts
