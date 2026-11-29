import PoleReduction.DifferentialForms.PoleNumeratorDifferential
import PoleReduction.DifferentialForms.LocalizedDeRhamNaturality
import PoleReduction.DifferentialForms.PrincipalPartPoleMaps

/-!
# The actual exterior differential on principal parts

Restriction of regular forms commutes with exterior differentiation.  Thus the
actual localized exterior derivative descends to the quotient by regular
forms.  Its bounded stages increase ordinary pole order by at most one, and
its regular numerator is the corrected operator already constructed on
`PoleNumeratorJet`.  No injectivity of restriction is needed for the quotient
differential or its pole bound.
-/

noncomputable section
set_option maxSynthPendingDepth 8
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] numeratorCoefficientTower

-- Use the coefficient-module projection used by the actual exterior derivative.
local instance (priority := 2100) principalPartsIntermediateTower (q : Nat) :
    @IsScalarTower R P (Forms R A q) _
      (inferInstance :
        Module P (Forms R A q)).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
      (coefficientModule R A q).toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap P A (algebraMap R P r)) • w = (algebraMap R A r) • w
  rw [← IsScalarTower.algebraMap_apply R P A]

/-- Restriction of actual forms preserves left exterior multiplication. -/
theorem formMap_wedgeLeft (q : ℕ) (v : Ω[P⁄R]) (w : Forms R P q) :
    formMap R P A (q + 1) (wedgeLeft R P q v w) =
      wedgeLeft R A q (KaehlerDifferential.map R R P A v) (formMap R P A q w) := by
  have h : (formMapAlgebraLinear R P A (q + 1)).comp (wedgeLeft R P q v) =
      ((wedgeLeft R A q (KaehlerDifferential.map R R P A v)).restrictScalars P).comp
        (formMapAlgebraLinear R P A q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, formMapAlgebraLinear_apply,
      wedgeLeft_ιMulti, formMap_ιMulti]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact LinearMap.congr_fun h w

variable {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]

include f in
omit [Fintype σ] in
/-- The ordinary localized derivative preserves the image of regular forms. -/
theorem exteriorDerivative_mem_regularLocalizedForms [Finite σ] (q : ℕ) (w : Forms R A q)
    (hw : w ∈ regularLocalizedForms R P A q) :
    exteriorDerivative R A g q w ∈ regularLocalizedForms R P A (q + 1) := by
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨v, rfl⟩ := hw
  exact ⟨exteriorDerivative R P f q v, formMap_exteriorDerivative R P A f g q v⟩

/-- Exterior differentiation on actual localized forms modulo regular forms. -/
def principalPartDifferential (q : ℕ) :
    LocalizedPrincipalParts R P A q →ₗ[R] LocalizedPrincipalParts R P A (q + 1) := by
  let J := regularLocalizedForms R P A q
  let K := regularLocalizedForms R P A (q + 1)
  let F : (Forms R A q ⧸ J.restrictScalars R) →ₗ[R]
      Forms R A (q + 1) ⧸ K.restrictScalars R :=
    (J.restrictScalars R).mapQ (K.restrictScalars R) (exteriorDerivative R A g q)
      (fun w hw => exteriorDerivative_mem_regularLocalizedForms R P A f g q w hw)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp]
theorem principalPartDifferential_mk (q : ℕ) (w : Forms R A q) :
    principalPartDifferential R P A f g q ((regularLocalizedForms R P A q).mkQ w) =
      (regularLocalizedForms R P A (q + 1)).mkQ (exteriorDerivative R A g q w) := rfl

/-- The quotient differential retains the universal Kaehler derivation in degree zero. -/
theorem principalPartDifferential_zero_mk (a : A) :
    principalPartDifferential R P A f g 0 ((regularLocalizedForms R P A 0).mkQ
      ((exteriorPower.zeroEquiv A Ω[A⁄R]).symm a)) =
      (regularLocalizedForms R P A 1).mkQ
        ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a)) := by
  rw [principalPartDifferential_mk, exteriorDerivative_zero]

/-- The actual quotient differential squares to zero in every degree. -/
theorem principalPartDifferential_sq (q : ℕ) (w : LocalizedPrincipalParts R P A q) :
    principalPartDifferential R P A f g (q + 1)
      (principalPartDifferential R P A f g q w) = 0 := by
  obtain ⟨v, rfl⟩ := (regularLocalizedForms R P A q).mkQ_surjective w
  rw [principalPartDifferential_mk, principalPartDifferential_mk,
    exteriorDerivative_sq, map_zero]

/-- Principal parts of actual localized forms, with their descended de Rham differential. -/
def principalPartDeRhamComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R (LocalizedPrincipalParts R P A q))
    (fun q => ModuleCat.ofHom (principalPartDifferential R P A f g q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact principalPartDifferential_sq R P A f g q w)

theorem principalPartDeRhamComplex_d (q : ℕ) :
    (principalPartDeRhamComplex R P A f g).d q (q + 1) =
      ModuleCat.ofHom (principalPartDifferential R P A f g q) := by
  simp only [principalPartDeRhamComplex, CochainComplex.of_d]

/-- The ordinary form quotient is a map of actual de Rham cochain complexes. -/
def principalPartDeRhamQuotient :
    localizedDeRhamComplex R A g ⟶ principalPartDeRhamComplex R P A f g :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom ((regularLocalizedForms R P A q).mkQ.restrictScalars R))
    (fun q => by
      rw [localizedDeRhamComplex_d, principalPartDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact (principalPartDifferential_mk R P A f g q w).symm)

variable (t : P) [IsLocalization.Away t A]

/-- The actual localized quotient rule, with its regular exterior-form numerator. -/
theorem exteriorDerivative_localizedPoleFormMap (q m : ℕ) (w : Forms R P q) :
    exteriorDerivative R A g q (localizedPoleFormMap R P A t q m w) =
      localizedPoleFormMap R P A t (q + 1) (m + 1)
        (poleNumeratorDifferential R P f t q m w) := by
  let s := IsLocalization.Away.invSelf (S := A) t
  have hs : s * algebraMap P A t = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf t
  have hpow : s ^ (m + 1) * algebraMap P A t = s ^ m := by
    rw [pow_succ, mul_assoc, hs, mul_one]
  change exteriorDerivative R A g q (s ^ m • formMap R P A q w) =
    s ^ (m + 1) • formMap R P A (q + 1) (poleNumeratorDifferential R P f t q m w)
  rw [exteriorDerivative_smul, D_inverse_pow R A (algebraMap P A t) s hs m,
    ← formMap_exteriorDerivative R P A f g q w, poleNumeratorDifferential_apply,
    map_sub, formMap_smul, map_nsmul, formMap_wedgeLeft, KaehlerDifferential.map_D]
  simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_smul, hpow]
  rw [← Nat.cast_smul_eq_nsmul A]
  module

/-- Differentiating an actual pole representative uses the corrected numerator formula. -/
theorem principalPartDifferential_polePrincipalPartMap (q m : ℕ) (w : Forms R P q) :
    principalPartDifferential R P A f g q (polePrincipalPartMap R P A t q m w) =
      polePrincipalPartMap R P A t (q + 1) (m + 1)
        (poleNumeratorDifferential R P f t q m w) := by
  rw [polePrincipalPartMap_apply, principalPartDifferential_mk,
    exteriorDerivative_localizedPoleFormMap R P A f g t, polePrincipalPartMap_apply]

/-- The actual exterior derivative raises ordinary geometric pole order by at most one. -/
theorem principalPartDifferential_mem_polePrincipalParts (q m : ℕ)
    (w : LocalizedPrincipalParts R P A q) (hw : w ∈ polePrincipalParts R P A t q m) :
    principalPartDifferential R P A f g q w ∈
      polePrincipalParts R P A t (q + 1) (m + 1) := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨poleNumeratorDifferential R P f t q m v,
    (principalPartDifferential_polePrincipalPartMap R P A f g t q m v).symm⟩

/-- The actual differential restricted to a bounded principal-part stage. -/
def boundedPrincipalPartDifferential (q m : ℕ) :
    polePrincipalParts R P A t q m →ₗ[R]
      polePrincipalParts R P A t (q + 1) (m + 1) :=
  ((principalPartDifferential R P A f g q).comp
    ((polePrincipalParts R P A t q m).subtype.restrictScalars R)).codRestrict
      ((polePrincipalParts R P A t (q + 1) (m + 1)).restrictScalars R)
      (fun w => principalPartDifferential_mem_polePrincipalParts R P A f g t q m w w.property)

@[simp]
theorem boundedPrincipalPartDifferential_coe (q m : ℕ)
    (w : polePrincipalParts R P A t q m) :
    (boundedPrincipalPartDifferential R P A f g t q m w :
      LocalizedPrincipalParts R P A (q + 1)) =
      principalPartDifferential R P A f g q w := rfl

/-- Consecutive bounded principal-part differentials square to zero. -/
theorem boundedPrincipalPartDifferential_sq (q m : ℕ)
    (w : polePrincipalParts R P A t q m) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1)
      (boundedPrincipalPartDifferential R P A f g t q m w) = 0 := by
  apply Subtype.ext
  exact principalPartDifferential_sq R P A f g q w

/-- The zero-pole stage contributes no differential. -/
theorem boundedPrincipalPartDifferential_pole_zero (q : ℕ) :
    boundedPrincipalPartDifferential R P A f g t q 0 = 0 := by
  apply LinearMap.ext
  intro w
  rw [polePrincipalParts_zero_eq R P A t q w, map_zero, LinearMap.zero_apply]

/-- Increasing the pole bound commutes with the actual bounded differential. -/
theorem boundedPrincipalPartDifferential_inclusion (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : polePrincipalParts R P A t q m) :
    boundedPrincipalPartDifferential R P A f g t q n
        (polePrincipalPartsInclusion R P A t q h w) =
      polePrincipalPartsInclusion R P A t (q + 1) (Nat.add_le_add_right h 1)
        (boundedPrincipalPartDifferential R P A f g t q m w) := by
  apply Subtype.ext
  rfl

/-- The numerator differential also commutes with numerator multiplication for
an arbitrary increase of pole bound. -/
theorem poleNumeratorJetDifferential_poleMap (q : ℕ) {m n : ℕ} (h : m ≤ n)
    (w : PoleNumeratorJet R P t q m) :
    poleNumeratorJetDifferential R P f t q n (poleNumeratorJetPoleMap R P t q h w) =
      poleNumeratorJetPoleMap R P t (q + 1) (Nat.add_le_add_right h 1)
        (poleNumeratorJetDifferential R P f t q m w) := by
  obtain ⟨v, rfl⟩ := (poleNumeratorMultiples R P t q m).mkQ_surjective w
  rw [poleNumeratorJetPoleMap_mk, poleNumeratorJetDifferential_mk,
    poleNumeratorJetDifferential_mk, poleNumeratorJetPoleMap_mk,
    poleNumeratorDifferential_raise_le R P f t q h]
  rw [Nat.add_sub_add_right]

/-- The numerator-jet equivalence intertwines the independently constructed actual
and regular-numerator differentials. -/
theorem poleNumeratorJetEquivPrincipalParts_differential (q m : ℕ)
    (hinj : Function.Injective (formMapAlgebraLinear R P A q))
    (hinj' : Function.Injective (formMapAlgebraLinear R P A (q + 1)))
    (w : PoleNumeratorJet R P t q m) :
    poleNumeratorJetEquivPrincipalParts R P A t (q + 1) (m + 1) hinj'
        (poleNumeratorJetDifferential R P f t q m w) =
      boundedPrincipalPartDifferential R P A f g t q m
        (poleNumeratorJetEquivPrincipalParts R P A t q m hinj w) := by
  obtain ⟨v, rfl⟩ := (poleNumeratorMultiples R P t q m).mkQ_surjective w
  apply Subtype.ext
  rw [poleNumeratorJetDifferential_mk, poleNumeratorJetEquivPrincipalParts_mk,
    boundedPrincipalPartDifferential_coe, poleNumeratorJetEquivPrincipalParts_mk,
    principalPartDifferential_polePrincipalPartMap]

end Projective.DifferentialForms
