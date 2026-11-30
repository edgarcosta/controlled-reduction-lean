import PoleReduction.Projective.ActualMixedDenominatorPrimitive
import PoleReduction.Projective.ScalarExtendedGeometricReduction
import PoleReduction.DifferentialForms.LogarithmicLocalizedForms

/-!
# Actual local logarithmic reduction with the original mixed denominators

Over a characteristic-zero scalar-extension field, the inverse integer weights
give the actual lower-pole correction. Only the derivative of the total input
is assumed logarithmic. Integral representatives retain their individual
strict pole bounds and denominators `c_j*k`.

These identities use the field's total inverse operation. An application
describing ordinary fractions must require each image of `c_j` to be nonzero.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct

namespace Projective.ActualMixedDenominatorReduction

open DifferentialForms ActualMixedDenominatorPrimitive

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u
variable (R K P A PK AK : Type u)
  [CommRing R] [Field K] [CharZero K] [CommRing P] [CommRing A]
  [CommRing PK] [CommRing AK]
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
  {σ τ σK τK : Type*}
  [Finite σ] [LinearOrder σ] [Finite τ] [LinearOrder τ]
  [Fintype σK] [LinearOrder σK] [Fintype τK] [LinearOrder τK]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  [Algebra (MvPolynomial σK K) PK] [IsScalarTower K (MvPolynomial σK K) PK]
  [Algebra (MvPolynomial τK K) AK] [IsScalarTower K (MvPolynomial τK K) AK]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (fK : MvPolynomial σK K) [IsLocalization.Away fK PK]
  (gK : MvPolynomial τK K) [IsLocalization.Away gK AK]
  {J : Type*} [Fintype J]

local notation "D" => boundedPrincipalPartDifferential K PK AK fK gK (algebraMap P PK t)
local notation "L" => ScalarExtendedPrincipalPartCoordinates.logarithmicPart
  R K P A PK AK hcomm t ht hinj
local notation "Log" => LogarithmicPrincipalParts.logarithmicPrincipalParts
  K PK AK (algebraMap P PK t)
local notation "Total" => mixedTotal R K P A PK AK hcomm t
local notation "Correction" => mixedCorrection R K P A PK AK hcomm t ht hinj

include f g

/-- The actual mixed-denominator correction differentiates to the
nonlogarithmic part of the total. -/
theorem mixed_differential_identity (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1))
    (hx : (D (q + 1) (M + 1) (Total q m M h c x) :
      LocalizedPrincipalParts K PK AK (q + 2)) ∈ Log (q + 2)) :
    D q M (Correction q m M h c x) =
      Total q m M h c x - L q M (Total q m M h c x) := by
  have hc (i : Fin (M + 1)) :
      (((i.val + 1 : ℕ) : K))⁻¹ * ((i.val + 1 : ℕ) : K) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hp := ScalarExtendedGeometricReduction.scaled_primitive
    R K P A PK AK hcomm t ht hinj f g fK gK q M 1 _ hc (Total q m M h c x) hx
  rw [primitive_mixedTotal R K P A PK AK hcomm t ht hinj q m M h c x] at hp
  exact hp.trans (one_smul K (Total q m M h c x - L q M (Total q m M h c x)))

/-- Only the total derivative must be logarithmic; every correction denominator stays `c_j*k`. -/
theorem mixed_reduction (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1))
    (hx : (D (q + 1) (M + 1) (Total q m M h c x) :
      LocalizedPrincipalParts K PK AK (q + 2)) ∈ Log (q + 2)) :
    ((Total q m M h c x : LocalizedPrincipalParts K PK AK (q + 1)) -
      (D q M (Correction q m M h c x) : LocalizedPrincipalParts K PK AK (q + 1))) ∈
      Log (q + 1) := by
  have hc (i : Fin (M + 1)) :
      (((i.val + 1 : ℕ) : K))⁻¹ * ((i.val + 1 : ℕ) : K) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hr := ScalarExtendedGeometricReduction.scaled_reduction
    R K P A PK AK hcomm t ht hinj f g fK gK q M 1 _ hc (Total q m M h c x) hx
  rw [primitive_mixedTotal R K P A PK AK hcomm t ht hinj q m M h c x] at hr
  have he := congrArg
    (fun z : LocalizedPrincipalParts K PK AK (q + 1) =>
      z - (D q M (Correction q m M h c x) : LocalizedPrincipalParts K PK AK (q + 1)))
    (one_smul K (Total q m M h c x : LocalizedPrincipalParts K PK AK (q + 1)))
  exact he ▸ hr

include ht hinj fK in
omit [Fintype σK] in
/-- The mixed reduction has literal integral numerator forms with their own strict pole bounds. -/
theorem exists_mixedForm_reduction [Finite σK] (q : ℕ) (m : J → ℕ) (M : ℕ)
    (h : ∀ j, m j ≤ M) (c : J → R)
    (x : ∀ j, polePrincipalParts R P A t (q + 1) (m j + 1))
    (alpha : Forms K AK (q + 1))
    (halpha : (regularLocalizedForms K PK AK (q + 1)).mkQ alpha =
      (Total q m M h c x : LocalizedPrincipalParts K PK AK (q + 1)))
    (hx : exteriorDerivative K AK gK (q + 1) alpha ∈
      LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 2)) :
    ∃ gamma : ∀ j, Fin (m j) → Forms R A q,
      (∀ j i, gamma j i ∈ localizedPoleForms R P A t q (i.val + 1)) ∧
      mixedForm R K A AK q m c gamma ∈
        localizedPoleForms K PK AK (algebraMap P PK t) q M ∧
      alpha - exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma) ∈
        LogarithmicLocalizedForms.logarithmicForms K PK AK (algebraMap P PK t) (q + 1) := by
  let := Fintype.ofFinite σK
  obtain ⟨gamma, hp, hbound, hclass⟩ :=
    exists_mixedForm R K P A PK AK hcomm t ht hinj q m M h c x
  refine ⟨gamma, hp, hbound, ?_⟩
  have hx' : (D (q + 1) (M + 1) (Total q m M h c x) :
      LocalizedPrincipalParts K PK AK (q + 2)) ∈ Log (q + 2) := by
    rw [boundedPrincipalPartDifferential_coe, ← halpha, principalPartDifferential_mk]
    exact hx
  have hr := mixed_reduction R K P A PK AK hcomm t ht hinj f g fK gK q m M h c x hx'
  change (regularLocalizedForms K PK AK (q + 1)).mkQ
    (alpha - exteriorDerivative K AK gK q (mixedForm R K A AK q m c gamma)) ∈ Log (q + 1)
  rw [map_sub, ← principalPartDifferential_mk K PK AK fK gK q, hclass, halpha]
  exact hr

end Projective.ActualMixedDenominatorReduction
