import PoleReduction.DifferentialForms.LogarithmicLocalizedForms
import PoleReduction.DifferentialForms.PrincipalPartPolarCalculus

/-!
# Functions whose differential is logarithmic

In characteristic zero, a function on an actual principal localization
whose derivative is logarithmic already comes from the ambient algebra.
The proof uses the existing finite principal-part coordinate theorem: the
positive integer weights are units, so every negative function coefficient
vanishes. No completion or compatibility of local primitive choices is
assumed.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

namespace Projective.LogarithmicFunctionRegularity

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (K : Type u) (P A : Type v) [Field K] [CharZero K]
  [CommRing P] [CommRing A] [Algebra K P] [Algebra K A]
  [Algebra P A] [IsScalarTower K P A]
  {sigma tau : Type*} [Finite sigma] [LinearOrder sigma]
  [Fintype tau] [LinearOrder tau]
  [Algebra (MvPolynomial sigma K) P] [IsScalarTower K (MvPolynomial sigma K) P]
  [Algebra (MvPolynomial tau K) A] [IsScalarTower K (MvPolynomial tau K) A]
  (f : MvPolynomial sigma K) [IsLocalization.Away f P]
  (g : MvPolynomial tau K) [IsLocalization.Away g A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth K (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : forall q, Function.Injective (formMapAlgebraLinear K P A q))

/-- Every finite positive Laurent weight is invertible over the generic field. -/
def positiveWeightUnit (m : Nat) (i : Fin m) : Kˣ :=
  Units.mk0 ((i.val + 1 : Nat) : K) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val))

@[simp]
theorem positiveWeightUnit_val (m : Nat) (i : Fin m) :
    (positiveWeightUnit K m i : K) = ((i.val + 1 : Nat) : K) := rfl

include f ht hinj in
/-- A bounded actual function with logarithmic derivative has zero principal part. -/
theorem bounded_principalPart_eq_zero (m : Nat) (x : Forms K A 0)
    (hx : x ∈ localizedPoleForms K P A t 0 m)
    (hd : exteriorDerivative K A g 0 x ∈ logarithmicForms K P A t 1) :
    (regularLocalizedForms K P A 0).mkQ x = 0 := by
  let : Fintype sigma := Fintype.ofFinite sigma
  let y : polePrincipalParts K P A t 0 m :=
    ⟨(regularLocalizedForms K P A 0).mkQ x,
      (mem_polePrincipalParts_iff K P A t 0 m _).mpr ⟨x, hx, rfl⟩⟩
  have hlog : (boundedPrincipalPartDifferential K P A f g t 0 m y :
      LocalizedPrincipalParts K P A 1) ∈ logarithmicPrincipalParts K P A t 1 := by
    exact hd
  have hy : y = 0 :=
    PrincipalPartPolarCalculus.unit_logarithmic_differential_degreeZero_eq_zero
      K P A f g t ht hinj m (positiveWeightUnit K m)
      (positiveWeightUnit_val K m) y
      ((mem_logarithmic_iff_eq_logarithmicPart K P A t ht hinj 0 m _).mp hlog)
  exact congrArg Subtype.val hy

include f ht hinj in
/-- Bounded functions with logarithmic derivative are regular. -/
theorem bounded_regular_of_logarithmic_differential (m : Nat) (x : Forms K A 0)
    (hx : x ∈ localizedPoleForms K P A t 0 m)
    (hd : exteriorDerivative K A g 0 x ∈ logarithmicForms K P A t 1) :
    x ∈ regularLocalizedForms K P A 0 :=
  (Submodule.Quotient.mk_eq_zero _).mp
    (bounded_principalPart_eq_zero K P A f g t ht hinj m x hx hd)

include f ht hinj in
/-- Every actual localized function has finite pole, so no pole bound is needed. -/
theorem regular_of_logarithmic_differential (x : Forms K A 0)
    (hd : exteriorDerivative K A g 0 x ∈ logarithmicForms K P A t 1) :
    x ∈ regularLocalizedForms K P A 0 := by
  obtain ⟨m, hm⟩ := exists_mem_localizedPoleForms K P A t 0 x
  exact bounded_regular_of_logarithmic_differential K P A f g t ht hinj m x hm hd

include f ht hinj in
/-- The terminal logarithmic function component has zero actual principal part. -/
theorem principalPart_eq_zero_of_logarithmic_differential (x : Forms K A 0)
    (hd : exteriorDerivative K A g 0 x ∈ logarithmicForms K P A t 1) :
    (regularLocalizedForms K P A 0).mkQ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (regular_of_logarithmic_differential K P A f g t ht hinj x hd)

include f ht hinj in
/-- In exterior degree zero, logarithmic differentiation is equivalent to regularity. -/
theorem logarithmic_differential_iff_regular (x : Forms K A 0) :
    exteriorDerivative K A g 0 x ∈ logarithmicForms K P A t 1 ↔
      x ∈ regularLocalizedForms K P A 0 := by
  let : Fintype sigma := Fintype.ofFinite sigma
  constructor
  · exact regular_of_logarithmic_differential K P A f g t ht hinj x
  · intro hx
    exact regularLocalizedForms_le_logarithmicForms K P A t 1
      (exteriorDerivative_mem_regularLocalizedForms K P A f g 0 x hx)

end Projective.LogarithmicFunctionRegularity
