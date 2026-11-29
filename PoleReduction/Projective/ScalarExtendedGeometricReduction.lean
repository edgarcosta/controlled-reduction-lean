import PoleReduction.Projective.ScalarExtendedPrincipalPartDifferential
import PoleReduction.Projective.ScalarExtendedPolarPrimitive
import PoleReduction.Projective.ScalarExtendedLogarithmicCoordinates

/-!
# Actual logarithmic reduction in the extended integral coordinates

Only the total derivative is assumed geometrically logarithmic. The actual
lower-pole correction uses scalar-extended integral coordinates, with the
integer multipliers and the geometric logarithmic remainder kept explicit.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct

namespace Projective.ScalarExtendedGeometricReduction

open DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u
variable (R S P A PS AS : Type u)
  [CommRing R] [CommRing S] [CommRing P] [CommRing A] [CommRing PS] [CommRing AS]
  [Algebra R S] [Algebra R P] [Algebra R A] [Algebra R PS] [Algebra R AS]
  [Algebra P A] [Algebra P PS] [Algebra A AS] [Algebra S PS] [Algebra S AS]
  [Algebra PS AS]
  [IsScalarTower R P A] [IsScalarTower R P PS] [IsScalarTower R A AS]
  [IsScalarTower R S PS] [IsScalarTower R S AS] [IsScalarTower S PS AS]
  [IsScalarTower R PS AS]
  [SMulCommClass S P PS] [SMulCommClass S A AS]
  [Algebra.IsPushout R S P PS] [Algebra.IsPushout R S A AS]
  [Module.Flat R S]
  (hcomm : ∀ p : P, algebraMap PS AS (algebraMap P PS p) =
    algebraMap A AS (algebraMap P A p))
  (t : P) [IsLocalization.Away t A]
  [IsLocalization.Away (algebraMap P PS t) AS]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))
  {σ τ σS τS : Type*}
  [Finite σ] [LinearOrder σ] [Finite τ] [LinearOrder τ]
  [Fintype σS] [LinearOrder σS] [Fintype τS] [LinearOrder τS]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  [Algebra (MvPolynomial σS S) PS] [IsScalarTower S (MvPolynomial σS S) PS]
  [Algebra (MvPolynomial τS S) AS] [IsScalarTower S (MvPolynomial τS S) AS]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (fS : MvPolynomial σS S) [IsLocalization.Away fS PS]
  (gS : MvPolynomial τS S) [IsLocalization.Away gS AS]

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => S ⊗[R] (Forms R B q : Type _)
local notation "dB" => fun q => LinearMap.baseChange S
  (CoefficientDeRham.differential R P f t ht q)
local notation "coord" => ScalarExtendedPrincipalPartCoordinates.positive
  R S P A PS AS hcomm t ht hinj
local notation "L" => ScalarExtendedPrincipalPartCoordinates.logarithmicPart
  R S P A PS AS hcomm t ht hinj
local notation "H" => ScalarExtendedPolarPrimitive.primitive
  R S P A PS AS hcomm t ht hinj
local notation "D" => boundedPrincipalPartDifferential S PS AS fS gS (algebraMap P PS t)
local notation "Log" => LogarithmicPrincipalParts.logarithmicPrincipalParts
  S PS AS (algebraMap P PS t)

include f g

set_option maxHeartbeats 1000000 in
-- The two degree cases retain the actual derivative and selected finite coefficient equivalences.
/-- Clearing all positive weights gives an actual lower-pole primitive for the total input. -/
theorem scaled_primitive (q m : ℕ) (C : S) (c : Fin (m + 1) → S)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : S) = C)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts S PS AS (q + 2)) ∈ Log (q + 2)) :
    D q m (H q m c x) = C • (x - L q m x) := by
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite τ
  have hx' := (ScalarExtendedLogarithmicCoordinates.mem_logarithmic_iff_eq_logarithmicPart
    R S P A PS AS hcomm t ht hinj (q + 1) (m + 1)
      (D (q + 1) (m + 1) x)).mp hx
  have hxc : PolarCoefficientComplex.positive S G dB (m + 1) q (coord q (m + 1) x) =
      FinitePolarLogReduction.logarithmicPart S G (m + 1) (q + 1)
        (PolarCoefficientComplex.positive S G dB (m + 1) q (coord q (m + 1) x)) := by
    simpa only [ScalarExtendedPrincipalPartCoordinates.logarithmicPart_coordinates,
      ScalarExtendedPrincipalPartCoordinates.positive_differential
        R S P A PS AS hcomm t ht hinj f g fS gS] using
      congrArg (coord (q + 1) (m + 2)) hx'
  cases q with
  | zero =>
    apply (coord 0 (m + 1)).injective
    change coord 0 (m + 1)
        (D 0 m (ScalarExtendedPolarPrimitive.primitiveDegreeOne
          R S P A PS AS hcomm t ht hinj m c x)) = _
    rw [ScalarExtendedPrincipalPartCoordinates.degreeZero_differential
        R S P A PS AS hcomm t ht hinj f g fS gS,
      ScalarExtendedPolarPrimitive.primitiveDegreeOne_coordinates,
      map_smul, map_sub, ScalarExtendedPrincipalPartCoordinates.logarithmicPart_coordinates]
    exact FinitePolarLogReduction.scaled_reductionDegreeOne S G dB m C c hc _ hxc
  | succ q =>
    apply (coord (q + 1) (m + 1)).injective
    change coord (q + 1) (m + 1)
        (D (q + 1) m (ScalarExtendedPolarPrimitive.primitivePositive
          R S P A PS AS hcomm t ht hinj q m c x)) = _
    rw [ScalarExtendedPrincipalPartCoordinates.positive_differential
        R S P A PS AS hcomm t ht hinj f g fS gS,
      ScalarExtendedPolarPrimitive.primitivePositive_coordinates,
      map_smul, map_sub, ScalarExtendedPrincipalPartCoordinates.logarithmicPart_coordinates]
    exact FinitePolarLogReduction.scaled_reductionPositive S G dB m q C c hc _ hxc

/-- The actual correction leaves a geometric logarithmic principal part. -/
theorem scaled_reduction (q m : ℕ) (C : S) (c : Fin (m + 1) → S)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : S) = C)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1))
    (hx : (D (q + 1) (m + 1) x : LocalizedPrincipalParts S PS AS (q + 2)) ∈ Log (q + 2)) :
    (C • (x : LocalizedPrincipalParts S PS AS (q + 1)) -
      (D q m (H q m c x) : LocalizedPrincipalParts S PS AS (q + 1))) ∈ Log (q + 1) := by
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite τ
  have hp := scaled_primitive R S P A PS AS hcomm t ht hinj f g fS gS q m C c hc x hx
  have he : C • x - D q m (H q m c x) = C • L q m x := by
    have hs : C • (x - L q m x) = C • x - C • L q m x := smul_sub C x (L q m x)
    rw [hp, hs]
    abel
  have hl : (L q m x : LocalizedPrincipalParts S PS AS (q + 1)) ∈ Log (q + 1) :=
    (ScalarExtendedLogarithmicCoordinates.mem_logarithmic_iff_eq_logarithmicPart
      R S P A PS AS hcomm t ht hinj q m (L q m x)).mpr
        (ScalarExtendedPrincipalPartCoordinates.logarithmicPart_idem
          R S P A PS AS hcomm t ht hinj q m x).symm
  change ((C • x - D q m (H q m c x) :
    polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) (m + 1)) :
      LocalizedPrincipalParts S PS AS (q + 1)) ∈ Log (q + 1)
  rw [he]
  exact ((Log (q + 1)).restrictScalars S).smul_mem C hl

end Projective.ScalarExtendedGeometricReduction
