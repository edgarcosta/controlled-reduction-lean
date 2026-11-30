import PoleReduction.Projective.ScalarExtendedPrincipalPartCoordinates

/-!
# The actual target differential in the extended integral coordinates

The actual bounded principal-part differential is identified with the
finite coefficient differential obtained from the original integral one.
The degree-zero boundary is included. No target normal splitting is chosen.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
open scoped TensorProduct

namespace Projective.ScalarExtendedPrincipalPartCoordinates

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
  [Fintype σ] [LinearOrder σ] [Finite τ] [LinearOrder τ]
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
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "dB" => CoefficientDeRham.differential R P f t ht
local notation "E" => finitePrincipalPartsBaseChangeEquiv R S P A PS AS hcomm t
local notation "C" => positive R S P A PS AS hcomm t ht hinj
local notation "C0" => degreeZero R S P A PS AS hcomm t ht hinj
local notation "D" => boundedPrincipalPartDifferential S PS AS fS gS (algebraMap P PS t)
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordZero" => NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
  R P t ht A

include g

set_option maxHeartbeats 1000000 in
-- The tensor and finite-coordinate maps retain the actual source and target scalar structures.
/-- The actual positive-degree differential has the extended integral finite coefficient formula. -/
theorem positive_differential (q m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) (q + 1) m) :
    C (q + 1) (m + 1) (D (q + 1) m x) =
      PolarCoefficientComplex.positive S (fun j => S ⊗[R] G j)
        (fun j => (dB j).baseChange S) m q (C q m x) := by
  let := Fintype.ofFinite τ
  obtain ⟨z, rfl⟩ := (E (q + 1) m).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    rw [← finitePrincipalPartsBaseChangeEquiv_differential R S P A PS AS hcomm t
      f g fS gS (q + 1) m, LinearMap.baseChange_tmul, positive_tmul, positive_tmul,
      PrincipalPartPolarCalculus.boundedDifferential_coordinates R P A f g t ht hinj q m]
    exact FinitePolarScalarExtension.positive_natural R S G dB q m
      (s ⊗ₜ[R] coord q m (hinj (q + 1)) y)
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 1000000 in
-- The function boundary uses the same finite tensor comparison as the positive degrees.
/-- Actual differentiation of functions retains the extended integral boundary formula. -/
theorem degreeZero_differential (m : ℕ)
    (x : polePrincipalParts S PS AS (algebraMap P PS t) 0 m) :
    C 0 (m + 1) (D 0 m x) =
      PolarCoefficientComplex.degreeZero S (fun j => S ⊗[R] G j)
        (fun j => (dB j).baseChange S) m (C0 m x) := by
  let := Fintype.ofFinite τ
  obtain ⟨z, rfl⟩ := (E 0 m).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    rw [← finitePrincipalPartsBaseChangeEquiv_differential R S P A PS AS hcomm t
      f g fS gS 0 m, LinearMap.baseChange_tmul, positive_tmul, degreeZero_tmul,
      PrincipalPartPolarCalculus.boundedDifferential_zero_coordinates R P A f g t ht hinj m]
    exact FinitePolarScalarExtension.degreeZero_natural R S G dB m
      (s ⊗ₜ[R] coordZero m (hinj 0) y)
  | add x y hx hy => simp only [map_add, hx, hy]

end Projective.ScalarExtendedPrincipalPartCoordinates
