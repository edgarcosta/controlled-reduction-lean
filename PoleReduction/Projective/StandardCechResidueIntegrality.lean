import PoleReduction.Projective.StandardCechRecordedDescent
import PoleReduction.Projective.StandardIntersectionResidueIntegrality
import Mathlib.RingTheory.Flat.Localization

/-!
# Integral residues of the actual logarithmic Cech cocycle

The geometric descent retains an integral numerator family and a strict
denominator path of length equal to its Cech degree. Positive exterior
degree implies that this length is at most one less than the total degree.
The path valuation theorem therefore clears every actual intrinsic residue
by the projective exponent. The terminal function is already regular.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] (n : Nat)

local notation "W" => WittVector p k

local instance recordedWittFractionFieldFlat : Module.Flat W F :=
  IsLocalization.flat F (nonZeroDivisors W)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  LocalParameterBaseChange.divisorAlgebra LocalParameterBaseChange.divisorScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) n f hf)]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

/-- Each scaled intrinsic residue is the image of one actual integral divisor form. -/
def StandardCechIntegralResidue (e a q : Nat)
    (rho : StandardCechForms W F n f hf a (q + 1)) : Prop :=
  ∃ hlog : rho ∈ standardCechLogarithmicForms W F n f hf a (q + 1),
    ∀ I : StandardCechIndex n a,
      ∃ z : Forms W (StandardDivisorIntersectionRing W n f hf I.val) q,
        relativeFormMap W F (StandardDivisorIntersectionRing W n f hf I.val)
          ((TensorStandardIntersectionRing W F n I.val) ⧸ Ideal.span
            {algebraMap (StandardIntersectionRing W n I.val.val)
              (TensorStandardIntersectionRing W F n I.val)
                (standardIntersectionEquation W n f hf I.val)}) q z =
          (p : F) ^ e • standardIntersectionTensorIntrinsicResidue W F n f hf I.val hf0 q
            ⟨(regularLocalizedForms F (TensorStandardIntersectionRing W F n I.val)
              (TensorStandardComplementIntersectionRing W F n f hf I.val) (q + 1)).mkQ
                (rho I), hlog I⟩

set_option maxHeartbeats 1000000 in
-- Retain the actual scalar-extended form actions along the finite total diagonal.
/-- All positive exterior degrees have integral scaled residues; the function is regular. -/
def StandardCechIntegralResidues (e a q : Nat) :
    StandardCechTotalForms W F n f hf a q → Prop :=
  match q with
  | 0 => fun rho => ∀ I : StandardCechIndex n a,
      rho I ∈ regularLocalizedForms F (TensorStandardIntersectionRing W F n I.val)
        (TensorStandardComplementIntersectionRing W F n f hf I.val) 0
  | q + 1 => fun rho =>
      StandardCechIntegralResidue F n f hf hf0 e a q rho.1 ∧
        StandardCechIntegralResidues e (a + 1) q rho.2

set_option maxHeartbeats 1000000 in
-- Specialize the integral finite-sum witness to the actual dependent residue numerators.
/-- The retained geometric histories prove the projective clearing bound on every residue. -/
theorem standardCechResidueWitnesses_integral (N m a q : Nat)
    (rho : StandardCechTotalForms W F n f hf a q)
    (h : StandardCechResidueWitnesses W F n f hf hf0 1 m a q rho)
    (hdegree : a + q ≤ N) :
    StandardCechIntegralResidues F n f hf hf0 (poleExponent p N m) a q rho := by
  induction q generalizing a with
  | zero => exact h
  | succ q ih =>
      obtain ⟨⟨head⟩, tail⟩ := h
      refine ⟨⟨head.logarithmic, ?_⟩, ih (a + 1) rho.2 tail (by omega)⟩
      intro I
      let x := head.incoming I
      have hlen (j : x.Index) : (x.records j).path.weights.length ≤ N - 1 := by
        rw [x.length_eq j]
        omega
      have hresult := standardIntersectionTensorRecordedResidue_integral (p := p) (k := k)
        F n f hf I.val (J := x.Index) q N m x.current x.records x.originalScalar_eq
        hlen (head.ambient I)
      let z := Classical.choose hresult
      have hz := Classical.choose_spec hresult
      refine ⟨z, ?_⟩
      rw [head.residue_eq I]
      exact hz

/-- Actual recorded descent starting with scalar one yields a logarithmic cocycle
whose intrinsic residues are cleared by the projective exponent. -/
theorem standardCechRecordedDescent_integralResidues (N m a q : Nat) (hm : 1 ≤ m)
    (hdegree : a + q ≤ N)
    (x : StandardCechRecordedForms W n f hf 1 m a a q)
    (hdelta : standardCechDelta W F n f hf a q (x.value F) = 0)
    (hd : standardCechExteriorDerivative W F n f hf a q (x.value F) = 0) :
    ∃ rho : StandardCechTotalForms W F n f hf a q,
      ∃ tau : StandardCechPrimitiveForms W F n f hf a q,
        StandardCechTotalLogarithmic W F n f hf a q rho ∧
        StandardCechResidueWitnesses W F n f hf hf0 1 m a q rho ∧
        StandardCechIntegralResidues F n f hf hf0 (poleExponent p N m) a q rho ∧
        standardCechTotalDifferential W F n f hf a q rho = 0 ∧
        rho = standardCechTotalHead W F n f hf a q (x.value F) -
          standardCechPrimitiveDifferential W F n f hf a q tau := by
  let : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  obtain ⟨rho, tau, hlog, hres, hclosed, heq⟩ :=
    standardCechRecordedDescent_cocycle W F n f hf hf0 1 m (by simp) hm a q x hdelta hd
  exact ⟨rho, tau, hlog, hres,
    standardCechResidueWitnesses_integral F n f hf hf0 N m a q rho hres hdegree,
    hclosed, heq⟩

end Projective.Hypersurface
