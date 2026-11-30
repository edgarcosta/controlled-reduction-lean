import PoleReduction.Projective.StandardCechGlobalDescent
import PoleReduction.Projective.StandardCechResidueIntegrality

/-!
# The projective exponent clears the residues of a global-form representative

The input is an actual integral global top form in the existing geometric
pole module. All initial cocycle equations and every denominator path are
constructed. The conclusion is a logarithmic Cech cocycle with an explicit
total boundary over the Witt fraction field and integral scaled residues.
It does not yet lift those residues to a global bounded integral top form.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open AlgebraicGeometry
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] {n d : Nat}

local notation "W" => WittVector p k

local instance wittGlobalCechFlat : Module.Flat W F :=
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

variable (f : Coordinates (WittVector p k) (n + 1)) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) (n + 1) f hf)]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

/-- Every actual integral bounded global top form has a logarithmic total
cocycle over the Witt fraction field whose residues are cleared by the
projective exponent. The primitive, all denominator records, and the
terminal regular-function statement are part of the conclusion. -/
theorem wittStandardCechGlobalResidueIntegral [PerfectRing k p]
    (hd : 0 < d) (m : Nat) (hm : 1 ≤ m)
    (omega : Forms W (ComplementRing W (n + 1) f) (n + 1))
    (homega : omega ∈ complementGeometricPoleForms W f hf (n + 1) m) :
    ∃ rho : StandardCechTotalForms W F (n + 1) f hf 0 (n + 1),
      ∃ tau : StandardCechPrimitiveForms W F (n + 1) f hf 0 (n + 1),
        StandardCechTotalLogarithmic W F (n + 1) f hf 0 (n + 1) rho ∧
        StandardCechResidueWitnesses W F (n + 1) f hf hf0 1 m 0 (n + 1) rho ∧
        StandardCechIntegralResidues F (n + 1) f hf hf0
          (poleExponent p (n + 1) m) 0 (n + 1) rho ∧
        standardCechTotalDifferential W F (n + 1) f hf 0 (n + 1) rho = 0 ∧
        rho = standardCechTotalHead W F (n + 1) f hf 0 (n + 1)
            (standardCechGlobalAugmentation W F (n + 1) f hf (n + 1) omega) -
          standardCechPrimitiveDifferential W F (n + 1) f hf 0 (n + 1) tau := by
  let : CharZero F := wittFractionField_charZero (p := p) (k := k) F
  have h :=
    standardCechGlobalLogarithmicRepresentative W F f hf hf0 hd m hm omega homega
  let rho := h.choose
  have hrho := h.choose_spec
  let tau := hrho.choose
  have htau := hrho.choose_spec
  exact ⟨rho, tau, htau.1, htau.2.1,
    standardCechResidueWitnesses_integral F (n + 1) f hf hf0
      (n + 1) m 0 (n + 1) rho htau.2.1 (by omega), htau.2.2.1, htau.2.2.2⟩

end Projective.Hypersurface
