import PoleReduction.Projective.StandardCechGlobalRecorded
import PoleReduction.Projective.StandardCechRecordedDescent

/-!
# Logarithmic total representatives of actual integral global top forms

The initial cochain and its finite integral records are constructed from
the original geometric pole module. The cocycle equations are proved from
global restriction and exterior degree, not supplied as extra premises.
The conclusion retains the actual total primitive and residue witnesses.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open AlgebraicGeometry
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms LogarithmicPrincipalParts

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
  [IsDomain R] [Module.Flat R K] [CharZero K] {n d : Nat}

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

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase R (n + 1) f hf)]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

/-- An actual integral global bounded top form has a logarithmic total
cocycle over the coefficient field. Its class is retained by an explicit
total boundary, and all residue denominators have their constructed paths. -/
theorem standardCechGlobalLogarithmicRepresentative (hd : 0 < d) (m : Nat) (hm : 1 ≤ m)
    (omega : Forms R (ComplementRing R (n + 1) f) (n + 1))
    (homega : omega ∈ complementGeometricPoleForms R f hf (n + 1) m) :
    ∃ rho : StandardCechTotalForms R K (n + 1) f hf 0 (n + 1),
      ∃ tau : StandardCechPrimitiveForms R K (n + 1) f hf 0 (n + 1),
        StandardCechTotalLogarithmic R K (n + 1) f hf 0 (n + 1) rho ∧
        StandardCechResidueWitnesses R K (n + 1) f hf hf0 1 m 0 (n + 1) rho ∧
        standardCechTotalDifferential R K (n + 1) f hf 0 (n + 1) rho = 0 ∧
        rho = standardCechTotalHead R K (n + 1) f hf 0 (n + 1)
            (standardCechGlobalAugmentation R K (n + 1) f hf (n + 1) omega) -
          standardCechPrimitiveDifferential R K (n + 1) f hf 0 (n + 1) tau := by
  let x := standardCechGlobalRecorded R f hf hd (n + 1) m omega homega
  have hx : x.value K = standardCechGlobalAugmentation R K (n + 1) f hf (n + 1) omega :=
    standardCechGlobalRecorded_value R K f hf hd (n + 1) m omega homega
  have hdelta : standardCechDelta R K (n + 1) f hf 0 (n + 1) (x.value K) = 0 :=
    (congrArg (standardCechDelta R K (n + 1) f hf 0 (n + 1)) hx).trans
      (standardCechDelta_globalAugmentation R K (n + 1) f hf hd (n + 1) omega)
  have hderivative : standardCechExteriorDerivative R K (n + 1) f hf 0 (n + 1)
      (x.value K) = 0 :=
    (congrArg (standardCechExteriorDerivative R K (n + 1) f hf 0 (n + 1)) hx).trans
      (standardCechExteriorDerivative_globalAugmentation_top R K (n + 1) f hf omega)
  have h :=
    standardCechRecordedDescent_cocycle R K (n + 1) f hf hf0 1 m (by simp) hm
      0 (n + 1) x hdelta hderivative
  let rho := h.choose
  have hrho := h.choose_spec
  let tau := hrho.choose
  have htau := hrho.choose_spec
  refine ⟨rho, tau, htau.1, htau.2.1, htau.2.2.1, ?_⟩
  exact htau.2.2.2.trans (congrArg
    (fun z => standardCechTotalHead R K (n + 1) f hf 0 (n + 1) z -
      standardCechPrimitiveDifferential R K (n + 1) f hf 0 (n + 1) tau) hx)

end Projective.Hypersurface
