import PoleReduction.Projective.WittStandardIntersectionIntegralLift
import PoleReduction.Projective.StandardCechResidueIntegrality
import PoleReduction.Projective.IntegralStandardCechPoleBounds
import PoleReduction.Projective.CechRegularScalarExtension

/-!
# Integral logarithmic cochain lifts of the actual residue cocycle

Each prescribed integral residue is lifted independently on its original
intersection. The terminal integral function is chosen to be zero. The
difference from the scaled generic cocycle is componentwise ambient regular.
Smooth divisor-form injectivity then detects integral regularity of the
total obstruction, without imposing compatibility on the local choices.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
open AlgebraicGeometry
open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable {p : Nat} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
variable (F : Type u) [Field F] [Algebra (WittVector p k) F]
  [IsFractionRing (WittVector p k) F] (n : Nat)

local notation "W" => WittVector p k

local instance wittCechIntegralLiftFlat : Module.Flat W F :=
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
attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

variable {d : Nat} (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
  (hf0 : f ≠ 0) [Smooth (divisorToBase (WittVector p k) n f hf)] [PerfectRing k p]

local instance (priority := 2500) wittCechLiftGenericFormsModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module (TensorStandardIntersectionRing W F n I)
      (Forms F (TensorStandardComplementIntersectionRing W F n f hf I) q) :=
  formsScalarModule F (TensorStandardComplementIntersectionRing W F n f hf I)
    (TensorStandardIntersectionRing W F n I) q

local instance (priority := 2500) wittCechLiftIntegralFormsModule
    (I : StandardIntersectionIndex n) (q : Nat) :
    Module (StandardIntersectionRing W n I.val)
      (Forms W (StandardComplementIntersectionRing W n f hf I) q) :=
  formsScalarModule W (StandardComplementIntersectionRing W n f hf I)
    (StandardIntersectionRing W n I.val) q

set_option maxHeartbeats 1000000 in
-- Keep the actual logarithmic quotient actions when scaling the prescribed residue.
/-- Integral residue preimages give independently chosen integral logarithmic cochains. -/
theorem wittStandardCechIntegralResidueLift (e a q : Nat)
    (rho : StandardCechForms W F n f hf a (q + 1))
    (hres : StandardCechIntegralResidue F n f hf hf0 e a q rho) :
    ∃ lambda : IntegralStandardCechForms W n f hf a (q + 1),
      lambda ∈ integralStandardCechLogarithmicForms W n f hf a (q + 1) ∧
        StandardCechRegular W F n f hf a (q + 1)
          (integralStandardCechToGeneric W F n f hf a (q + 1) lambda -
            (p : F) ^ e • rho) := by
  let hlog := hres.choose
  have hz := hres.choose_spec
  have hscaled : (p : F) ^ e • rho ∈ standardCechLogarithmicForms W F n f hf a (q + 1) :=
    Submodule.smul_mem _ _ hlog
  have hlift (I : StandardCechIndex n a) :
      ∃ lambda : Forms W (StandardComplementIntersectionRing W n f hf I.val) (q + 1),
        lambda ∈ logarithmicForms W (StandardIntersectionRing W n I.val.val)
          (StandardComplementIntersectionRing W n f hf I.val)
          (standardIntersectionEquation W n f hf I.val) (q + 1) ∧
        (p : F) ^ e • rho I - relativeFormMap W F
          (StandardComplementIntersectionRing W n f hf I.val)
          (TensorStandardComplementIntersectionRing W F n f hf I.val) (q + 1) lambda ∈
            regularLocalizedForms F (TensorStandardIntersectionRing W F n I.val)
              (TensorStandardComplementIntersectionRing W F n f hf I.val) (q + 1) := by
    let z := (hz I).choose
    have hzI := (hz I).choose_spec
    have hx := hscaled I
    apply standardIntersectionIntegralLogarithmicLift F n f hf hf0 I.val q
      ((p : F) ^ e • rho I) hx z
    let c := (regularLocalizedForms F (TensorStandardIntersectionRing W F n I.val)
      (TensorStandardComplementIntersectionRing W F n f hf I.val) (q + 1)).mkQ
    have hc : (⟨c ((p : F) ^ e • rho I), hx⟩ : logarithmicPrincipalParts F
        (TensorStandardIntersectionRing W F n I.val)
        (TensorStandardComplementIntersectionRing W F n f hf I.val)
        (algebraMap (StandardIntersectionRing W n I.val.val)
          (TensorStandardIntersectionRing W F n I.val)
          (standardIntersectionEquation W n f hf I.val)) (q + 1)) =
        (p : F) ^ e • ⟨c (rho I), hlog I⟩ := by
      apply Subtype.ext
      exact (c.restrictScalars F).map_smul _ _
    let res := standardIntersectionTensorIntrinsicResidue W F n f hf I.val hf0 q
    exact hzI.trans ((res.map_smul ((p : F) ^ e) ⟨c (rho I), hlog I⟩).symm.trans
      (congrArg res hc.symm))
  choose lambda hlambda using hlift
  refine ⟨lambda, fun I => (hlambda I).1, fun I => ?_⟩
  change relativeFormMap W F (StandardComplementIntersectionRing W n f hf I.val)
    (TensorStandardComplementIntersectionRing W F n f hf I.val) (q + 1) (lambda I) -
      (p : F) ^ e • rho I ∈ _
  simpa only [neg_sub] using
    Submodule.neg_mem _ (hlambda I).2

/-- The terminal integral function in the recursively stored total diagonal is zero. -/
def IntegralStandardCechTerminalZero (a q : Nat) :
    IntegralStandardCechTotalForms W n f hf a q → Prop :=
  match q with
  | 0 => fun x : IntegralStandardCechForms W n f hf a 0 => x = 0
  | q + 1 => fun x : IntegralStandardCechTotalForms W n f hf a (q + 1) =>
      IntegralStandardCechTerminalZero (a + 1) q x.2

set_option maxHeartbeats 1000000 in
-- Retain the actual integral and generic actions along the recursive total diagonal.
/-- The finite diagonal of local lifts has a regular generic difference.
The function case is the zero integral cochain. -/
theorem wittStandardCechIntegralResiduesLift (e a q : Nat)
    (rho : StandardCechTotalForms W F n f hf a q)
    (hres : StandardCechIntegralResidues F n f hf hf0 e a q rho) :
    ∃ lambda : IntegralStandardCechTotalForms W n f hf a q,
      IntegralStandardCechTotalLogarithmic W n f hf a q lambda ∧
        IntegralStandardCechTerminalZero n f hf a q lambda ∧
        StandardCechTotalRegular W F n f hf a q
          (integralStandardCechTotalToGeneric W F n f hf a q lambda -
            (p : F) ^ e • rho) := by
  induction q generalizing a with
  | zero =>
      refine ⟨0, Submodule.zero_mem _, rfl, ?_⟩
      rw [map_zero, zero_sub]
      apply (mem_standardCechTotalRegularForms W F n f hf a 0 _).mp
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _
        ((mem_standardCechTotalRegularForms W F n f hf a 0 rho).mpr hres))
  | succ q ih =>
      obtain ⟨head, hhead, hreghead⟩ :=
        wittStandardCechIntegralResidueLift F n f hf hf0 e a q rho.1 hres.1
      obtain ⟨tail, htail, hzero, hregtail⟩ := ih (a + 1) rho.2 hres.2
      exact ⟨(head, tail), ⟨hhead, htail⟩, hzero, ⟨hreghead, hregtail⟩⟩

include hf0
set_option maxHeartbeats 1000000 in
-- Match the componentwise integral and generic logarithmic quotient actions.
/-- Smooth divisor-form injectivity detects regularity of an integral logarithmic diagonal. -/
theorem wittStandardCechLogarithmic_regular_of_generic_regular (a q : Nat)
    (x : IntegralStandardCechTotalForms W n f hf a q)
    (hx : IntegralStandardCechTotalLogarithmic W n f hf a q x)
    (hxF : StandardCechTotalRegular W F n f hf a q
      (integralStandardCechTotalToGeneric W F n f hf a q x)) :
    IntegralStandardCechTotalRegular W n f hf a q x := by
  induction q generalizing a with
  | zero =>
      intro I
      exact wittStandardIntersectionLogarithmic_regular_of_generic_regular F n f hf hf0
        I.val 0 (x I) (hx I) (hxF I)
  | succ q ih =>
      refine ⟨fun I => ?_, ih (a + 1) x.2 hx.2 hxF.2⟩
      exact wittStandardIntersectionLogarithmic_regular_of_generic_regular F n f hf hf0
        I.val (q + 1) (x.1 I) (hx.1 I) (hxF.1 I)

end Projective.Hypersurface
