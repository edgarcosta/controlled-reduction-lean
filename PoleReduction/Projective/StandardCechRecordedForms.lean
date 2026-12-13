import PoleReduction.Projective.StandardCechComplex
import PoleReduction.Projective.StandardRecordedForms

/-!
# Actual finite witnesses under alternating restriction

The alternating sum retains the integral summands on every erased face.
Signs are applied to their numerators. Restriction and addition therefore
preserve every incoming denominator history and its exact length.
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
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Finite integral witnesses on every actual intersection of one Cech degree. -/
abbrev StandardCechRecordedForms (c : R) (m depth a q : Nat) :=
  (I : StandardCechIndex n a) → StandardRecordedForm R n f hf I.val c m depth q

namespace StandardCechRecordedForms

variable {R K n f hf} {c : R} {m depth a q : Nat}

/-- The actual cochain represented by the integral summands. -/
def value (K : Type u) [Field K] [Algebra R K]
    (x : StandardCechRecordedForms R n f hf c m depth a q) :
    StandardCechForms R K n f hf a q := fun I => (x I).value K

/-- A Cech sign changes integral numerators, without appending a weight. -/
def sign (x : StandardCechRecordedForms R n f hf c m depth a q) (r : Nat) :
    StandardCechRecordedForms R n f hf c m depth a q := fun I => (x I).sign r

@[simp]
theorem value_sign (x : StandardCechRecordedForms R n f hf c m depth a q) (r : Nat) :
    (x.sign r).value K = (-1 : K) ^ r • x.value K := by
  exact funext fun I => StandardRecordedForm.value_sign K (x I) r

/-- Alternating restriction retains every summand of every face separately. -/
def delta (x : StandardCechRecordedForms R n f hf c m depth a q) :
    StandardCechRecordedForms R n f hf c m depth (a + 1) q := fun I =>
  StandardRecordedForm.sum fun i : I.val.val =>
    ((x (I.face i)).restrict (I.face_subset i)).sign (I.rank i)

@[simp]
theorem value_delta (x : StandardCechRecordedForms R n f hf c m depth a q) :
    x.delta.value K = standardCechDelta R K n f hf a q (x.value K) := by
  funext I
  simp only [value, delta, StandardRecordedForm.value_sum,
    StandardRecordedForm.value_sign, StandardRecordedForm.value_restrict,
    standardCechDelta_apply, standardCechRestriction]

end StandardCechRecordedForms

/-- The actual logarithmic cochains, including the degree-zero term. -/
def standardCechLogarithmicForms (a q : Nat) :
    Submodule K (StandardCechForms R K n f hf a q) where
  carrier := {x | ∀ I, x I ∈ standardIntersectionTensorLogarithmicForms R K n f hf I.val q}
  zero_mem' := fun I => (standardIntersectionTensorLogarithmicForms R K n f hf I.val q).zero_mem
  add_mem' := fun {_ _} hx hy I => Submodule.add_mem _ (hx I) (hy I)
  smul_mem' := fun s _ hx I =>
    ((standardIntersectionTensorLogarithmicForms R K n f hf I.val q).restrictScalars K).smul_mem
      s (hx I)

@[simp]
theorem mem_standardCechLogarithmicForms (a q : Nat)
    (x : StandardCechForms R K n f hf a q) :
    x ∈ standardCechLogarithmicForms R K n f hf a q ↔
      ∀ I, x I ∈ standardIntersectionTensorLogarithmicForms R K n f hf I.val q := Iff.rfl

set_option maxHeartbeats 1000000 in
-- The pointwise logarithmic submodules retain the actual tensor coefficient actions.
/-- Alternating restriction preserves actual logarithmic cochains. -/
theorem standardCechDelta_mem_logarithmic (a q : Nat)
    (x : StandardCechForms R K n f hf a q)
    (hx : x ∈ standardCechLogarithmicForms R K n f hf a q) :
    standardCechDelta R K n f hf a q x ∈
      standardCechLogarithmicForms R K n f hf (a + 1) q := by
  intro I
  rw [standardCechDelta_apply]
  apply ((standardIntersectionTensorLogarithmicForms R K n f hf I.val q).restrictScalars K).sum_mem
  intro i _
  apply ((standardIntersectionTensorLogarithmicForms R K n f hf I.val q).restrictScalars K).smul_mem
  exact tensorStandardComplementIntersectionMap_mem_logarithmic
    R K n f hf (I.face_subset i) q (x (I.face i)) (hx (I.face i))

end Projective.Hypersurface
