import PoleReduction.Projective.TensorRecordedIntersectionRestriction
import PoleReduction.Projective.StandardIntersectionRestriction

/-!
# Finite integral witnesses for actual descent terms

Every summand retains its original scalar, its strictly decreasing history,
its own pole bound, and its integral numerator. Restrictions, signs, and
finite sums preserve the history length. Only the local correction extends
the histories. These witnesses describe actual forms on the original
standard intersections and their literal coefficient extensions.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms
open DecreasingDenominatorRecords

universe u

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

/-- Actual finite integral summands with a common original scalar and an
exact number of successive local integration weights. -/
structure StandardRecordedForm (R : Type u) [CommRing R] (n : Nat)
    {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
    (I : StandardIntersectionIndex n) (c : R) (m depth q : Nat) where
  Index : Type
  finiteIndex : Fintype Index
  current : Index → Nat
  records : ∀ j, Record R m (current j)
  originalScalar_eq : ∀ j, (records j).originalScalar = c
  length_eq : ∀ j, (records j).path.weights.length = depth
  numerator : Index → Forms R (StandardComplementIntersectionRing R n f hf I) q
  numerator_mem : ∀ j, numerator j ∈
    localizedPoleForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q (current j)

attribute [instance] StandardRecordedForm.finiteIndex

namespace StandardRecordedForm

variable {R : Type u} [CommRing R] {n d : Nat}
  {f : Coordinates R n} {hf : f.IsHomogeneous d}
  {I J : StandardIntersectionIndex n} {c : R} {m depth q : Nat}

local instance (priority := 2500) integralFormsModule (q : Nat) :
    Module R (Forms R (StandardComplementIntersectionRing R n f hf I) q) :=
  coefficientModule R (StandardComplementIntersectionRing R n f hf I) q

local instance (priority := 2500) tensorFormsModule
    (K : Type u) [Field K] [Algebra R K] (q : Nat) :
    Module K (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q) :=
  coefficientModule K (TensorStandardComplementIntersectionRing R K n f hf I) q

/-- The form represented by the actual integral numerator witnesses. -/
def value (K : Type u) [Field K] [Algebra R K]
    (x : StandardRecordedForm R n f hf I c m depth q) :
    Forms K (TensorStandardComplementIntersectionRing R K n f hf I) q :=
  ActualMixedDenominatorForms.mixedInputForm R K
    (StandardComplementIntersectionRing R n f hf I)
    (TensorStandardComplementIntersectionRing R K n f hf I) q
    (fun j => (x.records j).denominator) x.numerator

/-- An integral initial form has an empty denominator history. -/
def initial (c : R) (m : Nat)
    (eta : Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (heta : eta ∈ localizedPoleForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) :
    StandardRecordedForm R n f hf I c m 0 q where
  Index := PUnit
  finiteIndex := inferInstance
  current := fun _ => m
  records := fun _ => Record.initial R m c
  originalScalar_eq := fun _ => rfl
  length_eq := fun _ => rfl
  numerator := fun _ => eta
  numerator_mem := fun _ => heta

@[simp]
theorem value_initial (K : Type u) [Field K] [Algebra R K] (c : R) (m : Nat)
    (eta : Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (heta : eta ∈ localizedPoleForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) :
    (initial c m eta heta).value K =
      (algebraMap R K c)⁻¹ • relativeFormMap R K
        (StandardComplementIntersectionRing R n f hf I)
        (TensorStandardComplementIntersectionRing R K n f hf I) q eta := by
  simp [value, initial, ActualMixedDenominatorForms.mixedInputForm]

/-- Negation is placed in the integral numerator, leaving every denominator unchanged. -/
def neg (x : StandardRecordedForm R n f hf I c m depth q) :
    StandardRecordedForm R n f hf I c m depth q where
  Index := x.Index
  finiteIndex := x.finiteIndex
  current := x.current
  records := x.records
  originalScalar_eq := x.originalScalar_eq
  length_eq := x.length_eq
  numerator := fun j => -x.numerator j
  numerator_mem := fun j => Submodule.neg_mem _ (x.numerator_mem j)

@[simp]
theorem value_neg (K : Type u) [Field K] [Algebra R K]
    (x : StandardRecordedForm R n f hf I c m depth q) :
    x.neg.value K = -x.value K := by
  simp [value, neg, ActualMixedDenominatorForms.mixedInputForm,
    smul_neg, Finset.sum_neg_distrib]

/-- An alternating face sign acts only on the actual integral numerators. -/
def sign (x : StandardRecordedForm R n f hf I c m depth q) (a : Nat) :
    StandardRecordedForm R n f hf I c m depth q where
  Index := x.Index
  finiteIndex := x.finiteIndex
  current := x.current
  records := x.records
  originalScalar_eq := x.originalScalar_eq
  length_eq := x.length_eq
  numerator := fun j => if Even a then x.numerator j else -x.numerator j
  numerator_mem := fun j => by
    split_ifs
    · exact x.numerator_mem j
    · exact Submodule.neg_mem _ (x.numerator_mem j)

@[simp]
theorem value_sign (K : Type u) [Field K] [Algebra R K]
    (x : StandardRecordedForm R n f hf I c m depth q) (a : Nat) :
    (x.sign a).value K = (-1 : K) ^ a • x.value K := by
  by_cases h : Even a
  · simp [value, sign, ActualMixedDenominatorForms.mixedInputForm, h, h.neg_one_pow]
  · have ho : Odd a := (Nat.not_even_iff_odd).mp h
    simp [value, sign, ActualMixedDenominatorForms.mixedInputForm, h, ho.neg_one_pow,
      smul_neg, Finset.sum_neg_distrib]

/-- A face sign retains the same denominator record, literally. -/
@[simp]
theorem sign_records (x : StandardRecordedForm R n f hf I c m depth q)
    (a : Nat) (j : x.Index) : (x.sign a).records j = x.records j := rfl

/-- Actual restriction preserves each own pole bound and the complete record. -/
def restrict (x : StandardRecordedForm R n f hf I c m depth q)
    (hIJ : I.val ⊆ J.val) : StandardRecordedForm R n f hf J c m depth q where
  Index := x.Index
  finiteIndex := x.finiteIndex
  current := x.current
  records := x.records
  originalScalar_eq := x.originalScalar_eq
  length_eq := x.length_eq
  numerator := fun j => formMapOfHom R
    (StandardComplementIntersectionRing R n f hf I)
    (StandardComplementIntersectionRing R n f hf J)
    (standardComplementIntersectionMap R n f hf hIJ) q (x.numerator j)
  numerator_mem := fun j => standardComplementIntersectionMap_mem_pole
    R n f hf hIJ q (x.current j) (x.numerator j) (x.numerator_mem j)

/-- Restriction retains the same denominator record, literally. -/
@[simp]
theorem restrict_records (x : StandardRecordedForm R n f hf I c m depth q)
    (hIJ : I.val ⊆ J.val) (j : x.Index) :
    (x.restrict hIJ).records j = x.records j := rfl

@[simp]
theorem value_restrict (K : Type u) [Field K] [Algebra R K]
    (x : StandardRecordedForm R n f hf I c m depth q) (hIJ : I.val ⊆ J.val) :
    (x.restrict hIJ).value K =
      formMapOfHom K (TensorStandardComplementIntersectionRing R K n f hf I)
        (TensorStandardComplementIntersectionRing R K n f hf J)
        (tensorStandardComplementIntersectionMap R K n f hf hIJ) q (x.value K) := by
  exact (tensorStandardComplementIntersectionMap_mixedInputForm
    R K n f hf hIJ q (fun j => (x.records j).denominator) x.numerator).symm

/-- Finite addition keeps the individual integral summands and their individual records. -/
def sum {E : Type} [Fintype E]
    (x : E → StandardRecordedForm R n f hf I c m depth q) :
    StandardRecordedForm R n f hf I c m depth q where
  Index := (e : E) × (x e).Index
  finiteIndex := inferInstance
  current := fun j => (x j.1).current j.2
  records := fun j => (x j.1).records j.2
  originalScalar_eq := fun j => (x j.1).originalScalar_eq j.2
  length_eq := fun j => (x j.1).length_eq j.2
  numerator := fun j => (x j.1).numerator j.2
  numerator_mem := fun j => (x j.1).numerator_mem j.2

@[simp]
theorem value_sum (K : Type u) [Field K] [Algebra R K]
    {E : Type} [Fintype E] (x : E → StandardRecordedForm R n f hf I c m depth q) :
    (sum x).value K = ∑ e, (x e).value K := by
  change (∑ j : (e : E) × (x e).Index,
      (algebraMap R K ((x j.1).records j.2).denominator)⁻¹ •
        relativeFormMap R K (StandardComplementIntersectionRing R n f hf I)
          (TensorStandardComplementIntersectionRing R K n f hf I) q
            ((x j.1).numerator j.2)) = _
  rw [Fintype.sum_sigma]
  rfl

/-- The integral pole bounds required for the actual correction numerators. -/
def correctionPoleBounds (x : StandardRecordedForm R n f hf I c m depth (q + 1))
    (gamma : ∀ j : x.Index, Fin (x.current j - 1) →
      Forms R (StandardComplementIntersectionRing R n f hf I) q) : Prop :=
  ∀ j i, gamma j i ∈
    localizedPoleForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q (i.val + 1)

/-- Native correction indices extend the actual integral numerator witnesses. -/
def correction (x : StandardRecordedForm R n f hf I c m depth (q + 1))
    (gamma : ∀ j : x.Index, Fin (x.current j - 1) →
      Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (hgamma : correctionPoleBounds x gamma) :
    StandardRecordedForm R n f hf I c m (depth + 1) q where
  Index := NextIndex x.current
  finiteIndex := inferInstance
  current := fun e => e.2.val + 1
  records := fun e => (x.records e.1).extend e.2
  originalScalar_eq := fun e => (x.originalScalar_eq e.1)
  length_eq := fun e => by
    simp only [Record.path_extend, Path.length_extend, x.length_eq]
  numerator := fun e => gamma e.1 e.2
  numerator_mem := fun e => hgamma e.1 e.2

/-- The finite witness is exactly the actual mixed correction used by local reduction. -/
theorem value_correction
    (x : StandardRecordedForm R n f hf I c m depth (q + 1))
    (gamma : ∀ j : x.Index, Fin (x.current j - 1) →
      Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (hgamma : correctionPoleBounds x gamma)
    (K : Type u) [Field K] [Algebra R K] :
    (correction x gamma hgamma).value K =
      RecordedMixedDenominatorReduction.correctionForm R K
        (StandardComplementIntersectionRing R n f hf I)
        (TensorStandardComplementIntersectionRing R K n f hf I) q x.records gamma := rfl

end StandardRecordedForm

end Projective.Hypersurface
