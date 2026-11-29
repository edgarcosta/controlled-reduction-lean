import PoleReduction.DifferentialForms.FiniteOrderedCech
import PoleReduction.Projective.TensorStandardIntersectionRestriction
import PoleReduction.DifferentialForms.ComplexDescent

/-!
# The actual alternating Cech and exterior differentials

Every summand is a differential form on the original coefficient-extended
standard intersection. Restriction uses the existing algebra maps. The
square-zero and commutation identities use their proved composition and
differential naturality; no choices of local primitives enter these maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct BigOperators
open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u

/-- Increasing intersections of `a + 1` original standard charts. -/
abbrev StandardCechIndex (n a : Nat) :=
  FiniteOrderedCech.Index (Fin (n + 1)) a

namespace StandardCechIndex

abbrev singleton {n : Nat} (i : Fin (n + 1)) : StandardCechIndex n 0 :=
  FiniteOrderedCech.Index.singleton i

theorem eq_singleton_of_mem {n : Nat} (I : StandardCechIndex n 0)
    (i : Fin (n + 1)) (hi : i ∈ I.val.val) : I = singleton i :=
  FiniteOrderedCech.Index.eq_singleton_of_mem I i hi

abbrev pair {n : Nat} (i j : Fin (n + 1)) (hij : i < j) : StandardCechIndex n 1 :=
  FiniteOrderedCech.Index.pair i j hij

theorem singleton_subset_pair_left {n : Nat} (i j : Fin (n + 1)) (hij : i < j) :
    (singleton i).val.val ⊆ (pair i j hij).val.val :=
  FiniteOrderedCech.Index.singleton_subset_pair_left i j hij

theorem singleton_subset_pair_right {n : Nat} (i j : Fin (n + 1)) (hij : i < j) :
    (singleton j).val.val ⊆ (pair i j hij).val.val :=
  FiniteOrderedCech.Index.singleton_subset_pair_right i j hij

/-- The face obtained by erasing one chart. -/
abbrev face {n a : Nat} (I : StandardCechIndex n (a + 1)) (i : I.val.val) :
    StandardCechIndex n a := FiniteOrderedCech.Index.face I i

theorem face_subset {n a : Nat} (I : StandardCechIndex n (a + 1)) (i : I.val.val) :
    (I.face i).val.val ⊆ I.val.val := FiniteOrderedCech.Index.face_subset I i

/-- The position of a chart in the inherited increasing order. -/
def rank {n a : Nat} (I : StandardCechIndex n a) (i : I.val.val) : Nat :=
  (I.val.val.filter (fun j => j < i.val)).card

theorem degree_le_dimension {n a : Nat} (I : StandardCechIndex n a) : a ≤ n := by
  have hc := Finset.card_le_univ I.val.val
  rw [I.property, Fintype.card_fin] at hc
  omega

end StandardCechIndex

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

local instance (priority := 2500) standardCechIntersectionFormsModule
    (I : StandardIntersectionIndex n) (b : Nat) :
    Module K (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b) :=
  coefficientModule K (TensorStandardComplementIntersectionRing R K n f hf I) b

local instance standardCechIntersectionFormsGroups (b : Nat) :
    (I : StandardIntersectionIndex n) →
      AddCommGroup (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b) :=
  fun _ => inferInstance

local instance standardCechIntersectionFormsModules (b : Nat) :
    (I : StandardIntersectionIndex n) →
      Module K (Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b) :=
  fun I => coefficientModule K (TensorStandardComplementIntersectionRing R K n f hf I) b

/-- Actual generic-fiber forms on all intersections of one Cech degree. -/
def StandardCechForms (a b : Nat) :=
  (I : StandardCechIndex n a) →
    Forms K (TensorStandardComplementIntersectionRing R K n f hf I.val) b

/-- The additive structure is pointwise on the actual intersection forms. -/
instance (priority := 3000) standardCechFormsAddCommGroup (a b : Nat) :
    AddCommGroup (StandardCechForms R K n f hf a b) :=
  @Pi.addCommGroup (StandardCechIndex n a)
    (fun I => Forms K (TensorStandardComplementIntersectionRing R K n f hf I.val) b)
    (fun _ => inferInstance)

/-- The coefficient action is the pointwise action on the actual form modules. -/
instance (priority := 3000) standardCechFormsModule (a b : Nat) :
    Module K (StandardCechForms R K n f hf a b) := by
  letI : ∀ I : StandardCechIndex n a,
      Module K (Forms K (TensorStandardComplementIntersectionRing R K n f hf I.val) b) :=
    fun I => coefficientModule K (TensorStandardComplementIntersectionRing R K n f hf I.val) b
  exact Pi.module _ _ K

/-- The existing algebraic restriction, applied to differential forms. -/
def standardCechRestriction (b : Nat) {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b →ₗ[K]
      Forms K (TensorStandardComplementIntersectionRing R K n f hf J) b :=
  formMapOfHom K _ _ (tensorStandardComplementIntersectionMap R K n f hf hIJ) b

/-- Alternating restriction with the position sign on increasing intersections. -/
def standardCechDelta (a b : Nat) :
    StandardCechForms R K n f hf a b →ₗ[K] StandardCechForms R K n f hf (a + 1) b :=
  FiniteOrderedCech.delta K
    (fun I => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b)
    (fun hIJ => standardCechRestriction R K n f hf b hIJ) a

@[simp]
theorem standardCechDelta_apply (a b : Nat) (x : StandardCechForms R K n f hf a b)
    (I : StandardCechIndex n (a + 1)) :
    standardCechDelta R K n f hf a b x I =
      ∑ i : I.val.val, (-1 : K) ^ I.rank i •
        standardCechRestriction R K n f hf b (I.face_subset i) (x (I.face i)) := rfl

/-- Alternating restriction squares to zero on the actual intersection forms. -/
theorem standardCechDelta_comp (a b : Nat) :
    (standardCechDelta R K n f hf (a + 1) b).comp
      (standardCechDelta R K n f hf a b) = 0 := by
  apply FiniteOrderedCech.delta_comp
  intro I J L hIJ hJL
  exact tensorStandardComplementIntersectionForm_comp R K n f hf hIJ hJL b

theorem standardCechDelta_sq (a b : Nat) (x : StandardCechForms R K n f hf a b) :
    standardCechDelta R K n f hf (a + 1) b
      (standardCechDelta R K n f hf a b x) = 0 :=
  congrArg (fun F => F x) (standardCechDelta_comp R K n f hf a b)

/-- The actual alternating Cech complex in each fixed exterior degree. -/
def standardCechComplex (b : Nat) : CochainComplex (ModuleCat K) Nat :=
  linearCochainComplex K (fun a => StandardCechForms R K n f hf a b)
    (fun a => standardCechDelta R K n f hf a b)
    (fun a x => standardCechDelta_sq R K n f hf a b x)

theorem standardCechComplex_d (a b : Nat) :
    (standardCechComplex R K n f hf b).d a (a + 1) =
      ModuleCat.ofHom (standardCechDelta R K n f hf a b) :=
  linearCochainComplex_d K (fun a => StandardCechForms R K n f hf a b)
    (fun a => standardCechDelta R K n f hf a b)
    (fun a x => standardCechDelta_sq R K n f hf a b x) a

/-- The existing exterior derivative, independently on each actual intersection. -/
def standardCechExteriorDerivative (a b : Nat) :
    StandardCechForms R K n f hf a b →ₗ[K] StandardCechForms R K n f hf a (b + 1) :=
  FiniteOrderedCech.map K
    (fun I => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) b)
    (fun I => Forms K (TensorStandardComplementIntersectionRing R K n f hf I) (b + 1))
    (fun I => standardIntersectionTensorExteriorDerivative R K n f hf I b) a

@[simp]
theorem standardCechExteriorDerivative_apply (a b : Nat)
    (x : StandardCechForms R K n f hf a b) (I : StandardCechIndex n a) :
    standardCechExteriorDerivative R K n f hf a b x I =
      standardIntersectionTensorExteriorDerivative R K n f hf I.val b (x I) := rfl

/-- The actual exterior and alternating restriction differentials commute. -/
theorem standardCechExteriorDerivative_comp_delta (a b : Nat) :
    (standardCechExteriorDerivative R K n f hf (a + 1) b).comp
        (standardCechDelta R K n f hf a b) =
      (standardCechDelta R K n f hf a (b + 1)).comp
        (standardCechExteriorDerivative R K n f hf a b) := by
  symm
  apply FiniteOrderedCech.delta_map
  intro I J hIJ x
  exact tensorStandardComplementIntersectionMap_exteriorDerivative R K n f hf hIJ b x

theorem standardCechExteriorDerivative_delta (a b : Nat)
    (x : StandardCechForms R K n f hf a b) :
    standardCechExteriorDerivative R K n f hf (a + 1) b
        (standardCechDelta R K n f hf a b x) =
      standardCechDelta R K n f hf a (b + 1)
        (standardCechExteriorDerivative R K n f hf a b x) :=
  congrArg (fun F => F x) (standardCechExteriorDerivative_comp_delta R K n f hf a b)

/-- The mixed terms in `T^2` cancel for `T = delta + (-1)^a d`. -/
theorem standardCechTotal_mixed_terms (a b : Nat)
    (x : StandardCechForms R K n f hf a b) :
    standardCechDelta R K n f hf a (b + 1)
        ((-1 : K) ^ a • standardCechExteriorDerivative R K n f hf a b x) +
      (-1 : K) ^ (a + 1) • standardCechExteriorDerivative R K n f hf (a + 1) b
        (standardCechDelta R K n f hf a b x) = 0 := by
  rw [map_smul, standardCechExteriorDerivative_delta, pow_succ]
  simp only [mul_neg_one, neg_smul, add_neg_cancel]

/-- The vertical differential squares to zero, using the existing de Rham theorem. -/
theorem standardCechExteriorDerivative_sq (a b : Nat) :
    (standardCechExteriorDerivative R K n f hf a (b + 1)).comp
      (standardCechExteriorDerivative R K n f hf a b) = 0 := by
  apply LinearMap.ext
  intro x
  funext I
  exact exteriorDerivative_sq K
    (TensorStandardComplementIntersectionRing R K n f hf I.val)
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I.val))
    b (x I)

theorem standardCechExteriorDerivative_sq_apply (a b : Nat)
    (x : StandardCechForms R K n f hf a b) :
    standardCechExteriorDerivative R K n f hf a (b + 1)
      (standardCechExteriorDerivative R K n f hf a b x) = 0 :=
  congrArg (fun F => F x) (standardCechExteriorDerivative_sq R K n f hf a b)

/-- Exterior differentiation vanishes in the top degree of every actual intersection. -/
theorem standardCechExteriorDerivative_eq_zero_of_dimension_le (a b : Nat) (hb : n ≤ b) :
    standardCechExteriorDerivative R K n f hf a b = 0 := by
  apply LinearMap.ext
  intro x
  funext I
  have h := exteriorDerivative_eq_zero_of_card_le K
    (TensorStandardComplementIntersectionRing R K n f hf I.val)
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I.val))
    b (by simpa only [Fintype.card_fin] using hb)
  exact congrArg (fun F => F (x I)) h

/-- No ordered intersection has Cech degree greater than the dimension. -/
theorem standardCechForms_eq_zero_of_dimension_lt (a b : Nat) (ha : n < a)
    (x : StandardCechForms R K n f hf a b) : x = 0 := by
  funext I
  exact (Nat.not_lt_of_ge I.degree_le_dimension ha).elim

end Projective.Hypersurface
