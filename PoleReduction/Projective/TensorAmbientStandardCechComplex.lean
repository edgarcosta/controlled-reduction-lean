import PoleReduction.Projective.StandardCechComplex
import PoleReduction.Projective.TensorStandardIntersectionRestriction
import PoleReduction.DifferentialForms.ComplexDescent

/-!
# The coefficient-extended ambient Cech differentials

Every summand is a differential form on the original coefficient-extended
ambient standard intersection. Restriction uses the existing algebra maps. The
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
attribute [local instance 2100] jetFormsScalarTower principalPartsIntermediateTower
  deRhamStandardIntersectionCoefficientSMul standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

local instance (priority := 2500) tensorAmbientStandardCechIntersectionFormsModule
    (I : StandardIntersectionIndex n) (b : Nat) :
    Module K (Forms K (TensorStandardIntersectionRing R K n I) b) :=
  coefficientModule K (TensorStandardIntersectionRing R K n I) b

local instance tensorAmbientStandardCechIntersectionFormsGroups (b : Nat) :
    (I : StandardIntersectionIndex n) →
      AddCommGroup (Forms K (TensorStandardIntersectionRing R K n I) b) :=
  fun _ => inferInstance

local instance tensorAmbientStandardCechIntersectionFormsModules (b : Nat) :
    (I : StandardIntersectionIndex n) →
      Module K (Forms K (TensorStandardIntersectionRing R K n I) b) :=
  fun I => coefficientModule K (TensorStandardIntersectionRing R K n I) b

/-- Actual coefficient-extended ambient forms on each Cech degree. -/
def TensorAmbientStandardCechForms (a b : Nat) :=
  (I : StandardCechIndex n a) →
    Forms K (TensorStandardIntersectionRing R K n I.val) b

/-- The additive structure is pointwise on the actual intersection forms. -/
instance (priority := 3000) tensorAmbientStandardCechFormsAddCommGroup (a b : Nat) :
    AddCommGroup (TensorAmbientStandardCechForms R K n a b) :=
  @Pi.addCommGroup (StandardCechIndex n a)
    (fun I => Forms K (TensorStandardIntersectionRing R K n I.val) b)
    (fun _ => inferInstance)

/-- The coefficient action is the pointwise action on the actual form modules. -/
instance (priority := 3000) tensorAmbientStandardCechFormsModule (a b : Nat) :
    Module K (TensorAmbientStandardCechForms R K n a b) := by
  letI : ∀ I : StandardCechIndex n a,
      Module K (Forms K (TensorStandardIntersectionRing R K n I.val) b) :=
    fun I => coefficientModule K (TensorStandardIntersectionRing R K n I.val) b
  exact Pi.module _ _ K

/-- The existing algebraic restriction, applied to differential forms. -/
def tensorAmbientStandardCechRestriction (b : Nat) {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    Forms K (TensorStandardIntersectionRing R K n I) b →ₗ[K]
      Forms K (TensorStandardIntersectionRing R K n J) b :=
  formMapOfHom K _ _ (tensorStandardIntersectionMap R K n hIJ) b

/-- Alternating restriction with the position sign on increasing intersections. -/
def tensorAmbientStandardCechDelta (a b : Nat) :
    TensorAmbientStandardCechForms R K n a b →ₗ[K] TensorAmbientStandardCechForms R K n (a + 1) b :=
  FiniteOrderedCech.delta K
    (fun I => Forms K (TensorStandardIntersectionRing R K n I) b)
    (fun hIJ => tensorAmbientStandardCechRestriction R K n b hIJ) a

@[simp]
theorem tensorAmbientStandardCechDelta_apply (a b : Nat) (x : TensorAmbientStandardCechForms R K
  n a b)
    (I : StandardCechIndex n (a + 1)) :
    tensorAmbientStandardCechDelta R K n a b x I =
      ∑ i : I.val.val, (-1 : K) ^ I.rank i •
        tensorAmbientStandardCechRestriction R K n b (I.face_subset i) (x (I.face i)) := rfl

/-- Alternating restriction squares to zero on the actual intersection forms. -/
theorem tensorAmbientStandardCechDelta_comp (a b : Nat) :
    (tensorAmbientStandardCechDelta R K n (a + 1) b).comp
      (tensorAmbientStandardCechDelta R K n a b) = 0 := by
  apply FiniteOrderedCech.delta_comp
  intro I J L hIJ hJL
  simp only [tensorAmbientStandardCechRestriction, formMapOfHom_comp_general,
    tensorStandardIntersectionMap_comp]

theorem tensorAmbientStandardCechDelta_sq (a b : Nat) (x : TensorAmbientStandardCechForms R K n a
  b) :
    tensorAmbientStandardCechDelta R K n (a + 1) b
      (tensorAmbientStandardCechDelta R K n a b x) = 0 :=
  congrArg (fun F => F x) (tensorAmbientStandardCechDelta_comp R K n a b)

/-- The actual alternating Cech complex in each fixed exterior degree. -/
def tensorAmbientStandardCechComplex (b : Nat) : CochainComplex (ModuleCat K) Nat :=
  linearCochainComplex K (fun a => TensorAmbientStandardCechForms R K n a b)
    (fun a => tensorAmbientStandardCechDelta R K n a b)
    (fun a x => tensorAmbientStandardCechDelta_sq R K n a b x)

theorem tensorAmbientStandardCechComplex_d (a b : Nat) :
    (tensorAmbientStandardCechComplex R K n b).d a (a + 1) =
      ModuleCat.ofHom (tensorAmbientStandardCechDelta R K n a b) :=
  linearCochainComplex_d K (fun a => TensorAmbientStandardCechForms R K n a b)
    (fun a => tensorAmbientStandardCechDelta R K n a b)
    (fun a x => tensorAmbientStandardCechDelta_sq R K n a b x) a

/-- The existing exterior derivative, independently on each actual intersection. -/
def tensorAmbientStandardCechExteriorDerivative (a b : Nat) :
    TensorAmbientStandardCechForms R K n a b →ₗ[K] TensorAmbientStandardCechForms R K n a (b + 1) :=
  FiniteOrderedCech.map K
    (fun I => Forms K (TensorStandardIntersectionRing R K n I) b)
    (fun I => Forms K (TensorStandardIntersectionRing R K n I) (b + 1))
    (fun I => exteriorDerivative K (TensorStandardIntersectionRing R K n I)
      (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I)) b) a

@[simp]
theorem tensorAmbientStandardCechExteriorDerivative_apply (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) (I : StandardCechIndex n a) :
    tensorAmbientStandardCechExteriorDerivative R K n a b x I =
      exteriorDerivative K (TensorStandardIntersectionRing R K n I.val)
      (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I.val)) b (x I) := rfl

/-- The actual exterior and alternating restriction differentials commute. -/
theorem tensorAmbientStandardCechExteriorDerivative_comp_delta (a b : Nat) :
    (tensorAmbientStandardCechExteriorDerivative R K n (a + 1) b).comp
        (tensorAmbientStandardCechDelta R K n a b) =
      (tensorAmbientStandardCechDelta R K n a (b + 1)).comp
        (tensorAmbientStandardCechExteriorDerivative R K n a b) := by
  symm
  apply FiniteOrderedCech.delta_map
  intro I J hIJ x
  exact formMapOfHom_exteriorDerivative K _ _ _ _ _ b x

theorem tensorAmbientStandardCechExteriorDerivative_delta (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) :
    tensorAmbientStandardCechExteriorDerivative R K n (a + 1) b
        (tensorAmbientStandardCechDelta R K n a b x) =
      tensorAmbientStandardCechDelta R K n a (b + 1)
        (tensorAmbientStandardCechExteriorDerivative R K n a b x) :=
  congrArg (fun F => F x) (tensorAmbientStandardCechExteriorDerivative_comp_delta R K n a b)

/-- The mixed terms in `T^2` cancel for `T = delta + (-1)^a d`. -/
theorem tensorAmbientStandardCechTotal_mixed_terms (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) :
    tensorAmbientStandardCechDelta R K n a (b + 1)
        ((-1 : K) ^ a • tensorAmbientStandardCechExteriorDerivative R K n a b x) +
      (-1 : K) ^ (a + 1) • tensorAmbientStandardCechExteriorDerivative R K n (a + 1) b
        (tensorAmbientStandardCechDelta R K n a b x) = 0 := by
  rw [map_smul, tensorAmbientStandardCechExteriorDerivative_delta, pow_succ]
  simp only [mul_neg_one, neg_smul, add_neg_cancel]

/-- The vertical differential squares to zero, using the existing de Rham theorem. -/
theorem tensorAmbientStandardCechExteriorDerivative_sq (a b : Nat) :
    (tensorAmbientStandardCechExteriorDerivative R K n a (b + 1)).comp
      (tensorAmbientStandardCechExteriorDerivative R K n a b) = 0 := by
  refine LinearMap.ext fun x => funext fun I => ?_
  exact exteriorDerivative_sq K
    (TensorStandardIntersectionRing R K n I.val)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I.val))
    b (x I)

theorem tensorAmbientStandardCechExteriorDerivative_sq_apply (a b : Nat)
    (x : TensorAmbientStandardCechForms R K n a b) :
    tensorAmbientStandardCechExteriorDerivative R K n a (b + 1)
      (tensorAmbientStandardCechExteriorDerivative R K n a b x) = 0 :=
  congrArg (fun F => F x) (tensorAmbientStandardCechExteriorDerivative_sq R K n a b)

/-- Exterior differentiation vanishes in the top degree of every actual intersection. -/
theorem tensorAmbientStandardCechExteriorDerivative_eq_zero_of_dimension_le (a b : Nat) (hb : n ≤
  b) :
    tensorAmbientStandardCechExteriorDerivative R K n a b = 0 := by
  refine LinearMap.ext fun x => funext fun I => ?_
  have h := exteriorDerivative_eq_zero_of_card_le K
    (TensorStandardIntersectionRing R K n I.val)
    (MvPolynomial.map (algebraMap R K) (standardIntersectionPolynomial R n I.val))
    b (by simpa only [Fintype.card_fin] using hb)
  exact congrArg (fun F => F (x I)) h

/-- No ordered intersection has Cech degree greater than the dimension. -/
theorem tensorAmbientStandardCechForms_eq_zero_of_dimension_lt (a b : Nat) (ha : n < a)
    (x : TensorAmbientStandardCechForms R K n a b) : x = 0 :=
  funext fun I => (Nat.not_lt_of_ge I.degree_le_dimension ha).elim

end Projective.Hypersurface
