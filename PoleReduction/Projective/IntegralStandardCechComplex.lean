import PoleReduction.Projective.StandardCechComplex

/-!
# Integral forms on the actual complement Cech diagram

These modules use forms over the original coefficient ring. Their restriction
maps and exterior derivatives are the existing maps on the actual standard
intersections. All Cech and differential identities are derived here from
those geometric maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R : Type u) [CommRing R] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

local instance (priority := 2500) integralStandardCechIntersectionFormsModule
    (I : StandardIntersectionIndex n) (b : Nat) :
    Module R (Forms R (StandardComplementIntersectionRing R n f hf I) b) :=
  coefficientModule R (StandardComplementIntersectionRing R n f hf I) b

local instance integralStandardCechIntersectionFormsGroups (b : Nat) :
    (I : StandardIntersectionIndex n) →
      AddCommGroup (Forms R (StandardComplementIntersectionRing R n f hf I) b) :=
  fun _ => inferInstance

local instance integralStandardCechIntersectionFormsModules (b : Nat) :
    (I : StandardIntersectionIndex n) →
      Module R (Forms R (StandardComplementIntersectionRing R n f hf I) b) :=
  fun I => coefficientModule R (StandardComplementIntersectionRing R n f hf I) b

/-- Actual integral forms on all intersections of one Cech degree. -/
def IntegralStandardCechForms (a b : Nat) :=
  (I : StandardCechIndex n a) →
    Forms R (StandardComplementIntersectionRing R n f hf I.val) b

/-- The additive structure is pointwise on the actual intersection forms. -/
instance (priority := 3000) integralStandardCechFormsAddCommGroup (a b : Nat) :
    AddCommGroup (IntegralStandardCechForms R n f hf a b) :=
  @Pi.addCommGroup (StandardCechIndex n a)
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I.val) b)
    (fun _ => inferInstance)

/-- The coefficient action is the pointwise action on the actual form modules. -/
instance (priority := 3000) integralStandardCechFormsModule (a b : Nat) :
    Module R (IntegralStandardCechForms R n f hf a b) := by
  letI : ∀ I : StandardCechIndex n a,
      Module R (Forms R (StandardComplementIntersectionRing R n f hf I.val) b) :=
    fun I => coefficientModule R (StandardComplementIntersectionRing R n f hf I.val) b
  exact Pi.module _ _ R

/-- The existing algebraic restriction, applied to differential forms. -/
def integralStandardCechRestriction (b : Nat) {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    Forms R (StandardComplementIntersectionRing R n f hf I) b →ₗ[R]
      Forms R (StandardComplementIntersectionRing R n f hf J) b :=
  formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) b

/-- Alternating restriction with the position sign on increasing intersections. -/
def integralStandardCechDelta (a b : Nat) :
    IntegralStandardCechForms R n f hf a b →ₗ[R] IntegralStandardCechForms R n f hf (a + 1) b :=
  FiniteOrderedCech.delta R
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) b)
    (fun hIJ => integralStandardCechRestriction R n f hf b hIJ) a

@[simp]
theorem integralStandardCechDelta_apply (a b : Nat) (x : IntegralStandardCechForms R n f hf a b)
    (I : StandardCechIndex n (a + 1)) :
    integralStandardCechDelta R n f hf a b x I =
      ∑ i : I.val.val, (-1 : R) ^ I.rank i •
        integralStandardCechRestriction R n f hf b (I.face_subset i) (x (I.face i)) := rfl

/-- Alternating restriction squares to zero on the actual intersection forms. -/
theorem integralStandardCechDelta_comp (a b : Nat) :
    (integralStandardCechDelta R n f hf (a + 1) b).comp
      (integralStandardCechDelta R n f hf a b) = 0 := by
  apply FiniteOrderedCech.delta_comp
  intro I J L hIJ hJL
  exact standardComplementIntersectionForm_comp R n f hf hIJ hJL b

theorem integralStandardCechDelta_sq (a b : Nat) (x : IntegralStandardCechForms R n f hf a b) :
    integralStandardCechDelta R n f hf (a + 1) b
      (integralStandardCechDelta R n f hf a b x) = 0 :=
  congrArg (fun F => F x) (integralStandardCechDelta_comp R n f hf a b)

/-- The actual alternating Cech complex in each fixed exterior degree. -/
def integralStandardCechComplex (b : Nat) : CochainComplex (ModuleCat R) Nat :=
  linearCochainComplex R (fun a => IntegralStandardCechForms R n f hf a b)
    (fun a => integralStandardCechDelta R n f hf a b)
    (fun a x => integralStandardCechDelta_sq R n f hf a b x)

theorem integralStandardCechComplex_d (a b : Nat) :
    (integralStandardCechComplex R n f hf b).d a (a + 1) =
      ModuleCat.ofHom (integralStandardCechDelta R n f hf a b) :=
  linearCochainComplex_d R (fun a => IntegralStandardCechForms R n f hf a b)
    (fun a => integralStandardCechDelta R n f hf a b)
    (fun a x => integralStandardCechDelta_sq R n f hf a b x) a

/-- The existing exterior derivative, independently on each actual intersection. -/
def integralStandardCechExteriorDerivative (a b : Nat) :
    IntegralStandardCechForms R n f hf a b →ₗ[R] IntegralStandardCechForms R n f hf a (b + 1) :=
  FiniteOrderedCech.map R
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) b)
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) (b + 1))
    (fun I => exteriorDerivative R (StandardComplementIntersectionRing R n f hf I)
      (standardComplementIntersectionPolynomial R n f hf I) b) a

@[simp]
theorem integralStandardCechExteriorDerivative_apply (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b) (I : StandardCechIndex n a) :
    integralStandardCechExteriorDerivative R n f hf a b x I =
      exteriorDerivative R (StandardComplementIntersectionRing R n f hf I.val)
      (standardComplementIntersectionPolynomial R n f hf I.val) b (x I) := rfl

/-- The actual exterior and alternating restriction differentials commute. -/
theorem integralStandardCechExteriorDerivative_comp_delta (a b : Nat) :
    (integralStandardCechExteriorDerivative R n f hf (a + 1) b).comp
        (integralStandardCechDelta R n f hf a b) =
      (integralStandardCechDelta R n f hf a (b + 1)).comp
        (integralStandardCechExteriorDerivative R n f hf a b) := by
  symm
  apply FiniteOrderedCech.delta_map
  intro I J hIJ x
  exact standardComplementIntersectionMap_exteriorDerivative R n f hf hIJ b x

theorem integralStandardCechExteriorDerivative_delta (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b) :
    integralStandardCechExteriorDerivative R n f hf (a + 1) b
        (integralStandardCechDelta R n f hf a b x) =
      integralStandardCechDelta R n f hf a (b + 1)
        (integralStandardCechExteriorDerivative R n f hf a b x) :=
  congrArg (fun F => F x) (integralStandardCechExteriorDerivative_comp_delta R n f hf a b)

/-- The mixed terms in `T^2` cancel for `T = delta + (-1)^a d`. -/
theorem integralStandardCechTotal_mixed_terms (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b) :
    integralStandardCechDelta R n f hf a (b + 1)
        ((-1 : R) ^ a • integralStandardCechExteriorDerivative R n f hf a b x) +
      (-1 : R) ^ (a + 1) • integralStandardCechExteriorDerivative R n f hf (a + 1) b
        (integralStandardCechDelta R n f hf a b x) = 0 := by
  rw [map_smul, integralStandardCechExteriorDerivative_delta, pow_succ]
  simp only [mul_neg_one, neg_smul, add_neg_cancel]

/-- The vertical differential squares to zero, using the existing de Rham theorem. -/
theorem integralStandardCechExteriorDerivative_sq (a b : Nat) :
    (integralStandardCechExteriorDerivative R n f hf a (b + 1)).comp
      (integralStandardCechExteriorDerivative R n f hf a b) = 0 := by
  refine LinearMap.ext fun x => funext fun I => ?_
  exact exteriorDerivative_sq R
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardComplementIntersectionPolynomial R n f hf I.val)
    b (x I)

theorem integralStandardCechExteriorDerivative_sq_apply (a b : Nat)
    (x : IntegralStandardCechForms R n f hf a b) :
    integralStandardCechExteriorDerivative R n f hf a (b + 1)
      (integralStandardCechExteriorDerivative R n f hf a b x) = 0 :=
  congrArg (fun F => F x) (integralStandardCechExteriorDerivative_sq R n f hf a b)

/-- Exterior differentiation vanishes in the top degree of every actual intersection. -/
theorem integralStandardCechExteriorDerivative_eq_zero_of_dimension_le (a b : Nat) (hb : n ≤ b) :
    integralStandardCechExteriorDerivative R n f hf a b = 0 := by
  refine LinearMap.ext fun x => funext fun I => ?_
  have h := exteriorDerivative_eq_zero_of_card_le R
    (StandardComplementIntersectionRing R n f hf I.val)
    (standardComplementIntersectionPolynomial R n f hf I.val)
    b (by simpa only [Fintype.card_fin] using hb)
  exact congrArg (fun F => F (x I)) h

/-- No ordered intersection has Cech degree greater than the dimension. -/
theorem integralStandardCechForms_eq_zero_of_dimension_lt (a b : Nat) (ha : n < a)
    (x : IntegralStandardCechForms R n f hf a b) : x = 0 :=
  funext fun I => (Nat.not_lt_of_ge I.degree_le_dimension ha).elim

end Projective.Hypersurface
