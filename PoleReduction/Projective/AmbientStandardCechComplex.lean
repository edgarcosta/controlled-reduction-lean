import PoleReduction.Projective.StandardCechComplex

/-!
# Ambient regular forms on the actual projective Cech diagram

These modules use regular ambient forms over the original coefficient ring. Their restriction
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

local instance (priority := 2500) ambientStandardCechIntersectionFormsModule
    (I : StandardIntersectionIndex n) (b : Nat) :
    Module R (Forms R (StandardIntersectionRing R n I.val) b) :=
  coefficientModule R (StandardIntersectionRing R n I.val) b

local instance ambientStandardCechIntersectionFormsGroups (b : Nat) :
    (I : StandardIntersectionIndex n) →
      AddCommGroup (Forms R (StandardIntersectionRing R n I.val) b) :=
  fun _ => inferInstance

local instance ambientStandardCechIntersectionFormsModules (b : Nat) :
    (I : StandardIntersectionIndex n) →
      Module R (Forms R (StandardIntersectionRing R n I.val) b) :=
  fun I => coefficientModule R (StandardIntersectionRing R n I.val) b

/-- Actual integral forms on all intersections of one Cech degree. -/
def AmbientStandardCechForms (a b : Nat) :=
  (I : StandardCechIndex n a) →
    Forms R (StandardIntersectionRing R n I.val.val) b

/-- The additive structure is pointwise on the actual intersection forms. -/
instance (priority := 3000) ambientStandardCechFormsAddCommGroup (a b : Nat) :
    AddCommGroup (AmbientStandardCechForms R n a b) :=
  @Pi.addCommGroup (StandardCechIndex n a)
    (fun I => Forms R (StandardIntersectionRing R n I.val.val) b)
    (fun _ => inferInstance)

/-- The coefficient action is the pointwise action on the actual form modules. -/
instance (priority := 3000) ambientStandardCechFormsModule (a b : Nat) :
    Module R (AmbientStandardCechForms R n a b) := by
  letI : ∀ I : StandardCechIndex n a,
      Module R (Forms R (StandardIntersectionRing R n I.val.val) b) :=
    fun I => coefficientModule R (StandardIntersectionRing R n I.val.val) b
  exact Pi.module _ _ R

/-- The existing algebraic restriction, applied to differential forms. -/
def ambientStandardCechRestriction (b : Nat) {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    Forms R (StandardIntersectionRing R n I.val) b →ₗ[R]
      Forms R (StandardIntersectionRing R n J.val) b :=
  formMapOfHom R _ _ (standardIntersectionMap R n hIJ) b

/-- Alternating restriction with the position sign on increasing intersections. -/
def ambientStandardCechDelta (a b : Nat) :
    AmbientStandardCechForms R n a b →ₗ[R] AmbientStandardCechForms R n (a + 1) b :=
  FiniteOrderedCech.delta R
    (fun I => Forms R (StandardIntersectionRing R n I.val) b)
    (fun hIJ => ambientStandardCechRestriction R n b hIJ) a

@[simp]
theorem ambientStandardCechDelta_apply (a b : Nat) (x : AmbientStandardCechForms R n a b)
    (I : StandardCechIndex n (a + 1)) :
    ambientStandardCechDelta R n a b x I =
      ∑ i : I.val.val, (-1 : R) ^ I.rank i •
        ambientStandardCechRestriction R n b (I.face_subset i) (x (I.face i)) := rfl

/-- Alternating restriction squares to zero on the actual intersection forms. -/
theorem ambientStandardCechDelta_comp (a b : Nat) :
    (ambientStandardCechDelta R n (a + 1) b).comp
      (ambientStandardCechDelta R n a b) = 0 := by
  apply FiniteOrderedCech.delta_comp
  intro I J L hIJ hJL
  exact standardIntersectionForm_comp R n hIJ hJL b

theorem ambientStandardCechDelta_sq (a b : Nat) (x : AmbientStandardCechForms R n a b) :
    ambientStandardCechDelta R n (a + 1) b
      (ambientStandardCechDelta R n a b x) = 0 :=
  congrArg (fun F => F x) (ambientStandardCechDelta_comp R n a b)

/-- The actual alternating Cech complex in each fixed exterior degree. -/
def ambientStandardCechComplex (b : Nat) : CochainComplex (ModuleCat R) Nat :=
  linearCochainComplex R (fun a => AmbientStandardCechForms R n a b)
    (fun a => ambientStandardCechDelta R n a b)
    (fun a x => ambientStandardCechDelta_sq R n a b x)

theorem ambientStandardCechComplex_d (a b : Nat) :
    (ambientStandardCechComplex R n b).d a (a + 1) =
      ModuleCat.ofHom (ambientStandardCechDelta R n a b) :=
  linearCochainComplex_d R (fun a => AmbientStandardCechForms R n a b)
    (fun a => ambientStandardCechDelta R n a b)
    (fun a x => ambientStandardCechDelta_sq R n a b x) a

/-- The existing exterior derivative, independently on each actual intersection. -/
def ambientStandardCechExteriorDerivative (a b : Nat) :
    AmbientStandardCechForms R n a b →ₗ[R] AmbientStandardCechForms R n a (b + 1) :=
  FiniteOrderedCech.map R
    (fun I => Forms R (StandardIntersectionRing R n I.val) b)
    (fun I => Forms R (StandardIntersectionRing R n I.val) (b + 1))
    (fun I => exteriorDerivative R (StandardIntersectionRing R n I.val)
      (standardIntersectionPolynomial R n I) b) a

@[simp]
theorem ambientStandardCechExteriorDerivative_apply (a b : Nat)
    (x : AmbientStandardCechForms R n a b) (I : StandardCechIndex n a) :
    ambientStandardCechExteriorDerivative R n a b x I =
      exteriorDerivative R (StandardIntersectionRing R n I.val.val)
      (standardIntersectionPolynomial R n I.val) b (x I) := rfl

/-- The actual exterior and alternating restriction differentials commute. -/
theorem ambientStandardCechExteriorDerivative_comp_delta (a b : Nat) :
    (ambientStandardCechExteriorDerivative R n (a + 1) b).comp
        (ambientStandardCechDelta R n a b) =
      (ambientStandardCechDelta R n a (b + 1)).comp
        (ambientStandardCechExteriorDerivative R n a b) := by
  symm
  apply FiniteOrderedCech.delta_map
  intro I J hIJ x
  exact standardIntersectionMap_exteriorDerivative R n hIJ b x

theorem ambientStandardCechExteriorDerivative_delta (a b : Nat)
    (x : AmbientStandardCechForms R n a b) :
    ambientStandardCechExteriorDerivative R n (a + 1) b
        (ambientStandardCechDelta R n a b x) =
      ambientStandardCechDelta R n a (b + 1)
        (ambientStandardCechExteriorDerivative R n a b x) :=
  congrArg (fun F => F x) (ambientStandardCechExteriorDerivative_comp_delta R n a b)

/-- The mixed terms in `T^2` cancel for `T = delta + (-1)^a d`. -/
theorem ambientStandardCechTotal_mixed_terms (a b : Nat)
    (x : AmbientStandardCechForms R n a b) :
    ambientStandardCechDelta R n a (b + 1)
        ((-1 : R) ^ a • ambientStandardCechExteriorDerivative R n a b x) +
      (-1 : R) ^ (a + 1) • ambientStandardCechExteriorDerivative R n (a + 1) b
        (ambientStandardCechDelta R n a b x) = 0 := by
  rw [map_smul, ambientStandardCechExteriorDerivative_delta, pow_succ]
  simp only [mul_neg_one, neg_smul, add_neg_cancel]

/-- The vertical differential squares to zero, using the existing de Rham theorem. -/
theorem ambientStandardCechExteriorDerivative_sq (a b : Nat) :
    (ambientStandardCechExteriorDerivative R n a (b + 1)).comp
      (ambientStandardCechExteriorDerivative R n a b) = 0 := by
  apply LinearMap.ext
  intro x
  funext I
  exact exteriorDerivative_sq R
    (StandardIntersectionRing R n I.val.val)
    (standardIntersectionPolynomial R n I.val)
    b (x I)

theorem ambientStandardCechExteriorDerivative_sq_apply (a b : Nat)
    (x : AmbientStandardCechForms R n a b) :
    ambientStandardCechExteriorDerivative R n a (b + 1)
      (ambientStandardCechExteriorDerivative R n a b x) = 0 :=
  congrArg (fun F => F x) (ambientStandardCechExteriorDerivative_sq R n a b)

/-- Exterior differentiation vanishes in the top degree of every actual intersection. -/
theorem ambientStandardCechExteriorDerivative_eq_zero_of_dimension_le (a b : Nat) (hb : n ≤ b) :
    ambientStandardCechExteriorDerivative R n a b = 0 := by
  apply LinearMap.ext
  intro x
  funext I
  have h := exteriorDerivative_eq_zero_of_card_le R
    (StandardIntersectionRing R n I.val.val)
    (standardIntersectionPolynomial R n I.val)
    b (by simpa only [Fintype.card_fin] using hb)
  exact congrArg (fun F => F (x I)) h

/-- No ordered intersection has Cech degree greater than the dimension. -/
theorem ambientStandardCechForms_eq_zero_of_dimension_lt (a b : Nat) (ha : n < a)
    (x : AmbientStandardCechForms R n a b) : x = 0 := by
  funext I
  exact (Nat.not_lt_of_ge I.degree_le_dimension ha).elim

end Projective.Hypersurface
