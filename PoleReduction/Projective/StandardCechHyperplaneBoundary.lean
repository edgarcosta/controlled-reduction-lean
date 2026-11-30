import PoleReduction.Projective.StandardCechPairSigns
import PoleReduction.Projective.StandardCechTotalComplex
import PoleReduction.Projective.UnitLogarithmicForms

/-!
# The actual hyperplane transition form is a total boundary on the complement

The equation is a unit on every complement intersection. Its logarithmic
differentials give an explicit closed chartwise primitive. The transition
identity identifies its alternating difference with `dlog(x_j/x_i)`.
This proves the hyperplane-class vanishing step on the actual complex;
it does not claim that this class generates all ambient cohomology.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace Projective.Hypersurface

open DifferentialForms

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

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- The original local equation is an actual unit after passage to the complement. -/
def tensorStandardComplementEquationUnit (I : StandardIntersectionIndex n) :
    (TensorStandardComplementIntersectionRing R K n f hf I)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := TensorStandardComplementIntersectionRing R K n f hf I)
    (algebraMap (StandardIntersectionRing R n I.val)
      (TensorStandardIntersectionRing R K n I)
      (standardIntersectionEquation R n f hf I))).unit

@[simp]
theorem tensorStandardComplementEquationUnit_val (I : StandardIntersectionIndex n) :
    (tensorStandardComplementEquationUnit R K n f hf I :
      TensorStandardComplementIntersectionRing R K n f hf I) =
      algebraMap (TensorStandardIntersectionRing R K n I)
        (TensorStandardComplementIntersectionRing R K n f hf I)
        (algebraMap (StandardIntersectionRing R n I.val)
          (TensorStandardIntersectionRing R K n I)
          (standardIntersectionEquation R n f hf I)) :=
  IsUnit.unit_spec _

/-- The original coordinate transition unit, on the actual generic complement. -/
def tensorStandardComplementCoordinateUnit (I : StandardIntersectionIndex n)
    (i j : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) :
    (TensorStandardComplementIntersectionRing R K n f hf I)ˣ :=
  Units.map (algebraMap (TensorStandardIntersectionRing R K n I)
    (TensorStandardComplementIntersectionRing R K n f hf I)).toMonoidHom
      (Units.map (algebraMap (StandardIntersectionRing R n I.val)
        (TensorStandardIntersectionRing R K n I)).toMonoidHom
        (standardIntersectionCoordinateUnit R n I i j hi hj))

/-- The original coordinate cocycle remains a literal unit identity on the complement. -/
theorem tensorStandardComplementCoordinateUnit_cocycle (I : StandardIntersectionIndex n)
    (i j k : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) (hk : k ∈ I.val) :
    tensorStandardComplementCoordinateUnit R K n f hf I i j hi hj *
      tensorStandardComplementCoordinateUnit R K n f hf I j k hj hk =
      tensorStandardComplementCoordinateUnit R K n f hf I i k hi hk := by
  simp only [tensorStandardComplementCoordinateUnit, ← map_mul]
  rw [standardIntersectionCoordinateUnit_cocycle]

/-- Restriction of the equation retains its literal coordinate-transition power. -/
theorem tensorStandardComplementEquationUnit_restrict {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) :
    Units.map (tensorStandardComplementIntersectionMap R K n f hf hIJ).toMonoidHom
        (tensorStandardComplementEquationUnit R K n f hf I) =
      tensorStandardComplementCoordinateUnit R K n f hf J I.anchor J.anchor
          (hIJ I.anchor_mem) J.anchor_mem ^ d *
        tensorStandardComplementEquationUnit R K n f hf J := by
  apply Units.ext
  change tensorStandardComplementIntersectionMap R K n f hf hIJ
      (tensorStandardComplementEquationUnit R K n f hf I :
        TensorStandardComplementIntersectionRing R K n f hf I) =
    (tensorStandardComplementCoordinateUnit R K n f hf J I.anchor J.anchor
        (hIJ I.anchor_mem) J.anchor_mem :
          TensorStandardComplementIntersectionRing R K n f hf J) ^ d *
      (tensorStandardComplementEquationUnit R K n f hf J :
        TensorStandardComplementIntersectionRing R K n f hf J)
  rw [tensorStandardComplementEquationUnit_val,
    tensorStandardComplementIntersectionMap_regular, tensorStandardIntersectionMap_equation,
    map_mul, tensorStandardComplementEquationUnit_val]
  congr 1
  simp only [tensorStandardIntersectionEquationUnit, standardIntersectionEquationUnit,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, Units.val_pow_eq_pow_val, map_pow]
  rfl

/-- Unit transition between any two chart equations restricted to one intersection. -/
theorem tensorStandardComplementEquationUnit_compare
    {I J L : StandardIntersectionIndex n} (hIL : I.val ⊆ L.val) (hJL : J.val ⊆ L.val) :
    Units.map (tensorStandardComplementIntersectionMap R K n f hf hIL).toMonoidHom
        (tensorStandardComplementEquationUnit R K n f hf I) =
      tensorStandardComplementCoordinateUnit R K n f hf L I.anchor J.anchor
          (hIL I.anchor_mem) (hJL J.anchor_mem) ^ d *
        Units.map (tensorStandardComplementIntersectionMap R K n f hf hJL).toMonoidHom
          (tensorStandardComplementEquationUnit R K n f hf J) := by
  rw [tensorStandardComplementEquationUnit_restrict,
    tensorStandardComplementEquationUnit_restrict, ← mul_assoc, ← mul_pow,
    tensorStandardComplementCoordinateUnit_cocycle]

/-- Actual chartwise logarithmic differentials of the divisor equations. -/
def standardCechEquationLogarithmicForms : StandardCechForms R K n f hf 0 1 :=
  fun I => unitLogarithmicForm K
    (TensorStandardComplementIntersectionRing R K n f hf I.val)
    (tensorStandardComplementEquationUnit R K n f hf I.val)

/-- The pulled-back hyperplane transition form, identified on pairs below. -/
def standardCechHyperplaneForms : StandardCechForms R K n f hf 1 1 :=
  -((d : K)⁻¹) • standardCechDelta R K n f hf 0 1
    (standardCechEquationLogarithmicForms R K n f hf)

/-- The total degree-two representative supported in bidegree `(1,1)`. -/
def standardCechHyperplaneTotal : StandardCechTotalForms R K n f hf 0 2 :=
  (0, standardCechTotalHead R K n f hf 1 1 (standardCechHyperplaneForms R K n f hf))

end Projective.Hypersurface
