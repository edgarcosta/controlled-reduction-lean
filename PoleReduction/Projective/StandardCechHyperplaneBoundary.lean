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
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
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

/-- The chartwise logarithmic equation forms are closed for the actual derivative. -/
theorem standardCechEquationLogarithmicForms_closed :
    standardCechExteriorDerivative R K n f hf 0 1
      (standardCechEquationLogarithmicForms R K n f hf) = 0 := by
  funext I
  exact exteriorDerivative_unitLogarithmicForm K _
    (MvPolynomial.map (algebraMap R K) (standardComplementIntersectionPolynomial R n f hf I.val))
    (tensorStandardComplementEquationUnit R K n f hf I.val)

private theorem unitLog_difference (A : Type u) [CommRing A] [Algebra K A]
    (u v w : Aˣ) (d : Nat) (h : v = u ^ d * w) :
    unitLogarithmicForm K A w - unitLogarithmicForm K A v =
      -(d • unitLogarithmicForm K A u) := by
  rw [h, unitLogarithmicForm_mul, unitLogarithmicForm_pow]
  abel

private theorem cancel_degree [CharZero K] {M : Type u} [AddCommGroup M] [Module K M]
    (d : Nat) (hd : 0 < d) (x : M) :
    -((d : K)⁻¹) • -(d • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul K, smul_neg, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)), one_smul]

set_option maxHeartbeats 1000000 in
-- Compare the actual singleton and pair tensor-form module structures.
/-- The alternating equation differential on a pair is the negative degree
multiple of the original coordinate logarithmic differential. -/
theorem standardCechEquationLogarithmicForms_delta_pair
    (i j : Fin (n + 1)) (hij : i < j) :
    standardCechDelta R K n f hf 0 1
        (standardCechEquationLogarithmicForms R K n f hf)
        (StandardCechIndex.pair i j hij) =
      -(d • unitLogarithmicForm K
        (TensorStandardComplementIntersectionRing R K n f hf
          (StandardCechIndex.pair i j hij).val)
        (tensorStandardComplementCoordinateUnit R K n f hf
          (StandardCechIndex.pair i j hij).val i j
          (by simp [StandardCechIndex.pair, FiniteOrderedCech.Index.pair])
          (by simp [StandardCechIndex.pair, FiniteOrderedCech.Index.pair]))) := by
  let I := (StandardCechIndex.singleton i).val
  let J := (StandardCechIndex.singleton j).val
  let L := (StandardCechIndex.pair i j hij).val
  let hIL := StandardCechIndex.singleton_subset_pair_left i j hij
  let hJL := StandardCechIndex.singleton_subset_pair_right i j hij
  have hleft := formMapOfHom_unitLogarithmicForm K
    (TensorStandardComplementIntersectionRing R K n f hf I)
    (TensorStandardComplementIntersectionRing R K n f hf L)
    (tensorStandardComplementIntersectionMap R K n f hf hIL)
    (tensorStandardComplementEquationUnit R K n f hf I)
  have hright := formMapOfHom_unitLogarithmicForm K
    (TensorStandardComplementIntersectionRing R K n f hf J)
    (TensorStandardComplementIntersectionRing R K n f hf L)
    (tensorStandardComplementIntersectionMap R K n f hf hJL)
    (tensorStandardComplementEquationUnit R K n f hf J)
  have hu := tensorStandardComplementEquationUnit_compare R K n f hf hIL hJL
  have hdifference := unitLog_difference K
    (TensorStandardComplementIntersectionRing R K n f hf L) _ _ _ d hu
  have ha : StandardIntersectionIndex.anchor I = i := by
    simp [I, StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton,
      StandardIntersectionIndex.anchor]
  have hb : StandardIntersectionIndex.anchor J = j := by
    simp [J, StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton,
      StandardIntersectionIndex.anchor]
  have hc : tensorStandardComplementCoordinateUnit R K n f hf L
      (StandardIntersectionIndex.anchor I) (StandardIntersectionIndex.anchor J)
      (hIL (StandardIntersectionIndex.anchor_mem I))
      (hJL (StandardIntersectionIndex.anchor_mem J)) =
      tensorStandardComplementCoordinateUnit R K n f hf L i j
        (by simp [L, StandardCechIndex.pair, FiniteOrderedCech.Index.pair])
        (by simp [L, StandardCechIndex.pair, FiniteOrderedCech.Index.pair]) := by
    congr 1
  rw [hc] at hdifference
  exact (standardCechDelta_zero_pair R K n f hf 1 _ i j hij).trans
    ((congrArg₂ (fun x y => x - y) hright hleft).trans hdifference)

/-- The pulled-back hyperplane transition form, identified on pairs below. -/
def standardCechHyperplaneForms : StandardCechForms R K n f hf 1 1 :=
  -((d : K)⁻¹) • standardCechDelta R K n f hf 0 1
    (standardCechEquationLogarithmicForms R K n f hf)

set_option maxHeartbeats 1000000 in
-- Normalize the same actual module action through the field coefficient.
/-- On every increasing pair the constructed form is exactly `dlog(x_j/x_i)`. -/
theorem standardCechHyperplaneForms_pair [CharZero K] (hd : 0 < d)
    (i j : Fin (n + 1)) (hij : i < j) :
    standardCechHyperplaneForms R K n f hf (StandardCechIndex.pair i j hij) =
      unitLogarithmicForm K
        (TensorStandardComplementIntersectionRing R K n f hf
          (StandardCechIndex.pair i j hij).val)
        (tensorStandardComplementCoordinateUnit R K n f hf
          (StandardCechIndex.pair i j hij).val i j
          (by simp [StandardCechIndex.pair, FiniteOrderedCech.Index.pair])
          (by simp [StandardCechIndex.pair, FiniteOrderedCech.Index.pair])) := by
  exact (congrArg (fun x => -((d : K)⁻¹) • x)
    (standardCechEquationLogarithmicForms_delta_pair R K n f hf i j hij)).trans
      (cancel_degree K d hd _)

/-- The total degree-two representative supported in bidegree `(1,1)`. -/
def standardCechHyperplaneTotal : StandardCechTotalForms R K n f hf 0 2 :=
  (0, standardCechTotalHead R K n f hf 1 1 (standardCechHyperplaneForms R K n f hf))

/-- Trivializing O(d) by the actual equation gives an explicit total primitive. -/
theorem standardCechHyperplaneTotal_boundary :
    standardCechHyperplaneTotal R K n f hf =
      standardCechTotalDifferential R K n f hf 0 1
        (standardCechTotalHead R K n f hf 0 1
          (-((d : K)⁻¹) • standardCechEquationLogarithmicForms R K n f hf)) := by
  rw [standardCechTotalDifferential_head]
  simp only [map_smul, standardCechEquationLogarithmicForms_closed,
    smul_zero, standardCechHyperplaneTotal, standardCechHyperplaneForms]

/-- The actual hyperplane transition representative is a total cocycle. -/
theorem standardCechHyperplaneTotal_closed :
    standardCechTotalDifferential R K n f hf 0 2
      (standardCechHyperplaneTotal R K n f hf) = 0 := by
  rw [standardCechHyperplaneTotal_boundary,
    standardCechTotalDifferential_sq_apply]

end Projective.Hypersurface
