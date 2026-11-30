import PoleReduction.Projective.StandardIntersectionGeometry
import PoleReduction.DifferentialForms.GeneralFormMaps

/-!
# Actual algebra restriction on all nonempty standard intersections

The maps below use the actual homogeneous restrictions, the induced principal
localizations and divisor quotients, and the original exterior form functor.
All composition identities are equalities of these maps. Changing the first
chart of an intersection changes its equation by the displayed ambient unit.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

universe u
variable (R : Type u) [CommRing R] (n : Nat)

/-- The transition ratio as a unit, with its actual reverse ratio as inverse. -/
def standardIntersectionCoordinateUnit (I : StandardIntersectionIndex n)
    (i j : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) :
    (StandardIntersectionRing R n I.val)ˣ where
  val := intersectionRatio R n I.val i hi j
  inv := intersectionRatio R n I.val j hj i
  val_inv := intersectionRatio_inverse R n I.val i hi j hj
  inv_val := by
    rw [mul_comm]
    exact intersectionRatio_inverse R n I.val i hi j hj

/-- The transition unit from the source first chart to the target first chart. -/
def standardIntersectionEquationUnit (d : Nat) {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) : (StandardIntersectionRing R n J.val)ˣ :=
  standardIntersectionCoordinateUnit R n J I.anchor J.anchor
    (hIJ I.anchor_mem) J.anchor_mem ^ d

@[simp]
theorem standardIntersectionEquationUnit_coe (d : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (standardIntersectionEquationUnit R n d hIJ : StandardIntersectionRing R n J.val) =
      intersectionRatio R n J.val I.anchor (hIJ I.anchor_mem) J.anchor ^ d := rfl

/-- The actual ambient transition units satisfy the coordinate cocycle. -/
theorem standardIntersectionCoordinateUnit_cocycle (I : StandardIntersectionIndex n)
    (i j k : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) (hk : k ∈ I.val) :
    standardIntersectionCoordinateUnit R n I i j hi hj *
        standardIntersectionCoordinateUnit R n I j k hj hk =
      standardIntersectionCoordinateUnit R n I i k hi hk := by
  apply Units.ext
  exact (intersection_coordinate R n I.val i j hi hj k).symm

/-- Equation units obey the cocycle through the actual ambient restriction maps. -/
theorem standardIntersectionEquationUnit_cocycle (d : Nat)
    {I J K : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val) :
    Units.map (standardIntersectionMap R n hJK).toMonoidHom
        (standardIntersectionEquationUnit R n d hIJ) *
      standardIntersectionEquationUnit R n d hJK =
        standardIntersectionEquationUnit R n d (hIJ.trans hJK) := by
  apply Units.ext
  change standardIntersectionMap R n hJK
      (intersectionRatio R n J.val I.anchor (hIJ I.anchor_mem) J.anchor ^ d) *
      intersectionRatio R n K.val J.anchor (hJK J.anchor_mem) K.anchor ^ d =
    intersectionRatio R n K.val I.anchor ((hIJ.trans hJK) I.anchor_mem) K.anchor ^ d
  rw [map_pow, standardIntersectionMap_ratio, ← mul_pow, ← intersection_coordinate]

/-- The same unit cocycle as an equality in the actual ambient ring. -/
theorem standardIntersectionEquationUnit_cocycle_coe (d : Nat)
    {I J K : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val) :
    standardIntersectionMap R n hJK
        (standardIntersectionEquationUnit R n d hIJ : StandardIntersectionRing R n J.val) *
      (standardIntersectionEquationUnit R n d hJK : StandardIntersectionRing R n K.val) =
        (standardIntersectionEquationUnit R n d (hIJ.trans hJK) :
          StandardIntersectionRing R n K.val) :=
  congrArg (fun u : (StandardIntersectionRing R n K.val)ˣ =>
    (u : StandardIntersectionRing R n K.val))
      (standardIntersectionEquationUnit_cocycle R n d hIJ hJK)

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  {I J K : StandardIntersectionIndex n}

/-- The restriction of the chosen equation differs by the actual transition unit. -/
theorem standardIntersectionMap_equation (hIJ : I.val ⊆ J.val) :
    standardIntersectionMap R n hIJ (standardIntersectionEquation R n f hf I) =
      (standardIntersectionEquationUnit R n d hIJ : StandardIntersectionRing R n J.val) *
        standardIntersectionEquation R n f hf J := by
  change ((standardIntersectionMap R n hIJ).comp
    (chartToStandardIntersection R n I.val I.anchor I.anchor_mem))
      (chartEquation R n f hf I.anchor) = _
  rw [standardIntersectionMap_chartTo]
  exact intersection_equation R n f hf J.val I.anchor J.anchor
    (hIJ I.anchor_mem) J.anchor_mem

/-- Every source equation becomes invertible on the target complement. -/
theorem standardComplementIntersection_equation_isUnit (hIJ : I.val ⊆ J.val) :
    IsUnit (algebraMap (StandardIntersectionRing R n J.val)
      (StandardComplementIntersectionRing R n f hf J)
      (standardIntersectionMap R n hIJ (standardIntersectionEquation R n f hf I))) := by
  rw [standardIntersectionMap_equation, map_mul]
  exact ((standardIntersectionEquationUnit R n d hIJ).isUnit.map _).mul
    (IsLocalization.Away.algebraMap_isUnit _)

/-- The original homogeneous restriction extended to the actual complements. -/
def standardComplementIntersectionMap (hIJ : I.val ⊆ J.val) :
    StandardComplementIntersectionRing R n f hf I →ₐ[R]
      StandardComplementIntersectionRing R n f hf J :=
  IsLocalization.Away.liftAlgHom (standardIntersectionEquation R n f hf I)
    (f := (IsScalarTower.toAlgHom R (StandardIntersectionRing R n J.val)
      (StandardComplementIntersectionRing R n f hf J)).comp
        (standardIntersectionMap R n hIJ))
    (standardComplementIntersection_equation_isUnit R n f hf hIJ)

@[simp]
theorem standardComplementIntersectionMap_map (hIJ : I.val ⊆ J.val)
    (a : StandardIntersectionRing R n I.val) :
    standardComplementIntersectionMap R n f hf hIJ
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) a) =
      algebraMap (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
          (standardIntersectionMap R n hIJ a) := by
  simp [standardComplementIntersectionMap, IsLocalization.Away.liftAlgHom]

/-- Composition is equality of the actual complement algebra maps. -/
theorem standardComplementIntersectionMap_comp (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val) :
    (standardComplementIntersectionMap R n f hf hJK).comp
        (standardComplementIntersectionMap R n f hf hIJ) =
      standardComplementIntersectionMap R n f hf (hIJ.trans hJK) := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (standardIntersectionEquation R n f hf I))
  apply AlgHom.ext
  intro a
  change standardComplementIntersectionMap R n f hf hJK
      (standardComplementIntersectionMap R n f hf hIJ
        (algebraMap (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I) a)) =
    standardComplementIntersectionMap R n f hf (hIJ.trans hJK)
      (algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) a)
  rw [standardComplementIntersectionMap_map, standardComplementIntersectionMap_map,
    standardComplementIntersectionMap_map]
  exact congrArg (algebraMap (StandardIntersectionRing R n K.val)
    (StandardComplementIntersectionRing R n f hf K))
      (AlgHom.congr_fun (standardIntersectionMap_comp R n hIJ hJK) a)

/-- Identity restriction on the actual complement. -/
theorem standardComplementIntersectionMap_refl (I : StandardIntersectionIndex n) :
    standardComplementIntersectionMap R n f hf (show I.val ⊆ I.val from fun _ h => h) =
      AlgHom.id R (StandardComplementIntersectionRing R n f hf I) := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (standardIntersectionEquation R n f hf I))
  apply AlgHom.ext
  intro a
  change standardComplementIntersectionMap R n f hf (show I.val ⊆ I.val from fun _ h => h)
      (algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I) a) =
    algebraMap (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) a
  rw [standardComplementIntersectionMap_map, standardIntersectionMap_refl, AlgHom.id_apply]

/-- The actual divisor restriction induced by the ambient map and equation transition. -/
def standardDivisorIntersectionMap (hIJ : I.val ⊆ J.val) :
    StandardDivisorIntersectionRing R n f hf I →ₐ[R]
      StandardDivisorIntersectionRing R n f hf J :=
  Ideal.quotientMapₐ _ (standardIntersectionMap R n hIJ) (by
    apply Ideal.span_le.mpr
    intro a ha
    change standardIntersectionMap R n hIJ a ∈
      Ideal.span {standardIntersectionEquation R n f hf J}
    rw [Set.mem_singleton_iff.mp ha, standardIntersectionMap_equation]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))

@[simp]
theorem standardDivisorIntersectionMap_mk (hIJ : I.val ⊆ J.val)
    (a : StandardIntersectionRing R n I.val) :
    standardDivisorIntersectionMap R n f hf hIJ (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (standardIntersectionMap R n hIJ a) := rfl

/-- The induced maps of the actual divisor quotients compose. -/
theorem standardDivisorIntersectionMap_comp (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val) :
    (standardDivisorIntersectionMap R n f hf hJK).comp
        (standardDivisorIntersectionMap R n f hf hIJ) =
      standardDivisorIntersectionMap R n f hf (hIJ.trans hJK) := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk _
      (standardIntersectionMap R n hJK (standardIntersectionMap R n hIJ a)) =
    Ideal.Quotient.mk _ (standardIntersectionMap R n (hIJ.trans hJK) a)
  exact congrArg (Ideal.Quotient.mk _)
    (AlgHom.congr_fun (standardIntersectionMap_comp R n hIJ hJK) a)

/-- Identity restriction on the actual divisor quotient. -/
theorem standardDivisorIntersectionMap_refl (I : StandardIntersectionIndex n) :
    standardDivisorIntersectionMap R n f hf (show I.val ⊆ I.val from fun _ h => h) =
      AlgHom.id R (StandardDivisorIntersectionRing R n f hf I) := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk _
      (standardIntersectionMap R n (show I.val ⊆ I.val from fun _ h => h) a) =
    Ideal.Quotient.mk _ a
  rw [standardIntersectionMap_refl, AlgHom.id_apply]

/-- Two routes through an intermediate face give the same complement restriction. -/
theorem standardComplementIntersectionMap_coface {J' : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val)
    (hIJ' : I.val ⊆ J'.val) (hJ'K : J'.val ⊆ K.val) :
    (standardComplementIntersectionMap R n f hf hJK).comp
        (standardComplementIntersectionMap R n f hf hIJ) =
      (standardComplementIntersectionMap R n f hf hJ'K).comp
        (standardComplementIntersectionMap R n f hf hIJ') := by
  rw [standardComplementIntersectionMap_comp, standardComplementIntersectionMap_comp]

/-- The same coface identity holds on the actual divisor quotients. -/
theorem standardDivisorIntersectionMap_coface {J' : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val)
    (hIJ' : I.val ⊆ J'.val) (hJ'K : J'.val ⊆ K.val) :
    (standardDivisorIntersectionMap R n f hf hJK).comp
        (standardDivisorIntersectionMap R n f hf hIJ) =
      (standardDivisorIntersectionMap R n f hf hJ'K).comp
        (standardDivisorIntersectionMap R n f hf hIJ') := by
  rw [standardDivisorIntersectionMap_comp, standardDivisorIntersectionMap_comp]

omit f hf in
/-- Ambient form restriction has the same actual composition identities. -/
theorem standardIntersectionForm_comp (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val)
    (q : Nat) :
    (formMapOfHom R (StandardIntersectionRing R n J.val) (StandardIntersectionRing R n K.val)
      (standardIntersectionMap R n hJK) q).comp
      (formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
        (standardIntersectionMap R n hIJ) q) =
      formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n K.val)
        (standardIntersectionMap R n (hIJ.trans hJK)) q := by
  rw [formMapOfHom_comp_general, standardIntersectionMap_comp]

omit f hf in
/-- Actual ambient restriction commutes with the exterior differential on regular forms. -/
theorem standardIntersectionMap_exteriorDerivative (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
        (standardIntersectionMap R n hIJ) (q + 1)
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) =
      exteriorDerivative R (StandardIntersectionRing R n J.val)
        (standardIntersectionPolynomial R n J) q
        (formMapOfHom R (StandardIntersectionRing R n I.val) (StandardIntersectionRing R n J.val)
          (standardIntersectionMap R n hIJ) q w) :=
  formMapOfHom_exteriorDerivative R _ _ _ _ _ q w

/-- Actual exterior-form restrictions retain all coface composition identities. -/
theorem standardComplementIntersectionForm_comp (hIJ : I.val ⊆ J.val) (hJK : J.val ⊆ K.val)
    (q : Nat) :
    (formMapOfHom R (StandardComplementIntersectionRing R n f hf J)
      (StandardComplementIntersectionRing R n f hf K)
      (standardComplementIntersectionMap R n f hf hJK) q).comp
      (formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J)
        (standardComplementIntersectionMap R n f hf hIJ) q) =
      formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf K)
        (standardComplementIntersectionMap R n f hf (hIJ.trans hJK)) q := by
  rw [formMapOfHom_comp_general, standardComplementIntersectionMap_comp]

/-- The actual restrictions commute with the intrinsic exterior differential. -/
theorem standardComplementIntersectionMap_exteriorDerivative (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q) :
    formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J)
        (standardComplementIntersectionMap R n f hf hIJ) (q + 1)
        (exteriorDerivative R (StandardComplementIntersectionRing R n f hf I)
          (standardComplementIntersectionPolynomial R n f hf I) q w) =
      exteriorDerivative R (StandardComplementIntersectionRing R n f hf J)
        (standardComplementIntersectionPolynomial R n f hf J) q
        (formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
          (StandardComplementIntersectionRing R n f hf J)
          (standardComplementIntersectionMap R n f hf hIJ) q w) :=
  formMapOfHom_exteriorDerivative R _ _ _ _ _ q w


end Projective.Hypersurface
