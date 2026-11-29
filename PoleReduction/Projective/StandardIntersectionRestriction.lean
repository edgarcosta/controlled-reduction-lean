import PoleReduction.Projective.StandardIntersectionAlgebra
import PoleReduction.Projective.IntrinsicResidueNaturality
import PoleReduction.Projective.UnitEquationChange

/-!
# Fixed poles and logarithmic restriction on actual standard intersections

The actual ambient and complement restrictions retain every fixed pole bound
and actual geometric logarithmic module, including the original quotient by
regular forms. The chosen equation is compared by its actual ambient unit.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] numeratorCoefficientTower principalPartsIntermediateTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower

universe u
variable (R : Type u) [CommRing R] (n : Nat)
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  {I J K : StandardIntersectionIndex n}

/-- The same target complement is localized at the restricted source equation. -/
local instance standardIntersectionRestrictedParameterAway (hIJ : I.val ⊆ J.val) :
    IsLocalization.Away
      (standardIntersectionMap R n hIJ (standardIntersectionEquation R n f hf I))
      (StandardComplementIntersectionRing R n f hf J) := by
  rw [standardIntersectionMap_equation]
  exact UnitEquationChange.unitMulIsLocalization _ _
    (standardIntersectionEquation R n f hf J) (standardIntersectionEquationUnit R n d hIJ)

/-- Restriction changes only the integral numerator, at exactly the same pole bound. -/
theorem standardComplementIntersectionMap_poleNumerator (hIJ : I.val ⊆ J.val)
    (q m : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J)
        (standardComplementIntersectionMap R n f hf hIJ) q
        (localizedPoleFormMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionEquation R n f hf I) q m w) =
      localizedPoleFormMap R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q m
        (((((standardIntersectionEquationUnit R n d hIJ)⁻¹ :
            (StandardIntersectionRing R n J.val)ˣ) : StandardIntersectionRing R n J.val) ^ m) •
          formMapOfHom R (StandardIntersectionRing R n I.val)
            (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w) := by
  rw [LocalizedFormRestriction.formMapOfHom_localizedPoleFormMap
    R _ _ _ _ (standardIntersectionMap R n hIJ)
    (standardComplementIntersectionMap R n f hf hIJ)
    (standardComplementIntersectionMap_map R n f hf hIJ)]
  simpa only [standardIntersectionMap_equation] using
    (UnitEquationChange.localizedPoleFormMap_unit_mul R
      (StandardIntersectionRing R n J.val) (StandardComplementIntersectionRing R n f hf J)
      (standardIntersectionEquation R n f hf J) (standardIntersectionEquationUnit R n d hIJ)
      q m (formMapOfHom R (StandardIntersectionRing R n I.val)
        (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w))

/-- Every permitted ordinary pole bound survives actual restriction unchanged. -/
theorem standardComplementIntersectionMap_mem_pole (hIJ : I.val ⊆ J.val)
    (q m : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (hw : w ∈ localizedPoleForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q m) :
    formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J)
        (standardComplementIntersectionMap R n f hf hIJ) q w ∈
      localizedPoleForms R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q m := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨_, (standardComplementIntersectionMap_poleNumerator R n f hf hIJ q m v).symm⟩

/-- Geometric logarithmic membership is preserved in all degrees, including functions. -/
theorem standardComplementIntersectionMap_mem_logarithmic (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (hw : w ∈ logarithmicForms R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) q) :
    formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J)
        (standardComplementIntersectionMap R n f hf hIJ) q w ∈
      logarithmicForms R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q := by
  have h := LocalizedFormRestriction.formMapOfHom_mem_logarithmicForms
    R _ _ _ _ (standardIntersectionMap R n hIJ)
    (standardComplementIntersectionMap R n f hf hIJ)
    (standardComplementIntersectionMap_map R n f hf hIJ)
    (standardIntersectionEquation R n f hf I) q w hw
  simpa only [standardIntersectionMap_equation,
    UnitEquationChange.logarithmicForms_unit_mul] using h

/-- Restriction on the original quotient of actual forms by regular forms. -/
def standardIntersectionPrincipalPartRestriction (hIJ : I.val ⊆ J.val) (q : Nat) :=
  IntrinsicResidueNaturality.principalPartRestriction R
    (StandardIntersectionRing R n I.val) (StandardComplementIntersectionRing R n f hf I)
    (StandardIntersectionRing R n J.val) (StandardComplementIntersectionRing R n f hf J)
    (standardIntersectionMap R n hIJ) (standardComplementIntersectionMap R n f hf hIJ)
    (standardComplementIntersectionMap_map R n f hf hIJ) q

set_option maxHeartbeats 1000000 in
-- Retain the original ambient and quotient coefficient actions through the unit comparison.
/-- Actual logarithmic generators restrict after the actual unit change of equation. -/
theorem standardIntersectionPrincipalPartRestriction_generator (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionPrincipalPartRestriction R n f hf hIJ (q + 1)
        (logarithmicMap R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionEquation R n f hf I) q w) =
      logarithmicMap R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q
        (formMapOfHom R (StandardIntersectionRing R n I.val)
          (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w) := by
  have h := IntrinsicResidueNaturality.principalPartRestriction_logarithmicMap R
    (StandardIntersectionRing R n I.val) (StandardComplementIntersectionRing R n f hf I)
    (StandardIntersectionRing R n J.val) (StandardComplementIntersectionRing R n f hf J)
    (standardIntersectionMap R n hIJ) (standardComplementIntersectionMap R n f hf hIJ)
    (standardComplementIntersectionMap_map R n f hf hIJ)
    (standardIntersectionEquation R n f hf I) q w
  simpa only [standardIntersectionPrincipalPartRestriction, standardIntersectionMap_equation,
    UnitEquationChange.logarithmicMap_unit_mul] using h

set_option maxHeartbeats 1000000 in
-- The subtype uses the actual regular-form quotient and its inherited coefficient actions.
/-- The actual quotient restriction on geometric logarithmic principal parts. -/
def standardIntersectionLogarithmicRestriction (hIJ : I.val ⊆ J.val) (q : Nat) :
    logarithmicPrincipalParts R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)
      (standardIntersectionEquation R n f hf I) (q + 1) →ₗ[R]
    logarithmicPrincipalParts R (StandardIntersectionRing R n J.val)
      (StandardComplementIntersectionRing R n f hf J)
      (standardIntersectionEquation R n f hf J) (q + 1) where
  toFun x := ⟨standardIntersectionPrincipalPartRestriction R n f hf hIJ (q + 1) x, by
    obtain ⟨w, hw⟩ := x.property
    rw [← hw, standardIntersectionPrincipalPartRestriction_generator]
    exact ⟨_, rfl⟩⟩
  map_add' x y := Subtype.ext
    ((standardIntersectionPrincipalPartRestriction R n f hf hIJ (q + 1)).map_add x y)
  map_smul' a x := Subtype.ext
    ((standardIntersectionPrincipalPartRestriction R n f hf hIJ (q + 1)).map_smul a x)

theorem standardIntersectionLogarithmicRestriction_generator (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionLogarithmicRestriction R n f hf hIJ q
        (IntrinsicLogarithmicResidue.logarithmicGenerator R (StandardIntersectionRing R n I.val)
          (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionEquation R n f hf I) q w) =
      IntrinsicLogarithmicResidue.logarithmicGenerator R (StandardIntersectionRing R n J.val)
        (StandardComplementIntersectionRing R n f hf J)
        (standardIntersectionEquation R n f hf J) q
        (formMapOfHom R (StandardIntersectionRing R n I.val)
          (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w) := by
  apply Subtype.ext
  exact standardIntersectionPrincipalPartRestriction_generator R n f hf hIJ q w

/-- Divisor form restriction is induced by the original ambient form restriction. -/
theorem standardDivisorIntersectionMap_formMap (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    formMapOfHom R (StandardDivisorIntersectionRing R n f hf I)
        (StandardDivisorIntersectionRing R n f hf J)
        (standardDivisorIntersectionMap R n f hf hIJ) q
        (formMap R (StandardIntersectionRing R n I.val)
          (StandardDivisorIntersectionRing R n f hf I) q w) =
      formMap R (StandardIntersectionRing R n J.val)
        (StandardDivisorIntersectionRing R n f hf J) q
        (formMapOfHom R (StandardIntersectionRing R n I.val)
          (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w) :=
  LocalizedFormRestriction.formMapOfHom_regular R _ _ _ _
    (standardIntersectionMap R n hIJ) (standardDivisorIntersectionMap R n f hf hIJ)
    (fun _ => rfl) q w

end Projective.Hypersurface
