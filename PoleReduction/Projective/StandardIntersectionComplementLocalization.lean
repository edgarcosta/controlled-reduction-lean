import PoleReduction.Projective.StandardIntersectionGlobalRestriction
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The actual restriction maps are principal localizations

An inclusion of nonempty standard intersections is localization at the
homogeneous ratio of the added coordinate product. The same assertion
holds on the actual complements, since localization at the divisor
equation commutes with localization at the added coordinates.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous ratio inverted by an actual ambient restriction. -/
def standardIntersectionRestrictionDenominator (I J : StandardIntersectionIndex n) :
    StandardIntersectionRing R n I.val :=
  Away.isLocalizationElem (intersectionMonomial_homogeneous R n I.val)
    (intersectionMonomial_homogeneous R n (J.val \ I.val))

/-- The original homogeneous restriction is the indicated principal localization. -/
theorem standardIntersectionMap_isLocalization
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    letI : Algebra (StandardIntersectionRing R n I.val)
        (StandardIntersectionRing R n J.val) := (standardIntersectionMap R n hIJ).toAlgebra
    IsLocalization.Away (standardIntersectionRestrictionDenominator R n I J)
      (StandardIntersectionRing R n J.val) := by
  let : Algebra (StandardIntersectionRing R n I.val)
      (StandardIntersectionRing R n J.val) := (standardIntersectionMap R n hIJ).toAlgebra
  exact Away.isLocalization_mul (intersectionMonomial_homogeneous R n I.val)
    (intersectionMonomial_homogeneous R n (J.val \ I.val))
    (intersectionMonomial_sdiff R n hIJ) (Finset.card_pos.mpr I.property).ne'

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  {I J : StandardIntersectionIndex n}

/-- An actual complement restriction localizes at exactly the same ambient ratio. -/
theorem standardComplementIntersectionMap_isLocalization (hIJ : I.val ⊆ J.val) :
    letI : Algebra (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J) :=
      (standardComplementIntersectionMap R n f hf hIJ).toAlgebra
    IsLocalization.Away
      (algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionRestrictionDenominator R n I J))
      (StandardComplementIntersectionRing R n f hf J) := by
  let PI := StandardIntersectionRing R n I.val
  let PJ := StandardIntersectionRing R n J.val
  let AI := StandardComplementIntersectionRing R n f hf I
  let AJ := StandardComplementIntersectionRing R n f hf J
  let h := standardIntersectionMap R n hIJ
  let g := standardComplementIntersectionMap R n f hf hIJ
  let : Algebra PI PJ := h.toAlgebra
  let : Algebra AI AJ := g.toAlgebra
  let : Algebra PI AJ := ((IsScalarTower.toAlgHom R PJ AJ).comp h).toAlgebra
  let : SMul PI PJ := (inferInstance : Algebra PI PJ).toSMul
  let : SMul PI AI := (inferInstance : Algebra PI AI).toSMul
  let : SMul PI AJ := (inferInstance : Algebra PI AJ).toSMul
  let : SMul PJ AJ := (inferInstance : Algebra PJ AJ).toSMul
  let : SMul AI AJ := (inferInstance : Algebra AI AJ).toSMul
  have : IsScalarTower PI PJ AJ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower PI AI AJ :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (standardComplementIntersectionMap_map R n f hf hIJ a).symm
  have : IsLocalization.Away (standardIntersectionRestrictionDenominator R n I J) PJ :=
    standardIntersectionMap_isLocalization R n hIJ
  have ht : Associated (h (standardIntersectionEquation R n f hf I))
      (standardIntersectionEquation R n f hf J) := by
    change Associated (standardIntersectionMap R n hIJ
      (standardIntersectionEquation R n f hf I)) _
    rw [standardIntersectionMap_equation]
    exact associated_unit_mul_left _ _ (standardIntersectionEquationUnit R n d hIJ).isUnit
  have : IsLocalization.Away
      (algebraMap PI PJ (standardIntersectionEquation R n f hf I)) AJ :=
    IsLocalization.Away.of_associated ht.symm
  exact IsLocalization.Away.commutes AI PJ AJ
    (standardIntersectionEquation R n f hf I)
    (standardIntersectionRestrictionDenominator R n I J)

end Projective.Hypersurface
