import PoleReduction.Projective.StandardChartIntersections
import PoleReduction.Projective.ChartNormalCoordinates
import PoleReduction.Projective.LocalParameterLocalization
import PoleReduction.Projective.RegularLocalizedForms

/-!
# Local divisor geometry on every nonempty standard intersection

The finite set inherits the order of the original coordinate index. Its least
index chooses an ambient chart presentation and a local equation. The rings
are the actual homogeneous localizations, followed by the actual principal
localization or divisor quotient. Smoothness and parameter regularity are
derived from the original projective hypersurface.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open AlgebraicGeometry

namespace Projective.Hypersurface

open DifferentialForms

universe u

/-- Nonempty intersections, with the order induced by the coordinate index. -/
abbrev StandardIntersectionIndex (n : Nat) :=
  { I : Finset (Fin (n + 1)) // I.Nonempty }

/-- The first chart in the ordered intersection. -/
def StandardIntersectionIndex.anchor {n : Nat} (I : StandardIntersectionIndex n) :
    Fin (n + 1) := I.val.min' I.property

theorem StandardIntersectionIndex.anchor_mem {n : Nat} (I : StandardIntersectionIndex n) :
    I.anchor ∈ I.val := Finset.min'_mem _ _

variable (R : Type u) [CommRing R] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

local instance (priority := 2100) standardAnchorChartCoefficientSMul (i : Fin (n + 1)) :
    SMul R (ChartRing R n i) := (chartAlgebra R n i).toSMul

local instance (priority := 2100) deRhamStandardIntersectionCoefficientSMul
    (I : Finset (Fin (n + 1))) : SMul R (StandardIntersectionRing R n I) :=
  (standardIntersectionAlgebra R n I).toSMul

/-- The anchor chart acts through its actual homogeneous restriction. -/
instance standardIntersectionChartAlgebra (I : StandardIntersectionIndex n) :
    Algebra (ChartRing R n I.anchor) (StandardIntersectionRing R n I.val) :=
  (chartToStandardIntersection R n I.val I.anchor I.anchor_mem).toAlgebra

instance standardIntersectionChartTower (I : StandardIntersectionIndex n) :
    IsScalarTower R (ChartRing R n I.anchor) (StandardIntersectionRing R n I.val) :=
  IsScalarTower.of_algHom
    (chartToStandardIntersection R n I.val I.anchor I.anchor_mem)

/-- The uniform intersection is the anchor chart with the other ratios inverted. -/
instance standardIntersectionChartAway (I : StandardIntersectionIndex n) :
    IsLocalization.Away (intersectionChartDenominator R n I.val I.anchor)
      (StandardIntersectionRing R n I.val) :=
  standardIntersection_isLocalization R n I.val I.anchor I.anchor_mem

/-- Ordered polynomial coordinates come from the first original chart. -/
instance standardIntersectionPolynomialAlgebra (I : StandardIntersectionIndex n) :
    Algebra (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) :=
  ((chartToStandardIntersection R n I.val I.anchor I.anchor_mem).comp
    (chartAlgEquivFin R n I.anchor).symm.toAlgHom).toAlgebra

instance standardIntersectionPolynomialTower (I : StandardIntersectionIndex n) :
    IsScalarTower R (MvPolynomial (Fin n) R) (StandardIntersectionRing R n I.val) :=
  IsScalarTower.of_algHom
    ((chartToStandardIntersection R n I.val I.anchor I.anchor_mem).comp
      (chartAlgEquivFin R n I.anchor).symm.toAlgHom)

/-- The polynomial inverted in the chosen ordered chart coordinates. -/
def standardIntersectionPolynomial (I : StandardIntersectionIndex n) :
    MvPolynomial (Fin n) R :=
  chartAlgEquivFin R n I.anchor (intersectionChartDenominator R n I.val I.anchor)

instance standardIntersectionPolynomialAway (I : StandardIntersectionIndex n) :
    IsLocalization.Away (standardIntersectionPolynomial R n I)
      (StandardIntersectionRing R n I.val) := by
  apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R n I.anchor).symm.toRingEquiv
    (M₁ := Submonoid.powers (intersectionChartDenominator R n I.val I.anchor))
    (M₂ := Submonoid.powers (standardIntersectionPolynomial R n I))
  · rw [Submonoid.map_powers]
    congr 1
    exact (chartAlgEquivFin R n I.anchor).symm_apply_apply _
  · intro a
    rfl

/-- The equation is the actual restriction of the equation on the first chart. -/
abbrev standardIntersectionEquation {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    StandardIntersectionRing R n I.val :=
  chartToStandardIntersection R n I.val I.anchor I.anchor_mem
    (chartEquation R n f hf I.anchor)

/-- The complement in the actual ambient intersection. -/
abbrev StandardComplementIntersectionRing {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :=
  Localization.Away (standardIntersectionEquation R n f hf I)

/-- The divisor in the actual ambient intersection. -/
abbrev StandardDivisorIntersectionRing {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :=
  StandardIntersectionRing R n I.val ⧸
    Ideal.span {standardIntersectionEquation R n f hf I}

/-- Polynomial denominator for the complement, retaining the ambient chart. -/
def standardComplementIntersectionPolynomial {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    MvPolynomial (Fin n) R :=
  chartAlgEquivFin R n I.anchor
    (intersectionChartDenominator R n I.val I.anchor * chartEquation R n f hf I.anchor)

instance standardComplementIntersectionPolynomialAlgebra {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    Algebra (MvPolynomial (Fin n) R) (StandardComplementIntersectionRing R n f hf I) :=
  (((algebraMap (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I)).comp
    (chartToStandardIntersection R n I.val I.anchor I.anchor_mem).toRingHom).comp
      (chartAlgEquivFin R n I.anchor).symm.toRingHom).toAlgebra

instance standardComplementIntersectionPolynomialTower {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    @IsScalarTower R (MvPolynomial (Fin n) R) (StandardComplementIntersectionRing R n f hf I)
      _ (standardComplementIntersectionPolynomialAlgebra R n f hf I).toSMul _ := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap R _ r =
    algebraMap (StandardIntersectionRing R n I.val) _
      (chartToStandardIntersection R n I.val I.anchor I.anchor_mem
        ((chartAlgEquivFin R n I.anchor).symm (algebraMap R _ r)))
  rw [AlgEquiv.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

instance standardComplementIntersectionPolynomialAway {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (I : StandardIntersectionIndex n) :
    IsLocalization.Away (standardComplementIntersectionPolynomial R n f hf I)
      (StandardComplementIntersectionRing R n f hf I) := by
  have : IsLocalization.Away
      (intersectionChartDenominator R n I.val I.anchor * chartEquation R n f hf I.anchor)
      (StandardComplementIntersectionRing R n f hf I) :=
    IsLocalization.Away.mul' (StandardIntersectionRing R n I.val) _ _ _
  apply IsLocalization.of_ringEquiv_left (chartAlgEquivFin R n I.anchor).symm.toRingEquiv
    (M₁ := Submonoid.powers
      (intersectionChartDenominator R n I.val I.anchor * chartEquation R n f hf I.anchor))
    (M₂ := Submonoid.powers (standardComplementIntersectionPolynomial R n f hf I))
  · rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers ((chartAlgEquivFin R n I.anchor).symm_apply_apply _)
  · intro a
    rfl

/-- Original divisor smoothness supplies formal smoothness on every intersection. -/
theorem standardDivisorIntersection_formallySmooth {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) [Smooth (divisorToBase R n f hf)]
    (I : StandardIntersectionIndex n) :
    Algebra.FormallySmooth R (StandardDivisorIntersectionRing R n f hf I) := by
  have := divisorChart_formallySmooth R n f hf I.anchor
  exact LocalParameterLocalization.divisor_formallySmooth R
    (ChartRing R n I.anchor) (StandardIntersectionRing R n I.val)
    (intersectionChartDenominator R n I.val I.anchor) (chartEquation R n f hf I.anchor)

variable [IsDomain R]

/-- A nonzero homogeneous equation remains regular on every actual intersection. -/
theorem standardIntersectionEquation_mul_injective {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (I : StandardIntersectionIndex n) :
    Function.Injective (fun x : StandardIntersectionRing R n I.val =>
      standardIntersectionEquation R n f hf I * x) :=
  LocalParameterLocalization.parameter_mul_injective (ChartRing R n I.anchor)
    (StandardIntersectionRing R n I.val) (intersectionChartDenominator R n I.val I.anchor)
    (chartEquation R n f hf I.anchor) (chartEquation_mul_injective R n f hf hf0 I.anchor)

/-- Actual regular-form restriction is injective in every exterior degree. -/
theorem standardIntersectionRegularFormMap_injective {d : Nat} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (I : StandardIntersectionIndex n) (q : Nat) :
    Function.Injective (formMapAlgebraLinear R (StandardIntersectionRing R n I.val)
      (StandardComplementIntersectionRing R n f hf I) q) :=
  localizedPresentation_formMap_injective R (StandardIntersectionRing R n I.val)
    (StandardComplementIntersectionRing R n f hf I) (standardIntersectionPolynomial R n I)
    (standardIntersectionEquation R n f hf I) q
    (standardIntersectionEquation_mul_injective R n f hf hf0 I)

end Projective.Hypersurface
