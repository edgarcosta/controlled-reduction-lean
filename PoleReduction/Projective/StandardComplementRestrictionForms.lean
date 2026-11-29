import PoleReduction.Projective.StandardIntersectionComplementLocalization
import PoleReduction.Projective.StandardIntersectionLaurentEmbedding

/-!
# Faithful localization of actual complement forms

The original restriction maps of rings and forms are injective. On forms
they are the actual localization maps for the added-coordinate ratio.
These properties permit a common target for all Cech components and
denominator clearing before applying the ordered insertion primitive.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The original ambient inclusion maps are injective over any coefficient ring. -/
theorem standardIntersectionMap_injective {I J : StandardIntersectionIndex n}
    (hIJ : I.val ⊆ J.val) : Function.Injective (standardIntersectionMap R n hIJ) := by
  intro x y hxy
  apply standardIntersectionToLaurent_injective R n I.val
  have h := congrArg (standardIntersectionToLaurent R n J.val) hxy
  simpa only [standardIntersectionToLaurent_restriction] using h

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)
  {I J : StandardIntersectionIndex n}

/-- The original complement restriction maps remain injective after inverting the equation. -/
theorem standardComplementIntersectionMap_injective (hIJ : I.val ⊆ J.val) :
    Function.Injective (standardComplementIntersectionMap R n f hf hIJ) := by
  let PI := StandardIntersectionRing R n I.val
  let PJ := StandardIntersectionRing R n J.val
  let AI := StandardComplementIntersectionRing R n f hf I
  let AJ := StandardComplementIntersectionRing R n f hf J
  let h := standardIntersectionMap R n hIJ
  let t := standardIntersectionEquation R n f hf I
  have ht : Associated (h t) (standardIntersectionEquation R n f hf J) := by
    change Associated (standardIntersectionMap R n hIJ
      (standardIntersectionEquation R n f hf I)) _
    rw [standardIntersectionMap_equation]
    exact associated_unit_mul_left _ _ (standardIntersectionEquationUnit R n d hIJ).isUnit
  have : IsLocalization.Away (h t) AJ := IsLocalization.Away.of_associated ht.symm
  have hmap : standardComplementIntersectionMap R n f hf hIJ =
      IsLocalization.Away.mapₐ AI AJ h t := by
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    apply AlgHom.ext
    intro a
    change standardComplementIntersectionMap R n f hf hIJ (algebraMap PI AI a) =
      IsLocalization.Away.mapₐ AI AJ h t (algebraMap PI AI a)
    rw [standardComplementIntersectionMap_map]
    exact (IsLocalization.map_eq (S := AI) (Q := AJ)
      (M := Submonoid.powers t) (T := Submonoid.powers (h t))
      (g := h.toRingHom) (by
        rintro x ⟨k, rfl⟩
        exact ⟨k, (map_pow h t k).symm⟩) a).symm
  rw [hmap]
  exact IsLocalization.Away.mapₐ_injective_of_injective t
    (standardIntersectionMap_injective R n hIJ)

set_option maxHeartbeats 1000000 in
-- Resolve the two coefficient module structures on the actual localization of forms.
/-- Restriction of actual forms is localization at the explicit added-coordinate ratio. -/
theorem standardComplementIntersectionFormMap_isLocalizedModule
    (hIJ : I.val ⊆ J.val) (q : Nat) :
    letI : Algebra (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J) :=
      (standardComplementIntersectionMap R n f hf hIJ).toAlgebra
    letI : IsScalarTower R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J) :=
      IsScalarTower.of_algHom (standardComplementIntersectionMap R n f hf hIJ)
    letI : Module (StandardComplementIntersectionRing R n f hf I)
        (Forms R (StandardComplementIntersectionRing R n f hf J) q) :=
      formsScalarModule R (StandardComplementIntersectionRing R n f hf J)
        (StandardComplementIntersectionRing R n f hf I) q
    IsLocalizedModule (.powers
      (algebraMap (StandardIntersectionRing R n I.val)
        (StandardComplementIntersectionRing R n f hf I)
          (standardIntersectionRestrictionDenominator R n I J)))
      (formMapAlgebraLinear R (StandardComplementIntersectionRing R n f hf I)
        (StandardComplementIntersectionRing R n f hf J) q) := by
  let : Algebra (StandardComplementIntersectionRing R n f hf I)
      (StandardComplementIntersectionRing R n f hf J) :=
    (standardComplementIntersectionMap R n f hf hIJ).toAlgebra
  let : IsScalarTower R (StandardComplementIntersectionRing R n f hf I)
      (StandardComplementIntersectionRing R n f hf J) :=
    IsScalarTower.of_algHom (standardComplementIntersectionMap R n f hf hIJ)
  let : Module (StandardComplementIntersectionRing R n f hf I)
      (Forms R (StandardComplementIntersectionRing R n f hf J) q) :=
    formsScalarModule R (StandardComplementIntersectionRing R n f hf J)
      (StandardComplementIntersectionRing R n f hf I) q
  have := standardComplementIntersectionMap_isLocalization R n f hf hIJ
  exact formMap_isLocalizedModule R (StandardComplementIntersectionRing R n f hf I)
    (StandardComplementIntersectionRing R n f hf J) _ q

/-- The actual restriction of exterior forms is injective in every degree. -/
theorem standardComplementIntersectionFormMap_injective (hIJ : I.val ⊆ J.val) (q : Nat) :
    Function.Injective (formMapOfHom R (StandardComplementIntersectionRing R n f hf I)
      (StandardComplementIntersectionRing R n f hf J)
      (standardComplementIntersectionMap R n f hf hIJ) q) := by
  let AI := StandardComplementIntersectionRing R n f hf I
  let AJ := StandardComplementIntersectionRing R n f hf J
  let g := standardComplementIntersectionMap R n f hf hIJ
  let u := algebraMap (StandardIntersectionRing R n I.val) AI
    (standardIntersectionRestrictionDenominator R n I J)
  let : Algebra AI AJ := g.toAlgebra
  let : IsScalarTower R AI AJ := IsScalarTower.of_algHom g
  let : Module AI (Forms R AJ q) := formsScalarModule R AJ AI q
  have : IsLocalization.Away u AJ :=
    standardComplementIntersectionMap_isLocalization R n f hf hIJ
  have hu : Function.Injective (fun x : AI => u * x) := by
    intro x y hxy
    apply standardComplementIntersectionMap_injective R n f hf hIJ
    have h := congrArg (algebraMap AI AJ) hxy
    rw [map_mul, map_mul] at h
    exact (IsLocalization.Away.algebraMap_isUnit u).mul_left_cancel h
  exact localizedPresentation_formMap_injective R AI AJ
    (standardComplementIntersectionPolynomial R n f hf I) u q hu

end Projective.Hypersurface
