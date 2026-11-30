import PoleReduction.Projective.StandardLaurentDifferentialCoordinates
import PoleReduction.Projective.LocalizedFormMapCoefficients
import PoleReduction.Projective.ComplementConeRestriction

/-!
# Faithful actual intersection forms in the common Laurent algebra

Every intersection form is pulled back through its original ring embedding.
The map commutes with all actual restrictions and with the actual exterior
derivative. In positive projective dimension the pullback is injective;
the proof uses the existing faithful cone pullback and localized exterior
coefficient bases, rather than assuming a differential comparison.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- Pullback of actual ambient intersection forms into the homogeneous Laurent torus. -/
def standardIntersectionFormToLaurent (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardIntersectionRing R n I.val) q →ₗ[R]
      Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q :=
  formMapOfHom R (StandardIntersectionRing R n I.val)
    (CHK.LaurentRing (ι := Fin (n + 1)) R) (standardIntersectionToLaurent R n I.val) q

/-- The actual form restrictions all agree in the same Laurent module. -/
theorem standardIntersectionFormToLaurent_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionFormToLaurent R n J q
        (formMapOfHom R (StandardIntersectionRing R n I.val)
          (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w) =
      standardIntersectionFormToLaurent R n I q w := by
  have hc : (standardIntersectionFormToLaurent R n J q).comp
      (formMapOfHom R (StandardIntersectionRing R n I.val)
        (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q) =
      standardIntersectionFormToLaurent R n I q := by
    rw [standardIntersectionFormToLaurent, formMapOfHom_comp_general]
    have hring : (standardIntersectionToLaurent R n J.val).comp
        (standardIntersectionMap R n hIJ) = standardIntersectionToLaurent R n I.val := by
      apply AlgHom.ext
      intro x
      exact standardIntersectionToLaurent_restriction R n hIJ x
    rw [hring]
    rfl
  exact LinearMap.congr_fun hc w

/-- The actual exterior derivative is preserved by the Laurent comparison. -/
theorem standardIntersectionFormToLaurent_derivative
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionFormToLaurent R n I (q + 1)
        (exteriorDerivative R (StandardIntersectionRing R n I.val)
          (standardIntersectionPolynomial R n I) q w) =
      exteriorDerivative R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) q (standardIntersectionFormToLaurent R n I q w) :=
  formMapOfHom_exteriorDerivative R (StandardIntersectionRing R n I.val)
    (CHK.LaurentRing (ι := Fin (n + 1)) R) (standardIntersectionPolynomial R n I)
    (intersectionMonomial R n Finset.univ) (standardIntersectionToLaurent R n I.val) q w

/-- Laurent pullback of actual cone forms is injective, coefficient by coefficient. -/
theorem intersectionConeFormToLaurent_injective (I : Finset (Fin (n + 1))) (q : Nat) :
    Function.Injective (formMapOfHom R (Localization.Away (intersectionMonomial R n I))
      (CHK.LaurentRing (ι := Fin (n + 1)) R) (intersectionConeToLaurent R n I) q) :=
  formMapOfHom_injective_of_localizedCoordinates R
    (Localization.Away (intersectionMonomial R n I)) (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (intersectionMonomial R n I) (intersectionMonomial R n Finset.univ)
    (intersectionConeToLaurent R n I) (intersectionConeToLaurent_base R n I)
    (intersectionConeToLaurent_injective R n I) q

/-- The actual intersection pullback factors through the original homogeneous cone. -/
theorem standardIntersectionFormToLaurent_cone (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    standardIntersectionFormToLaurent R n I q w =
      formMapOfHom R (Localization.Away (intersectionMonomial R n I.val))
        (CHK.LaurentRing (ι := Fin (n + 1)) R) (intersectionConeToLaurent R n I.val) q
        (complementConeForm R (intersectionMonomial R n I.val) q w) := by
  have hc := formMapOfHom_comp_general R (StandardIntersectionRing R n I.val)
    (Localization.Away (intersectionMonomial R n I.val))
    (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (complementConeInclusion R (intersectionMonomial R n I.val))
    (intersectionConeToLaurent R n I.val) q
  exact (LinearMap.congr_fun hc w).symm

/-- Actual intersection forms embed faithfully in positive projective dimension. -/
theorem standardIntersectionFormToLaurent_injective
    (I : StandardIntersectionIndex (n + 1)) (q : Nat) :
    Function.Injective (standardIntersectionFormToLaurent R (n + 1) I q) := by
  intro x y hxy
  apply complementConeForm_injective R (intersectionMonomial R (n + 1) I.val)
    (intersectionMonomial_homogeneous R (n + 1) I.val) (Finset.card_pos.mpr I.property) q
  apply intersectionConeFormToLaurent_injective R (n + 1) I.val q
  rw [← standardIntersectionFormToLaurent_cone, ← standardIntersectionFormToLaurent_cone, hxy]

end Projective.Hypersurface
