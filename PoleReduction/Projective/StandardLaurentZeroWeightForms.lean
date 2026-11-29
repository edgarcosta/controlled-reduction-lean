import PoleReduction.Projective.StandardLaurentFormWeights
import PoleReduction.Projective.StandardIntersectionLaurentForms
import PoleReduction.Projective.UnitLogarithmicForms

/-!
# Actual zero-weight forms and their closedness

Zero Laurent weight is extracted from the logarithmic exterior coefficients.
These actual Laurent forms are closed over every coefficient ring. Pulling
this condition back along the faithful standard-intersection maps gives
actual intersection submodules, with their original restriction maps.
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

/-- Every actual logarithmic coordinate exterior basis vector is closed integrally. -/
theorem standardLaurentExteriorBasis_closed (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    exteriorDerivative R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) q (standardLaurentExteriorBasis R n q s) = 0 := by
  rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change exteriorDerivative R (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (intersectionMonomial R n Finset.univ) q
    (exteriorPower.ιMulti _ q (fun k =>
      standardLaurentLogarithmicBasis R n (Set.powersetCard.ofFinEmbEquiv.symm s k))) = 0
  simp_rw [standardLaurentLogarithmicBasis_apply]
  exact exteriorDerivative_unitLogarithmic_wedge R _ _ q _

/-- The actual zero-weight Laurent projection has zero exterior derivative. -/
theorem standardLaurentFormWeightProjection_zero_closed (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    exteriorDerivative R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) q
        (standardLaurentFormWeightProjection R n q 0 w) = 0 := by
  classical
  let b := standardLaurentExteriorBasis R n q
  rw [← b.sum_repr (standardLaurentFormWeightProjection R n q 0 w)]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s _
  have hc : b.repr (standardLaurentFormWeightProjection R n q 0 w) s =
      algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) ((b.repr w s).coeff 0) := by
    rw [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply]
    rfl
  rw [hc, IsScalarTower.algebraMap_smul (CHK.LaurentRing (ι := Fin (n + 1)) R), map_smul]
  rw [standardLaurentExteriorBasis_closed, smul_zero]

/-- Every logarithmic coefficient of a weight-zero form is its actual base coefficient. -/
theorem standardLaurentFormWeight_zero_coefficient (q : Nat)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q}
    (hw : w ∈ standardLaurentFormWeight R n q 0)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    (standardLaurentExteriorBasis R n q).repr w s =
      algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (((standardLaurentExteriorBasis R n q).repr w s).coeff 0) := by
  obtain ⟨v, rfl⟩ := hw
  rw [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rfl

/-- Every actual Laurent form in weight zero is closed. -/
theorem standardLaurentFormWeight_zero_closed (q : Nat)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q}
    (hw : w ∈ standardLaurentFormWeight R n q 0) :
    exteriorDerivative R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) q w = 0 := by
  obtain ⟨v, rfl⟩ := hw
  exact standardLaurentFormWeightProjection_zero_closed R n q v

/-- The literal weight submodule of the original intersection form module. -/
def standardIntersectionFormWeight (I : StandardIntersectionIndex n) (q : Nat)
    (alpha : Fin (n + 1) → Int) :
    Submodule R (Forms R (StandardIntersectionRing R n I.val) q) :=
  (standardLaurentFormWeight R n q alpha).comap (standardIntersectionFormToLaurent R n I q)

/-- The original intersection restriction preserves literal Laurent weights. -/
theorem standardIntersectionFormWeight_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (alpha : Fin (n + 1) → Int)
    {w : Forms R (StandardIntersectionRing R n I.val) q}
    (hw : w ∈ standardIntersectionFormWeight R n I q alpha) :
    formMapOfHom R (StandardIntersectionRing R n I.val)
        (StandardIntersectionRing R n J.val) (standardIntersectionMap R n hIJ) q w ∈
      standardIntersectionFormWeight R n J q alpha := by
  change standardIntersectionFormToLaurent R n J q _ ∈ standardLaurentFormWeight R n q alpha
  rw [standardIntersectionFormToLaurent_restriction]
  exact hw

/-- The actual zero-weight standard-intersection forms are closed integrally. -/
theorem standardIntersectionFormWeight_zero_closed
    (I : StandardIntersectionIndex (n + 1)) (q : Nat)
    {w : Forms R (StandardIntersectionRing R (n + 1) I.val) q}
    (hw : w ∈ standardIntersectionFormWeight R (n + 1) I q 0) :
    exteriorDerivative R (StandardIntersectionRing R (n + 1) I.val)
        (standardIntersectionPolynomial R (n + 1) I) q w = 0 := by
  apply standardIntersectionFormToLaurent_injective R n I (q + 1)
  rw [standardIntersectionFormToLaurent_derivative, map_zero]
  exact standardLaurentFormWeight_zero_closed R (n + 1) q hw

end Projective.Hypersurface
