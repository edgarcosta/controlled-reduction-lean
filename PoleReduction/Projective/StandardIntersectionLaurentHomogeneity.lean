import PoleReduction.Projective.StandardLaurentFormWeights
import PoleReduction.Projective.StandardIntersectionLaurentForms
import PoleReduction.Projective.ConeHomogeneousForms

/-!
# Actual intersection forms have homogeneous logarithmic coefficients

The original cone pullback has coordinate coefficients of weight minus the
form degree. Conversion from coordinate wedges to logarithmic wedges adds
exactly that degree. The resulting zero total weight is proved on the actual
forms and their original localization maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial KaehlerDifferential

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- Homogeneous cone coefficients retain their integer weight in the actual Laurent ring. -/
theorem intersectionConeToLaurent_homogeneous (I : Finset (Fin (n + 1))) (z : Int)
    {x : Localization.Away (intersectionMonomial R n I)}
    (hx : x ∈ coneHomogeneousPiece R (d := I.card) (intersectionMonomial R n I) z) :
    LaurentHomogeneous R (intersectionConeToLaurent R n I x) z := by
  obtain ⟨m, b, hb, rfl⟩ := (mem_coneHomogeneousPiece_iff R
    (intersectionMonomial R n I) (intersectionMonomial_homogeneous R n I) z x).mp hx
  rw [map_mul, map_pow, intersectionConeToLaurent_base, intersectionConeToLaurent_invSelf,
    intersectionLaurentUnit_inv_pow, mul_comm]
  have hh := laurentHomogeneous_single_mul R n
    (intersectionLaurentExponent n I (-(m : Int))) _ _
    (polynomialToLaurent_homogeneous R b _ hb)
  simpa only [intersectionLaurentExponent_sum, neg_mul, neg_add_cancel_left] using hh

/-- Every coordinate differential is its coordinate times its logarithmic differential. -/
theorem standardLaurentCoordinateBasis_eq_smul_logarithmic (i : Fin (n + 1)) :
    localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ) i =
      (CHK.laurentCoordinateUnit R i : CHK.LaurentRing (ι := Fin (n + 1)) R) •
        standardLaurentLogarithmicBasis R n i := by
  rw [localizedCoordinateBasis_apply, standardLaurentLogarithmicBasis_apply,
    smul_smul, Units.mul_inv, one_smul]
  change D R _ (CHK.polynomialToLaurent R (X i)) = _
  rw [CHK.polynomialToLaurent_X]

/-- Converting one actual coordinate wedge to logarithmic coordinates multiplies its coordinates. -/
theorem standardLaurentCoordinateExteriorBasis_eq_smul (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    (localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ)).exteriorPower q s =
      (∏ k : Fin q, (CHK.laurentCoordinateUnit R (Set.powersetCard.ofFinEmbEquiv.symm s k) :
        CHK.LaurentRing (ι := Fin (n + 1)) R)) • standardLaurentExteriorBasis R n q s := by
  rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_family]
  simpa only [Function.comp_def, standardLaurentCoordinateBasis_eq_smul_logarithmic] using
    (AlternatingMap.map_smul_univ (exteriorPower.ιMulti _ q)
      (fun k => (CHK.laurentCoordinateUnit R (Set.powersetCard.ofFinEmbEquiv.symm s k) :
        CHK.LaurentRing (ι := Fin (n + 1)) R))
      (fun k => standardLaurentLogarithmicBasis R n (Set.powersetCard.ofFinEmbEquiv.symm s k)))

set_option maxHeartbeats 1600000 in
-- The actual exterior coefficient bases retain both coefficient actions.
/-- A logarithmic coefficient is its coordinate coefficient
times the literal coordinate product. -/
theorem standardLaurentExteriorBasis_coefficient (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    (standardLaurentExteriorBasis R n q).repr w s =
      (∏ k : Fin q, (CHK.laurentCoordinateUnit R (Set.powersetCard.ofFinEmbEquiv.symm s k) :
        CHK.LaurentRing (ι := Fin (n + 1)) R)) *
        ((localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
          (intersectionMonomial R n Finset.univ)).exteriorPower q).repr w s := by
  classical
  let b := (localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (intersectionMonomial R n Finset.univ)).exteriorPower q
  have hb (t : Set.powersetCard (Fin (n + 1)) q) : b t =
      (∏ k : Fin q, (CHK.laurentCoordinateUnit R (Set.powersetCard.ofFinEmbEquiv.symm t k) :
        CHK.LaurentRing (ι := Fin (n + 1)) R)) • standardLaurentExteriorBasis R n q t :=
    standardLaurentCoordinateExteriorBasis_eq_smul R n q t
  conv_lhs => rw [← b.sum_repr w]
  simp only [hb, map_sum, map_smul,
    Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp [Finsupp.single_apply, mul_comm]
  rfl

/-- The product attached to a coordinate wedge is its actual Laurent exponent character. -/
theorem standardLaurentExteriorCoordinateProduct (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    (∏ k : Fin q, (CHK.laurentCoordinateUnit R (Set.powersetCard.ofFinEmbEquiv.symm s k) :
      CHK.LaurentRing (ι := Fin (n + 1)) R)) =
      AddMonoidAlgebra.single
        (∑ k : Fin q, Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) (1 : Int)) 1 := by
  have hh := congrArg (fun u : (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ =>
      (u : CHK.LaurentRing (ι := Fin (n + 1)) R))
    (CHK.latticeUnit_sum R Finset.univ
      (fun k : Fin q => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) (1 : Int)))
  simpa only [Units.coe_prod, CHK.laurentCoordinateUnit, CHK.latticeUnit] using hh.symm

/-- Logarithmic exterior coefficients of actual intersection forms have total degree zero. -/
theorem standardIntersectionFormToLaurent_homogeneous
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    StandardLaurentFormHomogeneous R n q 0 (standardIntersectionFormToLaurent R n I q w) := by
  intro s
  rw [standardLaurentExteriorBasis_coefficient, standardIntersectionFormToLaurent_cone,
    formMapOfHom_localizedCoordinateCoefficient R _ _
      (intersectionMonomial R n I.val) (intersectionMonomial R n Finset.univ)
      (intersectionConeToLaurent R n I.val) (intersectionConeToLaurent_base R n I.val)]
  have hh := intersectionConeToLaurent_homogeneous R n I.val (-(q : Int))
    (coneHomogeneousForms_coefficient R (intersectionMonomial R n I.val) q (-(q : Int))
      (complementConeForm_homogeneous R (intersectionMonomial R n I.val)
        (intersectionMonomial_homogeneous R n I.val) q w) s)
  rw [standardLaurentExteriorCoordinateProduct]
  have hz : (∑ i : Fin (n + 1),
      (∑ k : Fin q, Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) (1 : Int)) i) = q := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp
  simpa only [hz, add_neg_cancel] using laurentHomogeneous_single_mul R n
    (∑ k : Fin q, Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) (1 : Int)) _ _ hh

end Projective.Hypersurface
