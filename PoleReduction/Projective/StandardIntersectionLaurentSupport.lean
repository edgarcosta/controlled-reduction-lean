import PoleReduction.Projective.StandardIntersectionLaurentHomogeneity
import PoleReduction.Projective.StandardLaurentZeroWeightForms

/-!
# Coordinate support of actual zero-weight intersection forms

A differential containing an unlocalized homogeneous coordinate has a
positive exponent in that coordinate when written in the logarithmic basis.
Consequently its coefficient of weight zero is zero. This is a statement
about the actual form pullbacks and their literal Laurent coefficients.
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

/-- Original cone fractions have no negative exponents outside their inverted coordinates. -/
theorem intersectionConeToLaurent_regular (I : Finset (Fin (n + 1)))
    (x : Localization.Away (intersectionMonomial R n I)) :
    LaurentIntersectionRegular R n I (intersectionConeToLaurent R n I x) := by
  obtain ⟨b, ⟨_, m, rfl⟩, rfl⟩ :=
    IsLocalization.exists_mk'_eq (.powers (intersectionMonomial R n I)) x
  rw [← Localization.mk_eq_mk', intersectionConeToLaurent_mk,
    intersectionLaurentUnit_inv_pow, mul_comm]
  intro v hv j hj
  have he : (CHK.polynomialToLaurent R b).coeff
      (-(intersectionLaurentExponent n I (-(m : Int))) + v) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using hv
  have hp := polynomialToLaurent_nonnegative R b _ he j
  simpa only [Pi.add_apply, Pi.neg_apply, intersectionLaurentExponent_apply,
    ite_eq_right hj, neg_zero, zero_add] using hp

/-- Every ordinary coordinate exterior coefficient is regular outside the inverted set. -/
theorem standardIntersectionFormToLaurent_coordinate_regular
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    LaurentIntersectionRegular R n I.val
      (((localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (intersectionMonomial R n Finset.univ)).exteriorPower q).repr
          (standardIntersectionFormToLaurent R n I q w) s) := by
  rw [standardIntersectionFormToLaurent_cone,
    formMapOfHom_localizedCoordinateCoefficient R _ _
      (intersectionMonomial R n I.val) (intersectionMonomial R n Finset.univ)
      (intersectionConeToLaurent R n I.val) (intersectionConeToLaurent_base R n I.val)]
  exact intersectionConeToLaurent_regular R n I.val _

/-- An actual logarithmic coefficient contains each unlocalized wedge coordinate. -/
theorem standardIntersectionFormToLaurent_logarithmic_weight_pos
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q)
    (s : Set.powersetCard (Fin (n + 1)) q) (alpha : Fin (n + 1) → Int)
    (ha : ((standardLaurentExteriorBasis R n q).repr
      (standardIntersectionFormToLaurent R n I q w) s).coeff alpha ≠ 0)
    (j : Fin (n + 1)) (hj : j ∉ I.val) (hjs : j ∈ s.val) : 1 ≤ alpha j := by
  classical
  rw [standardLaurentExteriorBasis_coefficient, standardLaurentExteriorCoordinateProduct] at ha
  let t : Fin (n + 1) → Int :=
    ∑ k : Fin q, Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) 1
  have hh : (((localizedCoordinateBasis R (CHK.LaurentRing (ι := Fin (n + 1)) R)
      (intersectionMonomial R n Finset.univ)).exteriorPower q).repr
        (standardIntersectionFormToLaurent R n I q w) s).coeff (-t + alpha) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using ha
  have hp := standardIntersectionFormToLaurent_coordinate_regular R n I q w s
    (-t + alpha) hh j hj
  have hmem : j ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ j).mpr hjs
  obtain ⟨k, hk⟩ := hmem
  have ht : (1 : Int) ≤ t j := by
    dsimp only [t]
    rw [Finset.sum_apply]
    have hterm : (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) (1 : Int) :
        Fin (n + 1) → Int) j = 1 := by
      simp only [hk, Pi.single_eq_same]
    calc
      1 = (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s k) (1 : Int) :
        Fin (n + 1) → Int) j := hterm.symm
      _ ≤ _ := by
        apply Finset.single_le_sum (f := fun l : Fin q =>
          (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s l) (1 : Int) :
            Fin (n + 1) → Int) j)
        · intro l _
          simp only [Pi.single_apply]
          split_ifs <;> omega
        · exact Finset.mem_univ k
  simp only [Pi.add_apply, Pi.neg_apply] at hp
  omega

/-- Weight zero has no exterior coordinate outside the original inverted set. -/
theorem standardIntersectionFormToLaurent_zero_coefficient
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q)
    (s : Set.powersetCard (Fin (n + 1)) q) (hs : ¬s.val ⊆ I.val) :
    ((standardLaurentExteriorBasis R n q).repr
      (standardIntersectionFormToLaurent R n I q w) s).coeff 0 = 0 := by
  by_contra h
  obtain ⟨j, hjs, hj⟩ := Finset.not_subset.mp hs
  have hp := standardIntersectionFormToLaurent_logarithmic_weight_pos R n I q w s 0 h j hj hjs
  simp only [Pi.zero_apply] at hp
  omega

/-- An actual zero-weight intersection form is supported on exterior subsets of its charts. -/
theorem standardIntersectionFormWeight_zero_supported
    (I : StandardIntersectionIndex n) (q : Nat)
    {w : Forms R (StandardIntersectionRing R n I.val) q}
    (hw : w ∈ standardIntersectionFormWeight R n I q 0)
    (s : Set.powersetCard (Fin (n + 1)) q) (hs : ¬s.val ⊆ I.val) :
    (standardLaurentExteriorBasis R n q).repr
      (standardIntersectionFormToLaurent R n I q w) s = 0 := by
  obtain ⟨v, hv⟩ := hw
  have he := standardIntersectionFormToLaurent_zero_coefficient R n I q w s hs
  rw [← hv, standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply] at he ⊢
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at he
  rw [he, AddMonoidAlgebra.single_zero]

end Projective.Hypersurface
