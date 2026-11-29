import PoleReduction.Projective.StandardLaurentZeroExteriorSequence
import PoleReduction.Projective.StandardLaurentProjectionScalar

/-!
# Exterior differentiation preserves literal Laurent weights

The differential of an actual Laurent character is its character times
the integral exponent vector in the logarithmic basis. All exterior basis
vectors are closed, so finite coefficient extraction commutes with the
actual exterior differential over the original coefficient ring.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Integer unit powers retain their literal signed logarithmic multiplicity. -/
theorem unitLogarithmicForm_zpow (u : Aˣ) (z : Int) :
    unitLogarithmicForm R A (u ^ z) = z • unitLogarithmicForm R A u := by
  cases z with
  | ofNat k => simpa using unitLogarithmicForm_pow R A u k
  | negSucc k =>
      rw [zpow_negSucc, unitLogarithmicForm_inv, unitLogarithmicForm_pow]
      rw [show Int.negSucc k = -((k + 1 : Nat) : Int) by omega,
        neg_zsmul, natCast_zsmul]

/-- Logarithmic differentiation turns a finite unit product into the actual sum. -/
theorem unitLogarithmicForm_prod {κ : Type*} (S : Finset κ) (v : κ → Aˣ) :
    unitLogarithmicForm R A (∏ k ∈ S, v k) = ∑ k ∈ S, unitLogarithmicForm R A (v k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
      rw [Finset.prod_insert hk, unitLogarithmicForm_mul, ih, Finset.sum_insert hk]

end Projective.DifferentialForms

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- A Laurent character has precisely its integral exponent vector as logarithmic derivative. -/
theorem standardLaurentCharacter_logarithmic (alpha : Fin (n + 1) → Int) :
    (↑(CHK.latticeUnit R alpha)⁻¹ : L) • D R L (CHK.latticeUnit R alpha : L) =
      ∑ i, alpha i • standardLaurentLogarithmicBasis R n i := by
  have h := unitLogarithmicForm_prod R L Finset.univ
    (fun i : Fin (n + 1) => CHK.laurentCoordinateUnit R i ^ alpha i)
  rw [← CHK.monomialUnit, CHK.monomialUnit_laurentCoordinates] at h
  simp_rw [unitLogarithmicForm_zpow] at h
  have he := congrArg (exteriorPower.oneEquiv L (KaehlerDifferential R L)) h
  simpa only [unitLogarithmicForm, map_sum, map_zsmul, map_smul,
    LinearEquiv.apply_symm_apply, ← standardLaurentLogarithmicBasis_apply] using he

/-- The actual universal derivative of one Laurent character stays at its original weight. -/
theorem standardLaurentCharacter_derivative (alpha : Fin (n + 1) → Int) :
    D R L (AddMonoidAlgebra.single alpha (1 : R)) =
      AddMonoidAlgebra.single alpha (1 : R) •
        ∑ i, alpha i • standardLaurentLogarithmicBasis R n i := by
  have h := congrArg (fun v : KaehlerDifferential R L => (CHK.latticeUnit R alpha : L) • v)
    (standardLaurentCharacter_logarithmic R n alpha)
  rw [smul_smul, Units.mul_inv, one_smul] at h
  exact h

/-- Integral Laurent monomials satisfy the same actual logarithmic differentiation formula. -/
theorem standardLaurentSingle_derivative (alpha : Fin (n + 1) → Int) (r : R) :
    D R L (AddMonoidAlgebra.single alpha r) =
      AddMonoidAlgebra.single alpha r • ∑ i, alpha i • standardLaurentLogarithmicBasis R n i := by
  have hs : AddMonoidAlgebra.single alpha r = r • AddMonoidAlgebra.single alpha (1 : R) := by
    simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs]
  change (D R L).toLinearMap (r • AddMonoidAlgebra.single alpha (1 : R)) = _
  rw [map_smul]
  change r • D R L (AddMonoidAlgebra.single alpha (1 : R)) = _
  rw [standardLaurentCharacter_derivative, ← smul_assoc]


/-- Projection of a character times a constant form selects exactly that character. -/
theorem standardLaurentFormWeightProjection_single_smul_zero
    (q : Nat) (alpha beta : Fin (n + 1) → Int) (r : R)
    (v : Forms R L q) (hv : v ∈ standardLaurentFormWeight R n q 0) :
    standardLaurentFormWeightProjection R n q alpha (AddMonoidAlgebra.single beta r • v) =
      if alpha = beta then AddMonoidAlgebra.single beta r • v else 0 := by
  classical
  rw [standardLaurentFormWeightProjection_smul_constant R n q alpha _ v
    ((standardLaurentFormWeight_zero_iff R n q v).mp hv), standardLaurentWeightProjection_apply]
  by_cases he : alpha = beta
  · subst alpha
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, ite_true]
  · simp [AddMonoidAlgebra.coeff_single, he]

/-- The derivative of a character-weighted logarithmic basis vector retains that weight. -/
theorem standardLaurentSingleExterior_derivative (q : Nat)
    (beta : Fin (n + 1) → Int) (r : R) (s : Set.powersetCard (Fin (n + 1)) q) :
    ∃ v : Forms R L (q + 1), v ∈ standardLaurentFormWeight R n (q + 1) 0 ∧
      exteriorDerivative R L (intersectionMonomial R n Finset.univ) q
        (AddMonoidAlgebra.single beta r • standardLaurentExteriorBasis R n q s) =
          AddMonoidAlgebra.single beta r • v := by
  let v := wedgeLeft R L q (∑ i, beta i • standardLaurentLogarithmicBasis R n i)
    (standardLaurentExteriorBasis R n q s)
  refine ⟨v, ?_, ?_⟩
  · change wedgeLeft R L q (∑ i, beta i • standardLaurentLogarithmicBasis R n i)
      (standardLaurentExteriorBasis R n q s) ∈ _
    rw [map_sum, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [map_zsmul, LinearMap.smul_apply]
    apply (standardLaurentFormWeight R n (q + 1) 0).toAddSubgroup.zsmul_mem
    exact (standardLaurentZeroSupportedForms_wedge R n Finset.univ q i (Finset.mem_univ i)
      (standardLaurentExteriorBasis_mem_zeroSupported R n Finset.univ q s
        (Finset.subset_univ _))).1
  · rw [exteriorDerivative_smul, standardLaurentExteriorBasis_closed,
      smul_zero, add_zero, standardLaurentSingle_derivative, map_smul, LinearMap.smul_apply]

/-- Weight projection and differentiation commute on each integral basis monomial. -/
theorem standardLaurentFormWeightProjection_derivative_single (q : Nat)
    (alpha beta : Fin (n + 1) → Int) (r : R) (s : Set.powersetCard (Fin (n + 1)) q) :
    exteriorDerivative R L (intersectionMonomial R n Finset.univ) q
      (standardLaurentFormWeightProjection R n q alpha
        (AddMonoidAlgebra.single beta r • standardLaurentExteriorBasis R n q s)) =
      standardLaurentFormWeightProjection R n (q + 1) alpha
        (exteriorDerivative R L (intersectionMonomial R n Finset.univ) q
          (AddMonoidAlgebra.single beta r • standardLaurentExteriorBasis R n q s)) := by
  classical
  obtain ⟨v, hv, hd⟩ := standardLaurentSingleExterior_derivative R n q beta r s
  have hs : standardLaurentExteriorBasis R n q s ∈ standardLaurentFormWeight R n q 0 :=
    (standardLaurentExteriorBasis_mem_zeroSupported R n Finset.univ q s
      (Finset.subset_univ _)).1
  rw [standardLaurentFormWeightProjection_single_smul_zero R n q alpha beta r _ hs,
    hd, standardLaurentFormWeightProjection_single_smul_zero R n (q + 1) alpha beta r v hv]
  split_ifs
  · exact hd
  · exact map_zero _

set_option maxHeartbeats 400000 in
-- Expand the actual exterior coordinates and their finite Laurent supports.
/-- Coefficient extraction commutes with the actual exterior differential in every degree. -/
theorem standardLaurentFormWeightProjection_derivative (q : Nat)
    (alpha : Fin (n + 1) → Int) (w : Forms R L q) :
    exteriorDerivative R L (intersectionMonomial R n Finset.univ) q
      (standardLaurentFormWeightProjection R n q alpha w) =
      standardLaurentFormWeightProjection R n (q + 1) alpha
        (exteriorDerivative R L (intersectionMonomial R n Finset.univ) q w) := by
  classical
  let b := standardLaurentExteriorBasis R n q
  conv_lhs => rw [← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hc := (b.repr w s).sum_coeff_single
  conv_lhs => rw [← hc]
  conv_rhs => rw [← hc]
  simp only [Finsupp.sum, Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro beta _
  exact standardLaurentFormWeightProjection_derivative_single R n q alpha beta _ s

end Projective.Hypersurface
