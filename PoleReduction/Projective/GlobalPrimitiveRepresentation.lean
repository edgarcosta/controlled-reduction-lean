import PoleReduction.Projective.ConeHomogeneousForms
import PoleReduction.Projective.ComplementConeRestriction
import PoleReduction.DifferentialForms.ComplementNumeratorReduction

/-! # Homogeneous representations of arbitrary global primitives

An actual global form one below top degree is pulled to the cone, lifted
under Euler contraction by df/(D*f), expanded in the actual cofactor basis,
and given one common homogeneous denominator. The original chart maps then
identify it with the existing explicit global Jacobian primitive.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial KaehlerDifferential
open scoped BigOperators

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

include hf

set_option maxHeartbeats 1400000 in
-- Reindex actual exterior coefficients and transport their finite common denominator.
/-- Every pulled-back global primitive has one homogeneous Euler-contraction presentation. -/
theorem exists_complementConeEulerPrimitive (c : R) (hc : c * (d : R) = 1)
    (w : Forms R (ComplementRing R (n + 1) f) n) :
    ∃ (m : ℕ) (a : Fin (n + 2) → Coordinates R (n + 1))
      (_ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((m : ℤ) * (d : ℤ) - (n + 1 : ℕ))),
      eulerReductionPrimitive R (Localization.Away f)
        (polynomialCoordinates R (Localization.Away f))
        (fun i => algebraMap (Coordinates R (n + 1)) (Localization.Away f) (a i))
        (IsLocalization.Away.invSelf (S := Localization.Away f) f) m =
          complementConeForm R f n w := by
  classical
  let b := localizedCoordinateBasis R (Localization.Away f) f
  let η := complementConeEulerLift R f c n w
  let a := fun i : Fin (n + 2) =>
    (-1 : ℤ) ^ (i : ℕ) • (cofactorExteriorBasis b).repr η i
  have hη : η ∈ coneHomogeneousForms R (d := d) f (n + 1) (-((n + 1 : ℕ) : ℤ)) :=
    complementConeEulerLift_homogeneous R f hf c n w
  have ha (i : Fin (n + 2)) : a i ∈
      coneHomogeneousPiece R (d := d) f (-((n + 1 : ℕ) : ℤ)) := by
    apply (coneHomogeneousPiece R (d := d) f _).toAddSubgroup.zsmul_mem
    simp only [cofactorExteriorBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    exact coneHomogeneousForms_coefficient R f (n + 1) _ hη (cofactorIndexEquiv (n + 1) i)
  obtain ⟨m, A, hA, he⟩ := coneHomogeneousPiece_common_fraction R f hf _ a ha
  have hA' : ∀ i, (A i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    simpa only [sub_eq_add_neg] using hA
  have hsum : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (a i • exteriorPower.ιMulti (Localization.Away f) (n + 1)
        (fun j => b (i.succAbove j))) = η := by
    apply Eq.trans _ (cofactorExteriorBasis_sum_repr b η)
    apply Finset.sum_congr rfl
    intro i _
    have hs : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    change (-1 : ℤ) ^ (i : ℕ) •
      (((-1 : ℤ) ^ (i : ℕ) • (cofactorExteriorBasis b).repr η i) • _) = _
    rw [← smul_assoc, smul_smul, hs, one_smul]
  refine ⟨m, A, hA', ?_⟩
  rw [eulerReductionPrimitive_eq_contraction R (Localization.Away f)
    (eulerFunctional R (Localization.Away f) f) _ _
    (eulerFunctional_D_coordinate R (Localization.Away f) f)]
  have hsum' : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((algebraMap (Coordinates R (n + 1)) (Localization.Away f) (A i) *
          IsLocalization.Away.invSelf (S := Localization.Away f) f ^ m) •
        exteriorPower.ιMulti (Localization.Away f) (n + 1)
          (fun j => D R (Localization.Away f)
            (i.removeNth (polynomialCoordinates R (Localization.Away f)) j))) = η := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [he i]
    congr 2
    apply congrArg (exteriorPower.ιMulti (Localization.Away f) (n + 1))
    funext j
    exact (localizedCoordinateBasis_apply R (Localization.Away f) f (i.succAbove j)).symm
  rw [hsum']
  exact complementConeEulerLift_contract R f hf c hc n w

/-- The explicit global primitive restricts to its literal normalized chart formula. -/
theorem complementGlobalJacobianPrimitive_restrict (hd : 0 < d) (m : ℕ)
    (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((m : ℤ) * (d : ℤ) - (n + 1 : ℕ))) (i : Fin (n + 2)) :
    formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) n
        (complementGlobalJacobianPrimitive R f hf hd m a ha) =
      complementChartReductionPrimitive R f hf i a m :=
  congrArg (fun z : complementCompatibleForms R f hf n => z.val i)
    ((complementGlobalFormsEquiv R f hf hd n).apply_symm_apply _)

set_option maxHeartbeats 1000000 in
-- Descend the literal cone representation through the original normalized chart maps.
/-- Every actual global primitive has the established homogeneous Jacobian presentation. -/
theorem exists_complementGlobalJacobianPrimitive (hd : 0 < d)
    (c : R) (hc : c * (d : R) = 1)
    (w : Forms R (ComplementRing R (n + 1) f) n) :
    ∃ (m : ℕ) (a : Fin (n + 2) → Coordinates R (n + 1))
      (ha : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((m : ℤ) * (d : ℤ) - (n + 1 : ℕ))),
      complementGlobalJacobianPrimitive R f hf hd m a ha = w := by
  obtain ⟨m, a, ha, he⟩ := exists_complementConeEulerPrimitive R f hf c hc w
  refine ⟨m, a, ha, ?_⟩
  apply complementGlobalToCompatible_injective R f hf hd n
  apply Subtype.ext
  funext i
  change formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) n
    (complementGlobalJacobianPrimitive R f hf hd m a ha) =
      formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) n w
  rw [complementGlobalJacobianPrimitive_restrict]
  have hi := congrArg (formMapOfHom R (Localization.Away f)
    (ComplementChartRing R (n + 1) f hf i) (complementChartConeMap R f hf i) n) he
  rw [complementChartConeMap_primitive] at hi
  exact hi.trans (LinearMap.congr_fun (complementChartConeForm_comp R f hf i n) w)

end Projective.DifferentialForms
