import PoleReduction.Projective.ProjectiveHodgeRows

/-!
The ordered logarithmic ratio wedge is the Euler contraction of the coordinate wedge.
This identifies its Cech differential with a second contraction, which vanishes integrally.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.HyperplaneCech

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

section Alternating
variable {A M V : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup V] [Module A V]

theorem alternating_sub_anchor (q : Nat) (f : M [⋀^Fin (q + 1)]→ₗ[A] V)
    (v : M) (t : Fin q → M) :
    f (Fin.cons v (fun k => t k - v)) = f (Fin.cons v t) := by
  classical
  have h (s : Finset (Fin q)) :
      f (Fin.cons v (fun k => if k ∈ s then t k - v else t k)) = f (Fin.cons v t) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      let w : Fin (q + 1) → M := Fin.cons v (fun j => if j ∈ s then t j - v else t j)
      have he : Fin.cons v (fun j => if j ∈ insert k s then t j - v else t j) =
          Function.update w k.succ (t k - v) := by
        funext j
        refine Fin.cases ?_ (fun l => ?_) j
        · simp [w, Ne.symm (Fin.succ_ne_zero k)]
        · by_cases hl : l = k
          · subst l; simp [w]
          · simp [w, hl]
      rw [he, f.map_update_sub]
      have hw : Function.update w k.succ (t k) = w := by
        rw [← show w k.succ = t k by simp [w, hk], Function.update_eq_self]
      have hz : f (Function.update w k.succ v) = 0 := by
        exact f.map_eq_zero_of_eq _ (i := k.succ) (j := 0)
          (by simp [w, Ne.symm (Fin.succ_ne_zero k)]) (Fin.succ_ne_zero k)
      rw [hw, hz, sub_zero]
      exact ih
  simpa using h Finset.univ

end Alternating

section Contraction
variable {A : Type*} [CommRing A] [Algebra R A]

theorem contraction_anchor_wedge (q : Nat)
    (e : KaehlerDifferential R A →ₗ[A] A)
    (v : Fin (q + 2) → KaehlerDifferential R A) (he : ∀ k, e (v k) = 1) :
    contraction R A e (q + 1) (exteriorPower.ιMulti A (q + 2) v) =
      exteriorPower.ιMulti A (q + 1) (fun k => v k.succ - v 0) := by
  have hz : contraction R A e q
      (exteriorPower.ιMulti A (q + 1) (fun k => v k.succ - v 0)) = 0 := by
    rw [contraction_ιMulti]
    simp [map_sub, he]
  have hw : wedgeLeft R A (q + 1) (v 0)
      (exteriorPower.ιMulti A (q + 1) (fun k => v k.succ - v 0)) =
        exteriorPower.ιMulti A (q + 2) v := by
    rw [wedgeLeft_ιMulti, alternating_sub_anchor]
    congr 1
    exact Fin.cons_self_tail v
  rw [← hw, contraction_wedgeLeft_add, he, one_smul, hz, map_zero, sub_zero]

end Contraction

theorem face_order (q : Nat) (I : StandardCechIndex n (q + 1)) (k : Fin (q + 2)) :
    ((I.face (I.val.val.orderIsoOfFin I.property k)).val.val.orderEmbOfFin
      (I.face (I.val.val.orderIsoOfFin I.property k)).property : Fin (q + 1) → Fin (n + 1)) =
        fun j => I.val.val.orderEmbOfFin I.property (k.succAbove j) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro j
    apply Finset.mem_erase.mpr
    exact ⟨fun h => Fin.succAbove_ne k j ((I.val.val.orderEmbOfFin I.property).injective h),
      Finset.orderEmbOfFin_mem _ _ _⟩
  · exact (I.val.val.orderEmbOfFin I.property).strictMono.comp (Fin.strictMono_succAbove k)

theorem sign_order (q : Nat) (I : StandardCechIndex n q) (k : Fin (q + 1)) :
    FiniteOrderedCech.sign R I.val.val (I.val.val.orderEmbOfFin I.property k) =
      (-1 : R) ^ k.val := by
  classical
  unfold FiniteOrderedCech.sign
  congr 1
  have hf : I.val.val.filter (fun j => j < I.val.val.orderEmbOfFin I.property k) =
      (Finset.Iio k).image (I.val.val.orderEmbOfFin I.property) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hj, hlt⟩
      obtain ⟨l, hl⟩ := (I.val.val.orderIsoOfFin I.property).surjective ⟨j, hj⟩
      have hl' : I.val.val.orderEmbOfFin I.property l = j := congrArg Subtype.val hl
      exact ⟨l, (I.val.val.orderEmbOfFin I.property).lt_iff_lt.mp (by rw [hl']; exact hlt), hl'⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (I.val.val.orderEmbOfFin I.property).strictMono hl⟩
  rw [hf, Finset.card_image_of_injective _ (I.val.val.orderEmbOfFin I.property).injective,
    Fin.card_Iio]

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

def coordinateWedge (q : Nat) (I : StandardCechIndex n q) : Forms R L (q + 1) :=
  exteriorPower.ιMulti L (q + 1)
    (fun k => standardLaurentLogarithmicBasis R n (I.val.val.orderEmbOfFin I.property k))

theorem coordinateWedge_delta (q : Nat) (I : StandardCechIndex n (q + 1)) :
    FiniteOrderedCech.commonDelta R (Forms R L (q + 1)) q (coordinateWedge R n q) I =
      contraction R L (eulerFunctional R L (intersectionMonomial R n Finset.univ)) (q + 1)
        (coordinateWedge R n (q + 1) I) := by
  classical
  rw [coordinateWedge, contraction_ιMulti]
  simp only [standardLaurentEulerFunctional_logarithmic, one_smul]
  change (∑ i : I.val.val, FiniteOrderedCech.sign R I.val.val i.val •
    coordinateWedge R n q (I.face i)) = _
  rw [← (I.val.val.orderIsoOfFin I.property).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  change FiniteOrderedCech.sign R I.val.val (I.val.val.orderEmbOfFin I.property k) •
    coordinateWedge R n q (I.face (I.val.val.orderIsoOfFin I.property k)) = _
  rw [sign_order]
  rw [coordinateWedge, face_order]
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

def logarithmicWedge (q : Nat) : AmbientStandardCechForms R n (q + 1) (q + 1) :=
  fun I =>
    let e := I.val.val.orderIsoOfFin I.property
    standardIntersectionLogarithmicRatioWedge R n I.val (e 0).val (e 0).property (q + 1)
      (fun k => (e k.succ).val) (fun k => (e k.succ).property)

theorem logarithmicWedge_laurent (q : Nat) (I : StandardCechIndex n (q + 1)) :
    standardIntersectionFormToLaurent R n I.val (q + 1) (logarithmicWedge R n q I) =
      contraction R L (eulerFunctional R L (intersectionMonomial R n Finset.univ)) (q + 1)
        (coordinateWedge R n (q + 1) I) := by
  rw [logarithmicWedge, standardIntersectionLogarithmicRatioWedge_toLaurent]
  exact (contraction_anchor_wedge R (A := L) q
    (eulerFunctional R L (intersectionMonomial R n Finset.univ))
    (fun k => standardLaurentLogarithmicBasis R n (I.val.val.orderEmbOfFin I.property k))
    (fun k => standardLaurentEulerFunctional_logarithmic R n
      (I.val.val.orderEmbOfFin I.property k))).symm

open AmbientCechHodge

def horizontalWedge (q : Nat) :
    submoduleCechRow R n (horizontalZeroWeightForms R n (q + 1)) (q + 1) :=
  fun I => ⟨contraction R L (eulerFunctional R L (intersectionMonomial R n Finset.univ))
    (q + 1) (coordinateWedge R n (q + 1) I),
    standardLaurentZeroSupportedForms_contraction_horizontal R n I.val.val (q + 1)
      (standardLaurentLogarithmicWedge_mem R n I.val.val (q + 2) _
        (fun _ => Finset.orderEmbOfFin_mem _ _ _))⟩

theorem horizontalWedge_closed (q : Nat) :
    submoduleCechDelta R n (horizontalZeroWeightForms R n (q + 1))
      (horizontalZeroWeightForms_mono R n (q + 1)) (q + 1)
      (horizontalWedge R n q) = 0 := by
  apply submoduleCochainValue_injective R n _ (q + 2)
  rw [submoduleCochainValue_delta, map_zero]
  change FiniteOrderedCech.commonDelta R (Forms R L (q + 1)) (q + 1)
    (standardLaurentCommonCechContraction R n (q + 1) (q + 1)
      (coordinateWedge R n (q + 1))) = 0
  rw [standardLaurentCommonCechContraction_delta]
  funext I
  change contraction R L (eulerFunctional R L (intersectionMonomial R n Finset.univ))
    (q + 1) (FiniteOrderedCech.commonDelta R (Forms R L (q + 2)) (q + 1)
      (coordinateWedge R n (q + 1)) I) = 0
  rw [coordinateWedge_delta]
  exact contraction_contraction R L _ (q + 1) _

theorem horizontalWedge_lift (q : Nat) :
    (horizontalToAmbientComplex R n (q + 1)).f (q + 1) (horizontalWedge R (n + 1) q) =
      logarithmicWedge R (n + 1) q := by
  funext I
  apply standardIntersectionFormToLaurent_injective R n I.val (q + 1)
  change standardIntersectionFormToLaurent R (n + 1) I.val (q + 1)
    (horizontalFormLift R n (q + 1) I.val (horizontalWedge R (n + 1) q I)) = _
  rw [horizontalFormLift_toLaurent, logarithmicWedge_laurent]
  rfl

set_option backward.isDefEq.respectTransparency false in
-- The closedness rewrite must unfold the ambient Cech chain map.
theorem logarithmicWedge_closed (q : Nat) :
    ambientStandardCechDelta R (n + 1) (q + 1) (q + 1)
      (logarithmicWedge R (n + 1) q) = 0 := by
  rw [← horizontalWedge_lift]
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((horizontalToAmbientComplex R n (q + 1)).comm (q + 1) (q + 2))) (horizontalWedge R (n + 1) q)
  rw [submoduleCechComplex_d, ambientStandardCechComplex_d] at h
  change _ = (horizontalToAmbientComplex R n (q + 1)).f (q + 2)
    (submoduleCechDelta R (n + 1) (horizontalZeroWeightForms R (n + 1) (q + 1))
      (horizontalZeroWeightForms_mono R (n + 1) (q + 1)) (q + 1) (horizontalWedge R (n + 1) q)) at h
  rw [horizontalWedge_closed, map_zero] at h
  exact h

theorem logarithmicWedge_derivative (q : Nat) :
    ambientStandardCechExteriorDerivative R n (q + 1) (q + 1) (logarithmicWedge R n q) = 0 := by
  funext I
  exact standardIntersectionLogarithmicRatioWedge_closed R n I.val _ _ _ _ _

end Projective.Hypersurface.HyperplaneCech
