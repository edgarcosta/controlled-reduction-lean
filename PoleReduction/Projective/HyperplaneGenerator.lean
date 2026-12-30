import PoleReduction.Projective.HyperplaneCocycle
import PoleReduction.Projective.StandardLaurentConstantExterior

/-!
The diagonal horizontal row has no boundaries, and its cycle module has rank one.
A coefficient equal to one makes the ordered logarithmic wedge a primitive generator.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.HyperplaneCech
open AmbientCechHodge

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

theorem horizontal_below_diagonal (q : Nat) (x : submoduleCechRow R n
    (horizontalZeroWeightForms R n (q + 1)) q) :
    x = 0 := by
  funext I
  apply Subtype.ext
  apply horizontal_eq_zero_of_coefficients R L (standardLaurentLogarithmicBasis R n)
    (eulerFunctional R L (intersectionMonomial R n Finset.univ)) q
    (StandardIntersectionIndex.anchor I.val)
    (standardLaurentEulerFunctional_logarithmic R n (StandardIntersectionIndex.anchor I.val))
  · exact (x I).property.2
  · intro s hs
    apply (x I).property.1.2 s
    intro hsub
    have he : s.val = I.val.val :=
      Finset.eq_of_subset_of_card_le hsub (by rw [I.property, s.property])
    exact hs (he.symm ▸ (StandardIntersectionIndex.anchor_mem I.val))

abbrev DiagonalCycles (q : Nat) :=
  LinearMap.ker (submoduleCechDelta R n (horizontalZeroWeightForms R n (q + 1))
    (horizontalZeroWeightForms_mono R n (q + 1)) (q + 1))

def diagonalCycleEquiv (q : Nat) :
    (horizontalZeroWeightComplex R n (q + 1)).homology (q + 1) ≃ₗ[R] DiagonalCycles R n q := by
  let C := horizontalZeroWeightComplex R n (q + 1)
  have hf : (C.sc' q (q + 1) (q + 2)).f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = 0 := horizontal_below_diagonal R n q x
    rw [hx, map_zero]
    rfl
  let e := C.homologyIsoSc' q (q + 1) (q + 2) (by simp) (by simp) ≪≫
    ((C.sc' q (q + 1) (q + 2)).asIsoHomologyπ hf).symm ≪≫
      (C.sc' q (q + 1) (q + 2)).moduleCatCyclesIso
  change (horizontalZeroWeightComplex R n (q + 1)).homology (q + 1) ≃ₗ[R]
    LinearMap.ker (submoduleCechDelta R n (horizontalZeroWeightForms R n (q + 1))
      (horizontalZeroWeightForms_mono R n (q + 1)) (q + 1))
  have e' : (horizontalZeroWeightComplex R n (q + 1)).homology (q + 1) ≃ₗ[R]
      LinearMap.ker ((horizontalZeroWeightComplex R n (q + 1)).d (q + 1) (q + 2)).hom :=
        e.toLinearEquiv
  rw [submoduleCechComplex_d] at e'
  exact e'

theorem diagonalCycleBasis (q : Nat) (hq : q + 1 ≤ n) :
    Nonempty (Module.Basis (Fin 1) R (DiagonalCycles R n q)) := by
  obtain ⟨B⟩ := horizontalBasis R n (q + 1) hq (q + 1)
  exact ⟨by simpa using B.map (diagonalCycleEquiv R n q)⟩

def tailSubset (q : Nat) (I : StandardCechIndex n (q + 1)) :
    Set.powersetCard (Fin (n + 1)) (q + 1) :=
  ⟨(I.face (I.val.val.orderIsoOfFin I.property 0)).val.val,
    (I.face (I.val.val.orderIsoOfFin I.property 0)).property⟩

theorem tailSubset_avoids (q : Nat) (I : StandardCechIndex n (q + 1)) :
    I.val.val.orderEmbOfFin I.property 0 ∉ (tailSubset n q I).val := by
  exact Finset.notMem_erase _ _

theorem horizontalWedge_coefficient (q : Nat) (I : StandardCechIndex n (q + 1)) :
    (standardLaurentExteriorBasis R n (q + 1)).repr (horizontalWedge R n q I).val
      (tailSubset n q I) = 1 := by
  change (standardLaurentExteriorBasis R n (q + 1)).repr
    (contraction R L (eulerFunctional R L (intersectionMonomial R n Finset.univ))
      (q + 1) (coordinateWedge R n (q + 1) I)) (tailSubset n q I) = 1
  rw [coordinateWedge, contraction_anchor_wedge R q _ _
    (fun _ => standardLaurentEulerFunctional_logarithmic R n _)]
  have h := exteriorCoefficient_sub_anchor L (KaehlerDifferential R L)
    (standardLaurentLogarithmicBasis R n) (q + 1)
    (I.val.val.orderEmbOfFin I.property 0) (tailSubset n q I) (tailSubset_avoids n q I)
    (fun k => standardLaurentLogarithmicBasis R n (I.val.val.orderEmbOfFin I.property k.succ))
    (fun _ => 1)
  simp only [one_smul] at h
  change (standardLaurentExteriorBasis R n (q + 1)).repr _ _ =
    (standardLaurentExteriorBasis R n (q + 1)).repr _ _ at h
  rw [h]
  have he : exteriorPower.ιMulti L (q + 1)
      (fun k => standardLaurentLogarithmicBasis R n (I.val.val.orderEmbOfFin I.property k.succ)) =
      standardLaurentExteriorBasis R n (q + 1) (tailSubset n q I) := by
    rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1
    funext k
    congr 1
    change I.val.val.orderEmbOfFin I.property k.succ =
      (I.face (I.val.val.orderIsoOfFin I.property 0)).val.val.orderEmbOfFin
        (I.face (I.val.val.orderIsoOfFin I.property 0)).property k
    rw [face_order]
    rfl
  rw [he, Module.Basis.repr_self, Finsupp.single_eq_same]

set_option backward.isDefEq.respectTransparency false in
-- The diagonal coefficient map must unfold the induced scalar actions.
def diagonalCoefficient (q : Nat) (I : StandardCechIndex n (q + 1)) :
    DiagonalCycles R n q →ₗ[R] R :=
  (standardLaurentConstantCoefficient R n).comp
    ((((standardLaurentExteriorBasis R n (q + 1)).coord (tailSubset n q I)).restrictScalars R).comp
      ((horizontalZeroWeightForms R n (q + 1) I.val).subtype.comp
        ((LinearMap.proj I).comp (DiagonalCycles R n q).subtype)))

def wedgeCycle (q : Nat) : DiagonalCycles R n q :=
  ⟨horizontalWedge R n q, horizontalWedge_closed R n q⟩

theorem diagonalCoefficient_wedgeCycle (q : Nat) (I : StandardCechIndex n (q + 1)) :
    diagonalCoefficient R n q I (wedgeCycle R n q) = 1 := by
  change ((standardLaurentExteriorBasis R n (q + 1)).repr
    (horizontalWedge R n q I).val (tailSubset n q I)).coeff 0 = 1
  rw [horizontalWedge_coefficient]
  simp

section RankOne
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem rankOne_generator (B : Module.Basis (Fin 1) R M) (v : M) (f : M →ₗ[R] R)
    (hv : f v = 1) (x : M) : x = f x • v := by
  have repr (y : M) : B.repr y 0 • B 0 = y := by
    simpa using B.sum_repr y
  have hunit : B.repr v 0 * f (B 0) = 1 := by
    change B.repr v 0 • f (B 0) = 1
    rw [← map_smul, repr, hv]
  calc
    x = B.repr x 0 • B 0 := (repr x).symm
    _ = f (B.repr x 0 • B 0) • (B.repr v 0 • B 0) := by
      rw [map_smul, smul_eq_mul, smul_smul]
      congr 1
      rw [mul_assoc, mul_comm (f (B 0)), hunit, mul_one]
    _ = f x • v := by rw [repr, repr]

end RankOne

theorem diagonal_index_exists (q : Nat) (hq : q + 1 ≤ n) :
    Nonempty (StandardCechIndex n (q + 1)) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (n := q + 2) (by simpa using Nat.add_le_add_right hq 1)
  exact ⟨⟨⟨s, Finset.card_pos.mp (by omega)⟩, hs⟩⟩

set_option backward.isDefEq.respectTransparency false in
-- The generator rewrite must unfold the ambient Cech chain map.
theorem logarithmicWedge_generates (q : Nat) (hq : q + 1 ≤ n + 1)
    (x : AmbientStandardCechForms R (n + 1) (q + 1) (q + 1))
    (hx : ambientStandardCechDelta R (n + 1) (q + 1) (q + 1) x = 0) :
    ∃ c : R, ∃ b : AmbientStandardCechForms R (n + 1) q (q + 1),
      x = c • logarithmicWedge R (n + 1) q + ambientStandardCechDelta R (n + 1) q (q + 1) b := by
  obtain ⟨I⟩ := diagonal_index_exists (n + 1) q hq
  obtain ⟨B⟩ := diagonalCycleBasis R (n + 1) q hq
  let z : DiagonalCycles R (n + 1) q := ⟨ambientZeroWeightProjection R n (q + 1) (q + 1) x, by
    change submoduleCechDelta R (n + 1) (horizontalZeroWeightForms R (n + 1) (q + 1))
      (horizontalZeroWeightForms_mono R (n + 1) (q + 1)) (q + 1) _ = 0
    rw [ambientZeroWeightProjection_delta, hx, map_zero]⟩
  let c := diagonalCoefficient R (n + 1) q I z
  have hz : z = c • wedgeCycle R (n + 1) q :=
    rankOne_generator R B _ _ (diagonalCoefficient_wedgeCycle R (n + 1) q I) z
  have hp : ambientStandardCechFormWeightProjection R n (q + 1) (q + 1) 0 x =
      c • logarithmicWedge R (n + 1) q := by
    rw [← ambientInclusion_projection]
    have hz' : ambientZeroWeightProjection R n (q + 1) (q + 1) x =
      c • horizontalWedge R (n + 1) q :=
      congrArg Subtype.val hz
    rw [hz', map_smul, horizontalWedge_lift]
  obtain ⟨b, hb⟩ := ambientStandardCechCocycle_sub_zeroWeight_exact R n q (q + 1) x hx
  exact ⟨c, b, by rw [hb, hp]; module⟩

set_option maxHeartbeats 800000 in
-- Comparing scalar actions on projected dependent cochains exceeds the default budget.
theorem logarithmicWedge_primitive (q : Nat) (hq : q + 1 ≤ n + 1)
    (c : R) (b : AmbientStandardCechForms R (n + 1) q (q + 1))
    (hb : c • logarithmicWedge R (n + 1) q = ambientStandardCechDelta R (n + 1) q (q + 1) b) :
    c = 0 := by
  obtain ⟨I⟩ := diagonal_index_exists (n + 1) q hq
  have hp := congrArg (ambientZeroWeightProjection R n (q + 1) (q + 1)) hb
  rw [map_smul, ← horizontalWedge_lift, ambientProjection_inclusion,
    ← ambientZeroWeightProjection_delta,
    horizontal_below_diagonal R (n + 1) q (ambientZeroWeightProjection R n q (q + 1) b),
      map_zero] at hp
  have hc : c • wedgeCycle R (n + 1) q = 0 := Subtype.ext hp
  have he := congrArg (diagonalCoefficient R (n + 1) q I) hc
  simpa only [map_smul, diagonalCoefficient_wedgeCycle, map_zero, smul_eq_mul, mul_one] using he

end Projective.Hypersurface.HyperplaneCech

namespace Projective.Hypersurface
open HyperplaneCech

theorem logarithmicRatioWedge_closed_generates_and_primitive (R : Type*) [CommRing R]
    (N q : Nat) (hq : q + 1 <= N) :
    ∃ h : AmbientStandardCechForms R N (q + 1) (q + 1),
      (∀ I : StandardCechIndex N (q + 1),
        let e := I.val.val.orderIsoOfFin I.property
        h I = standardIntersectionLogarithmicRatioWedge R N I.val
          (e 0).val (e 0).property (q + 1)
          (fun k => (e k.succ).val) (fun k => (e k.succ).property)) ∧
      ambientStandardCechDelta R N (q + 1) (q + 1) h = 0 ∧
      ambientStandardCechExteriorDerivative R N (q + 1) (q + 1) h = 0 ∧
      (∀ x : AmbientStandardCechForms R N (q + 1) (q + 1),
        ambientStandardCechDelta R N (q + 1) (q + 1) x = 0 ->
        ∃ c : R, ∃ b : AmbientStandardCechForms R N q (q + 1),
          x = c • h + ambientStandardCechDelta R N q (q + 1) b) ∧
      (∀ c : R, ∀ b : AmbientStandardCechForms R N q (q + 1),
        c • h = ambientStandardCechDelta R N q (q + 1) b -> c = 0) := by
  cases N with
  | zero => omega
  | succ n =>
    exact ⟨logarithmicWedge R (n + 1) q, fun _ => rfl,
      logarithmicWedge_closed R n q, logarithmicWedge_derivative R (n + 1) q,
      logarithmicWedge_generates R n q hq, logarithmicWedge_primitive R n q hq⟩

end Projective.Hypersurface
