import PoleReduction.Projective.StandardComplementFormClearing
import PoleReduction.Projective.StandardComplementGlobalModules
import PoleReduction.Projective.FiniteLocalizationCechExactness

/-!
# Positive Cech exactness on the actual affine complement

The existing global functions `x_j^d/f` form a principal affine cover.
On the actual ordered intersections every form denominator clears by a
power of that global function. The signed insertion construction therefore
gives exactness of every positive row of the original Cech complex.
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
attribute [local instance] integralStandardCechIntersectionFormsModule
  integralStandardCechIntersectionFormsGroups integralStandardCechIntersectionFormsModules
  standardComplementIntersectionGlobalAlgebra standardComplementIntersectionGlobalTower
  standardComplementGlobalFormsModule standardComplementGlobalFormsModules
  standardComplementGlobalCechFormsModule

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

set_option maxHeartbeats 1600000 in
-- Compare the original local denominators and global coefficient action once.
/-- Every positive-degree cocycle of actual integral complement forms is
an alternating restriction of actual integral forms in the preceding degree. -/
theorem integralStandardCechRow_exact (hd : 0 < d) (a q : Nat)
    (x : IntegralStandardCechForms R n f hf (a + 1) q)
    (hx : integralStandardCechDelta R n f hf (a + 1) q x = 0) :
    ∃ y : IntegralStandardCechForms R n f hf a q,
      integralStandardCechDelta R n f hf a q y = x := by
  classical
  let C := ComplementRing R n f
  let M (I : StandardIntersectionIndex n) : Type u :=
    Forms R (StandardComplementIntersectionRing R n f hf I) q
  let V : Type u := M (standardFullIntersectionIndex n)
  let res := fun {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) =>
    standardComplementRestrictionGlobal R n f hf hd q hIJ
  let E := standardComplementGlobalEmbedding R n f hf hd q
  have hClear (j : Fin (n + 1)) (I : StandardCechIndex n a)
      (hj : j ∉ I.val.val) (w : M (I.insert j hj).val) :
      ∃ k : Nat, complementChartElement R n f hf j ^ k •
        E (I.insert j hj).val w ∈ LinearMap.range (E I.val) := by
    obtain ⟨k, v, hv⟩ :=
      standardComplementIntersectionForm_clear_chartElement R n f hf hd I.val j hj q w
    refine ⟨k, v, ?_⟩
    let hIJ : I.val.val ⊆ (I.insert j hj).val.val := Finset.subset_insert j I.val.val
    have hs : (complementChartElement R n f hf j ^ k : C) • w =
        complementGlobalToStandardIntersection R n f hf (I.insert j hj).val
          (complementChartElement R n f hf j) ^ k • w := by
      change complementGlobalToStandardIntersection R n f hf (I.insert j hj).val
        (complementChartElement R n f hf j ^ k) • w = _
      rw [map_pow]
    have hv' : res hIJ v = (complementChartElement R n f hf j ^ k : C) • w :=
      hv.trans hs.symm
    exact (standardComplementGlobalEmbedding_restriction R n f hf hd q hIJ v).symm.trans
      ((congrArg (E (I.insert j hj).val) hv').trans (map_smul _ _ _))
  have hx' : FiniteOrderedCech.delta C M res (a + 1) x = 0 :=
    (standardComplementGlobalCechDelta_eq R n f hf hd (a + 1) q x).trans hx
  obtain ⟨y, hy⟩ := FiniteOrderedCech.exists_primitive_of_finite_cover_clear
    C V M res E
    (fun hIJ w => standardComplementGlobalEmbedding_restriction R n f hf hd q hIJ w)
    (standardComplementGlobalEmbedding_injective R n f hf hd q)
    (complementChartElement R n f hf)
    (complementChartElements_span R n f hf hd) a hClear x hx'
  exact ⟨y, (standardComplementGlobalCechDelta_eq R n f hf hd a q y).symm.trans hy⟩

/-- Exactness is recorded as an actual pair of coefficient-linear maps,
so flat coefficient extension can be applied directly. -/
theorem integralStandardCechRow_function_exact (hd : 0 < d) (a q : Nat) :
    Function.Exact (integralStandardCechDelta R n f hf a q)
      (integralStandardCechDelta R n f hf (a + 1) q) := by
  intro x
  constructor
  · exact integralStandardCechRow_exact R n f hf hd a q x
  · rintro ⟨y, rfl⟩
    exact integralStandardCechDelta_sq R n f hf a q y

end Projective.Hypersurface
