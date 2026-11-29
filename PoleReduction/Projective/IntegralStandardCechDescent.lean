import PoleReduction.Projective.IntegralStandardCechPoleBounds
import PoleReduction.Projective.StandardSingletonPoleEquivalence

/-!
# Actual degree-zero Cech descent

The kernel of alternating restriction is identified with the original
compatible chart families using actual singleton and pair equivalences.
Consequently it glues by the existing finite principal-localization descent.
These results make no higher-Cech vanishing assumption.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- An integral degree-zero Cech cochain viewed on the original chart. -/
def integralStandardCechChartValue (q : Nat)
    (x : IntegralStandardCechForms R n f hf 0 q) (i : Fin (n + 1)) :
    Forms R (ComplementChartRing R n f hf i) q :=
  (formsEquivOfAlgEquiv R _ _ (standardSingletonComplementEquiv R n f hf i) q).symm
    (x (StandardCechIndex.singleton i))

/-- Restricting the recovered chart form gives the original Cech value. -/
theorem integralStandardCechChartValue_singleton (q : Nat)
    (x : IntegralStandardCechForms R n f hf 0 q) (i : Fin (n + 1)) :
    formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf
      (standardSingletonIndex n i) i (by simp)) q
      (integralStandardCechChartValue R n f hf q x i) =
      x (StandardCechIndex.singleton i) :=
  (formsEquivOfAlgEquiv R _ _ (standardSingletonComplementEquiv R n f hf i) q).apply_symm_apply _

set_option maxHeartbeats 1600000 in
-- Compare the coefficient actions through the actual localization presentations.
/-- Chart recovery commutes with restriction to every intersection containing the chart. -/
theorem integralStandardCechChartValue_restrict (q : Nat)
    (x : IntegralStandardCechForms R n f hf 0 q)
    (I : StandardIntersectionIndex n) (i : Fin (n + 1)) (hi : i ∈ I.val) :
    formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf I i hi) q
      (integralStandardCechChartValue R n f hf q x i) =
      integralStandardCechRestriction R n f hf q
        (show (StandardCechIndex.singleton i).val.val ⊆ I.val from
          by simpa [FiniteOrderedCech.Index.singleton] using Finset.singleton_subset_iff.mpr hi)
        (x (StandardCechIndex.singleton i)) := by
  let hsub : (StandardCechIndex.singleton i).val.val ⊆ I.val := by
    simpa [FiniteOrderedCech.Index.singleton] using Finset.singleton_subset_iff.mpr hi
  have h := LinearMap.congr_fun (formMapOfHom_comp_general R
    (ComplementChartRing R n f hf i)
    (StandardComplementIntersectionRing R n f hf (standardSingletonIndex n i))
    (StandardComplementIntersectionRing R n f hf I)
    (complementChartToStandardIntersection R n f hf (standardSingletonIndex n i) i (by simp))
    (standardComplementIntersectionMap R n f hf hsub) q)
    (integralStandardCechChartValue R n f hf q x i)
  rw [standardComplementIntersectionMap_chartTo] at h
  simpa only [LinearMap.comp_apply, integralStandardCechChartValue_singleton,
    integralStandardCechRestriction, StandardCechIndex.singleton,
    FiniteOrderedCech.Index.singleton, standardSingletonIndex] using h.symm

set_option maxHeartbeats 1600000 in
-- Compare the coefficient actions through the actual localization presentations.
/-- The first alternating restriction is the original right-minus-left convention. -/
theorem integralStandardCechDelta_zero_pair (q : Nat)
    (x : IntegralStandardCechForms R n f hf 0 q)
    (i j : Fin (n + 1)) (hij : i < j) :
    integralStandardCechDelta R n f hf 0 q x (StandardCechIndex.pair i j hij) =
      integralStandardCechRestriction R n f hf q
        (StandardCechIndex.singleton_subset_pair_right i j hij)
        (x (StandardCechIndex.singleton j)) -
      integralStandardCechRestriction R n f hf q
        (StandardCechIndex.singleton_subset_pair_left i j hij)
        (x (StandardCechIndex.singleton i)) :=
  FiniteOrderedCech.delta_zero_pair R
    (fun I => Forms R (StandardComplementIntersectionRing R n f hf I) q)
    (fun hIJ => integralStandardCechRestriction R n f hf q hIJ) x i j hij

set_option maxHeartbeats 1600000 in
-- Compare the coefficient actions through the actual localization presentations.
/-- A Cech zero-cocycle has equal chart restrictions on every actual intersection. -/
theorem integralStandardCechChartValue_compatible_on_intersection (q : Nat)
    (x : IntegralStandardCechForms R n f hf 0 q)
    (hx : integralStandardCechDelta R n f hf 0 q x = 0)
    (I : StandardIntersectionIndex n) (i j : Fin (n + 1))
    (hi : i ∈ I.val) (hj : j ∈ I.val) :
    formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf I i hi) q
        (integralStandardCechChartValue R n f hf q x i) =
      formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf I j hj) q
        (integralStandardCechChartValue R n f hf q x j) := by
  have hordered (k l : Fin (n + 1)) (hk : k ∈ I.val) (hl : l ∈ I.val) (hkl : k < l) :
      formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf I k hk) q
          (integralStandardCechChartValue R n f hf q x k) =
        formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf I l hl) q
          (integralStandardCechChartValue R n f hf q x l) := by
    have hp := integralStandardCechDelta_zero_pair R n f hf q x k l hkl
    rw [hx] at hp
    have he := (sub_eq_zero.mp hp.symm).symm
    let hsub : (StandardCechIndex.pair k l hkl).val.val ⊆ I.val := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hk
      · exact Finset.mem_singleton.mp hz ▸ hl
    have hre := congrArg (integralStandardCechRestriction R n f hf q hsub) he
    rw [integralStandardCechChartValue_restrict,
      integralStandardCechChartValue_restrict]
    simpa only [integralStandardCechRestriction, ← LinearMap.comp_apply,
      standardComplementIntersectionForm_comp] using hre
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hordered i j hi hj hij
  · rfl
  · exact (hordered j i hj hi hji).symm

set_option maxHeartbeats 1600000 in
-- Compare the coefficient actions through the actual localization presentations.
/-- The actual Cech zero-cocycle satisfies every original pair compatibility equation. -/
theorem integralStandardCechChartValue_compatible (q : Nat)
    (x : IntegralStandardCechForms R n f hf 0 q)
    (hx : integralStandardCechDelta R n f hf 0 q x = 0)
    (i j : Fin (n + 1)) :
    formMapOfHom R _ _ (complementOverlapLeft R n f hf i j) q
        (integralStandardCechChartValue R n f hf q x i) =
      formMapOfHom R _ _ (complementOverlapRight R n f hf i j) q
        (integralStandardCechChartValue R n f hf q x j) := by
  by_cases hij : i = j
  · subst j
    rfl
  · apply (formsEquivOfAlgEquiv R _ _ (standardPairComplementEquiv R n f hf i j hij) q).injective
    change formMapOfHom R _ _ (complementOverlapToStandardIntersection R n f hf
        (standardPairIndex n i j) i j (by simp) (by simp) hij) q
        (formMapOfHom R _ _ (complementOverlapLeft R n f hf i j) q _) =
      formMapOfHom R _ _ (complementOverlapToStandardIntersection R n f hf
        (standardPairIndex n i j) i j (by simp) (by simp) hij) q
        (formMapOfHom R _ _ (complementOverlapRight R n f hf i j) q _)
    simp only [← LinearMap.comp_apply, formMapOfHom_comp_general,
      complementOverlapToStandardIntersection_left, complementOverlapToStandardIntersection_right]
    exact integralStandardCechChartValue_compatible_on_intersection R n f hf q x hx
      (standardPairIndex n i j) i j (by simp) (by simp)


end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- The degree-zero Cech pole bound is reflected on the recovered original chart forms. -/
theorem integralStandardCechChartValue_mem_pole (q m : Nat)
    (x : IntegralStandardCechForms R (n + 1) f hf 0 q)
    (hx : x ∈ integralStandardCechPoleForms R (n + 1) f hf 0 q m)
    (i : Fin (n + 2)) :
    integralStandardCechChartValue R (n + 1) f hf q x i ∈
      complementChartPoleForms R f hf i q m := by
  apply (complementChartToStandardIntersection_singleton_mem_pole_iff R f hf i q m _).mp
  rw [integralStandardCechChartValue_singleton]
  exact hx (StandardCechIndex.singleton i)

set_option maxHeartbeats 1600000 in
-- Compare the original chart descent with the uniform singleton restrictions.
/-- A Cech zero-cocycle is the restriction of a single actual global form. -/
theorem integralStandardCechZeroCocycle_glues (hd : 0 < d) (q : Nat)
    (x : IntegralStandardCechForms R (n + 1) f hf 0 q)
    (hx : integralStandardCechDelta R (n + 1) f hf 0 q x = 0) :
    ∃ w : Forms R (ComplementRing R (n + 1) f) q,
      ∀ I : StandardCechIndex (n + 1) 0,
        standardGlobalFormRestriction R (n + 1) f hf I.val q w = x I := by
  let y : complementCompatibleForms R f hf q :=
    ⟨integralStandardCechChartValue R (n + 1) f hf q x,
      integralStandardCechChartValue_compatible R (n + 1) f hf q x hx⟩
  let w := (complementGlobalFormsEquiv R f hf hd q).symm y
  have hw (i : Fin (n + 2)) :
      formMapOfHom R _ _ (complementRestriction R (n + 1) f hf i) q w =
        integralStandardCechChartValue R (n + 1) f hf q x i :=
    congrArg (fun z : complementCompatibleForms R f hf q => z.val i)
      ((complementGlobalFormsEquiv R f hf hd q).apply_symm_apply y)
  refine ⟨w, ?_⟩
  intro I
  have hI := StandardCechIndex.eq_singleton_of_mem I
    (StandardIntersectionIndex.anchor I.val) (StandardIntersectionIndex.anchor_mem I.val)
  obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 2), I = StandardCechIndex.singleton i :=
    ⟨(StandardIntersectionIndex.anchor I.val), hI⟩
  rw [standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd _ i
    (by simp [StandardCechIndex.singleton, FiniteOrderedCech.Index.singleton]), hw]
  exact integralStandardCechChartValue_singleton R (n + 1) f hf q x i

set_option maxHeartbeats 1600000 in
-- Reflect the integral numerator bound through the actual singleton equivalence.
/-- A bounded integral Cech zero-cocycle glues with its same ordinary pole bound. -/
theorem integralStandardCechBoundedZeroCocycle_glues (hd : 0 < d) (q m : Nat)
    (x : IntegralStandardCechForms R (n + 1) f hf 0 q)
    (hx : integralStandardCechDelta R (n + 1) f hf 0 q x = 0)
    (hxm : x ∈ integralStandardCechPoleForms R (n + 1) f hf 0 q m) :
    ∃ w : Forms R (ComplementRing R (n + 1) f) q,
      w ∈ complementGeometricPoleForms R f hf q m ∧
      ∀ I : StandardCechIndex (n + 1) 0,
        standardGlobalFormRestriction R (n + 1) f hf I.val q w = x I := by
  obtain ⟨w, hw⟩ := integralStandardCechZeroCocycle_glues R f hf hd q x hx
  refine ⟨w, ?_, hw⟩
  rw [mem_complementGeometricPoleForms_iff]
  intro i
  apply (complementChartToStandardIntersection_singleton_mem_pole_iff R f hf i q m _).mp
  rw [← standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd]
  exact (hw (StandardCechIndex.singleton i)) ▸ hxm (StandardCechIndex.singleton i)

end Projective.Hypersurface
