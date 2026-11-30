import PoleReduction.Projective.StandardIntersectionLaurentRegularity
import PoleReduction.Projective.StandardLaurentFormWeights
import PoleReduction.Projective.AmbientStandardCechComplex
import PoleReduction.Projective.FiniteOrderedCechStarContraction

/-!
# Actual degree-zero forms and their Laurent weights

The original exterior degree-zero forms identify with their actual
intersection ring. Weight projection stays in that ring by the proved
Laurent regularity criterion. All projections commute with the original
restriction maps.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.DifferentialForms

universe u v
variable (R : Type u) (A B : Type v) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- The actual form map in degree zero is the original algebra map. -/
theorem formMapOfHom_zeroEquiv (g : A →ₐ[R] B) (w : Forms R A 0) :
    exteriorPower.zeroEquiv B (KaehlerDifferential R B)
        (formMapOfHom R A B g 0 w) =
      g (exteriorPower.zeroEquiv A (KaehlerDifferential R A) w) := by
  let : Algebra A B := g.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  change exteriorPower.zeroEquiv B (KaehlerDifferential R B) (formMap R A B 0 w) = _
  obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv A (KaehlerDifferential R A)).symm.surjective w
  simp only [exteriorPower.zeroEquiv_symm_apply, formMap_smul, formMap_ιMulti,
    map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  rfl

end Projective.DifferentialForms

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul principalPartBaseChangeCoefficientTower

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- Actual degree-zero ambient forms, regarded as their Laurent functions. -/
def standardIntersectionZeroFormToLaurent (I : StandardIntersectionIndex n) :
    Forms R (StandardIntersectionRing R n I.val) 0 →ₗ[R] L :=
  (standardIntersectionToLaurent R n I.val).toLinearMap.comp
    ((exteriorPower.zeroEquiv (StandardIntersectionRing R n I.val)
      (KaehlerDifferential R (StandardIntersectionRing R n I.val))).toLinearMap.restrictScalars R)

@[simp]
theorem standardIntersectionZeroFormToLaurent_apply (I : StandardIntersectionIndex n)
    (w : Forms R (StandardIntersectionRing R n I.val) 0) :
    standardIntersectionZeroFormToLaurent R n I w =
      standardIntersectionToLaurent R n I.val
        (exteriorPower.zeroEquiv (StandardIntersectionRing R n I.val)
          (KaehlerDifferential R (StandardIntersectionRing R n I.val)) w) := rfl

/-- The actual degree-zero Laurent map is injective over every commutative base ring. -/
theorem standardIntersectionZeroFormToLaurent_injective (I : StandardIntersectionIndex n) :
    Function.Injective (standardIntersectionZeroFormToLaurent R n I) :=
  (standardIntersectionToLaurent_injective R n I.val).comp
    (exteriorPower.zeroEquiv (StandardIntersectionRing R n I.val)
      (KaehlerDifferential R (StandardIntersectionRing R n I.val))).injective

/-- Degree-zero pullback commutes with the actual ambient form restrictions. -/
theorem standardIntersectionZeroFormToLaurent_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (w : Forms R (StandardIntersectionRing R n I.val) 0) :
    standardIntersectionZeroFormToLaurent R n J
        (ambientStandardCechRestriction R n 0 hIJ w) =
      standardIntersectionZeroFormToLaurent R n I w := by
  rw [standardIntersectionZeroFormToLaurent_apply,
    standardIntersectionZeroFormToLaurent_apply, ambientStandardCechRestriction,
    formMapOfHom_zeroEquiv, standardIntersectionToLaurent_restriction]

/-- The ring image criterion is the exact image criterion for actual degree-zero forms. -/
theorem mem_range_standardIntersectionZeroFormToLaurent_iff
    (I : StandardIntersectionIndex n) (h : L) :
    h ∈ LinearMap.range (standardIntersectionZeroFormToLaurent R n I) ↔
      LaurentHomogeneous R h 0 ∧ LaurentIntersectionRegular R n I.val h := by
  rw [← mem_range_standardIntersectionToLaurent_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨exteriorPower.zeroEquiv (StandardIntersectionRing R n I.val)
      (KaehlerDifferential R (StandardIntersectionRing R n I.val)) x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(exteriorPower.zeroEquiv (StandardIntersectionRing R n I.val)
      (KaehlerDifferential R (StandardIntersectionRing R n I.val))).symm x, ?_⟩
    simp

/-- Extracting one weight preserves the original homogeneous degree-zero condition. -/
theorem standardLaurentWeightProjection_homogeneous (alpha : Fin (n + 1) → Int)
    (h : L) (hh : LaurentHomogeneous R h 0) :
    LaurentHomogeneous R (standardLaurentWeightProjection R n alpha h) 0 := by
  classical
  intro beta hbeta
  have he : alpha = beta := by
    by_contra he
    simp [standardLaurentWeightProjection_apply, AddMonoidAlgebra.coeff_single, he] at hbeta
  subst beta
  exact hh alpha (by simpa [standardLaurentWeightProjection_apply] using hbeta)

/-- Extracting one weight preserves every actual coordinate regularity condition. -/
theorem standardLaurentWeightProjection_regular (I : Finset (Fin (n + 1)))
    (alpha : Fin (n + 1) → Int) (h : L) (hh : LaurentIntersectionRegular R n I h) :
    LaurentIntersectionRegular R n I (standardLaurentWeightProjection R n alpha h) := by
  classical
  intro beta hbeta j hj
  have he : alpha = beta := by
    by_contra he
    simp [standardLaurentWeightProjection_apply, AddMonoidAlgebra.coeff_single, he] at hbeta
  subst beta
  exact hh alpha (by simpa [standardLaurentWeightProjection_apply] using hbeta) j hj

/-- A projected function extends across a removed chart with a nonnegative exponent there. -/
theorem standardLaurentWeightProjection_regular_erase
    (I : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (alpha : Fin (n + 1) → Int) (halpha : 0 ≤ alpha j) (h : L)
    (hh : LaurentIntersectionRegular R n (Insert.insert j I) h) :
    LaurentIntersectionRegular R n I (standardLaurentWeightProjection R n alpha h) := by
  classical
  intro beta hbeta i hi
  have he : alpha = beta := by
    by_contra he
    simp [standardLaurentWeightProjection_apply, AddMonoidAlgebra.coeff_single, he] at hbeta
  subst beta
  by_cases hij : i = j
  · subst i; exact halpha
  · exact hh alpha (by simpa [standardLaurentWeightProjection_apply] using hbeta)
      i (by simp [hij, hi])

/-- Every actual Laurent weight projection has an actual integral degree-zero form preimage. -/
theorem standardIntersectionZeroForm_weight_mem_range (I : StandardIntersectionIndex n)
    (alpha : Fin (n + 1) → Int) (w : Forms R (StandardIntersectionRing R n I.val) 0) :
    standardLaurentWeightProjection R n alpha (standardIntersectionZeroFormToLaurent R n I w) ∈
      LinearMap.range (standardIntersectionZeroFormToLaurent R n I) := by
  apply (mem_range_standardIntersectionZeroFormToLaurent_iff R n I _).mpr
  have h := (mem_range_standardIntersectionZeroFormToLaurent_iff R n I _).mp ⟨w, rfl⟩
  exact ⟨standardLaurentWeightProjection_homogeneous R n alpha _ h.1,
    standardLaurentWeightProjection_regular R n I.val alpha _ h.2⟩

/-- Weight projection is an actual integral endomorphism of degree-zero intersection forms. -/
def standardIntersectionZeroFormWeightProjection (I : StandardIntersectionIndex n)
    (alpha : Fin (n + 1) → Int) :
    Forms R (StandardIntersectionRing R n I.val) 0 →ₗ[R]
      Forms R (StandardIntersectionRing R n I.val) 0 :=
  (LinearEquiv.ofInjective (standardIntersectionZeroFormToLaurent R n I)
    (standardIntersectionZeroFormToLaurent_injective R n I)).symm.toLinearMap.comp
      (((standardLaurentWeightProjection R n alpha).comp
        (standardIntersectionZeroFormToLaurent R n I)).codRestrict
          (LinearMap.range (standardIntersectionZeroFormToLaurent R n I))
          (standardIntersectionZeroForm_weight_mem_range R n I alpha))

/-- The lifted projection has exactly the original Laurent coefficient. -/
theorem standardIntersectionZeroFormWeightProjection_toLaurent
    (I : StandardIntersectionIndex n) (alpha : Fin (n + 1) → Int)
    (w : Forms R (StandardIntersectionRing R n I.val) 0) :
    standardIntersectionZeroFormToLaurent R n I
        (standardIntersectionZeroFormWeightProjection R n I alpha w) =
      standardLaurentWeightProjection R n alpha
        (standardIntersectionZeroFormToLaurent R n I w) := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (standardIntersectionZeroFormToLaurent R n I)
      (standardIntersectionZeroFormToLaurent_injective R n I)).apply_symm_apply
      ⟨_, standardIntersectionZeroForm_weight_mem_range R n I alpha w⟩)

/-- Weight projection commutes with the actual restriction map. -/
theorem standardIntersectionZeroFormWeightProjection_restriction
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (alpha : Fin (n + 1) → Int) (w : Forms R (StandardIntersectionRing R n I.val) 0) :
    standardIntersectionZeroFormWeightProjection R n J alpha
        (ambientStandardCechRestriction R n 0 hIJ w) =
      ambientStandardCechRestriction R n 0 hIJ
        (standardIntersectionZeroFormWeightProjection R n I alpha w) := by
  apply standardIntersectionZeroFormToLaurent_injective R n J
  simp only [standardIntersectionZeroFormWeightProjection_toLaurent,
    standardIntersectionZeroFormToLaurent_restriction]

/-- No function on a projective standard intersection has a nonzero total weight. -/
theorem standardIntersectionZeroFormWeightProjection_eq_zero
    (I : StandardIntersectionIndex n) (alpha : Fin (n + 1) → Int)
    (ha : ∑ j, alpha j ≠ 0) (w : Forms R (StandardIntersectionRing R n I.val) 0) :
    standardIntersectionZeroFormWeightProjection R n I alpha w = 0 := by
  apply standardIntersectionZeroFormToLaurent_injective R n I
  rw [standardIntersectionZeroFormWeightProjection_toLaurent, map_zero,
    standardLaurentWeightProjection_apply]
  have h := (mem_range_standardIntersectionZeroFormToLaurent_iff R n I _).mp ⟨w, rfl⟩
  have hz : (standardIntersectionZeroFormToLaurent R n I w).coeff alpha = 0 := by
    by_contra hz
    exact ha (h.1 alpha hz)
  rw [hz, AddMonoidAlgebra.single_zero]

/-- A finite common Laurent support reconstructs an actual integral intersection function. -/
theorem standardIntersectionZeroFormWeightProjection_sum
    (I : StandardIntersectionIndex n) (w : Forms R (StandardIntersectionRing R n I.val) 0)
    (s : Finset (Fin (n + 1) → Int))
    (hs : (standardIntersectionZeroFormToLaurent R n I w).coeff.support ⊆ s) :
    ∑ alpha ∈ s, standardIntersectionZeroFormWeightProjection R n I alpha w = w := by
  apply standardIntersectionZeroFormToLaurent_injective R n I
  simp only [map_sum, standardIntersectionZeroFormWeightProjection_toLaurent]
  exact standardLaurentWeightProjection_sum R n s _ hs

end Projective.Hypersurface
