import PoleReduction.Projective.StandardLaurentFormWeights
import PoleReduction.Projective.StandardIntersectionLaurentRegularity

/-!
# Scalar and character identities for actual Laurent weight projections

The identities act on the literal Laurent ring and its actual exterior
forms. Coefficient extraction preserves integral constants and commutes
with character shifts, without passing to a fraction field.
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
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- A retained nonzero coefficient has exactly the selected weight. -/
theorem standardLaurentWeightProjection_coeff_ne_zero_iff
    (alpha beta : Fin (n + 1) → Int) (h : CHK.LaurentRing (ι := Fin (n + 1)) R) :
    (standardLaurentWeightProjection R n alpha h).coeff beta ≠ 0 ↔
      beta = alpha ∧ h.coeff alpha ≠ 0 := by
  classical
  by_cases he : beta = alpha
  · subst beta
    simp
  · simp [standardLaurentWeightProjection_apply, AddMonoidAlgebra.coeff_single,
      he]

/-- Weight extraction preserves multiplication by an integral constant. -/
theorem standardLaurentWeightProjection_mul_algebraMap
    (alpha : Fin (n + 1) → Int) (h : CHK.LaurentRing (ι := Fin (n + 1)) R) (r : R) :
    standardLaurentWeightProjection R n alpha
        (h * algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) r) =
      standardLaurentWeightProjection R n alpha h *
        algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) r := by
  simpa only [Algebra.smul_def, mul_comm] using
    (standardLaurentWeightProjection R n alpha).map_smul r h

/-- Multiplication by a character translates the selected weight. -/
theorem standardLaurentWeightProjection_mul_character
    (alpha beta : Fin (n + 1) → Int) (h : CHK.LaurentRing (ι := Fin (n + 1)) R) :
    standardLaurentWeightProjection R n alpha (h * AddMonoidAlgebra.single beta 1) =
      standardLaurentWeightProjection R n (alpha - beta) h * AddMonoidAlgebra.single beta 1 := by
  simp only [standardLaurentWeightProjection_apply, AddMonoidAlgebra.coeff_mul_single_apply,
    mul_one, AddMonoidAlgebra.single_mul_single, sub_eq_add_neg, add_assoc,
    neg_add_cancel, add_zero]

/-- Coefficient extraction of functions preserves each actual intersection ring. -/
theorem standardLaurentWeightProjection_mem_intersection
    (I : Finset (Fin (n + 1))) (alpha : Fin (n + 1) → Int)
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R)
    (hh : h ∈ Set.range (standardIntersectionToLaurent R n I)) :
    standardLaurentWeightProjection R n alpha h ∈
      Set.range (standardIntersectionToLaurent R n I) := by
  obtain ⟨hhom, hreg⟩ := (mem_range_standardIntersectionToLaurent_iff R n I h).mp hh
  apply (mem_range_standardIntersectionToLaurent_iff R n I _).mpr
  constructor
  · intro beta hb
    obtain ⟨rfl, ha⟩ :=
      (standardLaurentWeightProjection_coeff_ne_zero_iff R n alpha beta h).mp hb
    exact hhom _ ha
  · intro beta hb j hj
    obtain ⟨rfl, ha⟩ :=
      (standardLaurentWeightProjection_coeff_ne_zero_iff R n alpha beta h).mp hb
    exact hreg _ ha j hj

/-- A constant-coefficient exterior vector lets projection act on its scalar alone. -/
theorem standardLaurentFormWeightProjection_smul_constant
    (q : Nat) (alpha : Fin (n + 1) → Int)
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R)
    (v : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (hv : ∀ s : Set.powersetCard (Fin (n + 1)) q, ∃ r : R,
      (standardLaurentExteriorBasis R n q).repr v s =
        algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) r) :
    standardLaurentFormWeightProjection R n q alpha (h • v) =
      standardLaurentWeightProjection R n alpha h • v := by
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro s
  rw [standardLaurentFormWeightProjection_repr]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨r, hr⟩ := hv s
  rw [hr]
  exact standardLaurentWeightProjection_mul_algebraMap R n alpha h r

/-- Actual exterior-form weight projection commutes with character shifts. -/
theorem standardLaurentFormWeightProjection_character_smul
    (q : Nat) (alpha beta : Fin (n + 1) → Int)
    (v : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    standardLaurentFormWeightProjection R n q alpha (AddMonoidAlgebra.single beta (1 : R) • v) =
      AddMonoidAlgebra.single beta (1 : R) •
        standardLaurentFormWeightProjection R n q (alpha - beta) v := by
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro s
  simp only [standardLaurentFormWeightProjection_repr, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  simpa only [mul_comm] using standardLaurentWeightProjection_mul_character R n alpha beta
    ((standardLaurentExteriorBasis R n q).repr v s)

/-- Every coefficient of a projected actual form is supported at the selected weight. -/
theorem standardLaurentFormWeightProjection_coeff_ne_zero
    (q : Nat) (alpha beta : Fin (n + 1) → Int)
    (v : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (s : Set.powersetCard (Fin (n + 1)) q)
    (h : ((standardLaurentExteriorBasis R n q).repr
      (standardLaurentFormWeightProjection R n q alpha v) s).coeff beta ≠ 0) :
    beta = alpha := by
  rw [standardLaurentFormWeightProjection_repr] at h
  exact ((standardLaurentWeightProjection_coeff_ne_zero_iff R n alpha beta _).mp h).1

end Projective.Hypersurface
