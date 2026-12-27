import PoleReduction.Projective.ProjectiveHodgeRows
import Mathlib.LinearAlgebra.Basis.Prod

/-! Products of short complexes compute the independent rows on a finite diagonal. -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.AmbientCechTotal

open AmbientCechHodge
universe u
variable {R : Type u} [CommRing R]

def shortComplexProduct (S T : ShortComplex (ModuleCat.{u} R)) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (S.f.hom.prodMap T.f.hom) (S.g.hom.prodMap T.g.hom) (by
    ext x <;> simp)

def shortComplexProductFirst (S T : ShortComplex (ModuleCat.{u} R)) :
    shortComplexProduct S T ⟶ S where
  τ₁ := ModuleCat.ofHom (LinearMap.fst R _ _)
  τ₂ := ModuleCat.ofHom (LinearMap.fst R _ _)
  τ₃ := ModuleCat.ofHom (LinearMap.fst R _ _)

def shortComplexProductSecond (S T : ShortComplex (ModuleCat.{u} R)) :
    shortComplexProduct S T ⟶ T where
  τ₁ := ModuleCat.ofHom (LinearMap.snd R _ _)
  τ₂ := ModuleCat.ofHom (LinearMap.snd R _ _)
  τ₃ := ModuleCat.ofHom (LinearMap.snd R _ _)

def productHomologyEquiv (S T : ShortComplex (ModuleCat.{u} R)) :
    (shortComplexProduct S T).homology ≃ₗ[R] S.homology × T.homology := by
  let f := (shortComplexHomologyQuotientMap (shortComplexProductFirst S T)).prod
    (shortComplexHomologyQuotientMap (shortComplexProductSecond S T))
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H x =>
        intro hx
        have h₁ : Submodule.Quotient.mk (shortComplexCycleMap (shortComplexProductFirst S T) x) =
          0 :=
          congrArg Prod.fst hx
        have h₂ : Submodule.Quotient.mk (shortComplexCycleMap (shortComplexProductSecond S T) x) =
          0 :=
          congrArg Prod.snd hx
        obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h₁
        obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h₂
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact ⟨(y, z), Subtype.ext (Prod.ext (congrArg Subtype.val hy)
          (congrArg Subtype.val hz))⟩
  have hs : Function.Surjective f := by
    rintro ⟨y, z⟩
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        refine ⟨Submodule.Quotient.mk ⟨(y.val, z.val), ?_⟩, rfl⟩
        exact Prod.ext y.property z.property
  exact (shortComplexProduct S T).moduleCatHomologyIso.toLinearEquiv.trans
    ((LinearEquiv.ofBijective f ⟨hi, hs⟩).trans
      (S.moduleCatHomologyIso.toLinearEquiv.symm.prodCongr
        T.moduleCatHomologyIso.toLinearEquiv.symm))

variable (R) (n : Nat)

def horizontalRowShortComplex (a q : Nat) : ShortComplex (ModuleCat.{u} R) :=
  (horizontalZeroWeightComplex R (n + 1) q).sc' (a - 1) a (a + 1)

def horizontalDiagonalShortComplex (a q : Nat) : ShortComplex (ModuleCat.{u} R) :=
  match q with
  | 0 => horizontalRowShortComplex R n a 0
  | q + 1 =>
    shortComplexProduct (horizontalRowShortComplex R n a (q + 1))
      (horizontalDiagonalShortComplex (a + 1) q)

def horizontalDiagonalRank (a q : Nat) : Nat :=
  match q with
  | 0 => if a = 0 then 1 else 0
  | q + 1 => (if a = q + 1 ∧ q + 1 ≤ n + 1 then 1 else 0) + horizontalDiagonalRank (a + 1) q

def rowHomologyEquiv (a q : Nat) :
    (horizontalRowShortComplex R n a q).homology ≃ₗ[R] (ambientStandardCechComplex R
      (n + 1) q).homology a :=
  ((horizontalZeroWeightComplex R (n + 1) q).homologyIsoSc' (a - 1) a (a + 1)
    (by cases a <;> simp) (by simp)).toLinearEquiv.symm.trans
      (horizontalAmbientHomologyEquiv R n a q)

set_option backward.isDefEq.respectTransparency false in
-- Transporting the diagonal basis must unfold the homology module structure.
theorem diagonalBasis (a q : Nat) :
    Nonempty (Module.Basis (Fin (horizontalDiagonalRank n a q)) R
      (horizontalDiagonalShortComplex R n a q).homology) := by
  classical
  induction q generalizing a with
  | zero =>
      obtain ⟨B⟩ := exists_basis_ambientStandardCech_homology R (n + 1) a 0
      exact ⟨by
        simpa [horizontalDiagonalRank, horizontalDiagonalShortComplex] using
          B.map (rowHomologyEquiv R n a 0).symm⟩
  | succ q ih =>
      obtain ⟨B⟩ := exists_basis_ambientStandardCech_homology R (n + 1) a (q + 1)
      obtain ⟨C⟩ := ih (a + 1)
      exact ⟨((B.map (rowHomologyEquiv R n a (q + 1)).symm).prod C |>.reindex
        (finSumFinEquiv)).map (productHomologyEquiv _ _).symm⟩

open Classical in
theorem horizontalDiagonalRank_eq (a q : Nat) :
    horizontalDiagonalRank n a q = if ∃ b, a ≤ b ∧ b ≤ n + 1 ∧ a + q = 2 * b then 1 else 0 := by
  induction q generalizing a with
  | zero =>
      simp only [horizontalDiagonalRank]
      congr 1
      apply propext
      constructor
      · rintro rfl
        exact ⟨0, by omega⟩
      · rintro ⟨b, hb⟩
        omega
  | succ q ih =>
      rw [horizontalDiagonalRank, ih]
      have he : (∃ b, a ≤ b ∧ b ≤ n + 1 ∧ a + (q + 1) = 2 * b) ↔
          (a = q + 1 ∧ q + 1 ≤ n + 1) ∨
            ∃ b, a + 1 ≤ b ∧ b ≤ n + 1 ∧ a + 1 + q = 2 * b := by
        constructor
        · rintro ⟨b, hb⟩
          by_cases h : a = b
          · left; omega
          · right; exact ⟨b, by omega⟩
        · rintro (h | ⟨b, hb⟩)
          · exact ⟨a, by omega⟩
          · exact ⟨b, by omega⟩
      rw [he]
      by_cases h : a = q + 1 ∧ q + 1 ≤ n + 1
      · have h' : ¬ ∃ b, a + 1 ≤ b ∧ b ≤ n + 1 ∧ a + 1 + q = 2 * b := by
          rintro ⟨b, hb⟩
          omega
        rw [ite_eq_left h, ite_eq_right h', ite_eq_left (Or.inl h), add_zero]
      · simp only [h, ite_false, false_or, zero_add]

theorem horizontalDiagonalRank_zero (r : Nat) :
    horizontalDiagonalRank n 0 r = if Even r ∧ r ≤ 2 * (n + 1) then 1 else 0 := by
  classical
  rw [horizontalDiagonalRank_eq]
  congr 1
  apply propext
  simp only [even_iff_exists_two_mul]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨⟨b, by omega⟩, by omega⟩
  · rintro ⟨⟨b, hb⟩, h⟩
    exact ⟨b, by omega⟩

end Projective.Hypersurface.AmbientCechTotal
