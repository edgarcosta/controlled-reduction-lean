import PoleReduction.DifferentialForms.PolynomialCotangentSplitting
import PoleReduction.DifferentialForms.ExteriorRankOneSplitting

/-!
# Tangential and normal-first polynomial exterior coordinates

The actual relative cotangent splitting gives coordinates in every exterior
degree.  Tangential components are exterior powers over `B[X]` of the
base-changed coefficient cotangent module.  This module is retained explicitly;
no exterior base-change identification is assumed in this file.
-/

noncomputable section

open scoped TensorProduct BigOperators
open KaehlerDifferential Polynomial

namespace Projective.PolynomialExterior

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- Exterior powers of the coefficient cotangent module after polynomial base change. -/
abbrev TangentialForms (q : ℕ) := ⋀[B[X]]^q (PolynomialCotangent.CoefficientForms R B)

/-- The actual positive-degree polynomial exterior splitting. -/
def equiv (q : ℕ) :
    (⋀[B[X]]^(q + 1) Ω[B[X]⁄R]) ≃ₗ[B[X]] TangentialForms R B (q + 1) × TangentialForms R B q :=
  (ExteriorRankOne.exteriorCongr B[X] Ω[B[X]⁄R] (PolynomialCotangent.equiv R B) (q + 1)).trans
    (ExteriorRankOne.equiv B[X] (PolynomialCotangent.CoefficientForms R B) q)

/-- Tangential exterior forms included in the actual polynomial form module. -/
def tangentialInclusion (q : ℕ) :
    TangentialForms R B q →ₗ[B[X]] ⋀[B[X]]^q Ω[B[X]⁄R] :=
  exteriorPower.map q (mapBaseChange R B B[X])

/-- The original `dX` wedged on the left of a tangential form. -/
def normalInclusion (q : ℕ) :
    TangentialForms R B q →ₗ[B[X]] ⋀[B[X]]^(q + 1) Ω[B[X]⁄R] :=
  exteriorPower.alternatingMapLinearEquiv
    (((exteriorPower.ιMulti B[X] (q + 1)).curryLeft (D R B[X] X)).compLinearMap
      (mapBaseChange R B B[X]))

@[simp]
theorem tangentialInclusion_ιMulti (q : ℕ)
    (v : Fin q → PolynomialCotangent.CoefficientForms R B) :
    tangentialInclusion R B q (exteriorPower.ιMulti B[X] q v) =
      exteriorPower.ιMulti B[X] q (fun i => mapBaseChange R B B[X] (v i)) :=
  exteriorPower.map_apply_ιMulti (mapBaseChange R B B[X]) v

@[simp]
theorem normalInclusion_ιMulti (q : ℕ)
    (v : Fin q → PolynomialCotangent.CoefficientForms R B) :
    normalInclusion R B q (exteriorPower.ιMulti B[X] q v) =
      exteriorPower.ιMulti B[X] (q + 1)
        (Fin.cons (D R B[X] X) (fun i => mapBaseChange R B B[X] (v i))) := by
  simp [normalInclusion, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

@[simp]
theorem equiv_tangential_generator (q : ℕ)
    (v : Fin (q + 1) → PolynomialCotangent.CoefficientForms R B) :
    equiv R B q (exteriorPower.ιMulti B[X] (q + 1)
      (fun i => mapBaseChange R B B[X] (v i))) =
      (exteriorPower.ιMulti B[X] (q + 1) v, 0) := by
  rw [equiv, LinearEquiv.trans_apply, ExteriorRankOne.exteriorCongr_ιMulti]
  simp only [PolynomialCotangent.equiv_apply, PolynomialCotangent.toCoordinates_mapBaseChange]
  exact ExteriorRankOne.equiv_tangential_generator B[X]
    (PolynomialCotangent.CoefficientForms R B) q v

@[simp]
theorem equiv_normal_generator (q : ℕ)
    (v : Fin q → PolynomialCotangent.CoefficientForms R B) :
    equiv R B q (exteriorPower.ιMulti B[X] (q + 1)
      (Fin.cons (D R B[X] X) (fun i => mapBaseChange R B B[X] (v i)))) =
      (0, exteriorPower.ιMulti B[X] q v) := by
  rw [equiv, LinearEquiv.trans_apply, ExteriorRankOne.exteriorCongr_ιMulti]
  have h : (fun (i : Fin (q + 1)) => PolynomialCotangent.equiv R B
      ((Fin.cons (D R B[X] X) (fun j => mapBaseChange R B B[X] (v j)) :
        Fin (q + 1) → Ω[B[X]⁄R]) i)) =
      Fin.cons (ExteriorRankOne.normalVector B[X] (PolynomialCotangent.CoefficientForms R B))
        (fun i => (v i, 0)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact PolynomialCotangent.equiv_D_X R B
    · exact PolynomialCotangent.toCoordinates_mapBaseChange R B (v j)
  rw [h]
  exact ExteriorRankOne.equiv_normal_generator B[X]
    (PolynomialCotangent.CoefficientForms R B) q v

@[simp]
theorem equiv_tangentialInclusion (q : ℕ) (a : TangentialForms R B (q + 1)) :
    equiv R B q (tangentialInclusion R B (q + 1) a) = (a, 0) := by
  have h : (equiv R B q).toLinearMap.comp (tangentialInclusion R B (q + 1)) =
      LinearMap.inl B[X] (TangentialForms R B (q + 1)) (TangentialForms R B q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change equiv R B q
      (tangentialInclusion R B (q + 1) (exteriorPower.ιMulti B[X] (q + 1) v)) = _
    rw [tangentialInclusion_ιMulti, equiv_tangential_generator]
    rfl
  exact LinearMap.congr_fun h a

@[simp]
theorem equiv_normalInclusion (q : ℕ) (b : TangentialForms R B q) :
    equiv R B q (normalInclusion R B q b) = (0, b) := by
  have h : (equiv R B q).toLinearMap.comp (normalInclusion R B q) =
      LinearMap.inr B[X] (TangentialForms R B (q + 1)) (TangentialForms R B q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change equiv R B q (normalInclusion R B q (exteriorPower.ιMulti B[X] q v)) = _
    rw [normalInclusion_ιMulti, equiv_normal_generator]
    rfl
  exact LinearMap.congr_fun h b

/-- Reconstructing actual forms uses the original `dX`, in normal-first order. -/
@[simp]
theorem equiv_symm_apply (q : ℕ)
    (a : TangentialForms R B (q + 1)) (b : TangentialForms R B q) :
    (equiv R B q).symm (a, b) =
      tangentialInclusion R B (q + 1) a + normalInclusion R B q b := by
  apply (equiv R B q).injective
  rw [LinearEquiv.apply_symm_apply, map_add, equiv_tangentialInclusion, equiv_normalInclusion]
  simp

/-- Coefficient exact wedges have only a tangential component. -/
theorem equiv_coefficient_exact_wedge (q : ℕ) (b : Fin (q + 1) → B) :
    equiv R B q (exteriorPower.ιMulti B[X] (q + 1) (fun i => D R B[X] (C (b i)))) =
      (exteriorPower.ιMulti B[X] (q + 1) (fun i => (1 : B[X]) ⊗ₜ[B] D R B (b i)), 0) := by
  have h := equiv_tangential_generator R B q (fun i => (1 : B[X]) ⊗ₜ[B] D R B (b i))
  simpa only [mapBaseChange_tmul, map_D, one_smul, Polynomial.algebraMap_eq] using h

/-- A normal-first exact wedge has exactly its indicated tangential coefficient. -/
theorem equiv_normal_exact_wedge (q : ℕ) (b : Fin q → B) :
    equiv R B q (exteriorPower.ιMulti B[X] (q + 1)
      (Fin.cons (D R B[X] X) (fun i => D R B[X] (C (b i))))) =
      (0, exteriorPower.ιMulti B[X] q (fun i => (1 : B[X]) ⊗ₜ[B] D R B (b i))) := by
  have h := equiv_normal_generator R B q (fun i => (1 : B[X]) ⊗ₜ[B] D R B (b i))
  simpa only [mapBaseChange_tmul, map_D, one_smul, Polynomial.algebraMap_eq] using h

/-- Degree zero retains the original polynomial coefficient and has no normal component. -/
def degreeZeroEquiv : (⋀[B[X]]^0 Ω[B[X]⁄R]) ≃ₗ[B[X]] B[X] :=
  exteriorPower.zeroEquiv B[X] Ω[B[X]⁄R]

@[simp]
theorem degreeZeroEquiv_ιMulti (v : Fin 0 → Ω[B[X]⁄R]) :
    degreeZeroEquiv R B (exteriorPower.ιMulti B[X] 0 v) = 1 :=
  exteriorPower.zeroEquiv_ιMulti v

end Projective.PolynomialExterior
