import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Prod

/-!
# Exterior powers after adjoining one free normal direction

The positive exterior powers of `M × R` split into a tangential part and
a normal-first part.  The normal coefficient is a signed contraction.
The proof uses spanning wedges and alternating universal properties, so
neither freeness of `M` nor division by any integer is required.
-/

noncomputable section

open scoped BigOperators

namespace Projective.ExteriorRankOne

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Exterior powers transport a genuine linear equivalence in every degree. -/
def exteriorCongr {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (q : ℕ) :
    (⋀[R]^q M) ≃ₗ[R] ⋀[R]^q N :=
  LinearEquiv.ofLinearMap (exteriorPower.map q e.toLinearMap)
    (exteriorPower.map q e.symm.toLinearMap)
    (by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp [Function.comp_def])
    (by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp [Function.comp_def])

@[simp]
theorem exteriorCongr_ιMulti {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (q : ℕ) (v : Fin q → M) :
    exteriorCongr R M e q (exteriorPower.ιMulti R q v) =
      exteriorPower.ιMulti R q (fun i => e (v i)) :=
  exteriorPower.map_apply_ιMulti e.toLinearMap v

/-- The distinguished generator of the added free direction. -/
def normalVector : M × R := (0, 1)

/-- Exterior projection onto the tangential module. -/
def tangentialProjection (q : ℕ) : (⋀[R]^q (M × R)) →ₗ[R] ⋀[R]^q M :=
  exteriorPower.map q (LinearMap.fst R M R)

/-- Exterior inclusion of tangential forms. -/
def tangentialInclusion (q : ℕ) : (⋀[R]^q M) →ₗ[R] ⋀[R]^q (M × R) :=
  exteriorPower.map q (LinearMap.inl R M R)

/-- Wedge the distinguished normal vector on the left of a tangential form. -/
def normalInclusion (q : ℕ) : (⋀[R]^q M) →ₗ[R] ⋀[R]^(q + 1) (M × R) :=
  exteriorPower.alternatingMapLinearEquiv
    (((exteriorPower.ιMulti R (q + 1)).curryLeft (normalVector R M)).compLinearMap
      (LinearMap.inl R M R))

/-- The signed normal coefficient, with the normal vector placed first. -/
def normalProjection (q : ℕ) : (⋀[R]^(q + 1) (M × R)) →ₗ[R] ⋀[R]^q M :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.alternatizeUncurryFin
      ((LinearMap.snd R M R).smulRight
        ((exteriorPower.ιMulti R q).compLinearMap (LinearMap.fst R M R))))

@[simp]
theorem tangentialInclusion_ιMulti (q : ℕ) (v : Fin q → M) :
    tangentialInclusion R M q (exteriorPower.ιMulti R q v) =
      exteriorPower.ιMulti R q (fun i => (v i, 0)) := by
  rw [tangentialInclusion, exteriorPower.map_apply_ιMulti]
  rfl

@[simp]
theorem normalInclusion_ιMulti (q : ℕ) (v : Fin q → M) :
    normalInclusion R M q (exteriorPower.ιMulti R q v) =
      exteriorPower.ιMulti R (q + 1) (Fin.cons (normalVector R M) (fun i => (v i, 0))) := by
  simp [normalInclusion, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

theorem normalProjection_ιMulti (q : ℕ) (v : Fin (q + 1) → M × R) :
    normalProjection R M q (exteriorPower.ιMulti R (q + 1) v) =
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((v i).2 • exteriorPower.ιMulti R q (fun j => (i.removeNth v j).1)) := by
  simp [normalProjection, AlternatingMap.alternatizeUncurryFin_apply]

/-- Tangential and normal-first exterior coordinates. -/
def toCoordinates (q : ℕ) :
    (⋀[R]^(q + 1) (M × R)) →ₗ[R] (⋀[R]^(q + 1) M) × (⋀[R]^q M) :=
  (tangentialProjection R M (q + 1)).prod (normalProjection R M q)

/-- Reassembly as a tangential form plus the normal vector wedged on the left. -/
def fromCoordinates (q : ℕ) :
    (⋀[R]^(q + 1) M) × (⋀[R]^q M) →ₗ[R] ⋀[R]^(q + 1) (M × R) :=
  (tangentialInclusion R M (q + 1)).coprod (normalInclusion R M q)

@[simp]
theorem fromCoordinates_apply (q : ℕ) (a : ⋀[R]^(q + 1) M) (b : ⋀[R]^q M) :
    fromCoordinates R M q (a, b) =
      tangentialInclusion R M (q + 1) a + normalInclusion R M q b := rfl

@[simp]
theorem toCoordinates_tangential_generator (q : ℕ) (v : Fin (q + 1) → M) :
    toCoordinates R M q (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0))) =
      (exteriorPower.ιMulti R (q + 1) v, 0) := by
  apply Prod.ext
  · change exteriorPower.map (q + 1) (LinearMap.fst R M R)
      (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0))) = _
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  · change normalProjection R M q
      (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0))) = 0
    simp [normalProjection_ιMulti]

@[simp]
theorem toCoordinates_normal_generator (q : ℕ) (v : Fin q → M) :
    toCoordinates R M q (exteriorPower.ιMulti R (q + 1)
      (Fin.cons (normalVector R M) (fun i => (v i, 0)))) =
      (0, exteriorPower.ιMulti R q v) := by
  apply Prod.ext
  · change exteriorPower.map (q + 1) (LinearMap.fst R M R)
      (exteriorPower.ιMulti R (q + 1)
        (Fin.cons (normalVector R M) (fun i => (v i, 0)))) = 0
    rw [exteriorPower.map_apply_ιMulti]
    exact (exteriorPower.ιMulti R (q + 1)).map_coord_zero 0 rfl
  · change normalProjection R M q (exteriorPower.ιMulti R (q + 1)
      (Fin.cons (normalVector R M) (fun i => (v i, 0)))) = _
    simp [normalProjection_ιMulti, Fin.sum_univ_succ, normalVector, Fin.removeNth]

@[simp]
theorem toCoordinates_tangentialInclusion (q : ℕ) (a : ⋀[R]^(q + 1) M) :
    toCoordinates R M q (tangentialInclusion R M (q + 1) a) = (a, 0) := by
  have h : (toCoordinates R M q).comp (tangentialInclusion R M (q + 1)) =
      LinearMap.inl R (⋀[R]^(q + 1) M) (⋀[R]^q M) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change toCoordinates R M q
      (tangentialInclusion R M (q + 1) (exteriorPower.ιMulti R (q + 1) v)) = _
    rw [tangentialInclusion_ιMulti, toCoordinates_tangential_generator]
    rfl
  exact LinearMap.congr_fun h a

@[simp]
theorem toCoordinates_normalInclusion (q : ℕ) (b : ⋀[R]^q M) :
    toCoordinates R M q (normalInclusion R M q b) = (0, b) := by
  have h : (toCoordinates R M q).comp (normalInclusion R M q) =
      LinearMap.inr R (⋀[R]^(q + 1) M) (⋀[R]^q M) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change toCoordinates R M q
      (normalInclusion R M q (exteriorPower.ιMulti R q v)) = _
    rw [normalInclusion_ιMulti, toCoordinates_normal_generator]
    rfl
  exact LinearMap.congr_fun h b

private theorem span_tangential_normal :
    Submodule.span R (Set.range (LinearMap.inl R M R) ∪ {normalVector R M}) = ⊤ := by
  apply top_unique
  intro v _
  have ha := Submodule.subset_span (R := R)
    (s := Set.range (LinearMap.inl R M R) ∪ {normalVector R M}) (Or.inl ⟨v.1, rfl⟩)
  have hb := Submodule.smul_mem
    (Submodule.span R (Set.range (LinearMap.inl R M R) ∪ {normalVector R M})) v.2
    (Submodule.subset_span (Or.inr (Set.mem_singleton (normalVector R M))))
  convert Submodule.add_mem _ ha hb using 1
  simp [normalVector]

/-- To compare exterior maps it suffices to check tangential wedges and wedges
with exactly one distinguished normal vector placed first. -/
theorem linearMap_ext_tangential_normal {N : Type*} [AddCommGroup N] [Module R N]
    (q : ℕ) (F G : (⋀[R]^(q + 1) (M × R)) →ₗ[R] N)
    (ht : ∀ v : Fin (q + 1) → M,
      F (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0))) =
        G (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0))))
    (hn : ∀ v : Fin q → M,
      F (exteriorPower.ιMulti R (q + 1)
        (Fin.cons (normalVector R M) (fun i => (v i, 0)))) =
      G (exteriorPower.ιMulti R (q + 1)
        (Fin.cons (normalVector R M) (fun i => (v i, 0))))) : F = G := by
  classical
  apply (Submodule.linearMap_eq_iff_of_span_eq_top F G
    (exteriorPower.ιMulti_span_of_span R (q + 1) (M × R)
      (span_tangential_normal R M))).mpr
  rintro ⟨_, v, hv, rfl⟩
  change F (exteriorPower.ιMulti R (q + 1) v) = G (exteriorPower.ιMulti R (q + 1) v)
  have hv' (i : Fin (q + 1)) :
      v i ∈ Set.range (LinearMap.inl R M R) ∪ {normalVector R M} := hv ⟨i, rfl⟩
  by_cases hex : ∃ i, v i = normalVector R M
  · obtain ⟨i, hi⟩ := hex
    by_cases hdup : ∃ j, j ≠ i ∧ v j = normalVector R M
    · obtain ⟨j, hji, hj⟩ := hdup
      rw [(exteriorPower.ιMulti R (q + 1)).map_eq_zero_of_eq v
        (hi.trans hj.symm) hji.symm, map_zero, map_zero]
    · let u : Fin q → M := fun j => (i.removeNth v j).1
      have hrest (j : Fin q) : i.removeNth v j = (u j, 0) := by
        rcases hv' (i.succAbove j) with ⟨a, ha⟩ | hn'
        · change v (i.succAbove j) = ((v (i.succAbove j)).1, 0)
          rw [← ha]
          rfl
        · exact (hdup ⟨i.succAbove j, Fin.succAbove_ne i j, hn'⟩).elim
      have he : v = i.insertNth (normalVector R M) (fun j => (u j, 0)) := by
        calc
          v = i.insertNth (v i) (i.removeNth v) := (Fin.insertNth_self_removeNth i v).symm
          _ = _ := by rw [hi]; congr 1; funext j; exact hrest j
      rw [he, AlternatingMap.map_insertNth, map_zsmul, map_zsmul]
      exact congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) (hn u)
  · have he (i : Fin (q + 1)) : v i = ((v i).1, 0) := by
      rcases hv' i with ⟨a, ha⟩ | hn'
      · rw [← ha]
        rfl
      · exact (hex ⟨i, hn'⟩).elim
    have he' : v = fun i => ((v i).1, 0) := funext he
    conv_lhs => rw [he']
    conv_rhs => rw [he']
    exact ht (fun i => (v i).1)

theorem fromCoordinates_toCoordinates (q : ℕ) (w : ⋀[R]^(q + 1) (M × R)) :
    fromCoordinates R M q (toCoordinates R M q w) = w := by
  have h : (fromCoordinates R M q).comp (toCoordinates R M q) = LinearMap.id := by
    apply linearMap_ext_tangential_normal R M q
    · intro v
      change fromCoordinates R M q (toCoordinates R M q
        (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0)))) = _
      rw [toCoordinates_tangential_generator, fromCoordinates_apply,
        map_zero, add_zero, tangentialInclusion_ιMulti]
      rfl
    · intro v
      change fromCoordinates R M q (toCoordinates R M q
        (exteriorPower.ιMulti R (q + 1)
          (Fin.cons (normalVector R M) (fun i => (v i, 0))))) = _
      rw [toCoordinates_normal_generator, fromCoordinates_apply,
        map_zero, zero_add, normalInclusion_ιMulti]
      rfl
  exact LinearMap.congr_fun h w

theorem toCoordinates_fromCoordinates (q : ℕ)
    (v : (⋀[R]^(q + 1) M) × (⋀[R]^q M)) :
    toCoordinates R M q (fromCoordinates R M q v) = v := by
  rcases v with ⟨a, b⟩
  rw [fromCoordinates_apply, map_add, toCoordinates_tangentialInclusion,
    toCoordinates_normalInclusion]
  simp

/-- Exterior splitting after adjoining one free direction, with that normal
direction placed first in the second summand. -/
def equiv (q : ℕ) :
    (⋀[R]^(q + 1) (M × R)) ≃ₗ[R] (⋀[R]^(q + 1) M) × (⋀[R]^q M) where
  __ := toCoordinates R M q
  invFun := fromCoordinates R M q
  left_inv := fromCoordinates_toCoordinates R M q
  right_inv := toCoordinates_fromCoordinates R M q

/-- The explicit signed coefficient formula on an arbitrary wedge. -/
theorem equiv_ιMulti (q : ℕ) (v : Fin (q + 1) → M × R) :
    equiv R M q (exteriorPower.ιMulti R (q + 1) v) =
      (exteriorPower.ιMulti R (q + 1) (fun i => (v i).1),
        ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
          ((v i).2 • exteriorPower.ιMulti R q (fun j => (i.removeNth v j).1))) := by
  apply Prod.ext
  · exact exteriorPower.map_apply_ιMulti (LinearMap.fst R M R) v
  · exact normalProjection_ιMulti R M q v

@[simp]
theorem equiv_tangential_generator (q : ℕ) (v : Fin (q + 1) → M) :
    equiv R M q (exteriorPower.ιMulti R (q + 1) (fun i => (v i, 0))) =
      (exteriorPower.ιMulti R (q + 1) v, 0) :=
  toCoordinates_tangential_generator R M q v

@[simp]
theorem equiv_normal_generator (q : ℕ) (v : Fin q → M) :
    equiv R M q (exteriorPower.ιMulti R (q + 1)
      (Fin.cons (normalVector R M) (fun i => (v i, 0)))) =
      (0, exteriorPower.ιMulti R q v) :=
  toCoordinates_normal_generator R M q v

@[simp]
theorem equiv_tangentialInclusion (q : ℕ) (a : ⋀[R]^(q + 1) M) :
    equiv R M q (tangentialInclusion R M (q + 1) a) = (a, 0) :=
  toCoordinates_tangentialInclusion R M q a

@[simp]
theorem equiv_normalInclusion (q : ℕ) (b : ⋀[R]^q M) :
    equiv R M q (normalInclusion R M q b) = (0, b) :=
  toCoordinates_normalInclusion R M q b

@[simp]
theorem equiv_symm_apply (q : ℕ) (a : ⋀[R]^(q + 1) M) (b : ⋀[R]^q M) :
    (equiv R M q).symm (a, b) =
      tangentialInclusion R M (q + 1) a + normalInclusion R M q b := rfl

/-- Degree zero contains only the scalar component. -/
def degreeZeroEquiv : (⋀[R]^0 (M × R)) ≃ₗ[R] R :=
  exteriorPower.zeroEquiv R (M × R)

@[simp]
theorem degreeZeroEquiv_ιMulti (v : Fin 0 → M × R) :
    degreeZeroEquiv R M (exteriorPower.ιMulti R 0 v) = 1 :=
  exteriorPower.zeroEquiv_ιMulti (R := R) (M := M × R) v

end Projective.ExteriorRankOne
