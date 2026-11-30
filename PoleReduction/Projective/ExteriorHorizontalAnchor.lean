import PoleReduction.Projective.ExteriorCoefficientAnchor
import PoleReduction.Projective.ComplementConeForms

/-!
# Recovering horizontal forms from coefficients away from one anchor

For a functional taking one basis vector to one, a horizontal exterior form
is determined by its coefficients on wedges avoiding that vector. The proof
uses the contraction identity on the actual exterior powers.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v w
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- Contraction and exterior multiplication satisfy their actual anticommutator identity. -/
theorem contraction_wedgeLeft_add (e : Ω[A⁄R] →ₗ[A] A) (q : Nat)
    (v : Ω[A⁄R]) (w : Forms R A (q + 1)) :
    contraction R A e (q + 1) (wedgeLeft R A (q + 1) v w) =
      e v • w - wedgeLeft R A q v (contraction R A e q w) := by
  suffices he : (contraction R A e (q + 1)).comp (wedgeLeft R A (q + 1) v) =
      e v • LinearMap.id - (wedgeLeft R A q v).comp (contraction R A e q) from
    LinearMap.congr_fun he w
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro t
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, wedgeLeft_ιMulti]
  rw [contraction_ιMulti, Fin.sum_univ_succ]
  have hzero : (0 : Fin (q + 2)).removeNth (Fin.cons v t : Fin (q + 2) → Ω[A⁄R]) = t := by
    funext k
    rfl
  have hsucc (k : Fin (q + 1)) : k.succ.removeNth (Fin.cons v t : Fin (q + 2) → Ω[A⁄R]) =
      Fin.cons v (k.removeNth t) := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · simp [Fin.removeNth]
    · simp [Fin.removeNth]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, hzero,
    Fin.val_succ, Fin.cons_succ, hsucc, pow_succ, mul_neg_one, neg_smul,
    contraction_ιMulti, map_sum, map_zsmul, map_smul, wedgeLeft_ιMulti,
    sub_eq_add_neg, Finset.sum_neg_distrib]

/-- The degree-zero contraction identity has no lower exterior component. -/
theorem contraction_wedgeLeft_zero (e : Ω[A⁄R] →ₗ[A] A)
    (v : Ω[A⁄R]) (w : Forms R A 0) :
    contraction R A e 0 (wedgeLeft R A 0 v w) = e v • w := by
  suffices he : (contraction R A e 0).comp (wedgeLeft R A 0 v) =
      e v • LinearMap.id from LinearMap.congr_fun he w
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro t
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, wedgeLeft_ιMulti]
  rw [contraction_ιMulti, Fin.sum_univ_one]
  have ht : (0 : Fin 1).removeNth (Fin.cons v t : Fin 1 → Ω[A⁄R]) = t := by
    funext k
    exact Fin.elim0 k
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, ht]

variable {sigma : Type w} [Finite sigma] [LinearOrder sigma]

omit [Finite sigma] in
/-- A basis wedge containing the anchor vanishes after a second exterior multiplication by it. -/
theorem wedgeLeft_exteriorBasis_of_mem (b : Module.Basis sigma A Ω[A⁄R])
    (q : Nat) (i : sigma) (s : Set.powersetCard sigma q) (hi : i ∈ s.val) :
    wedgeLeft R A q (b i) (b.exteriorPower q s) = 0 := by
  obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeLeft_ιMulti]
  apply (exteriorPower.ιMulti A (q + 1)).map_eq_zero_of_eq _ (i := 0) (j := k.succ)
  · simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, hk]
  · exact (Fin.succ_ne_zero k).symm

/-- If every off-anchor coefficient is zero, exterior multiplication by the anchor is zero. -/
theorem wedgeLeft_eq_zero_of_coefficients (b : Module.Basis sigma A Ω[A⁄R])
    (q : Nat) (i : sigma) (w : Forms R A q)
    (hw : ∀ s : Set.powersetCard sigma q, i ∉ s.val → (b.exteriorPower q).repr w s = 0) :
    wedgeLeft R A q (b i) w = 0 := by
  classical
  let := Fintype.ofFinite sigma
  rw [← (b.exteriorPower q).sum_repr w, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : i ∈ s.val
  · rw [map_smul, wedgeLeft_exteriorBasis_of_mem R A b q i s hs, smul_zero]
  · rw [hw s hs, zero_smul, map_zero]

/-- A horizontal form with zero off-anchor coefficients is zero. -/
theorem horizontal_eq_zero_of_coefficients (b : Module.Basis sigma A Ω[A⁄R])
    (e : Ω[A⁄R] →ₗ[A] A) (q : Nat) (i : sigma) (hi : e (b i) = 1)
    (w : Forms R A (q + 1)) (he : contraction R A e q w = 0)
    (hw : ∀ s : Set.powersetCard sigma (q + 1), i ∉ s.val →
      (b.exteriorPower (q + 1)).repr w s = 0) : w = 0 := by
  have h := contraction_wedgeLeft_add R A e q (b i) w
  rw [wedgeLeft_eq_zero_of_coefficients R A b (q + 1) i w hw,
    map_zero, hi, one_smul, he, map_zero, sub_zero] at h
  exact h.symm

/-- Equality of off-anchor coefficients detects equality of actual horizontal forms. -/
theorem horizontal_ext_of_coefficients (b : Module.Basis sigma A Ω[A⁄R])
    (e : Ω[A⁄R] →ₗ[A] A) (q : Nat) (i : sigma) (hi : e (b i) = 1)
    (x y : Forms R A (q + 1)) (hx : contraction R A e q x = 0)
    (hy : contraction R A e q y = 0)
    (hxy : ∀ s : Set.powersetCard sigma (q + 1), i ∉ s.val →
      (b.exteriorPower (q + 1)).repr x s = (b.exteriorPower (q + 1)).repr y s) : x = y := by
  apply sub_eq_zero.mp
  apply horizontal_eq_zero_of_coefficients R A b e q i hi (x - y)
  · rw [map_sub, hx, hy, sub_self]
  · intro s hs
    simp only [map_sub, Finsupp.sub_apply, hxy s hs, sub_self]

end Projective.DifferentialForms
