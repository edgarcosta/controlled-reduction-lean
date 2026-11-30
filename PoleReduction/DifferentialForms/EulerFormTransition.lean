import PoleReduction.DifferentialForms.LocalizedDeRhamEquiv
import PoleReduction.DifferentialForms.EulerChartReduction

/-! # Euler forms under a change of projective normalization

The proof is alternating multilinear algebra over an arbitrary commutative
ring. It does not divide by the dimension or by 2.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v

section ColumnOperation

variable {A M N ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Finite ι]

/-- Adding multiples of one fixed column to the other columns preserves an alternating map. -/
theorem alternatingMap_add_column (F : M [⋀^ι]→ₗ[A] N) (v : ι → M)
    (c : ι → A) (j : ι) (hc : c j = 0) :
    F (fun i => v i + c i • v j) = F v := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have h (s : Finset ι) (hj : j ∉ s) :
      F (fun i => if i ∈ s then v i + c i • v j else v i) = F v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      have hji : j ≠ i := fun hji => hj (hji ▸ Finset.mem_insert_self i s)
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      let w : ι → M := fun l => if l ∈ s then v l + c l • v j else v l
      have hiw : w i = v i := by simp [w, his]
      have hjw : w j = v j := by simp [w, hjs]
      have hw : (fun l => if l ∈ insert i s then v l + c l • v j else v l) =
          Function.update w i (v i + c i • v j) := by
        funext l
        by_cases hli : l = i
        · subst l; simp
        · simp [w, hli]
      rw [hw, F.map_update_add, F.map_update_smul, ← hiw, Function.update_eq_self,
        ← hjw, F.map_update_self w hji.symm, smul_zero, add_zero]
      exact ih hjs
  have he : (fun i => if i ∈ Finset.univ.erase j then v i + c i • v j else v i) =
      (fun i => v i + c i • v j) := by
    funext i
    by_cases hij : i = j
    · subst i; simp [hc]
    · simp [hij]
  simpa only [he] using h (Finset.univ.erase j) (Finset.notMem_erase j _)

end ColumnOperation

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- Euler's alternating form, evaluated on values and their differentials. -/
def coordinateEulerForm {q : ℕ} (t : Fin (q + 1) → A) : Forms R A q :=
  ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
    (t i • exteriorPower.ιMulti A q (fun j => D R A (i.removeNth t j)))

/-- The same construction as an alternating map on value-differential pairs. -/
def eulerAlternating (q : ℕ) :
    (A × Ω[A⁄R]) [⋀^Fin (q + 1)]→ₗ[A] Forms R A q :=
  AlternatingMap.alternatizeUncurryFin
    ((LinearMap.fst A A Ω[A⁄R]).smulRight
      ((exteriorPower.ιMulti A q).compLinearMap (LinearMap.snd A A Ω[A⁄R])))

theorem eulerAlternating_apply {q : ℕ} (v : Fin (q + 1) → A × Ω[A⁄R]) :
    eulerAlternating R A q v =
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((v i).1 • exteriorPower.ιMulti A q (fun j => (v (i.succAbove j)).2)) := by
  simp [eulerAlternating, AlternatingMap.alternatizeUncurryFin_apply,
    AlternatingMap.compLinearMap_apply, Fin.removeNth]

theorem coordinateEulerForm_eq {q : ℕ} (t : Fin (q + 1) → A) :
    coordinateEulerForm R A t = eulerAlternating R A q (fun i => (t i, D R A (t i))) := by
  rw [coordinateEulerForm, eulerAlternating_apply]
  rfl

/-- A normalized coordinate singles out the oriented affine volume. -/
theorem coordinateEulerForm_of_eq_one {q : ℕ} (t : Fin (q + 1) → A)
    (j : Fin (q + 1)) (hj : t j = 1) :
    coordinateEulerForm R A t = (-1 : ℤ) ^ (j : ℕ) •
      exteriorPower.ιMulti A q (fun l => D R A (j.removeNth t l)) := by
  rw [coordinateEulerForm, Finset.sum_eq_single j]
  · rw [hj, one_smul]
  · intro i _ hij
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij.symm
    have hz : exteriorPower.ιMulti A q (fun a => D R A (i.removeNth t a)) = 0 := by
      apply AlternatingMap.map_coord_zero _ l
      simp only [Fin.removeNth, hl, hj, Derivation.map_one_eq_zero]
    rw [hz, smul_zero, smul_zero]
  · simp

/-- Rescaling normalized homogeneous coordinates multiplies the Euler form by s^(q+1). -/
theorem coordinateEulerForm_scale {q : ℕ} (t : Fin (q + 1) → A)
    (j : Fin (q + 1)) (hj : t j = 1) (s : A) :
    coordinateEulerForm R A (fun l => s * t l) = s ^ (q + 1) • coordinateEulerForm R A t := by
  classical
  let v : Fin (q + 1) → A × Ω[A⁄R] := fun l =>
    if l = j then (s, D R A s) else (0, s • D R A (t l))
  let c : Fin (q + 1) → A := fun l => if l = j then 0 else t l
  have hc : c j = 0 := by simp [c]
  have he : (fun l => (s * t l, D R A (s * t l))) =
      (fun l => v l + c l • v j) := by
    funext l
    by_cases hlj : l = j
    · subst l; simp [v, c, hj]
    · apply Prod.ext
      · simp [v, c, hlj, mul_comm]
      · simp [v, c, hlj, Derivation.leibniz, add_comm]
  rw [coordinateEulerForm_eq, he, alternatingMap_add_column _ _ _ j hc,
    eulerAlternating_apply, Finset.sum_eq_single j]
  · have hv : (fun l => (v (j.succAbove l)).2) =
        (fun l => s • D R A (j.removeNth t l)) := by
      funext l
      simp [v, Fin.succAbove_ne, Fin.removeNth]
    rw [hv]
    have hvj : (v j).1 = s := by simp [v]
    rw [hvj]
    rw [AlternatingMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [coordinateEulerForm_of_eq_one R A t j hj, smul_smul,
      ← pow_succ', smul_comm ((-1 : ℤ) ^ (j : ℕ))]
  · intro i _ hij
    simp [v, hij]
  · simp

/-- Euler forms commute with the actual pullback on Kaehler exterior powers. -/
theorem formMapOfHom_coordinateEulerForm {B : Type v} [CommRing B] [Algebra R B]
    (h : A →ₐ[R] B) {q : ℕ} (t : Fin (q + 1) → A) :
    formMapOfHom R A B h q (coordinateEulerForm R A t) =
      coordinateEulerForm R B (fun i => h (t i)) := by
  simp only [coordinateEulerForm, map_sum, map_zsmul, formMapOfHom_smul,
    formMapOfHom_exact_wedge, Fin.removeNth]

/-- Coefficients and oriented forms with compensating transition factors give the same pullback. -/
theorem formMapOfHom_signed_smul_eq {B C : Type v} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (h : A →ₐ[R] C) (g : B →ₐ[R] C)
    {q : ℕ} (a : A) (b : B) (s : C) (z w : ℤ)
    (α : Forms R A q) (β : Forms R B q)
    (hform : formMapOfHom R A C h q (z • α) =
      s • formMapOfHom R B C g q (w • β))
    (hcoeff : h a * s = g b) :
    formMapOfHom R A C h q (z • (a • α)) =
      formMapOfHom R B C g q (w • (b • β)) := by
  rw [smul_comm z a, smul_comm w b, formMapOfHom_smul, formMapOfHom_smul,
    hform, smul_smul, hcoeff]

end Projective.DifferentialForms
