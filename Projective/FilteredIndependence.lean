import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Finset.Max

/-! # Independence from leading graded classes

A finite relation has a largest level with nonzero coefficients. A linear
map which kills all lower levels detects that leading relation. This gives
independence from independent leading classes. The second theorem derives
the detecting maps from actual numerator maps, raising maps, and containment
of their kernels in the kernels of the graded quotient maps.
-/

noncomputable section
open scoped BigOperators

namespace Projective

section LeadingMaps

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {Q : ℕ → Type*} [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]

/-- Independent leading classes, detected by maps killing all lower levels,
give an independent family. The family and its levels need not be finite. -/
theorem linearIndependent_of_leading_maps (v : ι → V) (level : ι → ℕ)
    (q : ∀ j, V →ₗ[R] Q j)
    (hlower : ∀ j i, level i < j → q j (v i) = 0)
    (hlevel : ∀ j, LinearIndepOn R (fun i => q j (v i)) {i | level i = j}) :
    LinearIndependent R v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hsum i hi
  by_contra hci
  let t := s.filter (fun i => c i ≠ 0)
  have htn : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨a, ha, hmax⟩ := t.exists_max_image level htn
  let top := t.filter (fun i => level i = level a)
  have htop : ∀ i ∈ top, level i = level a := fun i hi => (Finset.mem_filter.mp hi).2
  have htopsub : top ⊆ s := fun i hi =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hdetected : ∑ j ∈ top, c j • q (level a) (v j) = 0 := by
    calc
      _ = ∑ j ∈ s, c j • q (level a) (v j) := by
        apply Finset.sum_subset htopsub
        intro j hj hjtop
        by_cases hcj : c j = 0
        · rw [hcj, zero_smul]
        · have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hj, hcj⟩
          have hne : level j ≠ level a := fun h =>
            hjtop (Finset.mem_filter.mpr ⟨hjt, h⟩)
          rw [hlower (level a) j (lt_of_le_of_ne (hmax j hjt) hne), smul_zero]
      _ = q (level a) (∑ j ∈ s, c j • v j) := by simp only [map_sum, map_smul]
      _ = 0 := by rw [hsum, map_zero]
  have hazero := (linearIndepOn_iff'.mp (hlevel (level a))) top c
    (fun i hi => htop i hi) hdetected a (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  exact (Finset.mem_filter.mp ha).2 hazero

end LeadingMaps

section Factorization

variable {K E V Q : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q]

/-- A quotient invariant of numerator classes extends to a linear detecting
map on the ambient vector space whenever it kills the numerator kernel. -/
theorem exists_linear_factor_of_kernel_le (C : E →ₗ[K] V) (q : E →ₗ[K] Q)
    (hker : LinearMap.ker C ≤ LinearMap.ker q) :
    ∃ rho : V →ₗ[K] Q, rho.comp C = q := by
  let f : LinearMap.range C →ₗ[K] Q :=
    ((LinearMap.ker C).liftQ q hker).comp C.quotKerEquivRange.symm.toLinearMap
  obtain ⟨rho, hrho⟩ := f.exists_extend
  refine ⟨rho, ?_⟩
  ext x
  have hx : C x ∈ LinearMap.range C := ⟨x, rfl⟩
  calc
    rho (C x) = f ⟨C x, hx⟩ := LinearMap.congr_fun hrho ⟨C x, hx⟩
    _ = q x := by
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivRange_symm_apply_image]
      rfl

end Factorization

section NumeratorMaps

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {E Q : ℕ → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module K (E j)]
  [∀ j, AddCommGroup (Q j)] [∀ j, Module K (Q j)]
variable {ι : ℕ → Type*}

/-- Raising numerator degree preserves the class and kills its next graded
quotient. Kernel control and independent graded classes then prove full
independence across all pole orders. No independence conclusion is assumed. -/
theorem sigma_linearIndependent_of_kernel_control
    (C : ∀ j, E j →ₗ[K] V) (q : ∀ j, E j →ₗ[K] Q j)
    (raise : ∀ j, E j →ₗ[K] E (j + 1))
    (hraise : ∀ j, (C (j + 1)).comp (raise j) = C j)
    (hquot : ∀ j, (q (j + 1)).comp (raise j) = 0)
    (hker : ∀ j, LinearMap.ker (C j) ≤ LinearMap.ker (q j))
    (b : ∀ j, ι j → E j)
    (hli : ∀ j, LinearIndependent K (fun i => q j (b j i))) :
    LinearIndependent K (fun i : Σ j, ι j => C i.1 (b i.1 i.2)) := by
  classical
  choose rho hrho using fun j => exists_linear_factor_of_kernel_le (C j) (q j) (hker j)
  have hmono : Monotone (fun j => LinearMap.range (C j)) := by
    apply monotone_nat_of_le_succ
    intro j x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨raise j y, LinearMap.congr_fun (hraise j) y⟩
  apply linearIndependent_of_leading_maps _ Sigma.fst rho
  · intro j i hij
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y, hy⟩ := hmono (Nat.le_of_lt_succ hij)
        (show C i.1 (b i.1 i.2) ∈ LinearMap.range (C i.1) from ⟨b i.1 i.2, rfl⟩)
      calc
        rho (j + 1) (C i.1 (b i.1 i.2)) = rho (j + 1) (C j y) := congrArg _ hy.symm
        _ = rho (j + 1) (C (j + 1) (raise j y)) :=
          congrArg (rho (j + 1)) (LinearMap.congr_fun (hraise j) y).symm
        _ = q (j + 1) (raise j y) := LinearMap.congr_fun (hrho (j + 1)) _
        _ = 0 := LinearMap.congr_fun (hquot j) y
  · intro j
    have he : {i : Σ j, ι j | i.1 = j} = Set.range (Sigma.mk j) := by
      ext i
      rcases i with ⟨l, i⟩
      constructor
      · intro h
        change l = j at h
        subst l
        exact ⟨i, rfl⟩
      · rintro ⟨i', hi'⟩
        exact (congrArg Sigma.fst hi').symm
    have hinj : Function.Injective (Sigma.mk j : ι j → Σ j, ι j) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [he, linearIndepOn_range_iff hinj]
    have hf : (fun i => rho j (C j (b j i))) = fun i => q j (b j i) :=
      funext (fun i => LinearMap.congr_fun (hrho j) (b j i))
    change LinearIndependent K (fun i => rho j (C j (b j i)))
    rw [hf]
    exact hli j

end NumeratorMaps

end Projective
