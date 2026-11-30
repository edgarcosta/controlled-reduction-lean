import PoleReduction.DifferentialForms.Koszul

/-! # The degree-zero augmentation of the Koszul complex -/

noncomputable section
open scoped Pointwise

namespace Projective.Koszul

universe u v
variable {R : Type u} [CommRing R]

/-- Include the coefficient module in exterior degree zero. -/
def includeZero (M : ModuleCat.{v} R) : (n : ℕ) → M →ₗ[R] term M n
  | 0 => LinearMap.id
  | n + 1 => (includeZero M n).prod 0

/-- Take the coefficient of the empty exterior monomial. -/
def projectZero (M : ModuleCat.{v} R) : (n : ℕ) → term M n →ₗ[R] M
  | 0 => LinearMap.id
  | n + 1 => (projectZero M n).comp (LinearMap.fst R _ _)

@[simp]
theorem projectZero_includeZero (M : ModuleCat.{v} R) (n : ℕ) (m : M) :
    projectZero M n (includeZero M n m) = m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem includeZero_mem (M : ModuleCat.{v} R) (n : ℕ) (m : M) :
    includeZero M n m ∈ degree M n 0 := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih => exact ⟨ih, Submodule.zero_mem _⟩

theorem includeZero_projectZero (M : ModuleCat.{v} R) (n : ℕ)
    (z : term M n) (hz : z ∈ degree M n 0) :
    includeZero M n (projectZero M n z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (ih z.1 hz.1)
      (eq_zero_of_degree_neg M n (0 - 1) z.2 hz.2 (by decide)).symm

@[simp]
theorem differential_includeZero (M : ModuleCat.{v} R) (xs : List R) (m : M) :
    differential M xs (includeZero M xs.length m) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (differential M xs (includeZero M xs.length m) + x • 0,
      -differential M xs 0) = (0, 0)
    simp only [ih, smul_zero, add_zero, map_zero, neg_zero]

/-- Exterior degree zero is canonically the coefficient module. -/
def degreeZeroEquiv (M : ModuleCat.{v} R) (n : ℕ) : degree M n 0 ≃ₗ[R] M where
  toFun z := projectZero M n z
  invFun m := ⟨includeZero M n m, includeZero_mem M n m⟩
  left_inv z := Subtype.ext (includeZero_projectZero M n z z.property)
  right_inv m := projectZero_includeZero M n m
  map_add' a b := map_add (projectZero M n) a.val b.val
  map_smul' a b := map_smul (projectZero M n) a b.val

theorem projectZero_differential_mem (M : ModuleCat.{v} R) (xs : List R)
    (z : term M xs.length) :
    projectZero M xs.length (differential M xs z) ∈
      Ideal.ofList xs • (⊤ : Submodule R M) := by
  induction xs with
  | nil => exact Submodule.zero_mem _
  | cons x xs ih =>
    change projectZero M xs.length (differential M xs z.1 + x • z.2) ∈ _
    rw [map_add, map_smul, Ideal.ofList_cons_smul]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_right (ih z.1)
    · apply Submodule.mem_sup_left
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨projectZero M xs.length z.2, Submodule.mem_top, rfl⟩

/-- Boundaries in degree zero are exactly IM. -/
theorem range_degreeZero_dAt (M : ModuleCat.{v} R) (xs : List R) :
    LinearMap.range ((degreeZeroEquiv M xs.length).toLinearMap.comp (dAt M xs 0)) =
      Ideal.ofList xs • (⊤ : Submodule R M) := by
  apply le_antisymm
  · rintro m ⟨z, rfl⟩
    exact projectZero_differential_mem M xs z
  · apply Submodule.smul_le.mpr
    intro r hr m _
    obtain ⟨h⟩ := nullHomotopy_of_mem_ideal M xs r hr
    let z := includeZero M xs.length m
    have hz := includeZero_mem M xs.length m
    have hy : h.hom z ∈ degree M xs.length 1 := by
      simpa using h.homogeneous 0 z hz
    refine ⟨⟨h.hom z, hy⟩, ?_⟩
    change projectZero M xs.length (differential M xs (h.hom z)) = r • m
    have hd : differential M xs (h.hom z) = r • z := by
      simpa only [z, differential_includeZero, map_zero, add_zero] using h.identity z
    rw [hd, map_smul]
    exact congrArg (r • ·) (projectZero_includeZero M xs.length m)

/-- The augmentation to the coefficient module modulo the generated ideal. -/
def augmentation (M : ModuleCat.{v} R) (xs : List R) :
    degree M xs.length 0 →ₗ[R] M ⧸ (Ideal.ofList xs • (⊤ : Submodule R M)) :=
  (Ideal.ofList xs • (⊤ : Submodule R M)).mkQ.comp
    (degreeZeroEquiv M xs.length).toLinearMap

theorem augmentation_surjective (M : ModuleCat.{v} R) (xs : List R) :
    Function.Surjective (augmentation M xs) :=
  (Submodule.mkQ_surjective _).comp (degreeZeroEquiv M xs.length).surjective

/-- The augmented Koszul sequence is exact at degree zero without any regularity
or coordinate-power hypothesis. -/
theorem augmentation_exact (M : ModuleCat.{v} R) (xs : List R) :
    Function.Exact (dAt M xs 0) (augmentation M xs) := by
  intro z
  constructor
  · intro hz
    have hzmem : degreeZeroEquiv M xs.length z ∈ Ideal.ofList xs • (⊤ : Submodule R M) :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    rw [← range_degreeZero_dAt] at hzmem
    obtain ⟨y, hy⟩ := hzmem
    exact ⟨y, (degreeZeroEquiv M xs.length).injective hy⟩
  · rintro ⟨y, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact projectZero_differential_mem M xs y

end Projective.Koszul
