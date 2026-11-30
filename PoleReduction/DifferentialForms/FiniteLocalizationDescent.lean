import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Pi

/-! # Descent of modules on a finite principal cover

This is a denominator-clearing proof for arbitrary modules. No flatness,
finite generation, or freeness of the module is required.
-/

noncomputable section

namespace Projective.DifferentialForms

variable (R : Type*) [CommRing R] {ι : Type*} (s : ι → R)
variable (M : Type*) [AddCommGroup M] [Module R M]
variable (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (.powers (s i)) (f i)]

/-- Sections of any module are determined on a principal cover. -/
theorem finiteLocalization_injective (hs : Ideal.span (Set.range s) = ⊤) :
    Function.Injective (fun x : M => fun i => f i x) := by
  intro x y hxy
  have h1 : (1 : R) ∈ Module.eqIdeal R x y := by
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem
      (Module.eqIdeal R x y) (Set.range s) hs 1
    rintro ⟨_, i, rfl⟩
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalizedModule.eq_iff_exists (.powers (s i)) (f i)).mp (congrFun hxy i)
    refine ⟨k, ?_⟩
    change (s i ^ k * 1) • x = (s i ^ k * 1) • y
    simpa only [mul_one, Submonoid.smul_def] using hk
  change (1 : R) • x = (1 : R) • y at h1
  simpa only [one_smul] using h1

variable [Finite ι]
variable (P : ι → ι → Type*) [∀ i j, AddCommGroup (P i j)] [∀ i j, Module R (P i j)]
variable (l : ∀ i j, N i →ₗ[R] P i j) (r : ∀ i j, N j →ₗ[R] P i j)
variable [∀ i j, IsLocalizedModule (.powers (s i)) (r i j)]

/-- For a compatible local family, one power of each chart element clears every chart at once. -/
theorem finiteLocalization_clear (hcomm : ∀ i j, (l i j).comp (f i) = (r i j).comp (f j))
    (w : ∀ i, N i) (hw : ∀ i j, l i j (w i) = r i j (w j)) (i : ι) :
    ∃ k : ℕ, ∃ m : M, ∀ j, f j m = s i ^ k • w j := by
  classical
  obtain ⟨⟨m, ⟨_, a, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (.powers (s i)) (f i) (w i)
  change s i ^ a • w i = f i m at hm
  have he (j : ι) : r i j (f j m) = r i j (s i ^ a • w j) := by
    have hc : l i j (f i m) = r i j (f j m) := LinearMap.congr_fun (hcomm i j) m
    rw [← hc, ← hm, map_smul, hw, map_smul]
  have he' (j : ι) : ∃ b : ℕ, s i ^ b • f j m = s i ^ b • (s i ^ a • w j) := by
    obtain ⟨⟨_, b, rfl⟩, hb⟩ :=
      (IsLocalizedModule.eq_iff_exists (.powers (s i)) (r i j)).mp (he j)
    exact ⟨b, hb⟩
  choose b hb using he'
  obtain ⟨B, hB⟩ := Finite.exists_le b
  refine ⟨B + a, s i ^ B • m, fun j => ?_⟩
  calc
    f j (s i ^ B • m) = s i ^ B • f j m := (f j).map_smul _ _
    _ = s i ^ (B - b j) • (s i ^ b j • f j m) := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel (hB j)]
    _ = s i ^ (B - b j) • (s i ^ b j • (s i ^ a • w j)) := by rw [hb j]
    _ = s i ^ (B + a) • w j := by
      rw [smul_smul, smul_smul, ← pow_add, ← pow_add, Nat.sub_add_cancel (hB j)]

/-- Every compatible family on a finite principal cover has a unique global section. -/
theorem finiteLocalization_existsUnique (hs : Ideal.span (Set.range s) = ⊤)
    (hcomm : ∀ i j, (l i j).comp (f i) = (r i j).comp (f j))
    (w : ∀ i, N i) (hw : ∀ i j, l i j (w i) = r i j (w j)) :
    ∃! m : M, ∀ i, f i m = w i := by
  let F : M →ₗ[R] (∀ i, N i) := LinearMap.pi f
  have hw' : w ∈ LinearMap.range F := by
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem
      (LinearMap.range F) (Set.range s) hs w
    rintro ⟨_, i, rfl⟩
    obtain ⟨k, m, hm⟩ := finiteLocalization_clear R s M N f P l r hcomm w hw i
    exact ⟨k, m, funext hm⟩
  obtain ⟨m, hm⟩ := hw'
  refine ⟨m, fun i => congrFun hm i, fun m' hm' => ?_⟩
  apply finiteLocalization_injective R s M N f hs
  exact (funext hm').trans hm.symm

end Projective.DifferentialForms
