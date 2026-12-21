import Mathlib.Data.SetLike.Fintype
import PoleReduction.DifferentialForms.FiniteOrderedCech.StarContraction
import PoleReduction.DifferentialForms.FiniteLocalizationDescent

/-!
# Positive Cech exactness from actual finite-cover denominator clearing

The ordered insertion primitive is integral after clearing one chart
denominator. A finite bound clears all of its components simultaneously.
The chart elements span the unit ideal, so these local multiples suffice
to place the original cocycle in the image of the actual Cech differential.
-/

noncomputable section

namespace Projective.FiniteOrderedCech

universe u v w z
variable (C : Type u) [CommRing C] {ι : Type v} [LinearOrder ι] [Finite ι]
  (V : Type z) [AddCommGroup V] [Module C V]
  (M : NonemptySet ι → Type w) [∀ I, AddCommGroup (M I)] [∀ I, Module C (M I)]
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[C] M J)
  (E : ∀ I, M I →ₗ[C] V)

/-- A principal-cover denominator-clearing property yields exactness in every
positive degree of the original dependent ordered Cech complex. -/
theorem exists_primitive_of_finite_cover_clear
    (hE : ∀ {I J : NonemptySet ι} (hIJ : I.val ⊆ J.val) (x : M I),
      E J (res hIJ x) = E I x)
    (hEinj : ∀ I, Function.Injective (E I))
    (s : ι → C) (hs : Ideal.span (Set.range s) = ⊤) (a : Nat)
    (hClear : ∀ (j : ι) (I : Index ι a) (hj : j ∉ I.val.val)
      (z : M (I.insert j hj).val), ∃ k : Nat,
        s j ^ k • E (I.insert j hj).val z ∈ LinearMap.range (E I.val))
    (x : Cochains M (a + 1)) (hx : delta C M res (a + 1) x = 0) :
    ∃ y : Cochains M a, delta C M res a y = x := by
  classical
  change x ∈ LinearMap.range (delta C M res a)
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem
    (LinearMap.range (delta C M res a)) (Set.range s) hs x
  rintro ⟨_, j, rfl⟩
  have hc : ∀ I : Index ι a, ∃ k : Nat, ∀ hj : j ∉ I.val.val,
      s j ^ k • E (I.insert j hj).val (x (I.insert j hj)) ∈ LinearMap.range (E I.val) := by
    intro I
    by_cases hj : j ∈ I.val.val
    · exact ⟨0, fun h => (h hj).elim⟩
    · obtain ⟨k, hk⟩ := hClear j I hj (x (I.insert j hj))
      exact ⟨k, fun _ => hk⟩
  choose k hk using hc
  obtain ⟨B, hB⟩ := Finite.exists_le k
  refine ⟨B, ?_⟩
  have hscaled : delta C M res (a + 1) (s j ^ B • x) = 0 := by
    rw [map_smul, hx, smul_zero]
  apply exists_primitive_of_insert_extendable C V M res E hE hEinj j a
    (s j ^ B • x) hscaled
  intro I hj
  change E (I.insert j hj).val (s j ^ B • x (I.insert j hj)) ∈ _
  rw [map_smul]
  have h := (LinearMap.range (E I.val)).smul_mem (s j ^ (B - k I)) (hk I hj)
  rwa [smul_smul, ← pow_add, Nat.sub_add_cancel (hB I)] at h

end Projective.FiniteOrderedCech
