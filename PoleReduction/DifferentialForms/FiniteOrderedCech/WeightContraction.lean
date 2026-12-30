import PoleReduction.DifferentialForms.FiniteOrderedCech.StarContraction

/-!
# Finite weight sums of actual insertion primitives

This combines actual preimages of finitely many coefficient projections.
Its hypotheses are literal image membership and extension witnesses, not
cohomological vanishings. Geometry supplies them on the original forms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.FiniteOrderedCech

universe u v w z
variable {ι : Type v} [LinearOrder ι]
variable (K : Type u) [CommRing K]
variable (V : Type w) [AddCommGroup V] [Module K V]
variable (M : NonemptySet ι → Type*)
  [∀ I, AddCommGroup (M I)] [∀ I, Module K (M I)]
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[K] M J)
  (E : ∀ I, M I →ₗ[K] V)

/-- Finite compatible coefficient projections with literal chart extensions give a primitive. -/
theorem exists_primitive_of_finite_projected_extensions
    (hE : ∀ {I J : NonemptySet ι} (hIJ : I.val ⊆ J.val) (x : M I),
      E J (res hIJ x) = E I x)
    (hEinj : ∀ I, Function.Injective (E I))
    (κ : Type z) [Fintype κ] (P : κ → V →ₗ[K] V) (j : κ → ι)
    (a : Nat) (x : Cochains M (a + 1))
    (hx : delta K M res (a + 1) x = 0)
    (hProj : ∀ k (I : Index ι (a + 1)), P k (E I.val (x I)) ∈ LinearMap.range (E I.val))
    (hExtend : ∀ k (I : Index ι a) (hj : j k ∉ I.val.val),
      P k (E (I.insert (j k) hj).val (x (I.insert (j k) hj))) ∈ LinearMap.range (E I.val))
    (hSum : ∀ I : Index ι (a + 1), ∑ k, P k (E I.val (x I)) = E I.val (x I)) :
    ∃ y : Cochains M a, delta K M res a y = x := by
  classical
  choose xk hxk using hProj
  have hclosed (k : κ) : delta K M res (a + 1) (xk k) = 0 := by
    funext I
    apply hEinj I.val
    simp only [delta_apply, map_sum, map_smul, hE, hxk]
    have h0 := congrArg (fun z : M I.val => P k (E I.val z)) (congrFun hx I)
    simpa only [delta_apply, map_sum, map_smul, hE, Pi.zero_apply, map_zero] using h0
  have hprim (k : κ) : ∃ y : Cochains M a, delta K M res a y = xk k := by
    apply exists_primitive_of_insert_extendable K V M res E hE hEinj (j k) a (xk k)
      (hclosed k)
    intro I hj
    simpa only [hxk] using hExtend k I hj
  choose y hy using hprim
  refine ⟨∑ k, y k, ?_⟩
  rw [map_sum]
  simp_rw [hy]
  funext I
  apply hEinj I.val
  simp only [Finset.sum_apply, map_sum, hxk]
  exact hSum I

end Projective.FiniteOrderedCech
