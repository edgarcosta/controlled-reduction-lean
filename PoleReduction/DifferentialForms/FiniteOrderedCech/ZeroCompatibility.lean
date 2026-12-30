import PoleReduction.DifferentialForms.FiniteOrderedCech.WeightContraction

/-! # Actual zero-Cech compatibility in a common coefficient module -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Projective.FiniteOrderedCech

universe u v w
variable {ι : Type v} [LinearOrder ι]
variable (K : Type u) [CommRing K]
variable (V : Type w) [AddCommGroup V] [Module K V]
variable (M : NonemptySet ι → Type*)
  [∀ I, AddCommGroup (M I)] [∀ I, Module K (M I)]
  (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[K] M J)
  (E : ∀ I, M I →ₗ[K] V)

/-- A degree-zero cocycle has one common embedded value, by the actual pair defect formula. -/
theorem embedded_zero_cocycle_values_eq
    (hE : ∀ {I J : NonemptySet ι} (hIJ : I.val ⊆ J.val) (x : M I),
      E J (res hIJ x) = E I x)
    (x : Cochains M 0) (hx : delta K M res 0 x = 0) (I J : Index ι 0) :
    E I.val (x I) = E J.val (x J) := by
  obtain ⟨i, hi⟩ := I.val.property
  obtain ⟨j, hj⟩ := J.val.property
  have hI := Index.eq_singleton_of_mem I i hi
  have hJ := Index.eq_singleton_of_mem J j hj
  subst I
  subst J
  have hlt (i j : ι) (hij : i < j) :
      E (Index.singleton i).val (x (Index.singleton i)) =
        E (Index.singleton j).val (x (Index.singleton j)) := by
    have h := congrFun hx (Index.pair i j hij)
    rw [delta_zero_pair] at h
    have he := congrArg (E (Index.pair i j hij).val) h
    simp only [map_sub, hE, Pi.zero_apply, map_zero] at he
    exact (sub_eq_zero.mp he).symm
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hlt i j hij
  · subst j
    rfl
  · exact (hlt j i hij).symm

end Projective.FiniteOrderedCech
