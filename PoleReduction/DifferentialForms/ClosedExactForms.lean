import PoleReduction.DifferentialForms.LocalizedExteriorDerivative

/-! # Closed exact wedges and the image of the exterior derivative -/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]

omit [LinearOrder σ] in
/-- Symmetry of the localized Hessian cancels its exterior product. -/
theorem sum_wedge_hessian_eq_zero (q : ℕ) (a : A) (w : Forms R A q) :
    ∑ i, wedgeLeft R A (q + 1) (D R A (localizedPartial R A f i a))
      (wedgeLeft R A q (localizedCoordinateBasis R A f i) w) = 0 := by
  simp_rw [D_eq_sum_localizedPartial R A f, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply]
  apply sum_sum_eq_zero_of_skew
  · intro i
    rw [wedgeLeft_self, smul_zero]
  · intro i j
    rw [localizedPartial_commute R A f j i a,
      wedgeLeft_swap R A q (localizedCoordinateBasis R A f j), smul_neg]

/-- Wedging an exact one-form anticommutes with exterior differentiation. -/
theorem exteriorDerivative_wedge_D (q : ℕ) (a : A) (w : Forms R A q) :
    exteriorDerivative R A f (q + 1) (wedgeLeft R A q (D R A a) w) =
      -(wedgeLeft R A (q + 1) (D R A a) (exteriorDerivative R A f q w)) := by
  calc
    _ = (∑ i, wedgeLeft R A (q + 1) (D R A (localizedPartial R A f i a))
          (wedgeLeft R A q (localizedCoordinateBasis R A f i) w)) -
        wedgeLeft R A (q + 1) (D R A a) (exteriorDerivative R A f q w) := by
      rw [D_eq_sum_localizedPartial R A f a]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        exteriorDerivative_smul, exteriorDerivative_wedge_coordinate, smul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
    _ = _ := by rw [sum_wedge_hessian_eq_zero R A f, zero_sub]

/-- Wedges of exact one-forms are closed in every exterior degree, including zero. -/
theorem exteriorDerivative_exact_wedge (q : ℕ) (t : Fin q → A) :
    exteriorDerivative R A f q
      (exteriorPower.ιMulti A q (fun i => D R A (t i))) = 0 := by
  induction q with
  | zero =>
    have h := exteriorDerivative_smul_coordinateWedge R A f 0 (1 : A) Fin.elim0
    simpa only [one_smul, Derivation.map_one_eq_zero, map_zero, LinearMap.zero_apply,
      Subsingleton.elim (fun i : Fin 0 => D R A (t i))
        (localizedCoordinateBasis R A f ∘ Fin.elim0)] using h
  | succ q ih =>
    have he : (fun i => D R A (t i)) =
        Fin.cons (D R A (t 0)) (fun i => D R A (t i.succ)) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [he, ← wedgeLeft_ιMulti, exteriorDerivative_wedge_D, ih, map_zero, neg_zero]

/-- The derivative of an elementary primitive is the corresponding exact wedge. -/
theorem exteriorDerivative_smul_exact_wedge (q : ℕ) (a : A) (t : Fin q → A) :
    exteriorDerivative R A f q
        (a • exteriorPower.ιMulti A q (fun i => D R A (t i))) =
      exteriorPower.ιMulti A (q + 1) (Fin.cons (D R A a) (fun i => D R A (t i))) := by
  rw [exteriorDerivative_smul, exteriorDerivative_exact_wedge, smul_zero, add_zero,
    wedgeLeft_ιMulti]

/-- Every exterior derivative is in the coefficient-ring span of exact wedges. -/
theorem exteriorDerivative_mem_exactDifferentialSpan (q : ℕ) (w : Forms R A q) :
    exteriorDerivative R A f q w ∈ exactDifferentialSpan R A q := by
  classical
  let b := (localizedCoordinateBasis R A f).exteriorPower q
  rw [← b.sum_repr w, map_sum]
  apply Submodule.sum_mem
  intro s _
  dsimp only [b]
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorDerivative_smul_coordinateWedge, wedgeLeft_ιMulti]
  apply Submodule.subset_span
  refine ⟨Fin.cons (b.repr w s) (fun j =>
    algebraMap (MvPolynomial σ R) A (X (Set.powersetCard.ofFinEmbEquiv.symm s j))), ?_⟩
  dsimp only
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · exact (localizedCoordinateBasis_apply R A f _).symm

/-- Exact wedges are precisely the image of the exterior derivative. -/
theorem range_exteriorDerivative (q : ℕ) :
    LinearMap.range (exteriorDerivative R A f q) = exactDifferentialSpan R A q := by
  apply le_antisymm
  · rintro w ⟨z, rfl⟩
    exact exteriorDerivative_mem_exactDifferentialSpan R A f q z
  · apply Submodule.span_le.mpr
    rintro w ⟨t, rfl⟩
    refine ⟨t 0 • exteriorPower.ιMulti A q (fun i => D R A (t i.succ)), ?_⟩
    rw [exteriorDerivative_smul_exact_wedge]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem exactDifferentialSpan_le_ker (q : ℕ) :
    exactDifferentialSpan R A q ≤ LinearMap.ker (exteriorDerivative R A f (q + 1)) := by
  apply Submodule.span_le.mpr
  rintro w ⟨t, rfl⟩
  exact exteriorDerivative_exact_wedge R A f (q + 1) t

/-- The actual exterior derivative squares to zero in every degree. -/
theorem exteriorDerivative_sq (q : ℕ) (w : Forms R A q) :
    exteriorDerivative R A f (q + 1) (exteriorDerivative R A f q w) = 0 :=
  exactDifferentialSpan_le_ker R A f q
    (exteriorDerivative_mem_exactDifferentialSpan R A f q w)

/-- Degree-zero exterior differentiation is the universal Kaehler derivation. -/
theorem exteriorDerivative_zero (a : A) :
    exteriorDerivative R A f 0 ((exteriorPower.zeroEquiv A Ω[A⁄R]).symm a) =
      (exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a) := by
  have h := exteriorDerivative_smul_exact_wedge R A f 0 a Fin.elim0
  rw [exteriorPower.zeroEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
  convert h using 1
  · congr 3
  · congr 1
    funext i
    fin_cases i
    rfl

end Projective.DifferentialForms
