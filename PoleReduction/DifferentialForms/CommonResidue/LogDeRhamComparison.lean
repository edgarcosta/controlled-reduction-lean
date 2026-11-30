import PoleReduction.DifferentialForms.CommonResidue.LogExteriorDerivative
import PoleReduction.DifferentialForms.CommonResidue.LogEmbedding

/-! # Logarithmic differentiation on the boundary complement

The logarithmic boundary symbols become closed ordinary one-forms on
the boundary complement. This identifies the logarithmic differential
with the ordinary exterior derivative there.
-/

noncomputable section

open KaehlerDifferential
open scoped BigOperators

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} [Fintype I] (y : I → A)
  (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [IsLocalization.Away (∏ i, y i) B]

@[simp] theorem logEmbedding_d (a : A) :
    logEmbedding R A y B (LogCotangent.d R A y a) = D R B (algebraMap A B a) := by
  rw [LogCotangent.d_apply, logEmbedding_ofKaehler, KaehlerDifferential.map_D]

/-- The comparison preserves left exterior multiplication. -/
theorem logFormsEmbedding_wedgeLeft (q : ℕ) (v : LogCotangent R A y)
    (w : LogForms R A y q) :
    logFormsEmbedding R A y B (q + 1) (logWedgeLeft R A y q v w) =
      DifferentialForms.wedgeLeft R B q (logEmbedding R A y B v)
        (logFormsEmbedding R A y B q w) := by
  have h : (logFormsEmbedding R A y B (q + 1)).comp (logWedgeLeft R A y q v) =
      ((DifferentialForms.wedgeLeft R B q (logEmbedding R A y B v)).restrictScalars A).comp
        (logFormsEmbedding R A y B q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, logWedgeLeft_ιMulti, logFormsEmbedding_ιMulti,
      DifferentialForms.wedgeLeft_ιMulti]
    congr 1
    exact Fin.comp_cons _ _ _
  exact LinearMap.congr_fun h w

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) B] [IsScalarTower R (MvPolynomial σ R) B]
  (g : MvPolynomial σ R) [IsLocalization.Away g B]

/-- Wedging a logarithmic generator anticommutes with the ordinary differential. -/
theorem exteriorDerivative_wedge_logGenerator (q : ℕ) (v : Sum A I)
    (w : DifferentialForms.Forms R B q) :
    DifferentialForms.exteriorDerivative R B g (q + 1)
        (DifferentialForms.wedgeLeft R B q
          (logEmbedding R A y B (logDifferentialGenerator R A y v)) w) =
      -(DifferentialForms.wedgeLeft R B (q + 1)
        (logEmbedding R A y B (logDifferentialGenerator R A y v))
        (DifferentialForms.exteriorDerivative R B g q w)) := by
  cases v with
  | inl a =>
    simpa only [logDifferentialGenerator, logEmbedding_d] using
      DifferentialForms.exteriorDerivative_wedge_D R B g q (algebraMap A B a) w
  | inr i =>
    let s : B := ↑(boundaryUnit A y B i)⁻¹
    have hs : s * algebraMap A B (y i) = 1 := by
      rw [← boundaryUnit_val A y B i]
      exact Units.inv_mul _
    have hd : D R B s = -s ^ 2 • D R B (algebraMap A B (y i)) :=
      (D R B).leibniz_of_mul_eq_one hs
    simp only [logDifferentialGenerator, logEmbedding_dlog]
    change DifferentialForms.exteriorDerivative R B g (q + 1)
      (DifferentialForms.wedgeLeft R B q
        (s • D R B (algebraMap A B (y i))) w) =
      -(DifferentialForms.wedgeLeft R B (q + 1)
        (s • D R B (algebraMap A B (y i)))
        (DifferentialForms.exteriorDerivative R B g q w))
    simp only [map_smul, LinearMap.smul_apply, DifferentialForms.exteriorDerivative_smul,
      DifferentialForms.exteriorDerivative_wedge_D, hd,
      DifferentialForms.wedgeLeft_self, smul_zero, zero_add, smul_neg]

/-- Every wedge of ordinary and logarithmic generators is closed on the complement. -/
theorem exteriorDerivative_logGenerator_wedge (q : ℕ) (v : Fin q → Sum A I) :
    DifferentialForms.exteriorDerivative R B g q
      (exteriorPower.ιMulti B q
        (fun j => logEmbedding R A y B (logDifferentialGenerator R A y (v j)))) = 0 := by
  induction q with
  | zero =>
    have he : (fun j : Fin 0 => logEmbedding R A y B
        (logDifferentialGenerator R A y (v j))) =
        (fun j => D R B (Fin.elim0 j)) := Subsingleton.elim _ _
    rw [he]
    exact DifferentialForms.exteriorDerivative_exact_wedge R B g 0 Fin.elim0
  | succ q ih =>
    have he : (fun j => logEmbedding R A y B (logDifferentialGenerator R A y (v j))) =
        Fin.cons (logEmbedding R A y B (logDifferentialGenerator R A y (v 0)))
          (fun j => logEmbedding R A y B (logDifferentialGenerator R A y (v j.succ))) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    rw [he, ← DifferentialForms.wedgeLeft_ιMulti, exteriorDerivative_wedge_logGenerator,
      ih, map_zero, neg_zero]

variable [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [IsScalarTower (MvPolynomial σ R) A B]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

omit [Fintype I] [Fintype σ] [LinearOrder σ] in
/-- Each logarithmic coordinate is an ordinary or logarithmic generator. -/
theorem logCoordinateBasis_is_generator (j : σ) :
    ∃ v : Sum A I, logCoordinateBasis R A y f e hy j = logDifferentialGenerator R A y v := by
  classical
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact ⟨.inr i, logCoordinateBasis_boundary R A y f e hy i⟩
  · refine ⟨.inl (algebraMap (MvPolynomial σ R) A (MvPolynomial.X j)), ?_⟩
    simp only [logCoordinateBasis, logBasis_apply, logBasisVector_complement y _ e j hj,
      DifferentialForms.localizedCoordinateBasis_apply, logDifferentialGenerator,
      LogCotangent.d_apply]

omit [Algebra R A] [Fintype σ] [LinearOrder σ]
    [IsScalarTower R (MvPolynomial σ R) A] in
include f hy in
/-- The product of boundary coordinates remains a nonzerodivisor after localization. -/
theorem logCoordinate_boundaryProduct_regular : (∏ i, y i) ∈ nonZeroDivisors A := by
  apply (nonZeroDivisors A).prod_mem
  intro i _
  rw [hy i]
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) A
    (MvPolynomial.isRegular_X.mem_nonZeroDivisors)

omit [IsScalarTower (MvPolynomial σ R) A B] in
/-- The logarithmic differential agrees with the ordinary differential on the complement. -/
theorem logFormsEmbedding_exteriorDerivative (q : ℕ) (w : LogForms R A y q) :
    logFormsEmbedding R A y B (q + 1) (logExteriorDerivative R A y f e hy q w) =
      DifferentialForms.exteriorDerivative R B g q (logFormsEmbedding R A y B q w) := by
  classical
  let b := logCoordinateBasis R A y f e hy
  let bs := b.exteriorPower q
  choose v hv using logCoordinateBasis_is_generator R A y f e hy
  have hclosed (s : Set.powersetCard σ q) :
      DifferentialForms.exteriorDerivative R B g q (logFormsEmbedding R A y B q (bs s)) =
        0 := by
    simp only [bs, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      logFormsEmbedding_ιMulti, Function.comp_apply]
    have he : (fun j => logEmbedding R A y B (b (Set.powersetCard.ofFinEmbEquiv.symm s j))) =
        (fun j => logEmbedding R A y B
          (logDifferentialGenerator R A y (v (Set.powersetCard.ofFinEmbEquiv.symm s j)))) := by
      funext j
      rw [show b _ = _ from hv _]
    rw [he]
    exact exteriorDerivative_logGenerator_wedge R A y B g q _
  conv_lhs => rw [← bs.sum_repr w]
  conv_rhs => rw [← bs.sum_repr w]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [logExteriorDerivative_smul_basis, logFormsEmbedding_wedgeLeft, logEmbedding_d,
    map_smul, ← algebraMap_smul B, DifferentialForms.exteriorDerivative_smul,
    hclosed, smul_zero, add_zero]

omit [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
    [IsScalarTower (MvPolynomial σ R) A B] in
/-- Mixed wedges obey the generator formula after embedding in ordinary forms. -/
theorem exteriorDerivative_embedding_weightedLogWedge (q : ℕ) (a : A)
    (v : Fin q → Sum A I) :
    DifferentialForms.exteriorDerivative R B g q
        (logFormsEmbedding R A y B q (weightedLogWedge R A y q a v)) =
      logFormsEmbedding R A y B (q + 1)
        (weightedLogWedge R A y (q + 1) 1 (Fin.cons (.inl a) v)) := by
  rw [weightedLogWedge, map_smul, ← algebraMap_smul B,
    DifferentialForms.exteriorDerivative_smul]
  simp only [logFormsEmbedding_ιMulti, Function.comp_apply]
  rw [exteriorDerivative_logGenerator_wedge, smul_zero, add_zero,
    weightedLogWedge, one_smul, logFormsEmbedding_ιMulti,
    DifferentialForms.wedgeLeft_ιMulti]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero, Function.comp_apply, logDifferentialGenerator, logEmbedding_d]
  · rfl

omit [IsScalarTower (MvPolynomial σ R) A B] in
include B g in
/-- The intrinsic logarithmic differential differentiates only the displayed coefficient. -/
theorem logExteriorDerivative_generator_of_complement (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    logExteriorDerivative R A y f e hy q (weightedLogWedge R A y q a v) =
      weightedLogWedge R A y (q + 1) 1 (Fin.cons (.inl a) v) := by
  apply logFormsEmbedding_injective R A y B
    (DifferentialForms.localizedCoordinateBasis R A f) e
    (fun j => algebraMap (MvPolynomial σ R) A (MvPolynomial.X j))
    (DifferentialForms.localizedCoordinateBasis_apply R A f) hy
    (logCoordinate_boundaryProduct_regular R A y f e hy) (q + 1)
  rw [logFormsEmbedding_exteriorDerivative R A y B g f e hy,
    exteriorDerivative_embedding_weightedLogWedge R A y B g]

end Projective.CommonResidue
