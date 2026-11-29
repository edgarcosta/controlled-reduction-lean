import PoleReduction.DifferentialForms.CommonResidue.LogDeRhamComparison
import PoleReduction.DifferentialForms.CommonResidue.LogBaseChange

/-! # The logarithmic de Rham differential on localized polynomial charts

Embedding into the boundary complement gives the generator formula
without a choice of ambient ring in its statement. The formula implies
square zero and compatibility with restriction and scalar extension.
-/

noncomputable section

open KaehlerDifferential
open scoped BigOperators TensorProduct

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I σ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  (y : I → A)
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

/-- The generator formula on a localized polynomial chart. -/
theorem logExteriorDerivative_generator (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    logExteriorDerivative R A y f e hy q (weightedLogWedge R A y q a v) =
      weightedLogWedge R A y (q + 1) 1 (Fin.cons (.inl a) v) := by
  let : Fintype I := Fintype.ofFinite I
  let z : MvPolynomial σ R := ∏ i, MvPolynomial.X (e i)
  let B := Localization.Away (∏ i, y i)
  have hz : algebraMap (MvPolynomial σ R) A z = ∏ i, y i := by
    simp only [z, map_prod, ← hy]
  let : IsLocalization.Away (algebraMap (MvPolynomial σ R) A z) B :=
    hz.symm ▸ (inferInstance : IsLocalization.Away (∏ i, y i) B)
  let : IsLocalization.Away (f * z) B := IsLocalization.Away.mul' A B f z
  exact logExteriorDerivative_generator_of_complement R A y B (f * z) f e hy q a v

omit [Finite I] [Fintype σ] in
/-- Every exterior basis vector is a wedge of ordinary and logarithmic generators. -/
theorem logExteriorBasis_is_weightedLogWedge (q : ℕ) (s : Set.powersetCard σ q) :
    ∃ v : Fin q → Sum A I,
      (logCoordinateBasis R A y f e hy).exteriorPower q s = weightedLogWedge R A y q 1 v := by
  choose v hv using logCoordinateBasis_is_generator R A y f e hy
  refine ⟨fun j => v (Set.powersetCard.ofFinEmbEquiv.symm s j), ?_⟩
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    weightedLogWedge, one_smul]
  congr 1
  funext j
  exact hv _

/-- Logarithmic exterior differentiation squares to zero in every degree. -/
theorem logExteriorDerivative_sq (q : ℕ) (w : LogForms R A y q) :
    logExteriorDerivative R A y f e hy (q + 1)
      (logExteriorDerivative R A y f e hy q w) = 0 := by
  classical
  let b := (logCoordinateBasis R A y f e hy).exteriorPower q
  rw [← b.sum_repr w, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨v, hv⟩ := logExteriorBasis_is_weightedLogWedge R A y f e hy q s
  change logExteriorDerivative R A y f e hy (q + 1)
    (logExteriorDerivative R A y f e hy q (b.repr w s • b s)) = 0
  rw [show b s = _ from hv]
  simp only [weightedLogWedge, one_smul]
  change logExteriorDerivative R A y f e hy (q + 1)
    (logExteriorDerivative R A y f e hy q (weightedLogWedge R A y q (b.repr w s) v)) = 0
  rw [logExteriorDerivative_generator, logExteriorDerivative_generator,
    weightedLogWedge, one_smul]
  apply (exteriorPower.ιMulti A (q + 1 + 1)).map_coord_zero 0
  exact (LogCotangent.d R A y).map_one_eq_zero

/-- Exterior differentiation of logarithmic forms on the original chart. -/
abbrev dP (q : ℕ) : LogForms R A y q →ₗ[R] LogForms R A y (q + 1) :=
  logExteriorDerivative R A y f e hy q

/-- Exterior differentiation on a localized chart with its polynomial presentation. -/
abbrev dE (q : ℕ) : LogForms R A y q →ₗ[R] LogForms R A y (q + 1) :=
  logExteriorDerivative R A y f e hy q

/-- The generator formula for the differential on the original chart. -/
theorem dP_generator (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    dP R A y f e hy q (weightedLogWedge R A y q a v) =
      weightedLogWedge R A y (q + 1) 1 (Fin.cons (.inl a) v) :=
  logExteriorDerivative_generator R A y f e hy q a v

/-- The generator formula for the differential on a localized chart. -/
theorem dE_generator (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    dE R A y f e hy q (weightedLogWedge R A y q a v) =
      weightedLogWedge R A y (q + 1) 1 (Fin.cons (.inl a) v) :=
  logExteriorDerivative_generator R A y f e hy q a v

end Projective.CommonResidue
