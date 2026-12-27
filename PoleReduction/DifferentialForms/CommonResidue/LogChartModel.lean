import PoleReduction.DifferentialForms.CommonResidue.LogMixedReduction
import PoleReduction.DifferentialForms.CommonResidue.AdaptedCoverEmpty

/-! # Logarithmic chart models for an adapted cover

A chart model identifies the cover's local modules and maps with the
logarithmic chart calculation. These identifications are local to an
intersection; the reduction needs no compatibility between normal splittings.
-/

noncomputable section
open scoped TensorProduct BigOperators

namespace Projective.CommonResidue

open FiniteOrderedCech
universe u v w

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

/-- The chart data and identifications needed for local mixed reduction. -/
structure LogChartModel (V : NonemptySet ι) where
  P : Type w
  A : Type w
  [ringP : CommRing P]
  [ringA : CommRing A]
  [algP : Algebra R P]
  [algA : Algebra R A]
  [algPA : Algebra P A]
  [towerPA : IsScalarTower R P A]
  I : Type w
  σ : Type w
  τ : Type w
  [finiteI : Finite I]
  [fintypeσ : Fintype σ]
  [orderσ : LinearOrder σ]
  [fintypeτ : Fintype τ]
  [orderτ : LinearOrder τ]
  y : I → P
  [polyP : Algebra (MvPolynomial σ R) P]
  [towerPolyP : IsScalarTower R (MvPolynomial σ R) P]
  [polyA : Algebra (MvPolynomial τ R) A]
  [towerPolyA : IsScalarTower R (MvPolynomial τ R) A]
  f : MvPolynomial σ R
  [locP : IsLocalization.Away f P]
  g : MvPolynomial τ R
  [locA : IsLocalization.Away g A]
  e : I ↪ σ
  eA : I ↪ τ
  hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i))
  hyA : ∀ i, algebraMap P A (y i) = algebraMap (MvPolynomial τ R) A (MvPolynomial.X (eA i))
  t : P
  [locT : IsLocalization.Away t A]
  [boundaryAlg : Algebra (MvPolynomial I R) P]
  [boundaryTower : IsScalarTower R (MvPolynomial I R) P]
  hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i
  [smooth : Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  ht : Function.Injective (fun p : P => t * p)
  intEquiv : ∀ q, C.Int V q ≃ₗ[R] LogForms R A (fun i => algebraMap P A (y i)) q
  genEquiv : ∀ q, C.Gen V q ≃ₗ[K] EK R K P A y q
  divEquiv : ∀ q, C.Div V q ≃ₗ[R] LogForms R (P ⧸ Ideal.span {t})
    (fun i => algebraMap P (P ⧸ Ideal.span {t}) (y i)) q
  divKEquiv : ∀ q, C.DivK V q ≃ₗ[K] H R K P y t q
  toGen_compat : ∀ q x, genEquiv q (C.toGen V q x) = toK R K P A y q (intEquiv q x)
  d_compat : ∀ q x, genEquiv (q + 1) (C.d V q x) = dK R K P A y g eA hyA q (genEquiv q x)
  pole_iff : ∀ q s x, x ∈ C.pole V q s ↔ intEquiv q x ∈ pole R P A y t q s
  log_iff : ∀ q x, x ∈ C.log V q ↔ genEquiv q x ∈ LK R K P A y t q
  divToK_compat : ∀ q x, divKEquiv q (C.divToK V q x) = divToK R K P y t q (divEquiv q x)
  res_compat : ∀ [Module.Flat R K] q (x : C.log V (q + 1)),
    divKEquiv q (C.res V q x) = resK R K P A y t hyS ht f e hy q ⟨genEquiv (q + 1) x,
      (log_iff _ _).mp x.property⟩

namespace LogChartModel

attribute [instance] ringP ringA algP algA algPA towerPA finiteI fintypeσ orderσ fintypeτ orderτ
  polyP towerPolyP polyA towerPolyA locP locA locT boundaryAlg boundaryTower smooth

variable {C} {V : NonemptySet ι} (M : LogChartModel C V)

/-- The chart identification takes an incoming sum to the chart's mixed input. -/
theorem map_mixedInput {J : Type*} [Fintype J] (q : ℕ) (c : J → R) (eta : J → C.Int V q) :
    M.genEquiv q (∑ j, (algebraMap R K (c j))⁻¹ • C.toGen V q (eta j)) =
      mixedInput R K M.P M.A M.y q c (fun j => M.intEquiv q (eta j)) := by
  simp only [mixedInput, map_sum, map_smul, M.toGen_compat]

/-- The chart identification retains each primitive denominator. -/
theorem map_mixedPrimitive {J : Type*} [Fintype J] (q : ℕ) (s : J → ℕ) (c : J → R)
    (beta : (j : J) → Fin (s j - 1) → C.Int V q) :
    M.genEquiv q (∑ j, ∑ k : Fin (s j - 1),
      (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ • C.toGen V q (beta j k)) =
      mixedPrimitive R K M.P M.A M.y q s c (fun j k => M.intEquiv q (beta j k)) := by
  simp only [mixedPrimitive, map_sum, map_smul, M.toGen_compat]

end LogChartModel
end Projective.CommonResidue
