import PoleReduction.Toric.ToricChartRefinement
import PoleReduction.DifferentialForms.CommonResidue.LogChartData
import PoleReduction.Toric.ToricChartSmoothness
import PoleReduction.Projective.LocalParameterLocalization
import Mathlib.RingTheory.Smooth.Basic

/-! # Logarithmic models on a smooth toric cone chart

A unit partial derivative outside the boundary makes the divisor formally smooth
relative to the boundary coordinates. This supplies the chart data on the
principal-open refinement from `ToricChartRefinement`.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u
namespace Projective.ToricChart
variable {R : Type u} [CommRing R] {σ : Type u}

/-- Over a domain, a nonzero equation is a regular element on every principal
open of the chart. -/
theorem equation_mul_injective [IsDomain R] (g s : MvPolynomial σ R) (hs : s ≠ 0) :
    Function.Injective (fun p : Localization.Away g =>
      algebraMap (MvPolynomial σ R) (Localization.Away g) s * p) := by
  have hmem : algebraMap (MvPolynomial σ R) (Localization.Away g) s ∈
      nonZeroDivisors (Localization.Away g) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g) _
      (IsRegular.of_ne_zero hs).mem_nonZeroDivisors
  exact (isRegular_iff.mp (isRegular_iff_mem_nonZeroDivisors.mpr hmem)).1

/-- The chart-side data of a logarithmic chart model on the principal open
`D(g)` of the chart, with boundary coordinates `J`, equation `s`, and a unit
partial derivative in the direction `k` outside `J`: `P = R[y][1/g]`,
`A = P[1/s]`, `I = J`, `sigma = tau` the chart coordinates, `t = s`. -/
def toricLogChartData [IsDomain R] [Fintype σ] [LinearOrder σ] (J : Finset σ)
    (g s : MvPolynomial σ R) (k : σ) (hk : k ∉ J)
    (hunit : IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (pderiv k s)))
    (hs : s ≠ 0) :
    Projective.CommonResidue.LogChartData R :=
  letI := boundaryAlgebra J g
  haveI := boundaryAlgebra_isScalarTower J g
  haveI := formallySmooth_quotient_of_isUnit_pderiv J g s k hk hunit
  { P := Localization.Away g
    A := Localization.Away (algebraMap (MvPolynomial σ R) (Localization.Away g) s)
    I := J
    σ := σ
    τ := σ
    y := fun i => algebraMap (MvPolynomial σ R) (Localization.Away g) (X i.val)
    f := g
    g := g * s
    e := Function.Embedding.subtype _
    eA := Function.Embedding.subtype _
    hy := fun _ => rfl
    hyA := fun _ => (IsScalarTower.algebraMap_apply _ _ _ _).symm
    t := algebraMap (MvPolynomial σ R) (Localization.Away g) s
    hyS := fun i => boundaryAlgebra_X J g i
    ht := equation_mul_injective g s hs }

/-- The chart-side data on a piece of the second kind of the refinement:
boundary coordinates `J` and the partial derivative in the direction `k`
inverted. Pieces of the first kind miss the divisor and need no chart data. -/
def coverLogChartData [IsDomain R] [Fintype σ] [LinearOrder σ] (s : MvPolynomial σ R)
    (hs : s ≠ 0) (J : Finset σ) (k : σ) (hk : k ∉ J) :
    Projective.CommonResidue.LogChartData R :=
  toricLogChartData J (coverElement s J (some k)) s k hk
    (isUnit_pderiv_coverElement_some s J k) hs

end Projective.ToricChart
