import PoleReduction.DifferentialForms.CommonResidue.LogChartModel

/-! # Chart data for logarithmic chart models

The algebra of a chart is separated from its identifications with an adapted cover.
-/

noncomputable section
universe u v

namespace Projective.CommonResidue

/-- The chart-side fields of `LogChartModel`, without the identifications with
an adapted cover. A `LogChartModel C V` consists of exactly these fields plus
`intEquiv`, `genEquiv`, `divEquiv`, `divKEquiv` and their compatibilities.
`P` is a principal open of affine space over `R` with coordinates `sigma`,
the boundary equations `y` are coordinates, `t` is the equation of the
divisor, `A = P[1/t]`, and the divisor is formally smooth over the polynomial
ring in the boundary equations. -/
structure LogChartData (R : Type u) [CommRing R] where
  P : Type u
  A : Type u
  [ringP : CommRing P]
  [ringA : CommRing A]
  [algP : Algebra R P]
  [algA : Algebra R A]
  [algPA : Algebra P A]
  [towerPA : IsScalarTower R P A]
  I : Type u
  σ : Type u
  τ : Type u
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

namespace LogChartData

attribute [instance] ringP ringA algP algA algPA towerPA finiteI fintypeσ orderσ fintypeτ orderτ
  polyP towerPolyP polyA towerPolyA locP locA locT boundaryAlg boundaryTower smooth

end LogChartData

open FiniteOrderedCech

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] {C : AdaptedCover.{u, v, u} R K ι}

/-- Chart data together with identifications with the cover give a chart model. -/
def LogChartModel.ofData {V : NonemptySet ι} (D : LogChartData R)
    (intEquiv : ∀ q, C.Int V q ≃ₗ[R] LogForms R D.A (fun i => algebraMap D.P D.A (D.y i)) q)
    (genEquiv : ∀ q, C.Gen V q ≃ₗ[K] EK R K D.P D.A D.y q)
    (divEquiv : ∀ q, C.Div V q ≃ₗ[R] LogForms R (D.P ⧸ Ideal.span {D.t})
      (fun i => algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i)) q)
    (divKEquiv : ∀ q, C.DivK V q ≃ₗ[K] H R K D.P D.y D.t q)
    (toGen_compat : ∀ q x, genEquiv q (C.toGen V q x) = toK R K D.P D.A D.y q (intEquiv q x))
    (d_compat : ∀ q x, genEquiv (q + 1) (C.d V q x) =
      dK R K D.P D.A D.y D.g D.eA D.hyA q (genEquiv q x))
    (pole_iff : ∀ q s x, x ∈ C.pole V q s ↔ intEquiv q x ∈ pole R D.P D.A D.y D.t q s)
    (log_iff : ∀ q x, x ∈ C.log V q ↔ genEquiv q x ∈ LK R K D.P D.A D.y D.t q)
    (divToK_compat : ∀ q x, divKEquiv q (C.divToK V q x) =
      divToK R K D.P D.y D.t q (divEquiv q x))
    (res_compat : ∀ [Module.Flat R K] q (x : C.log V (q + 1)),
      divKEquiv q (C.res V q x) = resK R K D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q
        ⟨genEquiv (q + 1) x, (log_iff _ _).mp x.property⟩) :
    LogChartModel C V :=
  { D with
    intEquiv := intEquiv
    genEquiv := genEquiv
    divEquiv := divEquiv
    divKEquiv := divKEquiv
    toGen_compat := toGen_compat
    d_compat := d_compat
    pole_iff := pole_iff
    log_iff := log_iff
    divToK_compat := divToK_compat
    res_compat := res_compat }

end Projective.CommonResidue
