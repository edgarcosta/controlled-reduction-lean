import PoleReduction.DifferentialForms.LaurentEvaluation
import PoleReduction.DifferentialForms.ToricControlledRow
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Polynomial equations of smooth toric cone charts

A minimizing lattice point makes the shifted Laurent equation a polynomial.
Pairing with the ray basis identifies its constant term and its torus evaluation.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u

namespace Projective.ToricChart

variable {R : Type u} [CommRing R] {σ : Type u}

/-! ## Faces, initial forms and face nondegeneracy -/

/-- The support points of `f` on which the cocharacter `w` attains its minimum:
the lattice points of the face of the Newton polytope cut out by `w`.
For `w = 0` this is the whole support. -/
def faceSupport [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ)) (w : σ → ℤ) :
    Finset (σ → ℤ) :=
  f.coeff.support.filter (fun u => ∀ u' ∈ f.coeff.support, dotProduct u w ≤ dotProduct u' w)

/-- The initial form `f_F` of `f` on the face `F` cut out by `w`. -/
def initialForm [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ)) (w : σ → ℤ) :
    AddMonoidAlgebra R (σ → ℤ) :=
  ∑ u ∈ faceSupport f w, AddMonoidAlgebra.single u (f.coeff u)

/-- The logarithmic derivative `x_i d/dx_i` of a Laurent polynomial: the
coefficient at `u` is multiplied by `u i`. -/
def logDeriv (i : σ) (g : AddMonoidAlgebra R (σ → ℤ)) : AddMonoidAlgebra R (σ → ℤ) :=
  AddMonoidAlgebra.ofCoeff (CHKToricRow.weighted i 0 g.coeff)

/-- Face nondegeneracy of a Laurent equation over every geometric point of the
base: for every face (every cocharacter `w`, including `w = 0` for the whole
polytope), the initial form and all its logarithmic derivatives have no common
zero on the torus over any algebraically closed field. For `R = W(F_q)` this
is the condition on both geometric fibers used in `sec:toric-geometry`. -/
def FaceNondegenerate [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ)) : Prop :=
  ∀ (w : σ → ℤ) (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L] (z : σ → Lˣ),
    CHK.evalAlgHom R L z (initialForm f w) = 0 →
      ∃ i, CHK.evalAlgHom R L z (logDeriv i (initialForm f w)) ≠ 0

/-! ## The chart equation of a smooth cone -/

/-- The chart exponent of `chi^(u - v)`: its pairing with each ray `b i`.
It is a genuine monomial exponent when `v` minimizes every ray on `u`. -/
def chartExponent [Fintype σ] (b : Module.Basis σ ℤ (σ → ℤ)) (v u : σ → ℤ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (dotProduct (u - v) (b i)).toNat)

/-- The chart equation `s = chi^(-v) f` in the coordinates of the cone spanned
by the basis `b`. -/
def chartPolynomial [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ) : MvPolynomial σ R :=
  ∑ u ∈ f.coeff.support, MvPolynomial.monomial (chartExponent b v u) (f.coeff u)

/-- The torus point with chart coordinates `y`: its `j`-th Laurent coordinate is
`prod_i y_i ^ (b i j)`, so that `chi^u = prod_i y_i ^ <u, b i>`. -/
def torusPoint [Fintype σ] {A : Type*} [CommRing A] (b : Module.Basis σ ℤ (σ → ℤ))
    (y : σ → Aˣ) : σ → Aˣ :=
  fun j => ∏ i, y i ^ (b i j)

/-- Pairing with a lattice basis detects a zero lattice vector. -/
private theorem eq_zero_of_basis_dotProduct [Fintype σ]
    (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ)
    (h : ∀ i, dotProduct u (b i) = 0) : u = 0 := by
  apply dotProduct_eq_zero
  intro w
  conv_lhs => rw [← b.sum_repr w]
  simp only [dotProduct_sum, dotProduct_smul, h, smul_zero, Finset.sum_const_zero]

/-- On a minimizing support point, the zero chart exponent detects the vertex. -/
private theorem chartExponent_eq_zero_iff [Fintype σ]
    (b : Module.Basis σ ℤ (σ → ℤ)) (v u : σ → ℤ)
    (hu : ∀ i, 0 ≤ dotProduct (u - v) (b i)) :
    chartExponent b v u = 0 ↔ u = v := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply eq_zero_of_basis_dotProduct b
    intro i
    have hi := congrArg (fun d : σ →₀ ℕ => d i) h
    simp only [chartExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
      Finsupp.zero_apply, Int.toNat_eq_zero] at hi
    exact le_antisymm hi (hu i)
  · rintro rfl
    ext i
    simp [chartExponent]

/-- The chart equation has constant coefficient `f_v`: the origin of the chart
(the torus-fixed section) lies off `D` exactly when `f_v` is a unit. -/
theorem constantCoeff_chartPolynomial [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ)
    (hv : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - v) (b i)) :
    constantCoeff (chartPolynomial f b v) = f.coeff v := by
  classical
  simp only [chartPolynomial, map_sum, constantCoeff_monomial]
  have he : ∀ u ∈ f.coeff.support,
      (if chartExponent b v u = 0 then f.coeff u else 0) =
        (if u = v then f.coeff u else 0) := by
    intro u hu
    simp only [chartExponent_eq_zero_iff b v u (hv u hu)]
  rw [Finset.sum_congr rfl he]
  by_cases hmem : v ∈ f.coeff.support
  · simp [hmem]
  · simp [hmem, Finsupp.notMem_support_iff.mp hmem]

/-- With a unit vertex coefficient, the origin of the chart lies off `D`; this is
the hypothesis of `Projective.ToricFixedPoint.atOrigin`. -/
theorem isUnit_constantCoeff_chartPolynomial [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ)
    (hv : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - v) (b i))
    (hunit : IsUnit (f.coeff v)) :
    IsUnit (constantCoeff (chartPolynomial f b v)) := by
  rw [constantCoeff_chartPolynomial f b v hv]
  exact hunit

/-- With a unit vertex coefficient over a nontrivial ring, the chart equation is nonzero. -/
theorem chartPolynomial_ne_zero [Nontrivial R] [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ)
    (hv : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - v) (b i))
    (hunit : IsUnit (f.coeff v)) :
    chartPolynomial f b v ≠ 0 := by
  intro h
  have hc := isUnit_constantCoeff_chartPolynomial f b v hv hunit
  rw [h, map_zero] at hc
  exact not_isUnit_zero hc

/-- A lattice monomial evaluates in chart coordinates by pairing with the rays. -/
private theorem monomial_torusPoint [Fintype σ] {A : Type*} [CommRing A]
    (b : Module.Basis σ ℤ (σ → ℤ)) (y : σ → Aˣ) (u : σ → ℤ) :
    CHK.monomial A (torusPoint b y) u =
      ↑(∏ i, y i ^ dotProduct u (b i) : Aˣ) := by
  classical
  unfold CHK.monomial CHK.monomialUnit torusPoint
  congr 1
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  simp only [dotProduct, mul_comm]
  suffices ∀ t : Finset σ, (∏ j ∈ t, y i ^ (u j * b i j)) =
      y i ^ (∑ j ∈ t, u j * b i j) by exact this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih => simp [hj, ih, zpow_add]

/-- Nonnegative ray pairings identify polynomial and Laurent monomials. -/
theorem aeval_chartMonomial [Fintype σ] {A : Type*}
    [CommRing A] [Algebra R A] (b : Module.Basis σ ℤ (σ → ℤ))
    (v u : σ → ℤ) (hu : ∀ i, 0 ≤ dotProduct (u - v) (b i))
    (y : σ → Aˣ) (c : R) :
    aeval (fun i => (y i : A)) (monomial (chartExponent b v u) c) =
      algebraMap R A c * CHK.monomial A (torusPoint b y) (u - v) := by
  rw [aeval_monomial, Finsupp.prod_pow, monomial_torusPoint, Units.coe_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [chartExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  calc
    _ = ↑(y i ^ (dotProduct (u - v) (b i)).toNat) :=
      (Units.val_pow_eq_pow_val _ _).symm
    _ = ↑(y i ^ ((dotProduct (u - v) (b i)).toNat : ℤ)) := by rw [zpow_natCast]
    _ = _ := by rw [Int.toNat_of_nonneg (hu i)]

/-- On the torus part of the chart, the chart equation is `chi^(-v) f`. -/
theorem aeval_chartPolynomial_units [Fintype σ] {A : Type*} [CommRing A] [Algebra R A]
    (f : AddMonoidAlgebra R (σ → ℤ)) (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ)
    (hv : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - v) (b i)) (y : σ → Aˣ) :
    aeval (fun i => (y i : A)) (chartPolynomial f b v) =
      CHK.monomial A (torusPoint b y) (-v) * CHK.evalAlgHom R A (torusPoint b y) f := by
  classical
  rw [CHK.evalAlgHom, AddMonoidAlgebra.lift_apply]
  change _ = _ * (f.coeff.sum fun u c => c • CHK.monomial A (torusPoint b y) u)
  simp only [chartPolynomial, map_sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [aeval_chartMonomial b v u (hv u hu) y]
  rw [show u - v = -v + u by abel, CHK.monomial_add]
  simp only [Algebra.smul_def]
  ring

end Projective.ToricChart
