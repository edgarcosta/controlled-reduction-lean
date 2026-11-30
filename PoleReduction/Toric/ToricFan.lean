import PoleReduction.Toric.ToricChartTransversality

/-! # Smooth fans refining the Newton polytope

The fan records lattice bases and minimizing support points for its maximal cones.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u

namespace Projective.ToricChart

variable {R : Type u} [CommRing R] {σ : Type u}

/-! ## Part A: smooth fans given as data -/

/-- A smooth complete fan refining the normal fan of the Newton polytope of `f`,
given by its maximal cones. A maximal cone `c` is spanned by the lattice basis
`basis c` of `N = Z^sigma` (its primitive ray generators); a face of `c` is the cone
on a subset of these rays, so faces need no separate data. `vertex c` is a support
point of `f` minimized on every ray of `c`, hence on the whole cone: this is the
refinement of the normal fan. `inter` says that two maximal cones meet along the cone
on their common rays, tested on lattice points (`(basis c).repr w` are the coordinates
of `w` in the rays of `c`), and `complete` that the cones cover `N`. -/
structure SmoothFan [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ)) where
  /-- The index type of the maximal cones. -/
  Cone : Type u
  [fintypeCone : Fintype Cone]
  [decEqCone : DecidableEq Cone]
  /-- The ray generators of a maximal cone, a lattice basis. -/
  basis : Cone → Module.Basis σ ℤ (σ → ℤ)
  /-- The support point minimized on the cone. -/
  vertex : Cone → σ → ℤ
  vertex_mem : ∀ c, vertex c ∈ f.coeff.support
  vertex_le : ∀ c, ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - vertex c) (basis c i)
  inter : ∀ c c' (w : σ → ℤ), (∀ i, 0 ≤ (basis c).repr w i) → (∀ j, 0 ≤ (basis c').repr w j) →
    ∀ i, basis c i ∉ Set.range (basis c') → (basis c).repr w i = 0
  complete : ∀ w : σ → ℤ, ∃ c, ∀ i, 0 ≤ (basis c).repr w i

namespace SmoothFan

attribute [instance] fintypeCone decEqCone

variable [Fintype σ] {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

/-- The chart equation `s_c = chi^(-v_c) f` of the cone `c`. -/
def equation (c : F.Cone) : MvPolynomial σ R :=
  chartPolynomial f (F.basis c) (F.vertex c)

/-- Face nondegeneracy makes every chart equation transverse (previous step). -/
theorem chartTransverse_equation (hf : FaceNondegenerate f) (c : F.Cone) :
    ChartTransverse (F.equation c) :=
  chartTransverse_of_faceNondegenerate f (F.basis c) (F.vertex c) (F.vertex_mem c)
    (F.vertex_le c) hf

/-- The chart equation has the nonzero constant term `f_(v_c)`. -/
theorem equation_ne_zero (c : F.Cone) : F.equation c ≠ 0 := by
  intro h
  have hc := constantCoeff_chartPolynomial f (F.basis c) (F.vertex c) (F.vertex_le c)
  rw [← equation, h, map_zero] at hc
  exact (Finsupp.mem_support_iff.mp (F.vertex_mem c)) hc.symm

/-- The coordinates of the chart `c` whose rays are also rays of `c'`. -/
def commonRays (c c' : F.Cone) : Finset σ :=
  Finset.univ.filter (fun i => ∃ j, F.basis c' j = F.basis c i)

/-- Membership records the equality of the two ray generators. -/
theorem mem_commonRays {c c' : F.Cone} {i : σ} :
    i ∈ F.commonRays c c' ↔ ∃ j, F.basis c' j = F.basis c i := by
  simp [commonRays]

/-- The exponent of the coordinate `y_i` of `c` in the coordinate `y'_j` of `c'`: the
pairing of the dual vector `m'_j` of the basis of `c'` with the ray `b_i` of `c`. -/
def transitionExponent (c c' : F.Cone) (i j : σ) : ℤ :=
  (F.basis c').repr (F.basis c i) j

/-- On a common ray the exponents form a coordinate vector. -/
theorem transitionExponent_common [DecidableEq σ] (c c' : F.Cone) (i j : σ)
    (h : F.basis c' j = F.basis c i) (l : σ) :
    F.transitionExponent c c' i l = if l = j then 1 else 0 := by
  classical
  rw [transitionExponent, ← h, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- Both vertices minimize a common ray, so they pair equally with it. -/
theorem dotProduct_vertex_sub_common (c c' : F.Cone) (i j : σ)
    (h : F.basis c' j = F.basis c i) :
    dotProduct (F.vertex c - F.vertex c') (F.basis c i) = 0 := by
  have h₁ : 0 ≤ dotProduct (F.vertex c' - F.vertex c) (F.basis c i) :=
    F.vertex_le c (F.vertex c') (F.vertex_mem c') i
  have h₂ : 0 ≤ dotProduct (F.vertex c - F.vertex c') (F.basis c' j) :=
    F.vertex_le c' (F.vertex c) (F.vertex_mem c) j
  rw [h] at h₂
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h₁ h₂ ⊢
  omega

end SmoothFan


end Projective.ToricChart
