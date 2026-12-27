import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The Jacobian condition for a formally smooth affine hypersurface

If R[y]/(g) is formally smooth over a domain R, then g has no point, over any
nontrivial ring receiving R, at which g and all its partial derivatives vanish,
unless g = 0. The proof uses the section of R[y]/(g^2) -> R[y]/(g) given by
formal smoothness and a first-order Taylor expansion.
-/

noncomputable section

open MvPolynomial

namespace Projective.Hypersurface

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

/-- First-order Taylor expansion along the direction t * c. -/
theorem exists_taylor_one (t : MvPolynomial σ R) (c : σ → MvPolynomial σ R)
    (q : MvPolynomial σ R) :
    ∃ h, aeval (fun i ↦ X i + t * c i) q = q + t * ∑ i, c i * pderiv i q + t ^ 2 * h := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨h₁, h₁'⟩ := hp
    obtain ⟨h₂, h₂'⟩ := hq
    refine ⟨h₁ + h₂, ?_⟩
    simp only [map_add, h₁', h₂', mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    obtain ⟨h, h'⟩ := hp
    refine ⟨h * (X j + t * c j) + c j * ∑ i, c i * pderiv i p, ?_⟩
    have hs : ∑ i, c i * pderiv i (p * X j) = (∑ i, c i * pderiv i p) * X j + c j * p := by
      simp only [pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · classical
        simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [map_mul, aeval_X, h', hs]
    ring

/-- A formally smooth hypersurface R[y]/(g) over a domain has no singular point
over a nontrivial ring, unless g = 0. -/
theorem eq_zero_of_formallySmooth_of_singular [IsDomain R] (g : MvPolynomial σ R)
    [Algebra.FormallySmooth R (MvPolynomial σ R ⧸ Ideal.span {g})]
    {L : Type*} [CommRing L] [Nontrivial L] (c : R →+* L) (x : σ → L)
    (h₀ : eval₂ c x g = 0) (h : ∀ i, eval₂ c x (pderiv i g) = 0) : g = 0 := by
  set I := Ideal.span {g}
  let f := Ideal.Quotient.mkₐ R I
  have hker : RingHom.ker f.toRingHom = I := Ideal.Quotient.mkₐ_ker R I
  obtain ⟨s, hs⟩ := (Algebra.FormallySmooth.iff_split_surjection f
    (Ideal.Quotient.mkₐ_surjective R I)).mp inferInstance
  -- The section moves each coordinate by a multiple of g, modulo g^2.
  have hmove : ∀ i, ∃ ci, s (f (X i)) = Ideal.Quotient.mk _ (X i + g * ci) := by
    intro i
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s (f (X i)))
    have h1 : f.kerSquareLift (s (f (X i))) = f (X i) := congr($hs (f (X i)))
    rw [← ha] at h1
    have h2 : a - X i ∈ I := by
      rw [← Ideal.Quotient.eq]
      exact h1
    obtain ⟨ci, hci⟩ := Ideal.mem_span_singleton'.mp h2
    exact ⟨ci, by rw [← ha]; congr 1; linear_combination -hci⟩
  choose c' hc' using hmove
  obtain ⟨h₂, hT⟩ := exists_taylor_one g c' g
  -- Both sides agree with s after the quotient map on the generators.
  have hcomp : s.comp f = (Ideal.Quotient.mkₐ R (RingHom.ker f.toRingHom ^ 2)).comp
      (aeval fun i ↦ X i + g * c' i) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, hc' i, AlgHom.comp_apply, aeval_X]
    rfl
  have hzero : Ideal.Quotient.mk (RingHom.ker f.toRingHom ^ 2)
      (aeval (fun i ↦ X i + g * c' i) g) = 0 := by
    have := congr($hcomp g)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    rw [← this]
    have : f g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, hker, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton', hT] at hzero
  obtain ⟨k, hk⟩ := hzero
  have hprod : g * (1 + ∑ i, c' i * pderiv i g + g * h₂ - k * g) = 0 := by
    linear_combination -hk
  rcases mul_eq_zero.mp hprod with hg | hu
  · exact hg
  · have := congrArg (eval₂ c x) hu
    simp [eval₂_add, eval₂_mul, eval₂_sub, eval₂_sum, h₀, h] at this

end Hypersurface

end Projective
