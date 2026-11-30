import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.Binomial

/-!
# Dwork's polynomial Frobenius lift

Witt Frobenius on coefficients and the substitution `x_i -> x_i^p` define the lift.
Its difference from the `p`-th power is divisible by `p`. The binomial theorem
also gives the finite polynomial regrouping in Costa's thesis, Lemma 1.10.
-/

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace Projective.DworkLift

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] {σ : Type*}

/-- Dwork's Frobenius lift on `W[x]` (Costa, Section 1.2.3): the Witt vector Frobenius
on coefficients, and `x_i -> x_i ^ p` on variables. -/
def lift : MvPolynomial σ (WittVector p k) →+* MvPolynomial σ (WittVector p k) :=
  (expand p).toRingHom.comp (MvPolynomial.map WittVector.frobenius)

/-- The lift sends each variable to its `p`-th power. -/
@[simp] theorem lift_X (i : σ) :
    lift (X i : MvPolynomial σ (WittVector p k)) = X i ^ p := by
  simp [lift]

/-- On constants the lift is Witt Frobenius. -/
@[simp] theorem lift_C (c : WittVector p k) :
    lift (C c : MvPolynomial σ (WittVector p k)) = C (WittVector.frobenius c) := by
  simp [lift]

/-- The lift multiplies the (integer) degree of a homogeneous polynomial by `p`. -/
theorem lift_isWeightedHomogeneous {u : MvPolynomial σ (WittVector p k)} {e : ℤ}
    (h : u.IsWeightedHomogeneous (1 : σ → ℤ) e) :
    (lift u).IsWeightedHomogeneous (1 : σ → ℤ) ((p : ℤ) * e) := by
  classical
  intro v hv
  have hs : v ∈ (expand p (MvPolynomial.map WittVector.frobenius u)).support :=
    mem_support_iff.mpr hv
  rw [support_expand _ (Fact.out : p.Prime).ne_zero] at hs
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
  have hw0 : u.coeff w ≠ 0 := by
    intro hz
    simpa [coeff_map, hz] using mem_support_iff.mp hw
  change Finsupp.weight (1 : σ → ℤ) (p • w) = _
  rw [map_nsmul, h hw0, nsmul_eq_mul]

variable [CharP k p] [PerfectRing k p]

/-- `p` divides `sigma(u) - u ^ p` in `W[x]`; for `u = f` this is the divisibility
used in (1.6). -/
theorem exists_lift_sub_pow_eq (u : MvPolynomial σ (WittVector p k)) :
    ∃ g, lift u - u ^ p = C (p : WittVector p k) * g := by
  have hmap : MvPolynomial.map (WittVector.constantCoeff : WittVector p k →+* k)
      (lift u - u ^ p) = 0 := by
    have hc : (WittVector.constantCoeff : WittVector p k →+* k).comp
        WittVector.frobenius = (frobenius k p).comp WittVector.constantCoeff := by
      ext x
      exact WittVector.coeff_frobenius_charP p x 0
    simp only [map_sub, map_pow, lift, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_expand]
    rw [map_map, hc, ← map_map, ← map_expand, map_frobenius_expand]
    exact sub_self _
  have hm : lift u - u ^ p ∈ Ideal.map C
      (RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k)) := by
    rw [← MvPolynomial.ker_map]
    exact hmap
  rw [WittVector.ker_constantCoeff, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hm
  obtain ⟨g, hg⟩ := hm
  exact ⟨g, hg⟩

/-- The graded form: for `u` homogeneous of degree `e`, the quotient can be taken
homogeneous of degree `p * e`. -/
theorem exists_homogeneous_lift_sub_pow_eq {u : MvPolynomial σ (WittVector p k)} {e : ℤ}
    (h : u.IsWeightedHomogeneous (1 : σ → ℤ) e) :
    ∃ g : MvPolynomial σ (WittVector p k),
      g.IsWeightedHomogeneous (1 : σ → ℤ) ((p : ℤ) * e) ∧
        lift u - u ^ p = C (p : WittVector p k) * g := by
  obtain ⟨g, hg⟩ := exists_lift_sub_pow_eq u
  have hdiff : (lift u - u ^ p).IsWeightedHomogeneous (1 : σ → ℤ) ((p : ℤ) * e) :=
    (lift_isWeightedHomogeneous h).sub (by simpa [nsmul_eq_mul] using h.pow p)
  refine ⟨weightedHomogeneousComponent (1 : σ → ℤ) ((p : ℤ) * e) g,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rw [← weightedHomogeneousComponent_C_mul, ← hg, hdiff.weightedHomogeneousComponent_same]

end Projective.DworkLift

namespace Projective.DworkLift

/-- The binomial coefficient `binom(-m, i)` of (1.6), as an integer. -/
def negBinom (m i : ℕ) : ℤ := Ring.choose (-(m : ℤ)) i

/-- Costa's coefficient `D_{j,m}` of Lemma 1.10, for the truncation index `N`. -/
def lemma110Coeff (m N j : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico j N, (-1) ^ (i + j) * negBinom m i * (i.choose j : ℤ)

/-- The formal rewrite in the proof of Lemma 1.10, after clearing the common
denominator `B ^ (N - 1)` (with `A = sigma(f)`, `B = f ^ p`). It holds in every
commutative ring and for arbitrary coefficients `c`. -/
theorem regroup {S : Type*} [CommRing S] (A B : S) (c : ℕ → S) (N : ℕ) :
    ∑ i ∈ Finset.range N, c i * (A - B) ^ i * B ^ (N - 1 - i) =
      ∑ j ∈ Finset.range N,
        (∑ i ∈ Finset.Ico j N, (-1) ^ (i + j) * c i * (i.choose j : S)) *
          A ^ j * B ^ (N - 1 - j) := by
  classical
  calc
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        (-1) ^ (i + j) * c i * (i.choose j : S) * A ^ j * B ^ (N - 1 - j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [sub_pow, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hij : j ≤ i := by simpa using hj
      have hiN : i < N := Finset.mem_range.mp hi
      have he : i - j + (N - 1 - i) = N - 1 - j := by omega
      rw [show (-1 : S) ^ (j + i) = (-1 : S) ^ (i + j) by rw [Nat.add_comm]]
      calc
        _ = (-1) ^ (i + j) * c i * (i.choose j : S) * A ^ j *
            (B ^ (i - j) * B ^ (N - 1 - i)) := by ring
        _ = _ := by rw [← pow_add, he]
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico j N,
        (-1) ^ (i + j) * c i * (i.choose j : S) * A ^ j * B ^ (N - 1 - j) := by
      apply Finset.sum_comm'
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
    _ = _ := by simp only [Finset.sum_mul]

end Projective.DworkLift
