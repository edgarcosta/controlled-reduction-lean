import PoleReduction.DifferentialForms.CommonResidue.IntrinsicMixedReduction

/-! # Mixed denominators for logarithmic forms

Only the differential of the total incoming sum is assumed logarithmic.
Finite coordinates give integral primitive numerators at their native pole
bounds, and residue retains only the incoming scalar denominators.
-/

noncomputable section
open scoped BigOperators

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [Field K] [CharZero K]
  [CommRing P] [CommRing A] [Algebra R K] [Module.Flat R K] [Algebra R P] [Algebra R A]
  [Algebra P A] [IsScalarTower R P A]
  {I σ τ : Type*} [Finite I] [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  (y : I → P)
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (e : I ↪ σ) (eA : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (hyA : ∀ i, algebraMap P A (y i) =
    algebraMap (MvPolynomial τ R) A (MvPolynomial.X (eA i)))
  (t : P) [IsLocalization.Away t A]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "E" => fun q => (LogForms R A (fun i => algebraMap P A (y i)) q : Type _)
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "dgen" => dK R K P A y g eA hyA

/-- Mixed local reduction with the original scalar and strict pole denominators. -/
theorem log_mixed_reduction {J : Type*} [Fintype J] (q : ℕ)
    (s : J → ℕ) (c : J → R) (_hc : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J → E (q + 1)) (hp : ∀ j, eta j ∈ pole R P A y t (q + 1) (s j))
    (hd : dgen (q + 1) (mixedInput R K P A y (q + 1) c eta) ∈ LK R K P A y t (q + 2)) :
    ∃ beta : (j : J) → Fin (s j - 1) → E q, ∃ z : J → G q,
      (∀ j k, beta j k ∈ pole R P A y t q (k.val + 1)) ∧
      ∃ hl : mixedInput R K P A y (q + 1) c eta -
          dgen q (mixedPrimitive R K P A y q s c beta) ∈ LK R K P A y t (q + 1),
        resK R K P A y t hyS ht f e hy q ⟨_, hl⟩ =
          ∑ j, (algebraMap R K (c j))⁻¹ • divToK R K P y t q (z j) := by
  simp only [dK, Intrinsic.dE_eq_dP] at hd ⊢
  exact Intrinsic.log_mixed_reduction R K P A y t hyS ht q s c _hc eta hp hd

end Projective.CommonResidue
