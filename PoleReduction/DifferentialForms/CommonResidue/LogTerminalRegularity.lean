import PoleReduction.DifferentialForms.CommonResidue.IntrinsicTerminalRegularity

/-! # Terminal regularity for logarithmic functions

A function with logarithmic differential has no negative normal weights:
the coefficient at weight `-k` is killed by `k`, which is invertible in
characteristic zero. Finite principal parts then detect regularity.
-/

noncomputable section

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [Field K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

variable [Module.Flat R K] [CharZero K]
  {σ τ : Type*} [Finite I] [Finite σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (e : I ↪ σ) (eA : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (hyA : ∀ i, algebraMap P A (y i) =
    algebraMap (MvPolynomial τ R) A (MvPolynomial.X (eA i)))
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "dgen" => dK R K P A y g eA hyA

include f e hy hyS ht
/-- A localized function with logarithmic differential is regular along the normal divisor. -/
theorem log_terminal_regularity (w : EK R K P A y 0)
    (hd : dgen 0 w ∈ LK R K P A y t 1) : w ∈ LK R K P A y t 0 := by
  simp only [dK, Intrinsic.dE_eq_dP] at hd
  exact Intrinsic.log_terminal_regularity R K P A y t hyS ht w hd

end Projective.CommonResidue
