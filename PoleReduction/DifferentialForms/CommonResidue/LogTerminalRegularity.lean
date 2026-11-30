import PoleReduction.DifferentialForms.CommonResidue.LogScalarDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogScalarMembership
import PoleReduction.DifferentialForms.CommonResidue.LogStageInclusions

/-! # Terminal regularity for logarithmic functions

A function with logarithmic differential has no negative normal weights:
the coefficient at weight `-k` is killed by `k`, which is invertible in
characteristic zero. Finite principal parts then detect regularity.
-/

noncomputable section
open scoped TensorProduct
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [Field K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

private theorem exists_pole_bound (q : ℕ)
    (w : LogForms R A (fun i => algebraMap P A (y i)) q) :
    ∃ s, w ∈ pole R P A y t q s := by
  let := reg_isLocalizedModule R P A y t q
  obtain ⟨⟨v, ⟨_, s, rfl⟩⟩, hv⟩ := IsLocalizedModule.surj (.powers t) (reg R P A y q) w
  refine ⟨s, v, ?_⟩
  change IsLocalization.Away.invSelf (S := A) t ^ s • reg R P A y q v = w
  rw [← hv]
  change IsLocalization.Away.invSelf (S := A) t ^ s • (algebraMap P A (t ^ s) • w) = w
  rw [map_pow, smul_smul, ← mul_pow, mul_comm _ (algebraMap P A t),
    IsLocalization.Away.mul_invSelf, one_pow, one_smul]

set_option maxHeartbeats 1000000 in
-- Comparing finite-stage inclusions expands tensor-product maps.
private theorem exists_finite_class (q : ℕ) (w : EK R K P A y q) :
    ∃ s, ∃ x : PPK R K P A y t q s,
      classK R K P A y q w = ppKMap R K P A y t q s x := by
  induction w using TensorProduct.inductionOn with
  | tmul a w =>
    obtain ⟨s, hs⟩ := exists_pole_bound R P A y t q w
    exact ⟨s, a ⊗ₜ[R] poleClass R P A y t q s w hs, rfl⟩
  | add w z hw hz =>
    obtain ⟨s, x, hx⟩ := hw
    obtain ⟨n, v, hv⟩ := hz
    refine ⟨max s n, incKLE R K P A y t q (le_max_left s n) x +
      incKLE R K P A y t q (le_max_right s n) v, ?_⟩
    rw [map_add, map_add, ppKMap_incKLE, ppKMap_incKLE, hx, hv]

variable [Module.Flat R K]

private theorem mem_LK_zero_iff (w : EK R K P A y 0) :
    w ∈ LK R K P A y t 0 ↔ classK R K P A y 0 w = 0 := by
  have hzero : divide R P A y t 0 0 = reg R P A y 0 := by
    ext x
    simp [divide]
  have h : (classK R K P A y 0).ker = LK R K P A y t 0 := by
    rw [classK, LogScalarExtension.ker_baseChange]
    congr 1
    ext x
    change classOf R P A y 0 x = 0 ↔ x ∈ pole R P A y t 0 0
    rw [pole, hzero]
    exact Submodule.Quotient.mk_eq_zero (LinearMap.range (reg R P A y 0))
  rw [← h]
  rfl

variable [CharZero K]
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

local notation "HK" => H R K P y t
local notation "coordinatesZeroK" => coordZeroK R K P A y t hyS ht f e hy
local notation "dgen" => dK R K P A y g eA hyA
local notation "bd" => boundedDK R K P A y f g e eA hy hyA t

include f e hy hyS ht
set_option maxHeartbeats 1000000 in
-- The finite-coordinate comparison normalizes scalar-extended quotient maps.
/-- A localized function with logarithmic differential is regular along the normal divisor. -/
theorem log_terminal_regularity (w : EK R K P A y 0)
    (hd : dgen 0 w ∈ LK R K P A y t 1) : w ∈ LK R K P A y t 0 := by
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨s, x, hx⟩ := exists_finite_class R K P A y t 0 w
  have hdx : classK R K P A y 1 (dgen 0 w) =
      ppKMap R K P A y t 1 (s + 1) (bd 0 s x) := by
    rw [classK_dK R K P A y f g e eA hy hyA, hx, ppKMap_boundedDK]
  have hlog := (mem_LK_iff_coordK R K P A y t hyS ht f e hy 0 s _ _ hdx).mp hd
  rw [coordZeroK_d R K P A y f g e eA hy hyA t hyS ht] at hlog
  have hz : x = 0 := by
    apply coordinatesZeroK s |>.injective
    rw [map_zero]
    funext i
    have hn := congrArg (fun z => z.2 i.succ) hlog
    change PolarCoefficientComplex.normalWeight K (HK 0) s (coordinatesZeroK s x) i.succ = 0 at hn
    rw [PolarCoefficientComplex.normalWeight_succ, neg_eq_zero] at hn
    have hc : ((i.val + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
    have hs : ((i.val + 1 : ℕ) : K) • coordinatesZeroK s x i = 0 := by
      simpa only [Nat.cast_smul_eq_nsmul] using hn
    exact (smul_eq_zero.mp hs).resolve_left hc
  apply (mem_LK_zero_iff R K P A y t w).mpr
  rw [hx, hz, map_zero]

end Projective.CommonResidue
