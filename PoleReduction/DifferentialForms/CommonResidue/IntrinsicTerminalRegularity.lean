import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarDifferential
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarMembership
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicStageInclusions

/-! In characteristic zero, a function with logarithmic differential has no negative normal weights. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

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
    refine (map_add (classK R K P A y q) w z).trans ?_
    refine (congrArg₂ (fun a b : K ⊗[R] Q R P A y q => a + b) hx hv).trans ?_
    refine (congrArg₂ (fun a b : K ⊗[R] Q R P A y q => a + b)
      (ppKMap_incKLE R K P A y t q (le_max_left s n) x).symm
      (ppKMap_incKLE R K P A y t q (le_max_right s n) v).symm).trans ?_
    exact (map_add (ppKMap R K P A y t q (max s n)) _ _).symm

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
  [Finite I]
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "HK" => H R K P y t
local notation "coordinatesZeroK" => coordZeroK R K P A y t hyS ht
local notation "dgen" => dK R K P A y
local notation "bd" => boundedDK R K P A y t

include hyS ht

theorem log_terminal_regularity (w : EK R K P A y 0)
    (hd : dgen 0 w ∈ LK R K P A y t 1) : w ∈ LK R K P A y t 0 := by
  obtain ⟨s, x, hx⟩ := exists_finite_class R K P A y t 0 w
  have hdx : classK R K P A y 1 (dgen 0 w) =
      ppKMap R K P A y t 1 (s + 1) (bd 0 s x) := by
    rw [classK_dK R K P A y, hx, ppKMap_boundedDK]
  have hlog := (mem_LK_iff_coordK R K P A y t hyS ht 0 s _ _ hdx).mp hd
  rw [coordZeroK_d R K P A y t hyS ht] at hlog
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

end Projective.CommonResidue.Intrinsic
