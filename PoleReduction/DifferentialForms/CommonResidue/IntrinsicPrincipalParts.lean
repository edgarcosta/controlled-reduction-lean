import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidue

/-! Finite normal coordinates identify principal parts on smooth logarithmic charts.
They detect the localization kernel without a choice of polynomial chart. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct

namespace Projective.CommonResidue.Intrinsic

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P)
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [hsmC : Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective fun p : P => t * p)
  [IsLocalization.Away t A]
include hyS ht hsmC

private theorem positive_coordinates_zero (q n : ℕ)
    (w : LogForms R P y (q + 1)) (hw : t ^ n • w = 0) (s : ℕ) :
    logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w) = 0 := by
  induction n generalizing w s with
  | zero =>
    have hw' : w = 0 := by simpa only [pow_zero, one_smul] using hw
    rw [hw', Submodule.Quotient.mk_zero, map_zero]
  | succ n ih =>
    have htw : t ^ n • (t • w) = 0 := by
      rw [← mul_smul, ← pow_succ]
      exact hw
    have h := ih (t • w) htw (s + 1)
    rw [logNumeratorCoordinates_succ] at h
    apply Prod.ext
    · funext i
      exact congrArg (fun z => z.1 i.succ) h
    · funext i
      exact congrArg (fun z => z.2 i.succ) h

private theorem zero_coordinates_zero (n : ℕ)
    (w : LogForms R P y 0) (hw : t ^ n • w = 0) (s : ℕ) :
    logZeroNumeratorCoordinates R P y hyS t ht s (Submodule.Quotient.mk w) = 0 := by
  induction n generalizing w s with
  | zero =>
    have hw' : w = 0 := by simpa only [pow_zero, one_smul] using hw
    rw [hw', Submodule.Quotient.mk_zero, map_zero]
  | succ n ih =>
    have htw : t ^ n • (t • w) = 0 := by
      rw [← mul_smul, ← pow_succ]
      exact hw
    have h := ih (t • w) htw (s + 1)
    rw [logZeroNumeratorCoordinates_succ] at h
    funext i
    exact congrArg (fun z => z i.succ) h

private theorem jet_zero_of_pow_smul_zero (q n : ℕ)
    (w : LogForms R P y q) (hw : t ^ n • w = 0) (s : ℕ) :
    (Submodule.Quotient.mk w : QuotSMulTop (t ^ s) (LogForms R P y q)) = 0 := by
  cases q with
  | zero =>
    apply (logZeroNumeratorCoordinates R P y hyS t ht s).injective
    exact (zero_coordinates_zero R P y hyS t ht n w hw s).trans (map_zero _).symm
  | succ q =>
    apply (logNumeratorCoordinates R P y hyS t ht q s).injective
    exact (positive_coordinates_zero R P y hyS t ht q n w hw s).trans (map_zero _).symm

private theorem ker_classOf_divide (q s : ℕ) :
    LinearMap.ker ((classOf R P A y q).comp (divide R P A y t q s)) =
      t ^ s • (⊤ : Submodule P (LogForms R P y q)) := by
  ext w
  change classOf R P A y q (divide R P A y t q s w) = 0 ↔ _
  constructor
  · intro hw
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
    let := reg_isLocalizedModule R P A y t q
    have hz : reg R P A y q (w - t ^ s • v) = 0 := by
      rw [map_sub, map_smul, hv, divide_denom, sub_self]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalizedModule.eq_zero_iff (.powers t) (reg R P A y q)).mp hz
    have hj := jet_zero_of_pow_smul_zero R P y hyS t ht q n (w - t ^ s • v) hn s
    have hm : t ^ s • v ∈ t ^ s • (⊤ : Submodule P (LogForms R P y q)) :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, Submodule.mem_top, rfl⟩
    have hz' := (Submodule.Quotient.mk_eq_zero _).mp hj
    simpa only [sub_add_cancel] using add_mem hz' hm
  · intro hw
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    rw [divide_mul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩

def logNumeratorEquiv (q s : ℕ) :
    QuotSMulTop (t ^ s) (LogForms R P y q) ≃ₗ[P] PP R P A y t q s :=
  (Submodule.quotEquivOfEq _ _ (ker_classOf_divide R P A y hyS t ht q s).symm).trans
    ((classOf R P A y q).comp (divide R P A y t q s)).quotKerEquivRange

end Projective.CommonResidue.Intrinsic
