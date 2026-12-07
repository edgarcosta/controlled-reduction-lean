import PoleReduction.DifferentialForms.CommonResidue.LogarithmicResidue

/-! The residue sequence for smooth logarithmic charts.
Finite normal coordinates detect the kernel, and the quotient construction
retains linearity over the original ring. -/

noncomputable section
set_option autoImplicit false

open scoped Pointwise
open Projective Projective.DifferentialForms

namespace Projective.CommonResidue

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} (y : I → P)
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hy : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) (ht : Function.Injective fun x : P => t * x)
  [hsmC : Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]

include hy ht hsmC

private theorem coordinates_zero_of_pow_smul_zero (q n : ℕ)
    (w : LogForms R P y (q + 1)) (hw : t ^ n • w = 0) (s : ℕ) :
    logNumeratorCoordinates R P y hy t ht q s (Submodule.Quotient.mk w) = 0 := by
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

set_option maxHeartbeats 800000 in
-- Normal-coordinate quotients carry both the base and chart scalar actions.
private theorem logWedge_regular_iff (A : Type*) [CommRing A]
    [Algebra R A] [Algebra P A] [IsScalarTower R P A] [IsLocalization.Away t A]
    (q : ℕ) (w : LogForms R P y q) :
    logWedge R P A y t q w ∈ LinearMap.range (reg R P A y (q + 1)) ↔
      logFormMap R P y (P ⧸ Ideal.span {t}) q w = 0 := by
  let v := logWedgeLeft R P y q (LogCotangent.d R P y t) w
  let F := logNumeratorCoordinates R P y hy t ht q 1
  have hv : F (Submodule.Quotient.mk v) =
      (0, fun _ => logFormMap R P y (P ⧸ Ideal.span {t}) q w) :=
    logNumeratorCoordinates_wedge_one R P y hy t ht q w
  constructor
  · rintro ⟨u, hu⟩
    let := reg_isLocalizedModule R P A y t (q + 1)
    have hreg : reg R P A y (q + 1) (v - t • u) = 0 := by
      rw [map_sub, map_smul, hu]
      exact sub_eq_zero.mpr (by
        change reg R P A y (q + 1) v = t • divide R P A y t (q + 1) 1 v
        simpa only [pow_one] using (divide_denom R P A y t (q + 1) 1 v).symm)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalizedModule.eq_zero_iff (.powers t) (reg R P A y (q + 1))).mp hreg
    have hz := coordinates_zero_of_pow_smul_zero R P y hy t ht q n (v - t • u) hn 1
    have htu : (Submodule.Quotient.mk (t • u) :
        QuotSMulTop (t ^ 1) (LogForms R P y (q + 1))) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨u, Submodule.mem_top, by rw [pow_one]⟩
    change F (Submodule.Quotient.mk (v - t • u)) = 0 at hz
    have hz' : F (Submodule.Quotient.mk v) = 0 := by
      simpa only [Submodule.Quotient.mk_sub, htu, sub_zero] using hz
    exact congrArg (fun z => z.2 (0 : Fin 1)) (hv.symm.trans hz')
  · intro hw
    have hz : (Submodule.Quotient.mk v :
        QuotSMulTop (t ^ 1) (LogForms R P y (q + 1))) = 0 := by
      apply F.injective
      rw [map_zero, hv, hw]
      rfl
    obtain ⟨u, _, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz)
    refine ⟨u, ?_⟩
    change reg R P A y (q + 1) u = divide R P A y t (q + 1) 1 v
    rw [← hu, divide_mul]

end Projective.CommonResidue

namespace Projective.CommonResidue

open Projective.CommonResidue

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} [Finite I] (y : I → P)
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hy : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [hsmP : Algebra.FormallySmooth (MvPolynomial I R) P]
  (t : P) (ht : Function.Injective fun x : P => t * x)
  [hsmC : Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]

local notation "A" => Localization.Away t
local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)

include hy ht hsmP hsmC

set_option maxHeartbeats 800000 in
-- The quotient and range constructions retain several scalar actions.
set_option linter.unusedSectionVars false in
set_option backward.isDefEq.respectTransparency false in
-- The residue rewrite must unfold the induced kernel and quotient maps.
/-- Finite normal coordinates identify logarithmic forms modulo regular forms
with forms on the divisor; the residue sends `dt/t` wedges to restriction. -/
theorem exists_surjective_residue_with_regular_kernel (q : Nat) :
    ∃ res : L R P A y t (q+1) →ₗ[P]
      LogForms R C (fun i => algebraMap P C (y i)) q,
      Function.Surjective res ∧
      (∀ z, res z = 0 ↔ z.val ∈ LinearMap.range (reg R P A y (q+1))) ∧
      (∀ w : LogForms R P y q, ∃ hz : logWedge R P A y t q w ∈ L R P A y t (q+1),
        res ⟨_,hz⟩ = logFormMap R P y C q w) := by
  let g := logGenerator R P A y t q
  let r := logFormMap R P y C q
  have hker (w : LogForms R P y q) : g w = 0 ↔ r w = 0 := by
    change classOf R P A y (q + 1) (logWedge R P A y t q w) = 0 ↔ _
    exact (Submodule.Quotient.mk_eq_zero _).trans
      (logWedge_regular_iff R P y hy t ht A q w)
  let lift := (LinearMap.ker g).liftQ r (by
    intro w hw
    exact (hker w).mp hw)
  let residue := lift.comp g.quotKerEquivRange.symm.toLinearMap
  have hresidue (w : LogForms R P y q) (hw : g w ∈ LinearMap.range g) :
      residue ⟨g w, hw⟩ = r w := by
    simp only [residue, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, lift, Submodule.mkQ_apply]
    rfl
  let c : L R P A y t (q + 1) →ₗ[P] LinearMap.range g :=
    ((classOf R P A y (q + 1)).comp (L R P A y t (q + 1)).subtype).codRestrict
      (LinearMap.range g) (fun z => (mem_L_iff R P A y t q z).mp z.property)
  let res := residue.comp c
  have hwedge (w : LogForms R P y q) :
      logWedge R P A y t q w ∈ L R P A y t (q + 1) :=
    Submodule.mem_sup_right ⟨w, rfl⟩
  have hformula (w : LogForms R P y q) : res ⟨_, hwedge w⟩ = r w :=
    hresidue w _
  refine ⟨res, ?_, ?_, fun w => ⟨hwedge w, hformula w⟩⟩
  · intro z
    obtain ⟨w, hw⟩ := logDivisorRestriction_surjective R P y t q z
    refine ⟨⟨_, hwedge w⟩, ?_⟩
    change res ⟨_, hwedge w⟩ = z
    exact (hformula w).trans hw
  · intro z
    obtain ⟨w, hw⟩ := (c z).property
    have hc : c z = ⟨g w, ⟨w, rfl⟩⟩ := Subtype.ext hw.symm
    have hr : res z = r w := by
      change residue (c z) = r w
      rw [hc, hresidue]
    have hz : z.val ∈ LinearMap.range (reg R P A y (q + 1)) ↔ g w = 0 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change classOf R P A y (q + 1) z.val = 0 ↔ g w = 0
      exact (congrArg (· = 0) hw).symm.to_iff
    rw [hr, hz]
    exact (hker w).symm

end Projective.CommonResidue
