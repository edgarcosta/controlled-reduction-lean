import PoleReduction.DifferentialForms.CommonResidue.IntrinsicDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartDifferential

/-! The intrinsic differential preserves regular forms and raises pole bounds by at most one. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} [Finite I]
  (y : I → P)
theorem dE_mem_regular (q : ℕ)
    (w : LogForms R A (fun i => algebraMap P A (y i)) q)
    (hw : w ∈ LinearMap.range (reg R P A y q)) :
    dP R A (fun i => algebraMap P A (y i)) q w ∈
      LinearMap.range (reg R P A y (q + 1)) := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨dP R P y q v,
    logFormMap_dP R P y A q v⟩

def quotientD (q : ℕ) : Q R P A y q →ₗ[R] Q R P A y (q + 1) := by
  let J := LinearMap.range (reg R P A y q)
  let K := LinearMap.range (reg R P A y (q + 1))
  let F := (J.restrictScalars R).mapQ (K.restrictScalars R)
    (dP R A (fun i => algebraMap P A (y i)) q)
    (fun w hw => dE_mem_regular R P A y q w hw)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp] theorem quotientD_classOf (q : ℕ)
    (w : LogForms R A (fun i => algebraMap P A (y i)) q) :
    quotientD R P A y q (classOf R P A y q w) =
      classOf R P A y (q + 1)
        (dP R A (fun i => algebraMap P A (y i)) q w) := rfl

variable (t : P) [IsLocalization.Away t A]
def differentialNumerator (q s : ℕ) : LogForms R P y q →ₗ[R] LogForms R P y (q + 1) :=
  t • dP R P y q - s •
    ((logWedgeLeft R P y q (LogCotangent.d R P y t)).restrictScalars R)

theorem dE_divide (q s : ℕ) (w : LogForms R P y q) :
    dP R A (fun i => algebraMap P A (y i)) q
      (divide R P A y t q s w) =
      divide R P A y t (q + 1) (s + 1)
        (differentialNumerator R P y t q s w) := by
  let u := IsLocalization.Away.invSelf (S := A) t
  have hu : u * algebraMap P A t = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf t
  have hd : LogCotangent.d R A (fun i => algebraMap P A (y i)) (u ^ s) =
      -((s : A) * u ^ (s + 1)) •
        LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, Derivation.leibniz, ih,
        (LogCotangent.d R A (fun i => algebraMap P A (y i))).leibniz_of_mul_eq_one hu]
      simp only [Nat.cast_add, Nat.cast_one, smul_smul, pow_succ]
      module
  have hpow : u ^ (s + 1) * algebraMap P A t = u ^ s := by
    rw [pow_succ, mul_assoc, hu, mul_one]
  change dP R A _ q (u ^ s • reg R P A y q w) =
    u ^ (s + 1) • reg R P A y (q + 1)
      (differentialNumerator R P y t q s w)
  simp only [reg]
  rw [dP_smul, hd,
    ← logFormMap_dP R P y A q w]
  simp only [differentialNumerator, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.restrictScalars_apply, map_sub, map_smul, map_nsmul]
  rw [show logFormMap R P y A (q + 1) (logWedgeLeft R P y q (LogCotangent.d R P y t) w) =
      logWedgeLeft R A (fun i => algebraMap P A (y i)) q
        (LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t))
        (logFormMap R P y A q w) from by
          exact (logFormMap_wedgeLeft R P y A q _ w).trans
            (by rw [LogCotangent.restrictionLinear_d])]
  change _ = u ^ (s + 1) •
    (algebraMap P A t • logFormMap R P y A (q + 1) (dP R P y q w) -
      s • logWedgeLeft R A _ q (LogCotangent.d R A _ (algebraMap P A t))
        (logFormMap R P y A q w))
  simp only [smul_sub, smul_smul, hpow]
  rw [← Nat.cast_smul_eq_nsmul A]
  module

theorem quotientD_mem_PP (q s : ℕ) (x : Q R P A y q) (hx : x ∈ PP R P A y t q s) :
    quotientD R P A y q x ∈ PP R P A y t (q + 1) (s + 1) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨differentialNumerator R P y t q s w, ?_⟩
  change classOf R P A y (q + 1) _ =
    quotientD R P A y q (classOf R P A y q _)
  rw [quotientD_classOf, dE_divide R P A y t]

def boundedD (q s : ℕ) : PP R P A y t q s →ₗ[R] PP R P A y t (q + 1) (s + 1) :=
  ((quotientD R P A y q).comp
    ((PP R P A y t q s).subtype.restrictScalars R)).codRestrict
      ((PP R P A y t (q + 1) (s + 1)).restrictScalars R)
      (fun x => quotientD_mem_PP R P A y t q s x x.property)

@[simp] theorem boundedD_numerator (q s : ℕ) (w : LogForms R P y q) :
    boundedD R P A y t q s (numerator R P A y t q s w) =
      numerator R P A y t (q + 1) (s + 1)
        (differentialNumerator R P y t q s w) := by
  apply Subtype.ext
  exact congrArg (classOf R P A y (q + 1)) (dE_divide R P A y t q s w)

end Projective.CommonResidue.Intrinsic
