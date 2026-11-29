import PoleReduction.DifferentialForms.CommonResidue.LogDifferentialIdentities
import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalParts

/-! # Differentiation of actual logarithmic principal parts

Regular forms are stable under differentiation. The quotient differential
therefore comes from the actual localized differential. The product rule
identifies its numerator and bounds the increase in pole order by one.
-/

noncomputable section
set_option maxSynthPendingDepth 8

namespace Projective.CommonResidue

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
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

include f e hy in
/-- Differentiation preserves the image of regular logarithmic forms. -/
theorem dE_mem_regular (q : ℕ)
    (w : LogForms R A (fun i => algebraMap P A (y i)) q)
    (hw : w ∈ LinearMap.range (reg R P A y q)) :
    dE R A (fun i => algebraMap P A (y i)) g eA hyA q w ∈
      LinearMap.range (reg R P A y (q + 1)) := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨dP R P y f e hy q v,
    logFormMap_exteriorDerivative R P y f e hy A g eA hyA q v⟩

/-- The actual differential modulo regular logarithmic forms. -/
def quotientD (q : ℕ) : Q R P A y q →ₗ[R] Q R P A y (q + 1) := by
  let J := LinearMap.range (reg R P A y q)
  let K := LinearMap.range (reg R P A y (q + 1))
  let F := (J.restrictScalars R).mapQ (K.restrictScalars R)
    (dE R A (fun i => algebraMap P A (y i)) g eA hyA q)
    (fun w hw => dE_mem_regular R P A y f g e eA hy hyA q w hw)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp] theorem quotientD_classOf (q : ℕ)
    (w : LogForms R A (fun i => algebraMap P A (y i)) q) :
    quotientD R P A y f g e eA hy hyA q (classOf R P A y q w) =
      classOf R P A y (q + 1)
        (dE R A (fun i => algebraMap P A (y i)) g eA hyA q w) := rfl

/-- The quotient differential squares to zero. -/
theorem quotientD_sq (q : ℕ) (x : Q R P A y q) :
    quotientD R P A y f g e eA hy hyA (q + 1)
      (quotientD R P A y f g e eA hy hyA q x) = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change quotientD R P A y f g e eA hy hyA (q + 1)
    (quotientD R P A y f g e eA hy hyA q (classOf R P A y q w)) = 0
  rw [quotientD_classOf, quotientD_classOf, logExteriorDerivative_sq, map_zero]

variable (t : P) [IsLocalization.Away t A]

/-- The corrected numerator of a differential of pole order at most `s`. -/
def differentialNumerator (q s : ℕ) : LogForms R P y q →ₗ[R] LogForms R P y (q + 1) :=
  t • dP R P y f e hy q - s •
    ((logWedgeLeft R P y q (LogCotangent.d R P y t)).restrictScalars R)

/-- The quotient rule has an integral numerator and loses at most one pole order. -/
theorem dE_divide (q s : ℕ) (w : LogForms R P y q) :
    dE R A (fun i => algebraMap P A (y i)) g eA hyA q
      (divide R P A y t q s w) =
      divide R P A y t (q + 1) (s + 1)
        (differentialNumerator R P y f e hy t q s w) := by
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
  change logExteriorDerivative R A _ g eA hyA q (u ^ s • reg R P A y q w) =
    u ^ (s + 1) • reg R P A y (q + 1)
      (differentialNumerator R P y f e hy t q s w)
  simp only [reg]
  rw [logExteriorDerivative_smul, hd,
    ← logFormMap_exteriorDerivative R P y f e hy A g eA hyA q w]
  simp only [differentialNumerator, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.restrictScalars_apply, map_sub, map_smul, map_nsmul]
  rw [show logFormMap R P y A (q + 1) (logWedgeLeft R P y q (LogCotangent.d R P y t) w) =
      logWedgeLeft R A (fun i => algebraMap P A (y i)) q
        (LogCotangent.d R A (fun i => algebraMap P A (y i)) (algebraMap P A t))
        (logFormMap R P y A q w) from by
          exact (logFormMap_wedgeLeft R P y A q _ w).trans
            (by rw [LogCotangent.restrictionLinear_d])]
  change _ = u ^ (s + 1) •
    (algebraMap P A t • logFormMap R P y A (q + 1) (dP R P y f e hy q w) -
      s • logWedgeLeft R A _ q (LogCotangent.d R A _ (algebraMap P A t))
        (logFormMap R P y A q w))
  simp only [smul_sub, smul_smul, hpow]
  rw [← Nat.cast_smul_eq_nsmul A]
  module

/-- The actual quotient differential preserves the bounded stages with one extra pole. -/
theorem quotientD_mem_PP (q s : ℕ) (x : Q R P A y q) (hx : x ∈ PP R P A y t q s) :
    quotientD R P A y f g e eA hy hyA q x ∈ PP R P A y t (q + 1) (s + 1) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨differentialNumerator R P y f e hy t q s w, ?_⟩
  change classOf R P A y (q + 1) _ =
    quotientD R P A y f g e eA hy hyA q (classOf R P A y q _)
  rw [quotientD_classOf, dE_divide R P A y f g e eA hy hyA t]

/-- The bounded map is induced by the actual localized differential. -/
def boundedD (q s : ℕ) : PP R P A y t q s →ₗ[R] PP R P A y t (q + 1) (s + 1) :=
  ((quotientD R P A y f g e eA hy hyA q).comp
    ((PP R P A y t q s).subtype.restrictScalars R)).codRestrict
      ((PP R P A y t (q + 1) (s + 1)).restrictScalars R)
      (fun x => quotientD_mem_PP R P A y f g e eA hy hyA t q s x x.property)

@[simp] theorem boundedD_numerator (q s : ℕ) (w : LogForms R P y q) :
    boundedD R P A y f g e eA hy hyA t q s (numerator R P A y t q s w) =
      numerator R P A y t (q + 1) (s + 1)
        (differentialNumerator R P y f e hy t q s w) := by
  apply Subtype.ext
  exact congrArg (classOf R P A y (q + 1)) (dE_divide R P A y f g e eA hy hyA t q s w)

/-- Consecutive bounded differentials vanish. -/
theorem boundedD_sq (q s : ℕ) (x : PP R P A y t q s) :
    boundedD R P A y f g e eA hy hyA t (q + 1) (s + 1)
      (boundedD R P A y f g e eA hy hyA t q s x) = 0 := by
  apply Subtype.ext
  exact quotientD_sq R P A y f g e eA hy hyA q x

end Projective.CommonResidue
