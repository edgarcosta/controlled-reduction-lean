import PoleReduction.DifferentialForms.CommonResidue.LogarithmicNormalResidue
import PoleReduction.DifferentialForms.CommonResidue.LogarithmicBoundary
import PoleReduction.DifferentialForms.FinitePolarLogReduction

/-! # Geometric logarithmic membership and residue in every degree

The geometric logarithmic image is the pure normal weight-zero summand in
finite Laurent coordinates. Its residue is restriction of the numerator
to the divisor, so it identifies that image with the divisor forms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

namespace Projective.CommonResidue

variable (R P A : Type*) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "G" => fun q => (LogForms R C yC q : Type _)

/-- Every divisor logarithmic form lifts to a regular logarithmic form. -/
theorem logDivisorRestriction_surjective (q : ℕ) : Function.Surjective (logFormMap R P y C q) := by
  classical
  have hsur : Function.Surjective (algebraMap P C) := Ideal.Quotient.mk_surjective
  choose u hu using hsur
  intro w
  induction w using logForms_induction R C yC q with
  | hz => exact ⟨0, map_zero _⟩
  | ha w z hw hz =>
    obtain ⟨w', hw'⟩ := hw
    obtain ⟨z', hz'⟩ := hz
    exact ⟨w' + z', by rw [map_add, hw', hz']⟩
  | hv a v =>
    refine ⟨weightedLogWedge R P y q (u a) (fun i => (v i).map u id), ?_⟩
    rw [logFormMap_weightedLogWedge, hu]
    congr 1
    funext i
    cases v i with
    | inl b => exact congrArg Sum.inl (hu b)
    | inr i => rfl

/-- Inclusion of geometric logarithmic principal parts into the first pole stage. -/
def logToPoleOne (q : ℕ) : LinearMap.range (logGenerator R P A y t q) →ₗ[P]
    PP R P A y t (q + 1) 1 :=
  Submodule.inclusion (by
    rintro _ ⟨w, rfl⟩
    exact (logStage R P A y t q 0 w).property)

@[simp] theorem logToPoleOne_generator (q : ℕ) (w : LogForms R P y q) :
    logToPoleOne R P A y t q (logGeneratorInRange R P A y t q w) =
      logStage R P A y t q 0 w := rfl

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
  {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))

local notation "coordinates" => coord R P y hyS t ht A f e hy

set_option maxHeartbeats 2000000 in
-- The finite coordinates retain the original and divisor scalar actions.
/-- Every geometric logarithmic generator has its actual restriction in the residue slot. -/
theorem coord_logStage (q m : ℕ) (w : LogForms R P y q) :
    coordinates q (m + 1) (logStage R P A y t q m w) =
      FinitePolarLogReduction.residueSection R G m q (logFormMap R P y C q w) := by
  induction m with
  | zero =>
    change coordinates q 1 (numerator R P A y t (q + 1) 1
      (logWedgeLeft R P y q (LogCotangent.d R P y t) w)) = _
    rw [coord_numerator, logNumeratorCoordinates_wedge_one]
    apply Prod.ext
    · rfl
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  | succ m hm =>
    rw [← inc_logStage, coord_inc, hm]
    change (PolarCoefficientComplex.extend R (G (q + 1)) (m + 1) 0,
      Fin.snoc (Fin.cons (α := fun _ => G q) (logFormMap R P y C q w)
        (fun _ : Fin m => (0 : G q))) 0) =
        (0, Fin.cons (α := fun _ => G q) (logFormMap R P y C q w)
          (fun _ : Fin (m + 1) => (0 : G q)))
    rw [map_zero, ← Fin.cons_snoc_eq_snoc_cons]
    congr 2
    funext i
    cases i using Fin.lastCases <;> simp

set_option maxHeartbeats 2000000 in
-- The finite coordinates retain the original and divisor scalar actions.
/-- Finite coordinates recognize the actual geometric logarithmic image. -/
theorem log_membership (q m : ℕ) (x : PP R P A y t (q + 1) (m + 1)) :
    x.val ∈ LinearMap.range (logGenerator R P A y t q) ↔
      coordinates q (m + 1) x =
        FinitePolarLogReduction.logarithmicPart R G m q (coordinates q (m + 1) x) := by
  constructor
  · rintro ⟨w, hw⟩
    have hx : x = logStage R P A y t q m w :=
      Subtype.ext (hw.symm.trans (logStage_val R P A y t q m w).symm)
    rw [hx, coord_logStage, FinitePolarLogReduction.logarithmicPart_apply,
      FinitePolarLogReduction.residue_residueSection]
  · intro hx
    obtain ⟨w, hw⟩ := logDivisorRestriction_surjective R P y t q
      (PolarCoefficientComplex.residue R G m q (coordinates q (m + 1) x))
    have he : logStage R P A y t q m w = x := by
      apply (coordinates q (m + 1)).injective
      rw [coord_logStage, hw]
      exact hx.symm
    exact ⟨w, (logStage_val R P A y t q m w).symm.trans (congrArg Subtype.val he)⟩

/-- Residue on the geometric logarithmic image, computed in its first pole stage. -/
def logarithmicResidue (q : ℕ) : LinearMap.range (logGenerator R P A y t q) →ₗ[R] G q :=
  (PolarCoefficientComplex.residue R G 0 q).comp
    ((coordinates q 1).toLinearMap.comp ((logToPoleOne R P A y t q).restrictScalars R))

@[simp] theorem logarithmicResidue_generator (q : ℕ) (w : LogForms R P y q) :
    logarithmicResidue R P A y t hyS ht f e hy q (logGeneratorInRange R P A y t q w) =
      logFormMap R P y C q w := by
  change PolarCoefficientComplex.residue R G 0 q
    (coordinates q 1 (logStage R P A y t q 0 w)) = _
  rw [coord_logStage, FinitePolarLogReduction.residue_residueSection]

set_option maxHeartbeats 2000000 in
-- The finite coordinates retain the original and divisor scalar actions.
/-- Geometric logarithmic principal parts are determined by their residue. -/
theorem logarithmicResidue_injective (q : ℕ) :
    Function.Injective (logarithmicResidue R P A y t hyS ht f e hy q) := by
  intro x z hxz
  obtain ⟨w, hw⟩ := x.property
  obtain ⟨v, hv⟩ := z.property
  have hx : logGeneratorInRange R P A y t q w = x := Subtype.ext hw
  have hz : logGeneratorInRange R P A y t q v = z := Subtype.ext hv
  rw [← hx, ← hz, logarithmicResidue_generator, logarithmicResidue_generator] at hxz
  have he : logStage R P A y t q 0 w = logStage R P A y t q 0 v := by
    apply (coordinates q 1).injective
    rw [coord_logStage, coord_logStage, hxz]
  apply Subtype.ext
  exact hw.symm.trans ((congrArg Subtype.val he).trans hv)

/-- Every divisor form occurs as a geometric logarithmic residue. -/
theorem logarithmicResidue_surjective (q : ℕ) :
    Function.Surjective (logarithmicResidue R P A y t hyS ht f e hy q) := by
  intro b
  obtain ⟨w, hw⟩ := logDivisorRestriction_surjective R P y t q b
  exact ⟨logGeneratorInRange R P A y t q w, (logarithmicResidue_generator
    R P A y t hyS ht f e hy q w).trans hw⟩

/-- Intrinsic residue identifies the geometric logarithmic image with divisor forms. -/
def residueEquiv (q : ℕ) : LinearMap.range (logGenerator R P A y t q) ≃ₗ[R] G q :=
  LinearEquiv.ofBijective (logarithmicResidue R P A y t hyS ht f e hy q)
    ⟨logarithmicResidue_injective R P A y t hyS ht f e hy q,
      logarithmicResidue_surjective R P A y t hyS ht f e hy q⟩

/-- The residue of `dt/t` wedged with a regular form is its divisor restriction. -/
theorem residue_generator (q : ℕ) (w : LogForms R P y q) :
    residueEquiv R P A y t hyS ht f e hy q (logGeneratorInRange R P A y t q w) =
      logFormMap R P y C q w :=
  logarithmicResidue_generator R P A y t hyS ht f e hy q w

end Projective.CommonResidue
