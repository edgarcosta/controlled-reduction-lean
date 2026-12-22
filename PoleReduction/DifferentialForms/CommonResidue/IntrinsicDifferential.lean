import PoleReduction.DifferentialForms.CommonResidue.IntrinsicLogDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogDifferentialIdentities

/-! The intrinsic differential satisfies the product rule and commutes with restriction. -/

noncomputable section
set_option autoImplicit false

namespace Projective.CommonResidue.Intrinsic

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)
def dP (q : ℕ) : LogForms R A y q →ₗ[R] LogForms R A y (q + 1) :=
  (Projective.CommonResidue.exists_logDifferential_sq_zero R A y).choose q

theorem dP_generator (q : ℕ) (a : A) (v : Fin q → Sum A I) :
    dP R A y q (weightedLogWedge R A y q a v) =
      weightedLogWedge R A y (q + 1) 1 (Fin.cons (Sum.inl a) v) :=
  (Projective.CommonResidue.exists_logDifferential_sq_zero R A y).choose_spec.1 q a v

theorem dE_eq_dP [Finite I] {σ : Type*} [Fintype σ] [LinearOrder σ]
    [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
    (f : MvPolynomial σ R) [IsLocalization.Away f A] (e : I ↪ σ)
    (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i))) (q : ℕ) :
    dE R A y f e hy q = dP R A y q := by
  apply LinearMap.ext
  intro w
  induction w using logForms_induction R A y q with
  | hz => simp only [map_zero]
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v => rw [dE_generator, dP_generator]

/-- The scalar product rule retains the universal logarithmic differential. -/
theorem dP_smul (q : ℕ) (a : A) (w : LogForms R A y q) :
    dP R A y q (a • w) =
      logWedgeLeft R A y q (LogCotangent.d R A y a) w +
        a • dP R A y q w := by
  induction w using logForms_induction R A y q with
  | hz => simp
  | ha w z hw hz => simp only [smul_add, map_add, hw, hz]; abel
  | hv b v =>
    have hmul : a • weightedLogWedge R A y q b v =
        weightedLogWedge R A y q (a * b) v := by
      simp only [weightedLogWedge, smul_smul]
    rw [hmul, dP_generator, dP_generator]
    simp only [weightedLogWedge, one_smul, Fin.comp_cons]
    change exteriorPower.ιMulti A (q + 1)
        (Fin.cons (LogCotangent.d R A y (a * b)) (logDifferentialGenerator R A y ∘ v)) = _
    rw [Derivation.leibniz, ← logWedgeLeft_ιMulti]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      logWedgeLeft_ιMulti]
    exact add_comm _ _


variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
theorem logFormMap_dP (q : ℕ) (w : LogForms R A y q) :
    logFormMap R A y B (q + 1) (dP R A y q w) =
      dP R B (fun i => algebraMap A B (y i)) q (logFormMap R A y B q w) := by
  induction w using logForms_induction R A y q with
  | hz => simp
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v =>
    rw [dP_generator, logFormMap_weightedLogWedge,
      logFormMap_weightedLogWedge, dP_generator, map_one]
    congr 1
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

end Projective.CommonResidue.Intrinsic
