import PoleReduction.DifferentialForms.CommonResidue.LogFormMaps
import PoleReduction.DifferentialForms.CommonResidue.LogDeRhamNaturality

/-! # Product rules for logarithmic differentiation

The mixed-generator formula gives the scalar product rule in every degree.
Restriction preserves left exterior multiplication, so the same rule applies
before and after localization at the normal equation.
-/

noncomputable section

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)

variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Restriction preserves left exterior multiplication. -/
theorem logFormMap_wedgeLeft (q : ℕ) (v : LogCotangent R A y)
    (w : LogForms R A y q) :
    logFormMap R A y B (q + 1) (logWedgeLeft R A y q v w) =
      logWedgeLeft R B (fun i => algebraMap A B (y i)) q
        (LogCotangent.restrictionLinear R A y B v) (logFormMap R A y B q w) := by
  have h : (logFormMap R A y B (q + 1)).comp (logWedgeLeft R A y q v) =
      ((logWedgeLeft R B (fun i => algebraMap A B (y i)) q
        (LogCotangent.restrictionLinear R A y B v)).restrictScalars A).comp
          (logFormMap R A y B q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, logWedgeLeft_ιMulti, logFormMap_ιMulti]
    congr 1
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  exact LinearMap.congr_fun h w

variable {σ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A] (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

/-- The scalar product rule retains the universal logarithmic differential. -/
theorem logExteriorDerivative_smul (q : ℕ) (a : A) (w : LogForms R A y q) :
    logExteriorDerivative R A y f e hy q (a • w) =
      logWedgeLeft R A y q (LogCotangent.d R A y a) w +
        a • logExteriorDerivative R A y f e hy q w := by
  induction w using logForms_induction R A y q with
  | hz => simp
  | ha w z hw hz => simp only [smul_add, map_add, hw, hz]; abel
  | hv b v =>
    have hmul : a • weightedLogWedge R A y q b v =
        weightedLogWedge R A y q (a * b) v := by
      simp only [weightedLogWedge, smul_smul]
    rw [hmul, logExteriorDerivative_generator, logExteriorDerivative_generator]
    simp only [weightedLogWedge, one_smul, Fin.comp_cons]
    change exteriorPower.ιMulti A (q + 1)
        (Fin.cons (LogCotangent.d R A y (a * b)) (logDifferentialGenerator R A y ∘ v)) = _
    rw [Derivation.leibniz, ← logWedgeLeft_ιMulti]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      logWedgeLeft_ιMulti]
    exact add_comm _ _

end Projective.CommonResidue
