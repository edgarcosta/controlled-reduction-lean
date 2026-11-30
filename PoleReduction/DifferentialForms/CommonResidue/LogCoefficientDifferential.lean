import PoleReduction.DifferentialForms.CommonResidue.LogJetDifferential
import PoleReduction.DifferentialForms.CoefficientExteriorDerivative

/-! # The logarithmic coefficient differential

Constant inclusion, shifted normal differentiation, and form pullback at zero
construct the coefficient differential. Pullback kills dX and preserves the
dlog symbols. The mixed-generator formula implies square zero.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped Pointwise

namespace Projective.CommonResidue
namespace LogCoefficientDifferential

variable (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
  {I : Type*} (y : I → C)

local notation "yPoly" => fun i => Polynomial.C (y i)

/-- Include coefficient forms as constant polynomial form jets. -/
def includeJet (q m : ℕ) : LogForms R C y q →ₗ[R]
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ m) (LogForms R (Polynomial C) yPoly q) :=
  (((Polynomial.X : Polynomial C) ^ m •
    (⊤ : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly q))).mkQ.restrictScalars R).comp
      (LogFormMaps.map R C y (Polynomial C) yPoly (CoefficientDeRham.constantHom R C)
        (fun _ => rfl) q)

@[simp] theorem includeJet_generator (q m : ℕ) (a : C) (v : Fin q → Sum C I) :
    includeJet R C y q m (weightedLogWedge R C y q a v) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q (Polynomial.C a)
        (fun i => (v i).map Polynomial.C id)) := by
  exact congrArg Submodule.Quotient.mk (LogFormMaps.map_weightedLogWedge
    R C y (Polynomial C) yPoly (CoefficientDeRham.constantHom R C) (fun _ => rfl) q a v)


/-- Form pullback at zero descends at every positive scalar jet order. -/
def evaluateJet (q m : ℕ) :
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ (m + 1))
      (LogForms R (Polynomial C) yPoly q) →ₗ[R] LogForms R C y q := by
  let J : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly q) :=
    (Polynomial.X : Polynomial C) ^ (m + 1) • ⊤
  let F := LogFormMaps.map R (Polynomial C) yPoly C y
    (CoefficientDeRham.evaluationHom R C) (fun i => by simp) q
  let H := (J.restrictScalars R).liftQ F (by
    intro w hw
    change w ∈ (Polynomial.X : Polynomial C) ^ (m + 1) •
      (⊤ : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly q)) at hw
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨v, _, rfl⟩ := hw
    change F ((Polynomial.X : Polynomial C) ^ (m + 1) • v) = 0
    rw [LogFormMaps.map_smul, map_pow, CoefficientDeRham.evaluationHom_X,
      zero_pow (Nat.succ_ne_zero m), zero_smul])
  exact H.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap

@[simp] theorem evaluateJet_mk (q m : ℕ)
    (w : LogForms R (Polynomial C) yPoly q) :
    evaluateJet R C y q m (Submodule.Quotient.mk w) =
      LogFormMaps.map R (Polynomial C) yPoly C y
        (CoefficientDeRham.evaluationHom R C) (fun i => by simp) q w := rfl

/-- Form evaluation annihilates every wedge with leading dX. -/
theorem evaluateJet_normal_generator (q m : ℕ) (a : Polynomial C)
    (v : Fin q → Sum (Polynomial C) I) :
    evaluateJet R C y (q + 1) m
      (Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly (q + 1) a
        (Fin.cons (Sum.inl Polynomial.X) v))) = 0 := by
  rw [evaluateJet_mk, LogFormMaps.map_weightedLogWedge]
  simp only [weightedLogWedge]
  have hz : (exteriorPower.ιMulti C (q + 1))
      (logDifferentialGenerator R C y ∘
        (fun i => ((Fin.cons (Sum.inl (Polynomial.X : Polynomial C)) v :
            Fin (q + 1) → Sum (Polynomial C) I) i).map
          (CoefficientDeRham.evaluationHom R C) id)) = 0 := by
    apply (exteriorPower.ιMulti C (q + 1)).map_coord_zero 0
    simp [logDifferentialGenerator]
  rw [hz, smul_zero]

end LogCoefficientDifferential

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I σ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  (y : I → P) [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P] (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (t : P) [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "G" => fun q => LogForms R C yC q

/-- The coefficient differential uses constant inclusion and actual form pullback at zero. -/
def dC (q : ℕ) : G q →ₗ[R] G (q + 1) :=
  (LogCoefficientDifferential.evaluateJet R C yC (q + 1) 0).comp
    ((normalJetD R P y f e hy t hyS ht q 1).comp
      (LogCoefficientDifferential.includeJet R C yC q 2))

/-- The coefficient differential differentiates the weight and leaves mixed generators closed. -/
theorem dC_generator (q : ℕ) (a : C) (v : Fin q → Sum C I) :
    dC R P y f e hy t hyS ht q (weightedLogWedge R C yC q a v) =
      weightedLogWedge R C yC (q + 1) 1 (Fin.cons (Sum.inl a) v) := by
  simp only [dC, LinearMap.comp_apply, LogCoefficientDifferential.includeJet_generator,
    normalJetD_generator, LogCoefficientDifferential.evaluateJet_mk,
    LogFormMaps.map_weightedLogWedge, map_one]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.cons_succ]
    cases v j <;> simp

/-- Two coefficient differentials have zero composite in every degree. -/
theorem dC_sq (q : ℕ) (w : G q) :
    dC R P y f e hy t hyS ht (q + 1) (dC R P y f e hy t hyS ht q w) = 0 := by
  induction w using logForms_induction R C yC q with
  | hz => simp
  | ha w z hw hz => simp only [map_add, hw, hz, add_zero]
  | hv a v =>
    rw [dC_generator, dC_generator]
    simp only [weightedLogWedge, one_smul, Fin.comp_cons, logDifferentialGenerator]
    apply (exteriorPower.ιMulti C (q + 1 + 1)).map_coord_zero 0
    exact (LogCotangent.d R C yC).map_one_eq_zero

end Projective.CommonResidue
