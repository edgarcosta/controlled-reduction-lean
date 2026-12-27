import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialResidue

/-! # Normal coordinates of geometric logarithmic generators

The finite comparison preserves left multiplication by `dt`.
At the first pole stage its normal constant coefficient is restriction of
the numerator to the divisor, including in exterior degree zero.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

open scoped Pointwise

namespace Projective.CommonResidue

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} (y : I → P) [Algebra (MvPolynomial I R) P]
  [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "yPoly" => fun i => Polynomial.C (yC i)

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
/-- Finite normal coordinates preserve multiplication by the original parameter differential. -/
theorem logNormalExteriorEquiv_wedge (q r : ℕ) (w : LogForms R P y q) :
    logNormalExteriorEquiv R P y hyS t ht (q + 1) r
      (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t) w)) =
      QuotSMulTop.map ((Polynomial.X : Polynomial C) ^ r)
        (logWedgeLeft R (Polynomial C) yPoly q
          (LogCotangent.d R (Polynomial C) yPoly Polynomial.X))
        (logNormalExteriorEquiv R P y hyS t ht q r (Submodule.Quotient.mk w)) := by
  classical
  choose u hu using exists_logNormalLift R P (I := I) t ht r
  induction w using logForms_induction R P y q with
  | hz => simp
  | ha w z hw hz => simp only [map_add, Submodule.Quotient.mk_add, hw, hz]
  | hv a v =>
    have hw : logWedgeLeft R P y q (LogCotangent.d R P y t)
        (weightedLogWedge R P y q a v) =
        weightedLogWedge R P y (q + 1) a (Fin.cons (Sum.inl t) v) := by
      simp only [weightedLogWedge, map_smul, logWedgeLeft_ιMulti]
      congr 2
      exact (Fin.comp_cons (logDifferentialGenerator R P y) (Sum.inl t) v).symm
    have hn := logNormalExteriorEquiv_weightedLogWedge_of_lifts R P y hyS t ht q r u hu a v
    have h := logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht
      (q + 1) r a (Fin.cons (Sum.inl t) v) (u a)
      (Fin.cons (Sum.inl Polynomial.X) (fun i => (v i).map u id)) (hu a) (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · apply congrArg Sum.inl
          exact ((NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht r).symm_apply_eq.mp
            (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter
              (MvPolynomial I R) P t ht r)).symm
        · simp only [Fin.cons_succ]
          cases v j with
          | inl b => exact congrArg Sum.inl (hu b)
          | inr j => rfl)
    refine (congrArg (logNormalExteriorEquiv R P y hyS t ht (q + 1) r)
      (congrArg Submodule.Quotient.mk hw)).trans (h.trans (Eq.trans ?_
        (congrArg (QuotSMulTop.map ((Polynomial.X : Polynomial C) ^ r)
          (logWedgeLeft R (Polynomial C) yPoly q
            (LogCotangent.d R (Polynomial C) yPoly Polynomial.X))) hn).symm))
    change Submodule.Quotient.mk
      (weightedLogWedge R (Polynomial C) yPoly (q + 1) (u a)
        (Fin.cons (Sum.inl Polynomial.X) (fun i => (v i).map u id))) =
      Submodule.Quotient.mk
        (logWedgeLeft R (Polynomial C) yPoly q
          (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)
          (weightedLogWedge R (Polynomial C) yPoly q (u a) (fun i => (v i).map u id)))
    apply congrArg Submodule.Quotient.mk
    symm
    simp only [weightedLogWedge, map_smul]
    erw [logWedgeLeft_ιMulti]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

set_option maxHeartbeats 4000000 in
-- The function and exterior quotients retain several scalar towers.
/-- Evaluation of the polynomial normal coordinates is actual divisor restriction. -/
theorem logNormalExterior_evaluation (q : ℕ) (w : LogForms R P y q)
    (p : LogForms R (Polynomial C) yPoly q)
    (hp : logNormalExteriorEquiv R P y hyS t ht q 1 (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk p) :
    LogPolynomialResidue.evaluate R C yC q p = logFormMap R P y C q w := by
  classical
  let ev := LogFormMaps.map R (Polynomial C) yPoly C yC
    (CoefficientDeRham.evaluationHom R C) (fun i => by simp) q
  have hkill : (((Polynomial.X : Polynomial C) ^ 1 •
      (⊤ : Submodule (Polynomial C) (LogForms R (Polynomial C) yPoly q))).restrictScalars R) ≤
      LinearMap.ker ev := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    change ev (((Polynomial.X : Polynomial C) ^ 1) • v) = 0
    change LogFormMaps.map R (Polynomial C) yPoly C yC
        (CoefficientDeRham.evaluationHom R C) (fun i => by simp) q _ = 0
    rw [LogFormMaps.map_smul]
    simp
  let evJet := (((Polynomial.X : Polynomial C) ^ 1 •
    (⊤ : Submodule (Polynomial C) (LogForms R
      (Polynomial C) yPoly q))).restrictScalars R).liftQ ev hkill
  have hall (w : LogForms R P y q) :
      evJet (logNormalExteriorEquiv R P y hyS t ht q 1 (Submodule.Quotient.mk w)) =
        logFormMap R P y C q w := by
    choose u hu using exists_logNormalLift R P (I := I) t ht 1
    have he (a : P) : CoefficientDeRham.evaluationHom R C (u a) = algebraMap P C a := by
      rw [NormalJetDivisorEvaluation.evaluationHom_eq_coeff_zero]
      change (u a).coeff 0 = algebraMap P C a
      have h := NormalJetDivisorEvaluation.normalCoordinateLift_evaluation
        (MvPolynomial I R) P t ht 1 a (u a) (hu a)
      rw [NormalJetDivisorEvaluation.evaluationHom_eq_coeff_zero] at h
      exact h
    induction w using logForms_induction R P y q with
    | hz => simp
    | ha w z hw hz => simp only [map_add, Submodule.Quotient.mk_add, hw, hz]
    | hv a v =>
      have hn := logNormalExteriorEquiv_weightedLogWedge_of_lifts R P y hyS t ht q 1 u hu a v
      refine (congrArg evJet hn).trans ?_
      change LogFormMaps.map R (Polynomial C) yPoly C yC
        (CoefficientDeRham.evaluationHom R C) (fun i => by simp) q
        (weightedLogWedge R (Polynomial C) yPoly q (u a) (fun i => (v i).map u id)) = _
      rw [LogFormMaps.map_weightedLogWedge, logFormMap_weightedLogWedge, he]
      congr 1
      funext i
      cases v i <;> simp [he]
  exact (congrArg evJet hp).symm.trans (hall w)

set_option maxHeartbeats 4000000 in
-- The numerator coordinates pass through both finite quotients.
/-- At pole one, the normal-wedge numerator has only its divisor restriction as coordinate. -/
theorem logNumeratorCoordinates_wedge_one (q : ℕ) (w : LogForms R P y q) :
    logNumeratorCoordinates R P y hyS t ht q 1
      (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t) w)) =
      (0, fun _ => logFormMap R P y C q w) := by
  let N := logNormalExteriorEquiv R P y hyS t ht q 1
  let F := LogPolynomialCoordinates.finite R C yC q 1
  let W := QuotSMulTop.map ((Polynomial.X : Polynomial C) ^ 1)
    (logWedgeLeft R (Polynomial C) yPoly q
      (LogCotangent.d R (Polynomial C) yPoly Polynomial.X))
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (N (Submodule.Quotient.mk w))
  have hw := logNormalExteriorEquiv_wedge R P y hyS t ht q 1 w
  have hW : W (N (Submodule.Quotient.mk w)) =
      Submodule.Quotient.mk
        (logWedgeLeft R (Polynomial C) yPoly q
          (LogCotangent.d R (Polynomial C) yPoly Polynomial.X) p) := congrArg W hp.symm
  have hc := LogPolynomialResidue.finite_one_wedge R C yC q p
  have he := logNormalExterior_evaluation R P y hyS t ht q w p hp.symm
  change F (logNormalExteriorEquiv R P y hyS t ht (q + 1) 1
    (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t) w))) = _
  exact (congrArg F hw).trans ((congrArg F hW).trans
    (hc.trans (congrArg (fun b : LogForms R C yC q =>
      ((0 : Fin 1 → LogForms R C yC (q + 1)), (fun _ : Fin 1 => b))) he)))

end Projective.CommonResidue
