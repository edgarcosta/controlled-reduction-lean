import PoleReduction.DifferentialForms.CommonResidue.LogJetDifferential

/-! # The corrected numerator differential in logarithmic normal coordinates

Transport of the actual numerator differential retains the quotient-rule
correction. Two extra normal orders compute it without differentiating an
arbitrary representative of an insufficient scalar jet.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped Pointwise

namespace Projective.CommonResidue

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
local notation "yPoly" => fun i => Polynomial.C (yC i)
local notation "N" => logNormalExteriorEquiv R P y hyS t ht

/-- The actual corrected numerator differential transported to normal polynomial jets. -/
def normalNumeratorD (q s : ℕ) :
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ s) (LogForms R (Polynomial C) yPoly q) →ₗ[R]
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ (s + 1))
      (LogForms R (Polynomial C) yPoly (q + 1)) :=
  { toFun := fun x => N (q + 1) (s + 1)
      (numeratorJetD R P y f e hy t q s ((N q s).symm x))
    map_add' := fun x z => by simp only [map_add]
    map_smul' := fun r x => by simp only [map_smul, RingHom.id_apply] }


/-- Normal coordinates intertwine the actual corrected numerator differentials. -/
theorem normalNumeratorD_coordinate (q s : ℕ)
    (x : QuotSMulTop (t ^ s) (LogForms R P y q)) :
    normalNumeratorD R P y f e hy t hyS ht q s (N q s x) =
      N (q + 1) (s + 1) (numeratorJetD R P y f e hy t q s x) := by
  change N (q + 1) (s + 1)
    (numeratorJetD R P y f e hy t q s ((N q s).symm (N q s x))) = _
  exact congrArg (fun z => N (q + 1) (s + 1) (numeratorJetD R P y f e hy t q s z))
    ((N q s).symm_apply_apply x)

set_option maxHeartbeats 1000000 in
-- Parameter multiplication and the shifted derivative cross different finite orders.
/-- An original numerator computes its corrected differential using two extra normal orders. -/
theorem normalNumeratorD_original (q s : ℕ) (w : LogForms R P y q) :
    normalNumeratorD R P y f e hy t hyS ht q s (N q s (Submodule.Quotient.mk w)) =
      (Polynomial.X : Polynomial C) • normalJetD R P y f e hy t hyS ht q (s + 1)
        (N q (s + 2) (Submodule.Quotient.mk w)) -
      s • N (q + 1) (s + 1)
        (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t) w)) := by
  have hd := normalJetD_coordinate R P y f e hy t hyS ht q (s + 1)
    (Submodule.Quotient.mk w)
  have hs := logNormalExteriorEquiv_parameter_smul R P y hyS t ht (q + 1) (s + 1)
    (Submodule.Quotient.mk (dP R P y f e hy q w))
  have hc := normalNumeratorD_coordinate R P y f e hy t hyS ht q s
    (Submodule.Quotient.mk w)
  change _ = N (q + 1) (s + 1)
    (Submodule.Quotient.mk (t • dP R P y f e hy q w -
      s • logWedgeLeft R P y q (LogCotangent.d R P y t) w)) at hc
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_nsmul] at hc
  exact hc.trans (congrArg₂ (· - ·)
    (hs.trans (congrArg ((Polynomial.X : Polynomial C) • ·) hd.symm)) rfl)


set_option maxHeartbeats 1000000 in
-- Lifts at two higher orders control both the derivative and its correction term.
/-- The corrected numerator rule on a mixed polynomial generator. -/
theorem normalNumeratorD_generator (q s : ℕ) (a : Polynomial C)
    (v : Fin q → Sum (Polynomial C) I) :
    normalNumeratorD R P y f e hy t hyS ht q s
      (Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q a v)) =
      (Polynomial.X : Polynomial C) • normalJetD R P y f e hy t hyS ht q (s + 1)
        (Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q a v)) -
      s • Submodule.Quotient.mk
        (logWedgeLeft R (Polynomial C) yPoly q (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)
          (weightedLogWedge R (Polynomial C) yPoly q a v)) := by
  classical
  have hex (u : Polynomial C) : ∃ b : P,
      NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht (s + 2)
        (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ b := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht (s + 2)
        (Ideal.Quotient.mk _ u))
    exact ⟨b, hb.symm⟩
  choose lift hlift using hex
  have hl (r : ℕ) (h : r ≤ s + 2) (u : Polynomial C) :=
    NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
      (MvPolynomial I R) P t ht h (lift u) u (hlift u)
  have hgen (r : ℕ) (h : r ≤ s + 2) :=
    logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht q r
      (lift a) (fun i => (v i).map lift id) a v (hl r h a)
      (fun i => by cases v i with
        | inl b => exact congrArg Sum.inl (hl r h b)
        | inr j => rfl)
  have hlow := hgen s (by omega)
  have hhigh := hgen (s + 2) le_rfl
  have hnormal := logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht
    (q + 1) (s + 1) (lift a)
    (Fin.cons (Sum.inl t) (fun i => (v i).map lift id)) a
    (Fin.cons (Sum.inl Polynomial.X) v) (hl (s + 1) (by omega) a)
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · apply congrArg Sum.inl
        exact ((NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht (s + 1)).symm_apply_eq.mp
          (NormalJetDifferentials.normalCoordinateEquiv_symm_parameter
            (MvPolynomial I R) P t ht (s + 1))).symm
      · simp only [Fin.cons_succ]
        cases v j with
        | inl b => exact congrArg Sum.inl (hl (s + 1) (by omega) b)
        | inr j => rfl)
  have hnormal' : N (q + 1) (s + 1)
      (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t)
        (weightedLogWedge R P y q (lift a) (fun i => (v i).map lift id)))) =
      Submodule.Quotient.mk
        (logWedgeLeft R (Polynomial C) yPoly q (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)
          (weightedLogWedge R (Polynomial C) yPoly q a v)) := by
    have hp : logWedgeLeft R P y q (LogCotangent.d R P y t)
        (weightedLogWedge R P y q (lift a) (fun i => (v i).map lift id)) =
        weightedLogWedge R P y (q + 1) (lift a)
          (Fin.cons (Sum.inl t) (fun i => (v i).map lift id)) := by
      simp only [weightedLogWedge, map_smul, logWedgeLeft_ιMulti, Fin.comp_cons]
      rfl
    have hpoly : logWedgeLeft R (Polynomial C) yPoly q
        (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)
        (weightedLogWedge R (Polynomial C) yPoly q a v) =
        weightedLogWedge R (Polynomial C) yPoly (q + 1) a
          (Fin.cons (Sum.inl Polynomial.X) v) := by
      simp only [weightedLogWedge, map_smul, logWedgeLeft_ιMulti, Fin.comp_cons]
      rfl
    exact (congrArg (fun w => N (q + 1) (s + 1) (Submodule.Quotient.mk w)) hp).trans
      (hnormal.trans (congrArg Submodule.Quotient.mk hpoly.symm))
  refine (congrArg (normalNumeratorD R P y f e hy t hyS ht q s) hlow.symm).trans ?_
  exact (normalNumeratorD_original R P y f e hy t hyS ht q s
    (weightedLogWedge R P y q (lift a) (fun i => (v i).map lift id))).trans
      (congrArg₂ (· - ·)
        (congrArg (fun x => (Polynomial.X : Polynomial C) •
          normalJetD R P y f e hy t hyS ht q (s + 1) x) hhigh)
        (congrArg (s • ·) hnormal'))

/-- Every polynomial representative computes the corrected numerator rule. -/
theorem normalNumeratorD_polynomial (q s : ℕ)
    (w : LogForms R (Polynomial C) yPoly q) :
    normalNumeratorD R P y f e hy t hyS ht q s (Submodule.Quotient.mk w) =
      (Polynomial.X : Polynomial C) • normalJetD R P y f e hy t hyS ht q (s + 1)
        (Submodule.Quotient.mk w) -
      s • Submodule.Quotient.mk
        (logWedgeLeft R (Polynomial C) yPoly q
          (LogCotangent.d R (Polynomial C) yPoly Polynomial.X) w) := by
  induction w using logForms_induction R (Polynomial C) yPoly q with
  | hz => simp
  | ha w z hw hz =>
    simp only [Submodule.Quotient.mk_add, map_add, hw, hz, smul_add]
    abel
  | hv a v => exact normalNumeratorD_generator R P y f e hy t hyS ht q s a v

end Projective.CommonResidue
