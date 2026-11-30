import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogNormalExteriorCompatibility

/-! # Logarithmic differentiation on finite normal jets

Differentiation lowers scalar jet order by one. Boundary-fixed normal
coordinates transport this map to polynomial logarithmic form jets.
The formula on mixed generators retains every dlog label.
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
  (t : P)

/-- Differentiation of a scalar multiple of a normal-equation power. -/
theorem dP_parameter_pow_smul (q m : ℕ) (w : LogForms R P y q) :
    dP R P y f e hy q (t ^ (m + 1) • w) =
      t ^ m • ((m + 1) • logWedgeLeft R P y q (LogCotangent.d R P y t) w +
        t • dP R P y f e hy q w) := by
  rw [logExteriorDerivative_smul, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, map_nsmul, map_smul, LinearMap.smul_apply,
    smul_add, smul_smul, pow_succ]
  module

/-- A change by the denominator changes the differentiated numerator by the next denominator. -/
theorem differentialNumerator_parameter_pow_smul (q s : ℕ) (w : LogForms R P y q) :
    differentialNumerator R P y f e hy t q s (t ^ s • w) =
      t ^ (s + 1) • dP R P y f e hy q w := by
  cases s with
  | zero => simp [differentialNumerator]
  | succ s =>
    change t • dP R P y f e hy q (t ^ (s + 1) • w) -
      (s + 1) • logWedgeLeft R P y q (LogCotangent.d R P y t) (t ^ (s + 1) • w) = _
    rw [dP_parameter_pow_smul]
    simp only [map_smul, smul_add, smul_smul, pow_succ]
    module

/-- The corrected numerator differential on regular logarithmic numerator quotients. -/
def numeratorJetD (q s : ℕ) :
    QuotSMulTop (t ^ s) (LogForms R P y q) →ₗ[R]
      QuotSMulTop (t ^ (s + 1)) (LogForms R P y (q + 1)) := by
  let J : Submodule P (LogForms R P y q) := t ^ s • ⊤
  let K : Submodule P (LogForms R P y (q + 1)) := t ^ (s + 1) • ⊤
  let F := (J.restrictScalars R).mapQ (K.restrictScalars R)
    (differentialNumerator R P y f e hy t q s) (by
      intro w hw
      change w ∈ t ^ s • (⊤ : Submodule P (LogForms R P y q)) at hw
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw
      obtain ⟨v, _, rfl⟩ := hw
      change differentialNumerator R P y f e hy t q s (t ^ s • v) ∈ K
      rw [differentialNumerator_parameter_pow_smul]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, Submodule.mem_top, rfl⟩)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp] theorem numeratorJetD_mk (q s : ℕ) (w : LogForms R P y q) :
    numeratorJetD R P y f e hy t q s (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (differentialNumerator R P y f e hy t q s w) := rfl

/-- The actual differential on scalar jets, with one order lost. -/
def scalarJetD (q m : ℕ) :
    QuotSMulTop (t ^ (m + 1)) (LogForms R P y q) →ₗ[R]
      QuotSMulTop (t ^ m) (LogForms R P y (q + 1)) := by
  let J : Submodule P (LogForms R P y q) := t ^ (m + 1) • ⊤
  let K : Submodule P (LogForms R P y (q + 1)) := t ^ m • ⊤
  let F := (J.restrictScalars R).mapQ (K.restrictScalars R) (dP R P y f e hy q) (by
    intro w hw
    change w ∈ t ^ (m + 1) • (⊤ : Submodule P (LogForms R P y q)) at hw
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨v, _, rfl⟩ := hw
    change dP R P y f e hy q (t ^ (m + 1) • v) ∈ K
    rw [dP_parameter_pow_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, Submodule.mem_top, rfl⟩)
  exact (Submodule.Quotient.restrictScalarsEquiv R K).toLinearMap.comp
    (F.comp (Submodule.Quotient.restrictScalarsEquiv R J).symm.toLinearMap)

@[simp] theorem scalarJetD_mk (q m : ℕ) (w : LogForms R P y q) :
    scalarJetD R P y f e hy t q m (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (dP R P y f e hy q w) := rfl

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "yPoly" => fun i => Polynomial.C (yC i)

/-- The shifted polynomial normal differential transported from the original chart. -/
def normalJetD (q m : ℕ) :
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ (m + 1))
      (LogForms R (Polynomial C) yPoly q) →ₗ[R]
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ m)
      (LogForms R (Polynomial C) yPoly (q + 1)) :=
  (logNormalExteriorEquiv R P y hyS t ht (q + 1) m).toLinearMap.comp
    ((scalarJetD R P y f e hy t q m).comp
      (logNormalExteriorEquiv R P y hyS t ht q (m + 1)).symm.toLinearMap)

/-- The normal-coordinate map intertwines shifted differentiation. -/
theorem normalJetD_coordinate (q m : ℕ)
    (x : QuotSMulTop (t ^ (m + 1)) (LogForms R P y q)) :
    normalJetD R P y f e hy t hyS ht q m
      (logNormalExteriorEquiv R P y hyS t ht q (m + 1) x) =
      logNormalExteriorEquiv R P y hyS t ht (q + 1) m
        (scalarJetD R P y f e hy t q m x) := by
  simp only [normalJetD, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]


set_option maxHeartbeats 800000 in
-- The finite normal-coordinate equivalences require additional normalization.
/-- The transported differential has the mixed-generator formula, including dlog factors. -/
theorem normalJetD_generator (q m : ℕ) (a : Polynomial C)
    (v : Fin q → Sum (Polynomial C) I) :
    normalJetD R P y f e hy t hyS ht q m
      (Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly q a v)) =
      Submodule.Quotient.mk (weightedLogWedge R (Polynomial C) yPoly (q + 1) 1
        (Fin.cons (Sum.inl a) v)) := by
  classical
  have hex (u : Polynomial C) : ∃ b : P,
      NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht (m + 1)
        (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ b := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (NormalJets.normalCoordinateEquiv (MvPolynomial I R) t ht (m + 1)
        (Ideal.Quotient.mk _ u))
    exact ⟨b, hb.symm⟩
  choose lift hlift using hex
  have hpre := logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht
    q (m + 1) (lift a) (fun i => (v i).map lift id) a v (hlift a)
    (fun i => by cases v i with
      | inl b => exact congrArg Sum.inl (hlift b)
      | inr j => rfl)
  refine (congrArg (normalJetD R P y f e hy t hyS ht q m) hpre.symm).trans ?_
  refine (normalJetD_coordinate R P y f e hy t hyS ht q m _).trans ?_
  have hd : scalarJetD R P y f e hy t q m
      (Submodule.Quotient.mk (weightedLogWedge R P y q (lift a)
        (fun i => (v i).map lift id))) =
      Submodule.Quotient.mk (weightedLogWedge R P y (q + 1) 1
        (Fin.cons (Sum.inl (lift a)) (fun i => (v i).map lift id))) :=
    congrArg Submodule.Quotient.mk (dP_generator R P y f e hy q (lift a)
      (fun i => (v i).map lift id))
  refine (congrArg (logNormalExteriorEquiv R P y hyS t ht (q + 1) m) hd).trans ?_
  apply logNormalExteriorEquiv_weightedLogWedge_of_images R P y hyS t ht
  · simp only [map_one]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Sum.inl (NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
        (MvPolynomial I R) P t ht (Nat.le_succ m) (lift a) a (hlift a))
    · simp only [Fin.cons_succ]
      cases v j with
      | inl b =>
        exact congrArg Sum.inl (NormalJetDifferentials.normalCoordinateEquiv_lift_truncate
          (MvPolynomial I R) P t ht (Nat.le_succ m) (lift b) b (hlift b))
      | inr j => rfl


end Projective.CommonResidue
