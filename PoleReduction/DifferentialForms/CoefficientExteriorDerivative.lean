import PoleReduction.DifferentialForms.NormalJetDeRham

/-!
# The actual exterior differential on the divisor coefficient algebra

Let `B = A/(t)`, where `A` has the existing finite polynomial-localization
presentation, multiplication by `t` is injective, and `B` is formally smooth
over `R`.  Include actual coefficient forms in `B[X]` modulo `X^2`, apply the
proved normal-jet differential, and pull forms back along evaluation at zero.

The last map is the actual form pullback.  In particular it kills `dX`;
evaluation of scalar coefficients alone would not do this.  The resulting
map is `R`-linear, not `B`-linear.  Its weighted exact-wedge formula proves
uniqueness, compatibility with the universal derivation, and square zero.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Nested coefficient and scalar-quotient actions require deeper normalization.
set_option maxRecDepth 2048

namespace Projective.CoefficientDeRham

open KaehlerDifferential DifferentialForms FiniteJetExterior
open scoped Pointwise

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower

universe u v

section FormEvaluation

variable (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]

/-- Inclusion of coefficients, with the original base algebra retained. -/
def constantHom : B →ₐ[R] Polynomial B := Polynomial.CAlgHom

@[simp]
theorem constantHom_apply (b : B) : constantHom R B b = Polynomial.C b := rfl

/-- Evaluation at zero as an algebra map over the original base. -/
def evaluationHom : Polynomial B →ₐ[R] B :=
  NormalCoordinates.evaluation (AlgHom.id R B) 0

@[simp]
theorem evaluationHom_C (b : B) : evaluationHom R B (Polynomial.C b) = b := by
  simp [evaluationHom]

@[simp]
theorem evaluationHom_X : evaluationHom R B Polynomial.X = 0 := by
  simp [evaluationHom]

/-- Include the actual coefficient form module in any normal polynomial jet. -/
def includeJet (q m : ℕ) :
    Forms R B q →ₗ[R] RegularJet R (Polynomial B) Polynomial.X q m :=
  ((Polynomial.X ^ m • (⊤ : Submodule (Polynomial B)
    (Forms R (Polynomial B) q))).mkQ.restrictScalars R).comp
      (formMapOfHom R B (Polynomial B) (constantHom R B) q)

@[simp]
theorem includeJet_apply (q m : ℕ) (w : Forms R B q) :
    includeJet R B q m w = Submodule.Quotient.mk
      (formMapOfHom R B (Polynomial B) (constantHom R B) q w) := rfl

theorem includeJet_weighted_exact_wedge (q m : ℕ) (a : B) (w : Fin q → B) :
    includeJet R B q m
        (a • exteriorPower.ιMulti B q (fun i => D R B (w i))) =
      Submodule.Quotient.mk
        (Polynomial.C a • exteriorPower.ιMulti (Polynomial B) q
          (fun i => D R (Polynomial B) (Polynomial.C (w i)))) := by
  rw [includeJet_apply, formMapOfHom_smul, formMapOfHom_exact_wedge]
  rfl

/-- Pull actual forms back along evaluation at zero.  Positive scalar jet order
is enough because the form pullback annihilates every multiple of `X`. -/
def evaluateJet (q m : ℕ) :
    RegularJet R (Polynomial B) Polynomial.X q (m + 1) →ₗ[R] Forms R B q := by
  let P : Submodule (Polynomial B) (Forms R (Polynomial B) q) :=
    (Polynomial.X : Polynomial B) ^ (m + 1) • ⊤
  let F : (Forms R (Polynomial B) q ⧸ P.restrictScalars R) →ₗ[R] Forms R B q :=
    (P.restrictScalars R).liftQ
      (formMapOfHom R (Polynomial B) B (evaluationHom R B) q) (by
        intro w hw
        change w ∈ Polynomial.X ^ (m + 1) •
          (⊤ : Submodule (Polynomial B) (Forms R (Polynomial B) q)) at hw
        rw [Submodule.mem_smul_pointwise_iff_exists] at hw
        obtain ⟨v, _, rfl⟩ := hw
        change formMapOfHom R (Polynomial B) B (evaluationHom R B) q
          (Polynomial.X ^ (m + 1) • v) = 0
        rw [formMapOfHom_smul, map_pow, evaluationHom_X, zero_pow (Nat.succ_ne_zero m),
          zero_smul])
  exact F.comp (Submodule.Quotient.restrictScalarsEquiv R P).symm.toLinearMap

@[simp]
theorem evaluateJet_mk (q m : ℕ) (w : Forms R (Polynomial B) q) :
    evaluateJet R B q m (Submodule.Quotient.mk w) =
      formMapOfHom R (Polynomial B) B (evaluationHom R B) q w := rfl

theorem evaluateJet_weighted_exact_wedge (q m : ℕ)
    (a : Polynomial B) (w : Fin q → Polynomial B) :
    evaluateJet R B q m
        (Submodule.Quotient.mk
          (a • exteriorPower.ιMulti (Polynomial B) q
            (fun i => D R (Polynomial B) (w i)))) =
      evaluationHom R B a • exteriorPower.ιMulti B q
        (fun i => D R B (evaluationHom R B (w i))) := by
  rw [evaluateJet_mk, formMapOfHom_smul, formMapOfHom_exact_wedge]

/-- Form evaluation really removes the normal differential, even though the
scalar quotient by `X` alone retains it. -/
theorem evaluateJet_normal_exact_wedge (q m : ℕ) (w : Fin q → Polynomial B) :
    evaluateJet R B (q + 1) m
        (Submodule.Quotient.mk
          (exteriorPower.ιMulti (Polynomial B) (q + 1)
            (fun i => D R (Polynomial B)
              ((Fin.cons (Polynomial.X : Polynomial B) w : Fin (q + 1) → Polynomial B) i)))) =
      0 := by
  rw [evaluateJet_mk, formMapOfHom_exact_wedge]
  apply (exteriorPower.ιMulti B (q + 1)).map_coord_zero 0
  simp

/-- Including coefficient forms and then evaluating returns the original form. -/
theorem evaluateJet_includeJet (q m : ℕ) (w : Forms R B q) :
    evaluateJet R B q m (includeJet R B q (m + 1) w) = w := by
  rw [includeJet_apply, evaluateJet_mk]
  have h := LinearMap.congr_fun
    (formMapOfHom_comp_general R B (Polynomial B) B
      (constantHom R B) (evaluationHom R B) q) w
  have he : (evaluationHom R B).comp (constantHom R B) = AlgHom.id R B := by
    ext b
    simp
  rw [he, formMapOfHom_id_general] at h
  exact h

end FormEvaluation

section CoefficientDifferential

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

/-- The actual exterior differential of the divisor coefficient algebra,
constructed using the already proved normal differential at orders two and one. -/
def differential (q : ℕ) :
    Forms R (A ⧸ Ideal.span {t}) q →ₗ[R] Forms R (A ⧸ Ideal.span {t}) (q + 1) :=
  (evaluateJet R (A ⧸ Ideal.span {t}) (q + 1) 0).comp
    ((NormalJetDeRham.differential R A f t ht q 1).comp
      (includeJet R (A ⧸ Ideal.span {t}) q 2))

set_option maxHeartbeats 1000000 in
-- Normalize the original form quotient maps before applying their representative formulas.
/-- The intrinsic coefficient exterior-derivative formula, including degree zero. -/
theorem differential_weighted_exact_wedge (q : ℕ)
    (a : A ⧸ Ideal.span {t}) (w : Fin q → A ⧸ Ideal.span {t}) :
    differential R A f t ht q
        (a • exteriorPower.ιMulti (A ⧸ Ideal.span {t}) q
          (fun i => D R (A ⧸ Ideal.span {t}) (w i))) =
      exteriorPower.ιMulti (A ⧸ Ideal.span {t}) (q + 1)
        (Fin.cons (D R (A ⧸ Ideal.span {t}) a)
          (fun i => D R (A ⧸ Ideal.span {t}) (w i))) := by
  dsimp only [differential, LinearMap.comp_apply]
  rw [includeJet_weighted_exact_wedge, NormalJetDeRham.differential_weighted_exact_wedge,
    evaluateJet_mk]
  have he :
      Fin.cons (D R (Polynomial (A ⧸ Ideal.span {t})) (Polynomial.C a))
          (fun i => D R (Polynomial (A ⧸ Ideal.span {t})) (Polynomial.C (w i))) =
        (fun i => D R (Polynomial (A ⧸ Ideal.span {t}))
          ((Fin.cons (Polynomial.C a) (fun i => Polynomial.C (w i)) :
            Fin (q + 1) → Polynomial (A ⧸ Ideal.span {t})) i)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [he, formMapOfHom_exact_wedge]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The weighted exact-wedge rule uniquely determines this `R`-linear map. -/
theorem differential_unique (q : ℕ)
    (g : Forms R (A ⧸ Ideal.span {t}) q →ₗ[R] Forms R (A ⧸ Ideal.span {t}) (q + 1))
    (hg : ∀ (a : A ⧸ Ideal.span {t}) (w : Fin q → A ⧸ Ideal.span {t}),
      g (a • exteriorPower.ιMulti (A ⧸ Ideal.span {t}) q
          (fun i => D R (A ⧸ Ideal.span {t}) (w i))) =
        exteriorPower.ιMulti (A ⧸ Ideal.span {t}) (q + 1)
          (Fin.cons (D R (A ⧸ Ideal.span {t}) a)
            (fun i => D R (A ⧸ Ideal.span {t}) (w i)))) :
    g = differential R A f t ht q := by
  apply forms_linearMap_ext_general R (A ⧸ Ideal.span {t}) q
  intro a w
  rw [hg, differential_weighted_exact_wedge]

/-- Exact wedges over the coefficient algebra are closed. -/
theorem differential_exact_wedge (q : ℕ) (w : Fin q → A ⧸ Ideal.span {t}) :
    differential R A f t ht q
      (exteriorPower.ιMulti (A ⧸ Ideal.span {t}) q
        (fun i => D R (A ⧸ Ideal.span {t}) (w i))) = 0 := by
  have h := differential_weighted_exact_wedge R A f t ht q 1 w
  rw [one_smul] at h
  rw [h]
  apply (exteriorPower.ιMulti (A ⧸ Ideal.span {t}) (q + 1)).map_coord_zero 0
  simp

/-- Two coefficient exterior differentials have zero composite.  The proof
uses weighted exact wedges and their actual spanning property. -/
theorem differential_comp (q : ℕ) :
    (differential R A f t ht (q + 1)).comp (differential R A f t ht q) = 0 := by
  apply forms_linearMap_ext_general R (A ⧸ Ideal.span {t}) q
  intro a w
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, differential_weighted_exact_wedge]
  have he :
      Fin.cons (D R (A ⧸ Ideal.span {t}) a)
          (fun i => D R (A ⧸ Ideal.span {t}) (w i)) =
        (fun i => D R (A ⧸ Ideal.span {t})
          ((Fin.cons a w : Fin (q + 1) → A ⧸ Ideal.span {t}) i)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [he, differential_exact_wedge]

/-- The coefficient differential squares to zero on every actual form. -/
theorem differential_sq (q : ℕ) (w : Forms R (A ⧸ Ideal.span {t}) q) :
    differential R A f t ht (q + 1) (differential R A f t ht q w) = 0 :=
  LinearMap.congr_fun (differential_comp R A f t ht q) w

/-- In exterior degree zero the new differential is precisely the universal
Kaehler derivation of the actual coefficient algebra. -/
theorem differential_zero (a : A ⧸ Ideal.span {t}) :
    differential R A f t ht 0
        ((exteriorPower.zeroEquiv (A ⧸ Ideal.span {t})
          (KaehlerDifferential R (A ⧸ Ideal.span {t}))).symm a) =
      (exteriorPower.oneEquiv (A ⧸ Ideal.span {t})
        (KaehlerDifferential R (A ⧸ Ideal.span {t}))).symm
          (D R (A ⧸ Ideal.span {t}) a) := by
  have h := differential_weighted_exact_wedge R A f t ht 0 a Fin.elim0
  rw [exteriorPower.zeroEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
  convert h using 1
  · congr 3
  · congr 1
    funext i
    fin_cases i
    rfl

end CoefficientDifferential

end Projective.CoefficientDeRham
