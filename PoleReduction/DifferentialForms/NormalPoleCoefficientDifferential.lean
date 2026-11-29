import PoleReduction.DifferentialForms.NormalPoleNumeratorDifferential
import PoleReduction.DifferentialForms.SplitNormalJetDeRham
import PoleReduction.DifferentialForms.PolynomialParameterActions
import PoleReduction.DifferentialForms.PolarCoefficientComplex

/-!
# Actual pole differentials in finite normal coefficient arrays

The differential here is the already constructed actual numerator differential
in the selected normal coordinates.  Its tangential coefficients are the
coefficient differential with a zero prefix.  The normal Euler correction retains
the integer factor `j-m`, and the terminal coefficient of this weighted term cancels.
The separate normal contribution from the coefficient differential is retained.
All statements include pole order zero and the separate exterior-degree-zero
formula, over the original coefficient ring.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- The actual coefficient arrays retain the nested scalar actions of the original forms.
set_option maxRecDepth 2048

open scoped Pointwise TensorProduct
open KaehlerDifferential Polynomial

namespace Projective.NormalPoleCoefficientDifferential

open DifferentialForms PolynomialCoefficientExterior PolynomialModuleDifferential
open SplitNormalJetDeRham NormalPrincipalPartCoordinates PolynomialParameterActions

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

private theorem nsmul_sub_of_le {M : Type*} [AddCommGroup M]
    (n m : ℕ) (h : n ≤ m) (x : M) : n • x - m • x = -((m - n) • x) := by
  have h' := congrArg (fun k : ℕ => k • x) (Nat.add_sub_of_le h)
  simp only [add_nsmul] at h'
  rw [← h']
  abel

section PolynomialCoordinates

variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

private theorem finiteEquiv_components (q m : ℕ) (w : FormJet R B (q + 1) m) :
    PolynomialFormSequences.finiteEquiv R B q m w =
      (PolynomialCoefficientSequences.finiteEquiv R B (q + 1) m (jetEquiv R B q m w).1,
        PolynomialCoefficientSequences.finiteEquiv R B q m (jetEquiv R B q m w).2) := rfl

private theorem jetEquiv_mk_split (q m : ℕ)
    (a : CoefficientForms R B (q + 1)) (b : CoefficientForms R B q) :
    jetEquiv R B q m (Submodule.Quotient.mk
      (tangentialInclusion R B (q + 1) a + normalInclusion R B q b)) =
      (Submodule.Quotient.mk a, Submodule.Quotient.mk b) := by
  rw [jetEquiv_mk, map_add, equiv_tangentialInclusion, equiv_normalInclusion]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

private theorem jetEquiv_mk_neg_normal (q m : ℕ) (b : CoefficientForms R B q) :
    jetEquiv R B q m (Submodule.Quotient.mk (-normalInclusion R B q b)) =
      (0, -Submodule.Quotient.mk b) := by
  rw [jetEquiv_mk, map_neg, equiv_normalInclusion]
  simp only [Prod.neg_mk, neg_zero, Submodule.Quotient.mk_zero, Submodule.Quotient.mk_neg]

end PolynomialCoordinates

universe u v
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
  {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (t : A) [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))

local notation "B" => A ⧸ Ideal.span (Singleton.singleton t)
local notation "P" => Polynomial B
local notation "dB" => CoefficientDeRham.differential R A f t ht
local notation "D" => NormalPoleNumerator.differential R A f t ht

/-- The ordinary polynomial coefficient operator acts on every extracted coefficient. -/
theorem coefficientFiniteEquiv_polynomialCoefficientDifferential (q m : ℕ)
    (a : CoefficientForms R B q) :
    PolynomialCoefficientSequences.finiteEquiv R B (q + 1) m
        (Submodule.Quotient.mk (polynomialCoefficientDifferential R A f t ht q a)) =
      fun i => dB q (PolynomialCoefficientSequences.finiteEquiv R B q m
        (Submodule.Quotient.mk a) i) := by
  funext i
  rw [← finiteCoefficientDifferential_mk]
  change PolynomialModuleCoordinates.tensorJetEquiv B (Forms R B (q + 1)) m
      (tensorJetCoefficientMap R B (Forms R B q) (Forms R B (q + 1))
        (dB q) m (Submodule.Quotient.mk a)) i = _
  rw [tensorJetCoefficientMap_apply]
  rfl

/-- The tangential corrected operator prepends zero to the coefficient differential. -/
theorem coefficientFiniteEquiv_X_polynomialCoefficientDifferential (q m : ℕ)
    (a : CoefficientForms R B q) :
    PolynomialCoefficientSequences.finiteEquiv R B (q + 1) (m + 1)
        (Submodule.Quotient.mk ((X : P) • polynomialCoefficientDifferential R A f t ht q a)) =
      Fin.cons 0 (fun i => dB q (PolynomialCoefficientSequences.finiteEquiv R B q m
        (Submodule.Quotient.mk a) i)) := by
  rw [coefficientFiniteEquiv_mk_X_smul,
    coefficientFiniteEquiv_polynomialCoefficientDifferential]

section Euler

omit [Algebra.FormallySmooth R (A ⧸ Ideal.span {t})]

/-- The actual polynomial Euler operator multiplies coefficient `n` by `n`. -/
theorem polynomialNormalDerivative_euler_coefficient (q n : ℕ)
    (a : CoefficientForms R B q) :
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (Forms R B q)
        ((X : P) • polynomialNormalDerivative R A t q a)).coeff n =
      n • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
        (Forms R B q) a).coeff n := by
  simp only [map_smul, polynomialNormalDerivative, LinearMap.restrictScalars_apply,
    tensorNormalDerivative, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [← pow_one (X : P), PolynomialModuleCoordinates.X_pow_smul_coeff]
  cases n with
  | zero => simp
  | succ n => simp [normalDerivative_coeff]

set_option maxHeartbeats 1000000 in
-- Coefficient extraction passes through tensor and polynomial-module scalar equivalences.
/-- The corrected normal operator has the exact integer weights, and its new
terminal coefficient vanishes before any quotient or division by an integer. -/
theorem coefficientFiniteEquiv_correctedNormal (q m : ℕ) (a : CoefficientForms R B q) :
    PolynomialCoefficientSequences.finiteEquiv R B q (m + 1)
        (Submodule.Quotient.mk ((X : P) • polynomialNormalDerivative R A t q a - m • a)) =
      Fin.snoc (fun i : Fin m => -((m - i.val) •
        PolynomialCoefficientSequences.finiteEquiv R B q m (Submodule.Quotient.mk a) i)) 0 := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (Forms R B q)
      ((X : P) • polynomialNormalDerivative R A t q a - m • a)).coeff m = 0
    rw [map_sub, map_nsmul]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (Forms R B q)
      ((X : P) • polynomialNormalDerivative R A t q a)).coeff m -
        m • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
          (Forms R B q) a).coeff m = 0
    rw [polynomialNormalDerivative_euler_coefficient, sub_self]
  | cast i =>
    simp only [Fin.snoc_castSucc]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (Forms R B q)
      ((X : P) • polynomialNormalDerivative R A t q a - m • a)).coeff i.val =
        -((m - i.val) • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
          (Forms R B q) a).coeff i.val)
    rw [map_sub, map_nsmul]
    change (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B (Forms R B q)
      ((X : P) • polynomialNormalDerivative R A t q a)).coeff i.val -
        m • (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B
          (Forms R B q) a).coeff i.val = _
    rw [polynomialNormalDerivative_euler_coefficient]
    exact nsmul_sub_of_le i.val m (Nat.le_of_lt i.isLt) _

end Euler

set_option maxHeartbeats 1000000 in
-- The representative formula compares quotient modules with two coefficient scalar towers.
/-- The actual corrected differential of a tangential representative has its
coefficient differential and the corrected polynomial Euler term. -/
theorem differential_tangential_representative (q m : ℕ) (a : CoefficientForms R B q) :
    D q m (Submodule.Quotient.mk (tangentialInclusion R B q a)) =
      Submodule.Quotient.mk
        (tangentialInclusion R B (q + 1)
          ((X : P) • polynomialCoefficientDifferential R A f t ht q a) +
        normalInclusion R B q ((X : P) • polynomialNormalDerivative R A t q a - m • a)) := by
  let Q : PolynomialForms R B (q + 1) →ₗ[P] FormJet R B (q + 1) (m + 1) :=
    (((PolynomialCotangent.parameterIdeal B) ^ (m + 1)) •
      (⊤ : Submodule P (PolynomialForms R B (q + 1)))).mkQ
  let u := tangentialInclusion R B (q + 1)
    (polynomialCoefficientDifferential R A f t ht q a) +
    normalInclusion R B q (polynomialNormalDerivative R A t q a)
  let v := normalInclusion R B q a
  have hd : NormalJetDeRham.finiteAdicDifferential R A f t ht q (m + 1)
      (Submodule.Quotient.mk (tangentialInclusion R B q a)) = Q u :=
    finiteAdicDifferential_tangential R A f t ht q (m + 1) a
  have hw : Q (wedgeLeft R P q (KaehlerDifferential.D R P X)
      (tangentialInclusion R B q a)) = Q v :=
    congrArg Q (wedgeLeft_tangentialInclusion R B q a)
  have h := (NormalPoleNumerator.differential_polynomial_representative R A f t ht q m
    (tangentialInclusion R B q a)).trans
      (congrArg₂ (fun z z' : FormJet R B (q + 1) (m + 1) => (X : P) • z - m • z') hd hw)
  have hQ : (X : P) • Q u - m • Q v = Q ((X : P) • u - m • v) :=
    ((map_sub Q _ _).trans (congrArg₂ (fun z z' : FormJet R B (q + 1) (m + 1) => z - z')
      (Q.map_smul X u) (map_nsmul Q m v))).symm
  apply h.trans (hQ.trans (congrArg Q ?_))
  dsimp only [u, v]
  simp only [map_smul, map_nsmul, map_sub, smul_add]
  abel

set_option maxHeartbeats 1000000 in
-- Normal reassembly retains the same nested original-base scalar actions.
/-- The existing normal summand contributes minus its shifted coefficient differential. -/
theorem differential_normal_representative (q m : ℕ) (b : CoefficientForms R B q) :
    D (q + 1) m (Submodule.Quotient.mk (normalInclusion R B q b)) =
      Submodule.Quotient.mk
        (-normalInclusion R B (q + 1)
          ((X : P) • polynomialCoefficientDifferential R A f t ht q b)) := by
  let Q : PolynomialForms R B (q + 2) →ₗ[P] FormJet R B (q + 2) (m + 1) :=
    (((PolynomialCotangent.parameterIdeal B) ^ (m + 1)) •
      (⊤ : Submodule P (PolynomialForms R B (q + 2)))).mkQ
  let u := -normalInclusion R B (q + 1)
    (polynomialCoefficientDifferential R A f t ht q b)
  have hd : NormalJetDeRham.finiteAdicDifferential R A f t ht (q + 1) (m + 1)
      (Submodule.Quotient.mk (normalInclusion R B q b)) = Q u :=
    finiteAdicDifferential_normal R A f t ht q (m + 1) b
  have hw : Q (wedgeLeft R P (q + 1) (KaehlerDifferential.D R P X)
      (normalInclusion R B q b)) = 0 :=
    (congrArg Q (wedgeLeft_normalInclusion R B q b)).trans (map_zero Q)
  have h := (NormalPoleNumerator.differential_polynomial_representative R A f t ht
    (q + 1) m (normalInclusion R B q b)).trans
      (congrArg₂ (fun z z' : FormJet R B (q + 2) (m + 1) => (X : P) • z - m • z') hd hw)
  have hQ : (X : P) • Q u - m • (0 : FormJet R B (q + 2) (m + 1)) = Q ((X : P) • u) := by
    rw [smul_zero, sub_zero, Q.map_smul]
  apply h.trans (hQ.trans (congrArg Q ?_))
  dsimp only [u]
  rw [map_smul, smul_neg]

set_option maxHeartbeats 1000000 in
-- Reassembly and extraction compare adjacent original polynomial exterior quotients.
/-- The actual finite numerator differential on an arbitrary polynomial representative. -/
theorem differential_split_representative (q m : ℕ) (w : PolynomialForms R B (q + 1)) :
    jetEquiv R B (q + 1) (m + 1) (D (q + 1) m (Submodule.Quotient.mk w)) =
      (Submodule.Quotient.mk ((X : P) •
        polynomialCoefficientDifferential R A f t ht (q + 1) (equiv R B q w).1),
      Submodule.Quotient.mk
        ((X : P) • polynomialNormalDerivative R A t (q + 1) (equiv R B q w).1 -
          m • (equiv R B q w).1 -
          (X : P) • polynomialCoefficientDifferential R A f t ht q (equiv R B q w).2)) := by
  let Q : PolynomialForms R B (q + 1) →ₗ[P] FormJet R B (q + 1) m :=
    (((PolynomialCotangent.parameterIdeal B) ^ m) •
      (⊤ : Submodule P (PolynomialForms R B (q + 1)))).mkQ
  let a := (equiv R B q w).1
  let b := (equiv R B q w).2
  let J := jetEquiv R B (q + 1) (m + 1)
  have hw : w = tangentialInclusion R B (q + 1) (equiv R B q w).1 +
      normalInclusion R B q (equiv R B q w).2 := by
    rw [← equiv_symm_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  have hD : D (q + 1) m (Q w) = D (q + 1) m (Q (tangentialInclusion R B (q + 1) a)) +
      D (q + 1) m (Q (normalInclusion R B q b)) :=
    ((congrArg (D (q + 1) m) (congrArg Q hw)).trans
      (congrArg (D (q + 1) m) (Q.map_add _ _))).trans ((D (q + 1) m).map_add _ _)
  have hterms := congrArg₂ (fun x y : FormJet R B (q + 2) (m + 1) => x + y)
    (differential_tangential_representative R A f t ht (q + 1) m a)
    (differential_normal_representative R A f t ht q m b)
  apply (congrArg J (hD.trans hterms)).trans
  rw [J.map_add, jetEquiv_mk_split R B (q + 1) (m + 1),
    jetEquiv_mk_neg_normal R B (q + 1) (m + 1)]
  simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_neg, a, b]

set_option maxHeartbeats 1000000 in
-- The canonical degree-zero equivalence uses the same tensor coefficient scalar projections.
/-- The actual degree-zero polynomial representative has no source normal summand. -/
theorem differential_zero_split_representative (m : ℕ) (w : PolynomialForms R B 0) :
    jetEquiv R B 0 (m + 1) (D 0 m (Submodule.Quotient.mk w)) =
      (Submodule.Quotient.mk ((X : P) • polynomialCoefficientDifferential R A f t ht 0
        (PolynomialFormSequences.degreeZeroToCoefficients R B w)),
      Submodule.Quotient.mk ((X : P) • polynomialNormalDerivative R A t 0
        (PolynomialFormSequences.degreeZeroToCoefficients R B w) -
          m • PolynomialFormSequences.degreeZeroToCoefficients R B w)) := by
  let Q : PolynomialForms R B 0 →ₗ[P] FormJet R B 0 m :=
    (((PolynomialCotangent.parameterIdeal B) ^ m) •
      (⊤ : Submodule P (PolynomialForms R B 0))).mkQ
  let a := PolynomialFormSequences.degreeZeroToCoefficients R B w
  let J := jetEquiv R B 0 (m + 1)
  have hw : w = tangentialInclusion R B 0
      (PolynomialFormSequences.degreeZeroToCoefficients R B w) := by
    rw [← PolynomialFormSequences.degreeZeroToCoefficients_symm_apply,
      LinearEquiv.symm_apply_apply]
  have h := (congrArg (D 0 m) (congrArg Q hw)).trans
    (differential_tangential_representative R A f t ht 0 m a)
  exact (congrArg J h).trans (jetEquiv_mk_split R B 0 (m + 1) _ _)

set_option maxHeartbeats 1000000 in
-- Finite extraction passes through both the polynomial exterior and coefficient jet equivalences.
/-- Increasing-power finite coefficients of the actual positive-degree pole differential. -/
theorem differential_coefficients (q m : ℕ) (w : FormJet R B (q + 1) m) :
    PolynomialFormSequences.finiteEquiv R B (q + 1) (m + 1) (D (q + 1) m w) =
      (Fin.cons 0 (fun i => dB (q + 1)
        ((PolynomialFormSequences.finiteEquiv R B q m w).1 i)),
      Fin.snoc (fun i : Fin m => -((m - i.val) •
        (PolynomialFormSequences.finiteEquiv R B q m w).1 i)) 0 -
      Fin.cons 0 (fun i => dB q ((PolynomialFormSequences.finiteEquiv R B q m w).2 i))) := by
  refine Quotient.inductionOn' w ?_
  intro v
  let F := fun z : CoefficientJet R B (q + 2) (m + 1) × CoefficientJet R B (q + 1) (m + 1) =>
    (PolynomialCoefficientSequences.finiteEquiv R B (q + 2) (m + 1) z.1,
      PolynomialCoefficientSequences.finiteEquiv R B (q + 1) (m + 1) z.2)
  have h := congrArg F (differential_split_representative R A f t ht q m v)
  apply ((finiteEquiv_components R B (q + 1) (m + 1) _).trans h).trans
  dsimp only [F]
  apply Prod.ext
  · exact coefficientFiniteEquiv_X_polynomialCoefficientDifferential
      R A f t ht (q + 1) m (equiv R B q v).1
  · let Q : CoefficientForms R B (q + 1) →ₗ[P] CoefficientJet R B (q + 1) (m + 1) :=
      (((PolynomialCotangent.parameterIdeal B) ^ (m + 1)) •
        (⊤ : Submodule P (CoefficientForms R B (q + 1)))).mkQ
    let E := PolynomialCoefficientSequences.finiteEquiv R B (q + 1) (m + 1)
    let a := (equiv R B q v).1
    let b := (equiv R B q v).2
    let c := (X : P) • polynomialNormalDerivative R A t (q + 1) a - m • a
    let e := (X : P) • polynomialCoefficientDifferential R A f t ht q b
    have hsub : E (Q (c - e)) = E (Q c) - E (Q e) :=
      (congrArg E (map_sub Q c e)).trans (map_sub E (Q c) (Q e))
    exact hsub.trans (congrArg₂
      (fun x y : Fin (m + 1) → Forms R B (q + 1) => x - y)
      (coefficientFiniteEquiv_correctedNormal R A t (q + 1) m a)
      (coefficientFiniteEquiv_X_polynomialCoefficientDifferential R A f t ht q m b))

set_option maxHeartbeats 1000000 in
-- The degree-zero coefficient extraction uses its separate actual exterior equivalence.
/-- The separate degree-zero finite coefficient formula, including pole order zero. -/
theorem differential_zero_coefficients (m : ℕ) (w : FormJet R B 0 m) :
    PolynomialFormSequences.finiteEquiv R B 0 (m + 1) (D 0 m w) =
      (Fin.cons 0 (fun i => dB 0 (PolynomialFormSequences.finiteZeroEquiv R B m w i)),
      Fin.snoc (fun i : Fin m => -((m - i.val) •
        PolynomialFormSequences.finiteZeroEquiv R B m w i)) 0) := by
  refine Quotient.inductionOn' w ?_
  intro v
  let F := fun z : CoefficientJet R B 1 (m + 1) × CoefficientJet R B 0 (m + 1) =>
    (PolynomialCoefficientSequences.finiteEquiv R B 1 (m + 1) z.1,
      PolynomialCoefficientSequences.finiteEquiv R B 0 (m + 1) z.2)
  have h := congrArg F (differential_zero_split_representative R A f t ht m v)
  apply ((finiteEquiv_components R B 0 (m + 1) _).trans h).trans
  dsimp only [F]
  rw [coefficientFiniteEquiv_X_polynomialCoefficientDifferential R A f t ht 0 m,
    coefficientFiniteEquiv_correctedNormal R A t 0 m]
  rfl

/-- Reversing the actual finite numerator arrays identifies their differential
with the independently defined finite Laurent-weight differential. -/
theorem differential_polarCoefficients (q m : ℕ) (w : FormJet R B (q + 1) m) :
    ((fun i : Fin (m + 1) =>
        (PolynomialFormSequences.finiteEquiv R B (q + 1) (m + 1)
          (D (q + 1) m w)).1 i.rev),
      (fun i : Fin (m + 1) =>
        (PolynomialFormSequences.finiteEquiv R B (q + 1) (m + 1)
          (D (q + 1) m w)).2 i.rev)) =
      PolarCoefficientComplex.positive R (fun q => ↥(Forms R B q)) dB m q
        ((fun i => (PolynomialFormSequences.finiteEquiv R B q m w).1 i.rev),
          (fun i => (PolynomialFormSequences.finiteEquiv R B q m w).2 i.rev)) := by
  rw [differential_coefficients]
  exact PolarCoefficientComplex.positive_reverseNumerator R (fun q => ↥(Forms R B q)) dB m q
    (PolynomialFormSequences.finiteEquiv R B q m w).1
    (PolynomialFormSequences.finiteEquiv R B q m w).2

/-- The degree-zero actual numerator map has the same finite polar identification. -/
theorem differential_zero_polarCoefficients (m : ℕ) (w : FormJet R B 0 m) :
    ((fun i : Fin (m + 1) =>
        (PolynomialFormSequences.finiteEquiv R B 0 (m + 1) (D 0 m w)).1 i.rev),
      (fun i : Fin (m + 1) =>
        (PolynomialFormSequences.finiteEquiv R B 0 (m + 1) (D 0 m w)).2 i.rev)) =
      PolarCoefficientComplex.degreeZero R (fun q => ↥(Forms R B q)) dB m
        (fun i => PolynomialFormSequences.finiteZeroEquiv R B m w i.rev) := by
  rw [differential_zero_coefficients]
  exact PolarCoefficientComplex.degreeZero_reverseNumerator R (fun q => ↥(Forms R B q)) dB m
    (PolynomialFormSequences.finiteZeroEquiv R B m w)

end Projective.NormalPoleCoefficientDifferential
