import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarMembership
import PoleReduction.DifferentialForms.CommonResidue.LogScalarResidue

/-! The scalar residue is the constant normal coefficient in every finite pole stage. -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A] [Module.Flat R K]
variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "coordinates" => coord R P y hyS t ht A
local notation "coordinatesK" => coordK R K P A y t hyS ht

set_option maxHeartbeats 800000 in
-- Comparing the residue section coordinates exceeds the default heartbeat budget.
omit [Module.Flat R K] in
theorem coord_logToStage (q m : ℕ) (x : LinearMap.range (logGenerator R P A y t q)) :
    coordinates q (m + 1) (logToStage R P A y t q m x) =
      FinitePolarLogReduction.residueSection R G m q
        (residueEquiv R P A y t hyS ht q x) := by
  obtain ⟨w, hw⟩ := x.property
  have hx : logGeneratorInRange R P A y t q w = x := Subtype.ext hw
  rw [← hx, residue_generator]
  have he : logToStage R P A y t q m (logGeneratorInRange R P A y t q w) =
      logStage R P A y t q m w := Subtype.ext (logStage_val R P A y t q m w).symm
  exact (congrArg (coordinates q (m + 1)) he).trans
    (coord_logStage R P A y t hyS ht q m w)

set_option maxHeartbeats 800000 in
-- Comparing the residue section coordinates exceeds the default heartbeat budget.
omit [Module.Flat R K] in
theorem residue_coordK_logToStage (q m : ℕ)
    (x : K ⊗[R] LinearMap.range (logGenerator R P A y t q)) :
    PolarCoefficientComplex.residue K (H R K P y t) m q
        (coordinatesK q (m + 1) (((logToStage R P A y t q m).restrictScalars R).baseChange K x)) =
      (residueEquiv R P A y t hyS ht q).toLinearMap.baseChange K x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change PolarCoefficientComplex.residue K (H R K P y t) m q
      (coordinatesK q (m + 1) (a ⊗ₜ[R] logToStage R P A y t q m x)) = _
    rw [coordK_tmul, coord_logToStage]
    rfl
  | add x z hx hz => simp only [map_add, hx, hz]

private theorem logClass_baseChange (q : ℕ)
    (u : K ⊗[R] L R P A y t (q + 1)) :
    ((LinearMap.range (logGenerator R P A y t q)).subtype.restrictScalars R).baseChange K
        ((logClass R P A y t q).baseChange K u) =
      classK R K P A y (q + 1)
        ((((L R P A y t (q + 1)).subtype.restrictScalars R).baseChange K) u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a w => rfl
  | add w z hw hz => simp only [map_add, hw, hz]

private theorem logToStage_baseChange (q m : ℕ)
    (v : K ⊗[R] LinearMap.range (logGenerator R P A y t q)) :
    ppKMap R K P A y t (q + 1) (m + 1)
        (((logToStage R P A y t q m).restrictScalars R).baseChange K v) =
      ((LinearMap.range (logGenerator R P A y t q)).subtype.restrictScalars R).baseChange K v := by
  induction v using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add v z hv hz => simp only [map_add, hv, hz]

private theorem resL_baseChange (q : ℕ) (u : K ⊗[R] L R P A y t (q + 1)) :
    (resL R P A y t hyS ht q).baseChange K u =
      (residueEquiv R P A y t hyS ht q).toLinearMap.baseChange K
        ((logClass R P A y t q).baseChange K u) := by
  exact LinearMap.congr_fun (LinearMap.baseChange_comp (A := K)
    (logClass R P A y t q) (residueEquiv R P A y t hyS ht q).toLinearMap) u

set_option maxRecDepth 2048 in
-- The base-change residue coefficient comparison exceeds the default recursion depth.
theorem resK_eq_coefficient (q m : ℕ) (w : LK R K P A y t (q + 1))
    (x : PPK R K P A y t (q + 1) (m + 1))
    (hx : classK R K P A y (q + 1) w.val =
      ppKMap R K P A y t (q + 1) (m + 1) x) :
    resK R K P A y t hyS ht q w =
      PolarCoefficientComplex.residue K (H R K P y t) m q (coordinatesK q (m + 1) x) := by
  let u := (Submodule.toBaseChange.toLinearEquiv K
    ((L R P A y t (q + 1)).restrictScalars R)).symm w
  let v := (logClass R P A y t q).baseChange K u
  have hu : (((L R P A y t (q + 1)).subtype.restrictScalars R).baseChange K) u = w.val :=
    congrArg Subtype.val ((Submodule.toBaseChange.toLinearEquiv K
      ((L R P A y t (q + 1)).restrictScalars R)).apply_symm_apply w)
  have he : ((logToStage R P A y t q m).restrictScalars R).baseChange K v = x := by
    apply ppKMap_injective R K P A y t (q + 1) (m + 1)
    exact (logToStage_baseChange R K P A y t q m v).trans
      ((logClass_baseChange R K P A y t q u).trans
        ((congrArg (classK R K P A y (q + 1)) hu).trans hx))
  have hr : resK R K P A y t hyS ht q w =
      (residueEquiv R P A y t hyS ht q).toLinearMap.baseChange K v :=
    resL_baseChange R K P A y t hyS ht q u
  exact hr.trans ((residue_coordK_logToStage R K P A y t hyS ht q m v).symm.trans
    (congrArg (fun z => PolarCoefficientComplex.residue K (H R K P y t) m q
      (coordinatesK q (m + 1) z)) he))

end Projective.CommonResidue.Intrinsic
