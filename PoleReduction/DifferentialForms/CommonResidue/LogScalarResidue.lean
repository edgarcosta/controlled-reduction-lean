import PoleReduction.DifferentialForms.CommonResidue.LogScalarMembership

/-! # Residue in scalar-extended finite coordinates

The residue of an actual logarithmic form is its normal weight-zero
coefficient. The comparison uses the integral geometric residue.
-/

noncomputable section
open scoped TensorProduct
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A] [Module.Flat R K]

/-- Inclusion of geometric logarithmic classes in any positive pole stage. -/
def logToStage (q m : ℕ) : LinearMap.range (logGenerator R P A y t q) →ₗ[P]
    PP R P A y t (q + 1) (m + 1) :=
  Submodule.inclusion (by
    rintro _ ⟨w, rfl⟩
    simpa only [logStage_val] using (logStage R P A y t q m w).property)

variable [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
  {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))

local notation "G" => fun q => (LogForms R (P ⧸ Ideal.span (Singleton.singleton t))
  (fun i => algebraMap P (P ⧸ Ideal.span (Singleton.singleton t)) (y i)) q : Type _)
local notation "coordinates" => coord R P y hyS t ht A f e hy
local notation "coordinatesK" => coordK R K P A y t hyS ht f e hy

set_option maxHeartbeats 1100000 in
-- Transporting the chosen generator unfolds the range and pole-stage coercions.
omit [Module.Flat R K] in
/-- Coordinates of a geometric logarithmic class are its residue section. -/
theorem coord_logToStage (q m : ℕ) (x : LinearMap.range (logGenerator R P A y t q)) :
    coordinates q (m + 1) (logToStage R P A y t q m x) =
      FinitePolarLogReduction.residueSection R G m q
        (residueEquiv R P A y t hyS ht f e hy q x) := by
  obtain ⟨w, hw⟩ := x.property
  have hx : logGeneratorInRange R P A y t q w = x := Subtype.ext hw
  rw [← hx, residue_generator]
  have he : logToStage R P A y t q m (logGeneratorInRange R P A y t q w) =
      logStage R P A y t q m w := Subtype.ext (logStage_val R P A y t q m w).symm
  exact (congrArg (coordinates q (m + 1)) he).trans
    (coord_logStage R P A y t hyS ht f e hy q m w)

set_option maxHeartbeats 1000000 in
-- The pure tensor case reduces the lifted residue to its weight-zero coordinate.
omit [Module.Flat R K] in
/-- The extended residue remains the normal weight-zero coefficient. -/
theorem residue_coordK_logToStage (q m : ℕ)
    (x : K ⊗[R] LinearMap.range (logGenerator R P A y t q)) :
    PolarCoefficientComplex.residue K (H R K P y t) m q
        (coordinatesK q (m + 1) (((logToStage R P A y t q m).restrictScalars R).baseChange K x)) =
      (residueEquiv R P A y t hyS ht f e hy q).toLinearMap.baseChange K x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change PolarCoefficientComplex.residue K (H R K P y t) m q
      (coordinatesK q (m + 1) (a ⊗ₜ[R] logToStage R P A y t q m x)) = _
    rw [coordK_tmul, coord_logToStage]
    rfl
  | add x z hx hz => simp only [map_add, hx, hz]

set_option maxHeartbeats 1800000 in
-- The tensor induction unfolds the scalar-extended quotient class and residue maps.
/-- Actual residue and finite coefficient residue agree after scalar extension. -/
theorem resK_eq_coefficient (q m : ℕ) (w : LK R K P A y t (q + 1))
    (x : PPK R K P A y t (q + 1) (m + 1))
    (hx : classK R K P A y (q + 1) w.val =
      ppKMap R K P A y t (q + 1) (m + 1) x) :
    resK R K P A y t hyS ht f e hy q w =
      PolarCoefficientComplex.residue K (H R K P y t) m q (coordinatesK q (m + 1) x) := by
  let u := (Submodule.toBaseChange.toLinearEquiv K
    ((L R P A y t (q + 1)).restrictScalars R)).symm w
  let v := (logClass R P A y t q).baseChange K u
  have hu : (((L R P A y t (q + 1)).subtype.restrictScalars R).baseChange K) u = w.val :=
    congrArg Subtype.val ((Submodule.toBaseChange.toLinearEquiv K
      ((L R P A y t (q + 1)).restrictScalars R)).apply_symm_apply w)
  have hv :
      ((LinearMap.range (logGenerator R P A y t q)).subtype.restrictScalars R).baseChange K v =
      classK R K P A y (q + 1) w.val := by
    dsimp only [v]
    rw [← hu]
    induction u using TensorProduct.inductionOn with
    | tmul a w => rfl
    | add w z hw hz => simp only [map_add, hw, hz]
  have he : ((logToStage R P A y t q m).restrictScalars R).baseChange K v = x := by
    apply ppKMap_injective R K P A y t (q + 1) (m + 1)
    calc
      _ = ((LinearMap.range (logGenerator R P A y t q)).subtype.restrictScalars R).baseChange K
        v := by
        induction v using TensorProduct.inductionOn with
        | tmul a v => rfl
        | add v z hv hz => simp only [map_add, hv, hz]
      _ = _ := hv.trans hx
  have hr : resK R K P A y t hyS ht f e hy q w =
      (residueEquiv R P A y t hyS ht f e hy q).toLinearMap.baseChange K v := by
    change ((resL R P A y t hyS ht f e hy q).baseChange K) u = _
    rw [resL, LinearMap.baseChange_comp]
    rfl
  exact hr.trans ((residue_coordK_logToStage R K P A y t hyS ht f e hy q m v).symm.trans
    (congrArg (fun z => PolarCoefficientComplex.residue K (H R K P y t) m q
      (coordinatesK q (m + 1) z)) he))

end Projective.CommonResidue
