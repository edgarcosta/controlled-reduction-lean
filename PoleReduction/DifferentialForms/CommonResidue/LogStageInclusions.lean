import PoleReduction.DifferentialForms.CommonResidue.LogScalarExtension

/-! # Increasing logarithmic pole bounds

The inclusions keep the same principal part and append zero coefficients.
Every finite principal part has an integral lift at its own pole bound.
-/

noncomputable section
open scoped TensorProduct
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A]

/-- A larger ordinary pole bound contains the smaller stage. -/
theorem pole_mono (q : ℕ) {s n : ℕ} (h : s ≤ n) :
    pole R P A y t q s ≤ pole R P A y t q n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    rintro x hx
    obtain ⟨w, rfl⟩ := ih hx
    exact ⟨t • w, divide_succ_mul R P A y t q n w⟩

/-- A larger principal-part stage contains the smaller stage. -/
theorem PP_mono (q : ℕ) {s n : ℕ} (h : s ≤ n) :
    PP R P A y t q s ≤ PP R P A y t q n := by
  rintro x ⟨w, rfl⟩
  obtain ⟨v, hv⟩ := pole_mono R P A y t q h (show divide R P A y t q s w ∈ _ from ⟨w, rfl⟩)
  exact ⟨v, congrArg (classOf R P A y q) hv⟩

/-- Inclusion at any larger finite pole bound. -/
def incLE (q : ℕ) {s n : ℕ} (h : s ≤ n) : PP R P A y t q s →ₗ[P] PP R P A y t q n :=
  Submodule.inclusion (PP_mono R P A y t q h)

/-- Inclusion after extension of scalars. -/
def incKLE (q : ℕ) {s n : ℕ} (h : s ≤ n) :
    PPK R K P A y t q s →ₗ[K] PPK R K P A y t q n :=
  ((incLE R P A y t q h).restrictScalars R).baseChange K

/-- An increased bound keeps the same extended quotient element. -/
theorem ppKMap_incKLE (q : ℕ) {s n : ℕ} (h : s ≤ n) (x : PPK R K P A y t q s) :
    ppKMap R K P A y t q n (incKLE R K P A y t q h x) = ppKMap R K P A y t q s x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x z hx hz => simp only [map_add, hx, hz]

/-- Every bounded class lifts to an integral form at that bound. -/
theorem exists_pole_lift (q s : ℕ) (x : PP R P A y t q s) :
    ∃ w : LogForms R A (fun i => algebraMap P A (y i)) q,
      w ∈ pole R P A y t q s ∧ classOf R P A y q w = x.val := by
  obtain ⟨v, hv⟩ := x.property
  exact ⟨divide R P A y t q s v, ⟨v, rfl⟩, hv⟩

/-- The principal-part class of an integral form with a given pole bound. -/
def poleClass (q s : ℕ) (w : LogForms R A (fun i => algebraMap P A (y i)) q)
    (hw : w ∈ pole R P A y t q s) : PP R P A y t q s :=
  ⟨classOf R P A y q w, by obtain ⟨v, rfl⟩ := hw; exact ⟨v, rfl⟩⟩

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
local notation "coordinatesZero" => coordZero R P y hyS t ht A f e hy

/-- Increasing a positive-degree pole bound pads both Laurent arrays by zero. -/
theorem coord_incLE (q : ℕ) {s n : ℕ} (h : s ≤ n) (x : PP R P A y t (q + 1) s) :
    coordinates q n (incLE R P A y t (q + 1) h x) =
      PolarStageInclusions.includePositiveLE R G h q (coordinates q s x) := by
  induction n, h using Nat.le_induction with
  | base =>
    change coordinates q s x = _
    apply Prod.ext
    · exact (PolarStageInclusions.extendLE_refl R (G (q + 1)) s _).symm
    · exact (PolarStageInclusions.extendLE_refl R (G q) s _).symm
  | succ n h ih =>
    have he : incLE R P A y t (q + 1) (h.trans (Nat.le_succ n)) x =
        inc R P A y t (incLE R P A y t (q + 1) h x) := Subtype.ext rfl
    calc
      _ = PolarCoefficientComplex.includePositive R G n q
          (coordinates q n (incLE R P A y t (q + 1) h x)) :=
        congrArg (coordinates q (n + 1)) he |>.trans
          (coord_inc R P y hyS t ht A f e hy q n _)
      _ = PolarCoefficientComplex.includePositive R G n q
          (PolarStageInclusions.includePositiveLE R G h q (coordinates q s x)) :=
        congrArg (PolarCoefficientComplex.includePositive R G n q) ih
      _ = _ := by
        apply Prod.ext
        · exact PolarStageInclusions.extend_extendLE R (G (q + 1)) h (coordinates q s x).1
        · exact PolarStageInclusions.extend_extendLE R (G q) h (coordinates q s x).2

set_option maxHeartbeats 850000 in
-- The successor case reduces the inclusion on degree-zero pole quotients.
/-- Increasing a degree-zero pole bound pads the Laurent array by zero. -/
theorem coordZero_incLE {s n : ℕ} (h : s ≤ n) (x : PP R P A y t 0 s) :
    coordinatesZero n (incLE R P A y t 0 h x) =
      PolarStageInclusions.extendLE R (G 0) h (coordinatesZero s x) := by
  induction n, h using Nat.le_induction with
  | base => exact (PolarStageInclusions.extendLE_refl R (G 0) s _).symm
  | succ n h ih =>
    have he : incLE R P A y t 0 (h.trans (Nat.le_succ n)) x =
        inc R P A y t (incLE R P A y t 0 h x) := Subtype.ext rfl
    rw [he, coordZero_inc R P y hyS t ht A f e hy n, ih]
    exact PolarStageInclusions.extend_extendLE R (G 0) h _

variable [Module.Flat R K]

set_option maxHeartbeats 1400000 in
-- Rewriting on pure tensors unfolds the positive-degree pole-stage inclusion.
omit [Module.Flat R K] in
/-- Extended positive-degree coordinates keep the original Laurent support. -/
theorem coordK_incLE (q : ℕ) {s n : ℕ} (h : s ≤ n) (x : PPK R K P A y t (q + 1) s) :
    coordK R K P A y t hyS ht f e hy q n (incKLE R K P A y t (q + 1) h x) =
      PolarStageInclusions.includePositiveLE K (H R K P y t) h q
        (coordK R K P A y t hyS ht f e hy q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change coordK R K P A y t hyS ht f e hy q n (a ⊗ₜ[R] incLE R P A y t _ h x) = _
    rw [coordK_tmul, coord_incLE, coordK_tmul]
    exact (FinitePolarScalarExtension.includePositiveLE_tmul R K G q h a _).symm
  | add x z hx hz => simp only [map_add, hx, hz]

omit [Module.Flat R K] in
/-- Extended function coordinates keep the original Laurent support. -/
theorem coordZeroK_incLE {s n : ℕ} (h : s ≤ n) (x : PPK R K P A y t 0 s) :
    coordZeroK R K P A y t hyS ht f e hy n (incKLE R K P A y t 0 h x) =
      PolarStageInclusions.extendLE K (H R K P y t 0) h
        (coordZeroK R K P A y t hyS ht f e hy s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change (fun i => a ⊗ₜ[R] coordinatesZero n (incLE R P A y t 0 h x) i) = _
    rw [coordZero_incLE]
    exact (FinitePolarScalarExtension.extendLE_tmul R K (G 0) h a _).symm
  | add x z hx hz => simp only [map_add, hx, hz]

end Projective.CommonResidue
