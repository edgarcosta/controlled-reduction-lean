import PoleReduction.DifferentialForms.CommonResidue.LogScalarExtension

/-! # Logarithmic membership after flat scalar extension

Membership in the geometric logarithmic stage is detected by the same
finite coefficient projection after extending scalars.
-/

noncomputable section
open scoped TensorProduct
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace Projective.CommonResidue
namespace LogScalarExtension

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- Flat scalar extension preserves inverse images of submodules. -/
theorem baseChange_comap (f : M →ₗ[R] N) (p : Submodule R N) :
    (p.comap f).baseChange K = (p.baseChange K).comap (f.baseChange K) := by
  calc
    _ = (p.mkQ.comp f).ker.baseChange K := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    _ = ((p.mkQ.comp f).baseChange K).ker := (ker_baseChange R K _).symm
    _ = _ := by
      rw [LinearMap.baseChange_comp, LinearMap.ker_comp, ker_baseChange, Submodule.ker_mkQ]

end LogScalarExtension

variable (R K P A : Type*) [CommRing R] [CommRing K] [CommRing P] [CommRing A]
  [Algebra R K] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {I : Type*} (y : I → P) (t : P) [IsLocalization.Away t A] [Module.Flat R K]

/-- Principal parts detect geometric logarithmic membership after flat extension. -/
theorem mem_LK_iff (q : ℕ) (w : EK R K P A y (q + 1)) :
    w ∈ LK R K P A y t (q + 1) ↔ classK R K P A y (q + 1) w ∈
      ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R).baseChange K := by
  have h : (L R P A y t (q + 1)).restrictScalars R =
      ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R).comap
        ((classOf R P A y (q + 1)).restrictScalars R) := by
    ext x
    exact mem_L_iff R P A y t q x
  simp only [LK, h, LogScalarExtension.baseChange_comap, Submodule.mem_comap, classK]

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
local notation "HK" => H R K P y t
local notation "coordinates" => coord R P y hyS t ht A f e hy
local notation "coordinatesK" => coordK R K P A y t hyS ht f e hy

set_option maxHeartbeats 2700000 in
-- The kernel comparison rewrites the comap and range after scalar extension.
/-- In a finite stage, logarithmic membership is the weight-zero condition. -/
theorem ppK_log_membership (q m : ℕ) (x : PPK R K P A y t (q + 1) (m + 1)) :
    ppKMap R K P A y t (q + 1) (m + 1) x ∈
        ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R).baseChange K ↔
      coordinatesK q (m + 1) x =
        FinitePolarLogReduction.logarithmicPart K HK m q (coordinatesK q (m + 1) x) := by
  let F : PP R P A y t (q + 1) (m + 1) →ₗ[R]
      (Fin (m + 1) → G (q + 1)) × (Fin (m + 1) → G q) :=
    (LinearMap.id - FinitePolarLogReduction.logarithmicPart R G m q).comp
      (coordinates q (m + 1)).toLinearMap
  have hF : (((LinearMap.range (logGenerator R P A y t q)).restrictScalars R).comap
      ((PP R P A y t (q + 1) (m + 1)).subtype.restrictScalars R)) = F.ker := by
    ext z
    change z.val ∈ LinearMap.range (logGenerator R P A y t q) ↔ F z = 0
    rw [log_membership R P A y t hyS ht f e hy]
    change _ ↔ coordinates q (m + 1) z -
      FinitePolarLogReduction.logarithmicPart R G m q (coordinates q (m + 1) z) = 0
    exact sub_eq_zero.symm
  have hFx : FinitePolarScalarExtension.positiveEquiv R K G q (m + 1)
      (F.baseChange K x) = coordinatesK q (m + 1) x -
        FinitePolarLogReduction.logarithmicPart K HK m q (coordinatesK q (m + 1) x) := by
    simp only [F, LinearMap.baseChange_comp, LinearMap.baseChange_sub,
      LinearMap.baseChange_id, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, FinitePolarScalarExtension.logarithmicPart_natural]
    rfl
  change x ∈ (((LinearMap.range (logGenerator R P A y t q)).restrictScalars R).baseChange K).comap
    (((PP R P A y t (q + 1) (m + 1)).subtype.restrictScalars R).baseChange K) ↔ _
  rw [← LogScalarExtension.baseChange_comap R K
    ((PP R P A y t (q + 1) (m + 1)).subtype.restrictScalars R)
    ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R),
    hF, ← LogScalarExtension.ker_baseChange R K F]
  change F.baseChange K x = 0 ↔ _
  constructor
  · intro hz
    exact sub_eq_zero.mp (hFx.symm.trans
      ((congrArg (FinitePolarScalarExtension.positiveEquiv R K G q (m + 1)) hz).trans
        (map_zero _)))
  · intro he
    have hz := hFx.trans (sub_eq_zero.mpr he)
    exact (FinitePolarScalarExtension.positiveEquiv R K G q (m + 1)).injective
      (hz.trans (map_zero _).symm)

set_option maxHeartbeats 1650000 in
-- Rewriting membership unfolds the range and the scalar-extended pole map.
/-- The actual extended form is logarithmic exactly when its finite coordinates are. -/
theorem mem_LK_iff_coordK (q m : ℕ) (w : EK R K P A y (q + 1))
    (x : PPK R K P A y t (q + 1) (m + 1))
    (hx : classK R K P A y (q + 1) w = ppKMap R K P A y t (q + 1) (m + 1) x) :
    w ∈ LK R K P A y t (q + 1) ↔ coordinatesK q (m + 1) x =
      FinitePolarLogReduction.logarithmicPart K HK m q (coordinatesK q (m + 1) x) := by
  rw [mem_LK_iff, hx, ppK_log_membership R K P A y t hyS ht f e hy]

end Projective.CommonResidue
