import PoleReduction.DifferentialForms.CommonResidue.IntrinsicScalarExtension
import PoleReduction.DifferentialForms.CommonResidue.LogScalarMembership

/-! Finite coefficient projections detect logarithmic membership after flat scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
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
local notation "HK" => H R K P y t
local notation "coordinates" => coord R P y hyS t ht A
local notation "coordinatesK" => coordK R K P A y t hyS ht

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
    rw [log_membership R P A y t hyS ht]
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
  have hker := (LogScalarExtension.baseChange_comap R K
    ((PP R P A y t (q + 1) (m + 1)).subtype.restrictScalars R)
    ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R)).symm.trans
      ((congrArg (fun S => S.baseChange K) hF).trans
        (LogScalarExtension.ker_baseChange R K F).symm)
  refine (congrArg (fun S => x ∈ S) hker).to_iff.trans ?_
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

theorem mem_LK_iff_coordK (q m : ℕ) (w : EK R K P A y (q + 1))
    (x : PPK R K P A y t (q + 1) (m + 1))
    (hx : classK R K P A y (q + 1) w = ppKMap R K P A y t (q + 1) (m + 1) x) :
    w ∈ LK R K P A y t (q + 1) ↔ coordinatesK q (m + 1) x =
      FinitePolarLogReduction.logarithmicPart K HK m q (coordinatesK q (m + 1) x) := by
  exact (mem_LK_iff R K P A y t q w).trans
    ((congrArg (fun z => z ∈
      ((LinearMap.range (logGenerator R P A y t q)).restrictScalars R).baseChange K) hx).to_iff.trans
      (ppK_log_membership R K P A y t hyS ht q m x))

end Projective.CommonResidue.Intrinsic
