import PoleReduction.DifferentialForms.CommonResidue.IntrinsicMixedReduction
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicTerminalRegularity
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidueCompatibility

/-! Mixed-denominator reduction and terminal regularity on smooth logarithmic charts. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped BigOperators TensorProduct
open MvPolynomial Module
open Projective
namespace Projective.CommonResidue
variable (R K P A : Type*) [CommRing R] [Field K] [CharZero K] [Algebra R K]
  [Module.Flat R K] [CommRing P] [Algebra R P] [CommRing A] [Algebra R A]
  [Algebra P A] [IsScalarTower R P A] {I : Type*} [Finite I] (y : I -> P)
  [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hy : ∀ i, algebraMap (MvPolynomial I R) P (X i) = y i)
  [hsmP : Algebra.FormallySmooth (MvPolynomial I R) P]
  (t : P) (ht : Function.Injective fun x : P => t*x)
  [hsmC : Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
variable [IsLocalization.Away t A]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
variable (dgen : (q : Nat) -> EK R K P A y q →ₗ[K] EK R K P A y (q+1))
  (hgen : ∀ q a v, dgen q (toK R K P A y q (weightedLogWedge R A (fun i => algebraMap P A (y i)) q a v)) =
  toK R K P A y (q+1) (weightedLogWedge R A (fun i => algebraMap P A (y i)) (q+1) 1 (Fin.cons (Sum.inl a) v)))
include hy ht hgen hsmP hsmC
/-- On the smooth logarithmic chart above, let `eta j` have pole order at most `s j`.
A finite sum of forms `eta j / c j` whose differential is logarithmic becomes logarithmic
after subtracting an exact form.
Assume each `c j` has nonzero image in `K`. The primitive has terms with pole order
at most `k + 1` and scalar denominator `c j * (k + 1)`, for `k < s j - 1`. -/
theorem intrinsic_mixed_denominator_reduction {J : Type*} [Fintype J] (q : Nat) (s : J -> Nat) (c : J -> R)
    (hc : ∀ j, algebraMap R K (c j) ≠ 0)
    (eta : J -> LogForms R A (fun i => algebraMap P A (y i)) (q+1))
    (hpole : ∀ j, eta j ∈ pole R P A y t (q+1) (s j))
    (hclosed : dgen (q+1)
      (∑ j, (algebraMap R K (c j))⁻¹ • toK R K P A y (q+1) (eta j))
      ∈ LK R K P A y t (q+2)) :
    ∃ beta : (j : J) -> Fin (s j-1) -> LogForms R A (fun i => algebraMap P A (y i)) q,
      (∀ j k, beta j k ∈ pole R P A y t q (k.val+1)) ∧
      (∑ j, (algebraMap R K (c j))⁻¹ • toK R K P A y (q+1) (eta j)) -
        dgen q (∑ j, ∑ k : Fin (s j-1),
          (algebraMap R K (c j) * (k.val+1 : K))⁻¹ • toK R K P A y q (beta j k))
        ∈ LK R K P A y t (q+1) := by
  have heq := Intrinsic.dK_eq R K P A y dgen hgen
  subst dgen
  obtain ⟨beta, z, hb, hl, _⟩ :=
    Intrinsic.log_mixed_reduction R K P A y t hy ht q s c hc eta hpole hclosed
  refine ⟨beta, hb, ?_⟩
  simpa only [mixedInput, mixedPrimitive, Nat.cast_add, Nat.cast_one] using hl

/-- On the smooth logarithmic chart above, a degree-zero form over `K` whose
differential is logarithmic is itself logarithmic. Here `K` has characteristic zero,
is flat over `R`, and the supplied differential satisfies the generator rule `hgen`. -/
theorem intrinsic_terminal_regularity (x : EK R K P A y 0)
    (hx : dgen 0 x ∈ LK R K P A y t 1) :
    x ∈ LK R K P A y t 0 := by
  have heq := Intrinsic.dK_eq R K P A y dgen hgen
  subst dgen
  exact Intrinsic.log_terminal_regularity R K P A y t hy ht x hx

end Projective.CommonResidue
