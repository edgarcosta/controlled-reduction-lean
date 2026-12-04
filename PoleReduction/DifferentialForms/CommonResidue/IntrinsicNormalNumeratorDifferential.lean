import PoleReduction.DifferentialForms.CommonResidue.IntrinsicJetDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogarithmicNormalResidue

/-! Finite normal coordinates transport the corrected numerator differential. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} [Finite I]
  (y : I → P)
  (t : P) [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))
local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "yPoly" => fun i => Polynomial.C (yC i)
local notation "N" => logNormalExteriorEquiv R P y hyS t ht

def normalNumeratorD (q s : ℕ) :
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ s) (LogForms R (Polynomial C) yPoly q) →ₗ[R]
    QuotSMulTop ((Polynomial.X : Polynomial C) ^ (s + 1))
      (LogForms R (Polynomial C) yPoly (q + 1)) :=
  { toFun := fun x => N (q + 1) (s + 1)
      (numeratorJetD R P y t q s ((N q s).symm x))
    map_add' := fun x z => by simp only [map_add]
    map_smul' := fun r x => by simp only [map_smul, RingHom.id_apply] }

theorem normalNumeratorD_coordinate (q s : ℕ)
    (x : QuotSMulTop (t ^ s) (LogForms R P y q)) :
    normalNumeratorD R P y t hyS ht q s (N q s x) =
      N (q + 1) (s + 1) (numeratorJetD R P y t q s x) := by
  change N (q + 1) (s + 1)
    (numeratorJetD R P y t q s ((N q s).symm (N q s x))) = _
  exact congrArg (fun z => N (q + 1) (s + 1) (numeratorJetD R P y t q s z))
    ((N q s).symm_apply_apply x)

theorem normalNumeratorD_original (q s : ℕ) (w : LogForms R P y q) :
    normalNumeratorD R P y t hyS ht q s (N q s (Submodule.Quotient.mk w)) =
      (Polynomial.X : Polynomial C) • normalJetD R P y t hyS ht q (s + 1)
        (N q (s + 2) (Submodule.Quotient.mk w)) -
      s • N (q + 1) (s + 1)
        (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t) w)) := by
  have hd := normalJetD_coordinate R P y t hyS ht q (s + 1)
    (Submodule.Quotient.mk w)
  have hs := logNormalExteriorEquiv_parameter_smul R P y hyS t ht (q + 1) (s + 1)
    (Submodule.Quotient.mk (dP R P y q w))
  have hc := normalNumeratorD_coordinate R P y t hyS ht q s
    (Submodule.Quotient.mk w)
  change _ = N (q + 1) (s + 1)
    (Submodule.Quotient.mk (t • dP R P y q w -
      s • logWedgeLeft R P y q (LogCotangent.d R P y t) w)) at hc
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_nsmul] at hc
  exact hc.trans (congrArg₂ (· - ·)
    (hs.trans (congrArg ((Polynomial.X : Polynomial C) • ·) hd.symm)) rfl)

theorem normalNumeratorD_polynomial (q s : ℕ)
    (w : LogForms R (Polynomial C) yPoly q) :
    normalNumeratorD R P y t hyS ht q s (Submodule.Quotient.mk w) =
      (Polynomial.X : Polynomial C) • normalJetD R P y t hyS ht q (s + 1)
        (Submodule.Quotient.mk w) -
      s • Submodule.Quotient.mk
        (logWedgeLeft R (Polynomial C) yPoly q
          (LogCotangent.d R (Polynomial C) yPoly Polynomial.X) w) := by
  let z : QuotSMulTop (t ^ (s + 2)) (LogForms R P y q) :=
    (N q (s + 2)).symm (Submodule.Quotient.mk w)
  let v : LogForms R P y q := Quotient.out z
  have hv : (Submodule.Quotient.mk v : QuotSMulTop (t ^ (s + 2)) (LogForms R P y q)) = z :=
    Quotient.out_eq z
  have hhigh : N q (s + 2) (Submodule.Quotient.mk v) = Submodule.Quotient.mk w :=
    (congrArg (N q (s + 2)) hv).trans ((N q (s + 2)).apply_symm_apply _)
  have htr (r : ℕ) (hr : r ≤ s + 2) :
      N q r (Submodule.Quotient.mk v) = Submodule.Quotient.mk w :=
    (logNormalExteriorEquiv_truncate R P y hyS t ht q hr
      (Submodule.Quotient.mk v)).symm.trans
        (congrArg (LogFiniteExterior.truncate R (Polynomial C) yPoly Polynomial.X q hr) hhigh)
  have hwedge : N (q + 1) (s + 1)
      (Submodule.Quotient.mk (logWedgeLeft R P y q (LogCotangent.d R P y t) v)) =
      Submodule.Quotient.mk (logWedgeLeft R (Polynomial C) yPoly q
        (LogCotangent.d R (Polynomial C) yPoly Polynomial.X) w) :=
    (logNormalExteriorEquiv_wedge R P y hyS t ht q (s + 1) v).trans
      (congrArg (QuotSMulTop.map ((Polynomial.X : Polynomial C) ^ (s + 1))
        (logWedgeLeft R (Polynomial C) yPoly q
          (LogCotangent.d R (Polynomial C) yPoly Polynomial.X)))
            (htr (s + 1) (by omega)))
  exact (congrArg (normalNumeratorD R P y t hyS ht q s) (htr s (by omega)).symm).trans
    ((normalNumeratorD_original R P y t hyS ht q s v).trans
      (congrArg₂ (· - ·)
        (congrArg (fun z => (Polynomial.X : Polynomial C) •
          normalJetD R P y t hyS ht q (s + 1) z) hhigh)
        (congrArg (s • ·) hwedge)))


end Projective.CommonResidue.Intrinsic
