import PoleReduction.DifferentialForms.CommonResidue.IntrinsicNormalNumeratorDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogNormalCoefficientDifferential

/-! The corrected normal differential acts on tangential and normal coefficient forms. -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

open LogPolynomialCoordinates LogPolynomialRepresentatives PolynomialModuleDifferential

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
local notation "G" => fun q => LogForms R C yC q
def dC (q : ℕ) : G q →ₗ[R] G (q + 1) := dP R C yC q

theorem dC_generator (q : ℕ) (a : C) (v : Fin q → Sum C I) :
    dC R P y t q (weightedLogWedge R C yC q a v) =
      weightedLogWedge R C yC (q + 1) 1 (Fin.cons (Sum.inl a) v) :=
  dP_generator R C yC q a v

local notation "dB" => dC R P y t
local notation "D" => normalNumeratorD R P y t hyS ht
local notation "Djet" => normalJetD R P y t hyS ht
local notation "dc" => fun q : ℕ => tensorCoefficientMap R C (G q) (G (q + 1)) (dB q)
local notation "dx" => fun q : ℕ => tensorNormalDerivative C (G q)

set_option maxRecDepth 2048 in
-- The normal jet coordinate comparison exceeds the default recursion depth.
theorem normalJetD_tangential (q m : ℕ) (a : Coeff R C yC q) :
    Djet q m (Submodule.Quotient.mk (tangential R C yC q a)) =
      Submodule.Quotient.mk
        (tangential R C yC (q + 1) (dc q a) + normal R C yC q (dx q a)) :=
  LogPolynomialSplitDifferential.tangential_differential R C yC q m (dB q)
    (dC_generator R P y t q) (Djet q m)
    (normalJetD_generator R P y t hyS ht q m) a

set_option maxRecDepth 2048 in
-- The normal jet coordinate comparison exceeds the default recursion depth.
theorem normalJetD_normal (q m : ℕ) (b : Coeff R C yC q) :
    Djet (q + 1) m (Submodule.Quotient.mk (normal R C yC q b)) =
      Submodule.Quotient.mk (-normal R C yC (q + 1) (dc q b)) :=
  LogPolynomialSplitDifferential.normal_differential R C yC q m (dB q)
    (dC_generator R P y t q) (Djet (q + 1) m)
    (normalJetD_generator R P y t hyS ht (q + 1) m) b

omit [Finite I] [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})] in
private theorem wedge_self (q : ℕ) (v : LogCotangent R (Polynomial C) yPoly)
    (w : LogForms R (Polynomial C) yPoly q) :
    logWedgeLeft R (Polynomial C) yPoly (q + 1) v
      (logWedgeLeft R (Polynomial C) yPoly q v w) = 0 := by
  have h : (logWedgeLeft R (Polynomial C) yPoly (q + 1) v).comp
      (logWedgeLeft R (Polynomial C) yPoly q v) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      logWedgeLeft_ιMulti, LinearMap.zero_compAlternatingMap, AlternatingMap.zero_apply]
    exact ExteriorCons.iotaMulti_cons_cons_self (Polynomial C) q v z
  exact LinearMap.congr_fun h w

set_option maxHeartbeats 800000 in
-- The numerator coordinate comparison exceeds the default heartbeat budget.
theorem normalNumeratorD_tangential (q s : ℕ) (a : Coeff R C yC q) :
    D q s (Submodule.Quotient.mk (tangential R C yC q a)) =
      Submodule.Quotient.mk
        (tangential R C yC (q + 1) ((Polynomial.X : Polynomial C) • dc q a) +
          normal R C yC q ((Polynomial.X : Polynomial C) • dx q a - s • a)) := by
  simp only [normalNumeratorD_polynomial, normalJetD_tangential]
  change (Polynomial.X : Polynomial C) •
      Submodule.Quotient.mk (tangential R C yC (q + 1) (dc q a) + normal R C yC q (dx q a)) -
      s • Submodule.Quotient.mk (normal R C yC q a) = _
  simp only [map_smul, map_sub, map_nsmul, Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
  module

theorem normalNumeratorD_normal (q s : ℕ) (b : Coeff R C yC q) :
    D (q + 1) s (Submodule.Quotient.mk (normal R C yC q b)) =
      Submodule.Quotient.mk
        (-normal R C yC (q + 1) ((Polynomial.X : Polynomial C) • dc q b)) := by
  simp only [normalNumeratorD_polynomial, normalJetD_normal]
  have hzero : logWedgeLeft R (Polynomial C) yPoly (q + 1)
      (LogCotangent.d R (Polynomial C) yPoly Polynomial.X) (normal R C yC q b) = 0 :=
    wedge_self R P y t q _ _
  simp only [hzero, Submodule.Quotient.mk_zero, smul_zero, sub_zero]
  simp only [map_smul, Submodule.Quotient.mk_neg, Submodule.Quotient.mk_smul, smul_neg]

set_option maxHeartbeats 800000 in
-- The numerator coordinate comparison exceeds the default heartbeat budget.
theorem normalNumeratorD_split (q s : ℕ)
    (w : LogForms R (Polynomial C) yPoly (q + 1)) :
    D (q + 1) s (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        (tangential R C yC (q + 2)
          ((Polynomial.X : Polynomial C) • dc (q + 1) ((split R C yC q w).1)) +
        normal R C yC (q + 1)
          ((Polynomial.X : Polynomial C) • dx (q + 1) ((split R C yC q w).1) -
            s • (split R C yC q w).1 -
            (Polynomial.X : Polynomial C) • dc q ((split R C yC q w).2))) := by
  have hw := ((split R C yC q).symm_apply_apply w).symm.trans
    (split_symm R C yC q (split R C yC q w).1 (split R C yC q w).2)
  refine (congrArg (fun z => D (q + 1) s (Submodule.Quotient.mk z)) hw).trans ?_
  simp only [Submodule.Quotient.mk_add, map_add, normalNumeratorD_tangential,
    normalNumeratorD_normal]
  let a := (split R C yC q w).1
  let b := (split R C yC q w).2
  let u := (Polynomial.X : Polynomial C) • dc (q + 1) a
  let c := (Polynomial.X : Polynomial C) • dx (q + 1) a - s • a
  let z := (Polynomial.X : Polynomial C) • dc q b
  change Submodule.Quotient.mk (tangential R C yC (q + 2) u + normal R C yC (q + 1) c) +
      Submodule.Quotient.mk (-normal R C yC (q + 1) z) =
    Submodule.Quotient.mk (tangential R C yC (q + 2) u + normal R C yC (q + 1) (c - z))
  refine (Submodule.Quotient.mk_add _).symm.trans ?_
  apply congrArg Submodule.Quotient.mk
  exact (show tangential R C yC (q + 2) u + normal R C yC (q + 1) c +
      -normal R C yC (q + 1) z =
      tangential R C yC (q + 2) u + (normal R C yC (q + 1) c - normal R C yC (q + 1) z)
      from by abel).trans
    (congrArg (tangential R C yC (q + 2) u + ·) (map_sub (normal R C yC (q + 1)) c z).symm)

theorem normalNumeratorD_zero_split (s : ℕ) (w : LogForms R (Polynomial C) yPoly 0) :
    D 0 s (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        (tangential R C yC 1
          ((Polynomial.X : Polynomial C) • dc 0 (splitZero R C yC w)) +
        normal R C yC 0
          ((Polynomial.X : Polynomial C) • dx 0 (splitZero R C yC w) -
            s • splitZero R C yC w)) := by
  have hw := ((splitZero R C yC).symm_apply_apply w).symm.trans
    (splitZero_symm R C yC (splitZero R C yC w))
  exact (congrArg (fun z => D 0 s (Submodule.Quotient.mk z)) hw).trans
    (normalNumeratorD_tangential R P y t hyS ht 0 s (splitZero R C yC w))

end Projective.CommonResidue.Intrinsic
