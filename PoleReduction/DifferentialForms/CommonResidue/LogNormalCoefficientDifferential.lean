import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialZeroCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogCoefficientDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogNormalNumeratorDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialSplitDifferential

/-! # Corrected normal differentials in logarithmic coefficient forms

The tangential part is X times the coefficient differential. The normal part
is the corrected Euler operator minus X times the coefficient differential
of the original normal part. The coefficient differential is R-linear.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped Pointwise TensorProduct

namespace Projective.CommonResidue

open LogPolynomialCoordinates LogPolynomialRepresentatives PolynomialModuleDifferential

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I σ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  (y : I → P) [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P] (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))
  (t : P) [Algebra (MvPolynomial I R) P] [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "yPoly" => fun i => Polynomial.C (yC i)
local notation "G" => fun q => LogForms R C yC q
local notation "dB" => dC R P y f e hy t hyS ht
local notation "D" => normalNumeratorD R P y f e hy t hyS ht
local notation "Djet" => normalJetD R P y f e hy t hyS ht
local notation "dc" => fun q : ℕ => tensorCoefficientMap R C (G q) (G (q + 1)) (dB q)
local notation "dx" => fun q : ℕ => tensorNormalDerivative C (G q)

/-- The shifted normal differential of an arbitrary tangential coefficient form. -/
theorem normalJetD_tangential (q m : ℕ) (a : Coeff R C yC q) :
    Djet q m (Submodule.Quotient.mk (tangential R C yC q a)) =
      Submodule.Quotient.mk
        (tangential R C yC (q + 1) (dc q a) + normal R C yC q (dx q a)) :=
  LogPolynomialSplitDifferential.tangential_differential R C yC q m (dB q)
    (dC_generator R P y f e hy t hyS ht q) (Djet q m)
    (normalJetD_generator R P y f e hy t hyS ht q m) a

/-- Normal-first tangential coefficients have the negative coefficient differential. -/
theorem normalJetD_normal (q m : ℕ) (b : Coeff R C yC q) :
    Djet (q + 1) m (Submodule.Quotient.mk (normal R C yC q b)) =
      Submodule.Quotient.mk (-normal R C yC (q + 1) (dc q b)) :=
  LogPolynomialSplitDifferential.normal_differential R C yC q m (dB q)
    (dC_generator R P y f e hy t hyS ht q) (Djet (q + 1) m)
    (normalJetD_generator R P y f e hy t hyS ht (q + 1) m) b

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

set_option maxHeartbeats 1000000 in
-- The quotient rule and tensor scalar actions use different coefficient rings.
/-- The corrected differential of a tangential coefficient form. -/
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

set_option maxHeartbeats 1000000 in
-- Alternation removes the second normal factor before passing to the quotient.
/-- The corrected differential of a normal-first coefficient form. -/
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

set_option maxHeartbeats 1000000 in
-- Both adjacent coefficient degrees occur under the scalar quotient.
/-- The corrected normal differential acts on both split coefficient summands. -/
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


/-- Degree zero has a tangential coefficient form and no preceding normal summand. -/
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
    (normalNumeratorD_tangential R P y f e hy t hyS ht 0 s (splitZero R C yC w))

end Projective.CommonResidue
