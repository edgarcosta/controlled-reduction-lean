import PoleReduction.DifferentialForms.CommonResidue.IntrinsicNormalCoefficientDifferential
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidueCoordinates
import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartDifferentialCoordinates

/-! Reversed numerator coordinates identify the intrinsic differential with the finite polar differential. -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise TensorProduct BigOperators

namespace Projective.CommonResidue.Intrinsic

open LogPolynomialCoordinates LogPolynomialRepresentatives LogPolynomialCoefficientCalculus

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
local notation "G" => fun q : ℕ => (LogForms R C yC q : Type _)
local notation "dB" => dC R P y t
local notation "D" => normalNumeratorD R P y t hyS ht

set_option maxRecDepth 2048 in
-- Expanding the normal numerator coefficients exceeds the default recursion depth.
theorem normalNumeratorD_coefficients (q s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly (q + 1))) :
    finite R C yC (q + 1) (s + 1) (D (q + 1) s x) =
      (Fin.cons 0 (fun i => dB (q + 1) ((finite R C yC q s x).1 i)),
        Fin.snoc (fun i : Fin s => -((s - i.val) • (finite R C yC q s x).1 i)) 0 -
        Fin.cons 0 (fun i => dB q ((finite R C yC q s x).2 i))) := by
  refine Quotient.inductionOn' x (fun w => ?_)
  have h := congrArg (finite R C yC (q + 1) (s + 1))
    (normalNumeratorD_split R P y t hyS ht q s w)
  refine h.trans ?_
  refine (finite_corrected R C yC q s (dB q) (dB (q + 1))
    (split R C yC q w).1 (split R C yC q w).2).trans ?_
  have hs := finite_mk R C yC q s w
  have ha := (congrArg Prod.fst hs).symm
  have hb := (congrArg Prod.snd hs).symm
  apply Prod.ext
  · exact congrArg (fun a : Fin s → G (q + 1) =>
      (Fin.cons (0 : G (q + 1 + 1)) (fun i => dB (q + 1) (a i)) :
        Fin (s + 1) → G (q + 1 + 1))) ha
  · exact congrArg₂ (fun a b : Fin (s + 1) → G (q + 1) => a - b)
      (congrArg (fun a : Fin s → G (q + 1) =>
        (Fin.snoc (fun i : Fin s => -((s - i.val) • a i)) (0 : G (q + 1)) :
          Fin (s + 1) → G (q + 1))) ha)
      (congrArg (fun b : Fin s → G q =>
        (Fin.cons (0 : G (q + 1)) (fun i => dB q (b i)) : Fin (s + 1) → G (q + 1))) hb)

set_option maxRecDepth 2048 in
-- Expanding the normal numerator coefficients exceeds the default recursion depth.
theorem normalNumeratorD_zero_coefficients (s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly 0)) :
    finite R C yC 0 (s + 1) (D 0 s x) =
      (Fin.cons 0 (fun i => dB 0 (finiteZero R C yC s x i)),
        Fin.snoc (fun i : Fin s => -((s - i.val) • finiteZero R C yC s x i)) 0) := by
  refine Quotient.inductionOn' x (fun w => ?_)
  have h := congrArg (finite R C yC 0 (s + 1))
    (normalNumeratorD_zero_split R P y t hyS ht s w)
  refine h.trans ?_
  refine (finite_correctedZero R C yC s (dB 0) (splitZero R C yC w)).trans ?_
  let F : (Fin s → G 0) → ((Fin (s + 1) → G 1) × (Fin (s + 1) → G 0)) := fun z =>
    (Fin.cons 0 (fun i => dB 0 (z i)),
      Fin.snoc (fun i : Fin s => -((s - i.val) • z i)) 0)
  exact congrArg F (finiteZero_mk R C yC s w).symm

theorem normalNumeratorD_polar (q s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly (q + 1))) :
    ((fun i : Fin (s + 1) => (finite R C yC (q + 1) (s + 1) (D (q + 1) s x)).1 i.rev),
      (fun i : Fin (s + 1) => (finite R C yC (q + 1) (s + 1) (D (q + 1) s x)).2 i.rev)) =
      PolarCoefficientComplex.positive R G dB s q
        ((fun i => (finite R C yC q s x).1 i.rev),
          (fun i => (finite R C yC q s x).2 i.rev)) := by
  simp only [normalNumeratorD_coefficients]
  exact PolarCoefficientComplex.positive_reverseNumerator R G dB s q
    (finite R C yC q s x).1 (finite R C yC q s x).2

theorem normalNumeratorD_zero_polar (s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly 0)) :
    ((fun i : Fin (s + 1) => (finite R C yC 0 (s + 1) (D 0 s x)).1 i.rev),
      (fun i : Fin (s + 1) => (finite R C yC 0 (s + 1) (D 0 s x)).2 i.rev)) =
      PolarCoefficientComplex.degreeZero R G dB s (fun i => finiteZero R C yC s x i.rev) := by
  simp only [normalNumeratorD_zero_coefficients]
  exact PolarCoefficientComplex.degreeZero_reverseNumerator R G dB s (finiteZero R C yC s x)

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  [IsLocalization.Away t A]
theorem coord_d (q s : ℕ) (x : PP R P A y t (q + 1) s) :
    coord R P y hyS t ht A (q + 1) (s + 1)
      (boundedD R P A y t (q + 1) s x) =
      PolarCoefficientComplex.positive R G dB s q (coord R P y hyS t ht A q s x) := by
  have hx : ∃ w, numerator R P A y t (q + 1) s w = x := by
    obtain ⟨w, hw⟩ := x.property
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨w, rfl⟩ := hx
  simp only [boundedD_numerator, coord_numerator]
  have h := normalNumeratorD_polar R P y t hyS ht q s
    (logNormalExteriorEquiv R P y hyS t ht (q + 1) s (Submodule.Quotient.mk w))
  simpa only [normalNumeratorD_coordinate, numeratorJetD_mk, logNumeratorCoordinates,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply] using h

theorem coordZero_d (s : ℕ) (x : PP R P A y t 0 s) :
    coord R P y hyS t ht A 0 (s + 1)
      (boundedD R P A y t 0 s x) =
      PolarCoefficientComplex.degreeZero R G dB s (coordZero R P y hyS t ht A s x) := by
  have hx : ∃ w, numerator R P A y t 0 s w = x := by
    obtain ⟨w, hw⟩ := x.property
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨w, rfl⟩ := hx
  simp only [boundedD_numerator, coord_numerator, coordZero_numerator]
  have h := normalNumeratorD_zero_polar R P y t hyS ht s
    (logNormalExteriorEquiv R P y hyS t ht 0 s (Submodule.Quotient.mk w))
  simpa only [normalNumeratorD_coordinate, numeratorJetD_mk, logNumeratorCoordinates,
    logZeroNumeratorCoordinates, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply] using h

end Projective.CommonResidue.Intrinsic
