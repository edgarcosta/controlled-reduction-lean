import PoleReduction.DifferentialForms.CommonResidue.LogNormalCoefficientDifferential
import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialCoefficientCalculus
import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalPartCoordinates

/-! # Differentiation in logarithmic principal-part coordinates

The actual differential agrees with the finite polar coefficient differential.
Reversal of the numerator arrays gives tangential weight -(i+1) and normal
weight -i in dt/t notation, with the normal-first negative sign.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048

open scoped Pointwise

namespace Projective.CommonResidue

open LogPolynomialCoordinates LogPolynomialRepresentatives LogPolynomialCoefficientCalculus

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
local notation "G" => fun q : ℕ => (LogForms R C yC q : Type _)
local notation "dB" => dC R P y f e hy t hyS ht
local notation "D" => normalNumeratorD R P y f e hy t hyS ht

set_option maxHeartbeats 1000000 in
-- Finite extraction crosses the two scalar quotient presentations.
/-- Increasing-degree coefficients of the actual corrected normal differential. -/
theorem normalNumeratorD_coefficients (q s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly (q + 1))) :
    finite R C yC (q + 1) (s + 1) (D (q + 1) s x) =
      (Fin.cons 0 (fun i => dB (q + 1) ((finite R C yC q s x).1 i)),
        Fin.snoc (fun i : Fin s => -((s - i.val) • (finite R C yC q s x).1 i)) 0 -
        Fin.cons 0 (fun i => dB q ((finite R C yC q s x).2 i))) := by
  refine Quotient.inductionOn' x (fun w => ?_)
  have h := congrArg (finite R C yC (q + 1) (s + 1))
    (normalNumeratorD_split R P y f e hy t hyS ht q s w)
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


/-- Degree-zero corrected normal coefficients, including the empty pole stage. -/
theorem normalNumeratorD_zero_coefficients (s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly 0)) :
    finite R C yC 0 (s + 1) (D 0 s x) =
      (Fin.cons 0 (fun i => dB 0 (finiteZero R C yC s x i)),
        Fin.snoc (fun i : Fin s => -((s - i.val) • finiteZero R C yC s x i)) 0) := by
  refine Quotient.inductionOn' x (fun w => ?_)
  have h := congrArg (finite R C yC 0 (s + 1))
    (normalNumeratorD_zero_split R P y f e hy t hyS ht s w)
  refine h.trans ?_
  refine (finite_correctedZero R C yC s (dB 0) (splitZero R C yC w)).trans ?_
  let F : (Fin s → G 0) → ((Fin (s + 1) → G 1) × (Fin (s + 1) → G 0)) := fun z =>
    (Fin.cons 0 (fun i => dB 0 (z i)),
      Fin.snoc (fun i : Fin s => -((s - i.val) • z i)) 0)
  exact congrArg F (finiteZero_mk R C yC s w).symm

/-- Reversing the corrected numerator arrays gives the finite positive polar differential. -/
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

/-- Reversal gives the separate finite degree-zero polar differential. -/
theorem normalNumeratorD_zero_polar (s : ℕ)
    (x : QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
      (LogForms R (Polynomial C) yPoly 0)) :
    ((fun i : Fin (s + 1) => (finite R C yC 0 (s + 1) (D 0 s x)).1 i.rev),
      (fun i : Fin (s + 1) => (finite R C yC 0 (s + 1) (D 0 s x)).2 i.rev)) =
      PolarCoefficientComplex.degreeZero R G dB s (fun i => finiteZero R C yC s x i.rev) := by
  simp only [normalNumeratorD_zero_coefficients]
  exact PolarCoefficientComplex.degreeZero_reverseNumerator R G dB s (finiteZero R C yC s x)

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  [IsLocalization.Away t A] {τ : Type*} [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (g : MvPolynomial τ R) [IsLocalization.Away g A] (eA : I ↪ τ)
  (hyA : ∀ i, algebraMap P A (y i) =
    algebraMap (MvPolynomial τ R) A (MvPolynomial.X (eA i)))

/-- Actual bounded differentiation is the finite positive polar coefficient differential. -/
theorem coord_d (q s : ℕ) (x : PP R P A y t (q + 1) s) :
    coord R P y hyS t ht A f e hy (q + 1) (s + 1)
      (boundedD R P A y f g e eA hy hyA t (q + 1) s x) =
      PolarCoefficientComplex.positive R G dB s q (coord R P y hyS t ht A f e hy q s x) := by
  have hx : ∃ w, numerator R P A y t (q + 1) s w = x := by
    obtain ⟨w, hw⟩ := x.property
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨w, rfl⟩ := hx
  simp only [boundedD_numerator, coord_numerator]
  have h := normalNumeratorD_polar R P y f e hy t hyS ht q s
    (logNormalExteriorEquiv R P y hyS t ht (q + 1) s (Submodule.Quotient.mk w))
  simpa only [normalNumeratorD_coordinate, numeratorJetD_mk, logNumeratorCoordinates,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply] using h

/-- Actual degree-zero differentiation is the finite degree-zero polar coefficient differential. -/
theorem coordZero_d (s : ℕ) (x : PP R P A y t 0 s) :
    coord R P y hyS t ht A f e hy 0 (s + 1)
      (boundedD R P A y f g e eA hy hyA t 0 s x) =
      PolarCoefficientComplex.degreeZero R G dB s (coordZero R P y hyS t ht A f e hy s x) := by
  have hx : ∃ w, numerator R P A y t 0 s w = x := by
    obtain ⟨w, hw⟩ := x.property
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨w, rfl⟩ := hx
  simp only [boundedD_numerator, coord_numerator, coordZero_numerator]
  have h := normalNumeratorD_zero_polar R P y f e hy t hyS ht s
    (logNormalExteriorEquiv R P y hyS t ht 0 s (Submodule.Quotient.mk w))
  simpa only [normalNumeratorD_coordinate, numeratorJetD_mk, logNumeratorCoordinates,
    logZeroNumeratorCoordinates, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply] using h

end Projective.CommonResidue
