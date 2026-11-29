import PoleReduction.DifferentialForms.CommonResidue.LogNormalExteriorCompatibility
import PoleReduction.DifferentialForms.CommonResidue.LogPrincipalParts
import PoleReduction.DifferentialForms.CommonResidue.LogPolynomialCoordinates
import PoleReduction.DifferentialForms.NormalPolarPrincipalPartCoordinates

/-! # Laurent coordinates on actual logarithmic principal parts

Both numerator arrays are reversed. The tangential entry at index `i` has
weight `-(i + 1)`, and the normal-first entry has weight `-i` when written
with `dt/t`. Raising the pole bound appends a zero to each array.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

open scoped Pointwise

namespace Projective.CommonResidue

variable (R P : Type*) [CommRing R] [CommRing P] [Algebra R P]
  {I : Type*} (y : I → P) [Algebra (MvPolynomial I R) P]
  [IsScalarTower R (MvPolynomial I R) P]
  (hyS : ∀ i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i)
  (t : P) [Algebra.FormallySmooth (MvPolynomial I R) (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (fun p : P => t * p))

local notation "C" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "yC" => fun i => algebraMap P C (y i)
local notation "G" => fun q => (LogForms R C yC q : Type _)

/-- Finite logarithmic numerator coordinates in increasing polynomial degree. -/
def logNumeratorCoordinates (q s : ℕ) :
    QuotSMulTop (t ^ s) (LogForms R P y (q + 1)) ≃ₗ[R]
      (Fin s → G (q + 1)) × (Fin s → G q) :=
  (logNormalExteriorEquiv R P y hyS t ht (q + 1) s).trans
    ((LogPolynomialCoordinates.finite R C yC q s).restrictScalars R)

/-- Degree-zero logarithmic numerator coordinates. -/
def logZeroNumeratorCoordinates (s : ℕ) :
    QuotSMulTop (t ^ s) (LogForms R P y 0) ≃ₗ[R] (Fin s → G 0) :=
  (logNormalExteriorEquiv R P y hyS t ht 0 s).trans
    ((LogPolynomialCoordinates.finiteZero R C yC s).restrictScalars R)

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
/-- Raising the numerator pole bound prepends zero to both polynomial arrays. -/
theorem logNumeratorCoordinates_succ (q s : ℕ) (w : LogForms R P y (q + 1)) :
    logNumeratorCoordinates R P y hyS t ht q (s + 1) (Submodule.Quotient.mk (t • w)) =
      (Fin.cons 0 (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).1,
        Fin.cons 0 (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).2) := by
  let z := logNormalExteriorEquiv R P y hyS t ht (q + 1) (s + 1)
    (Submodule.Quotient.mk w)
  let p : LogForms R (Polynomial C) (fun i => Polynomial.C (yC i)) (q + 1) := Quotient.out z
  have hp : (Submodule.Quotient.mk p : QuotSMulTop ((Polynomial.X : Polynomial C) ^ (s + 1))
      (LogForms R (Polynomial C) (fun i => Polynomial.C (yC i)) (q + 1))) = z := Quotient.out_eq z
  have hl : (Submodule.Quotient.mk p :
      QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
        (LogForms R (Polynomial C) (fun i => Polynomial.C (yC i)) (q + 1))) =
      logNormalExteriorEquiv R P y hyS t ht (q + 1) s (Submodule.Quotient.mk w) :=
    (congrArg (LogFiniteExterior.truncate R (Polynomial C)
      (fun i => Polynomial.C (yC i)) Polynomial.X (q + 1) (Nat.le_succ s)) hp).trans
      (logNormalExteriorEquiv_truncate R P y hyS t ht (q + 1) (Nat.le_succ s)
        (Submodule.Quotient.mk w))
  have hs : logNormalExteriorEquiv R P y hyS t ht (q + 1) (s + 1)
      (Submodule.Quotient.mk (t • w)) = (Polynomial.X : Polynomial C) • Submodule.Quotient.mk p :=
    (logNormalExteriorEquiv_parameter_smul R P y hyS t ht (q + 1) (s + 1)
      (Submodule.Quotient.mk w)).trans (congrArg ((Polynomial.X : Polynomial C) • ·) hp.symm)
  exact ((congrArg (LogPolynomialCoordinates.finite R C yC q (s + 1)) hs).trans
    (LogPolynomialCoordinates.finite_X_smul R C yC q s p)).trans
      (congrArg (fun z : (Fin s → G (q + 1)) × (Fin s → G q) =>
        ((Fin.cons (0 : G (q + 1)) z.1 : Fin (s + 1) → G (q + 1)),
          (Fin.cons (0 : G q) z.2 : Fin (s + 1) → G q)))
        (congrArg (LogPolynomialCoordinates.finite R C yC q s) hl))

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
/-- The numerator shift in degree zero prepends one zero coefficient. -/
theorem logZeroNumeratorCoordinates_succ (s : ℕ) (w : LogForms R P y 0) :
    logZeroNumeratorCoordinates R P y hyS t ht (s + 1) (Submodule.Quotient.mk (t • w)) =
      Fin.cons 0 (logZeroNumeratorCoordinates R P y hyS t ht s (Submodule.Quotient.mk w)) := by
  let z := logNormalExteriorEquiv R P y hyS t ht 0 (s + 1) (Submodule.Quotient.mk w)
  let p : LogForms R (Polynomial C) (fun i => Polynomial.C (yC i)) 0 := Quotient.out z
  have hp : (Submodule.Quotient.mk p : QuotSMulTop ((Polynomial.X : Polynomial C) ^ (s + 1))
      (LogForms R (Polynomial C) (fun i => Polynomial.C (yC i)) 0)) = z := Quotient.out_eq z
  have hl : (Submodule.Quotient.mk p :
      QuotSMulTop ((Polynomial.X : Polynomial C) ^ s)
        (LogForms R (Polynomial C) (fun i => Polynomial.C (yC i)) 0)) =
      logNormalExteriorEquiv R P y hyS t ht 0 s (Submodule.Quotient.mk w) :=
    (congrArg (LogFiniteExterior.truncate R (Polynomial C)
      (fun i => Polynomial.C (yC i)) Polynomial.X 0 (Nat.le_succ s)) hp).trans
      (logNormalExteriorEquiv_truncate R P y hyS t ht 0 (Nat.le_succ s)
        (Submodule.Quotient.mk w))
  have hs : logNormalExteriorEquiv R P y hyS t ht 0 (s + 1)
      (Submodule.Quotient.mk (t • w)) = (Polynomial.X : Polynomial C) • Submodule.Quotient.mk p :=
    (logNormalExteriorEquiv_parameter_smul R P y hyS t ht 0 (s + 1)
      (Submodule.Quotient.mk w)).trans (congrArg ((Polynomial.X : Polynomial C) • ·) hp.symm)
  exact ((congrArg (LogPolynomialCoordinates.finiteZero R C yC (s + 1)) hs).trans
    (LogPolynomialCoordinates.finiteZero_X_smul R C yC s p)).trans
      (congrArg (fun z : Fin s → G 0 => (Fin.cons (0 : G 0) z : Fin (s + 1) → G 0))
        (congrArg (LogPolynomialCoordinates.finiteZero R C yC s) hl))

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra P A]
  [IsScalarTower R P A] [IsLocalization.Away t A]
  {σ : Type*} [LinearOrder σ] [Algebra (MvPolynomial σ R) P]
  [IsScalarTower R (MvPolynomial σ R) P]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (e : I ↪ σ) (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) P (MvPolynomial.X (e i)))

/-- Actual logarithmic principal parts in tangential and normal-first Laurent weights. -/
def coord (q s : ℕ) : PP R P A y t (q + 1) s ≃ₗ[R]
    (Fin s → G (q + 1)) × (Fin s → G q) :=
  ((logNumeratorEquiv R P A y t f e hy ht (q + 1) s).symm.restrictScalars R).trans
    ((logNumeratorCoordinates R P y hyS t ht q s).trans
      ((NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) s).prodCongr
        (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) s)))

/-- Actual degree-zero logarithmic principal parts in negative-power order. -/
def coordZero (s : ℕ) : PP R P A y t 0 s ≃ₗ[R] (Fin s → G 0) :=
  ((logNumeratorEquiv R P A y t f e hy ht 0 s).symm.restrictScalars R).trans
    ((logZeroNumeratorCoordinates R P y hyS t ht s).trans
      (NormalPolarPrincipalPartCoordinates.reverseArray R (G 0) s))

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
@[simp] theorem coord_numerator (q s : ℕ) (w : LogForms R P y (q + 1)) :
    coord R P y hyS t ht A f e hy q s (numerator R P A y t (q + 1) s w) =
      ((fun i => (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).1 i.rev),
        (fun i => (logNumeratorCoordinates R P y hyS t ht q s
          (Submodule.Quotient.mk w)).2 i.rev)) := by
  exact congrArg
    ((logNumeratorCoordinates R P y hyS t ht q s).trans
      ((NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) s).prodCongr
        (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) s)))
    ((logNumeratorEquiv R P A y t f e hy ht (q + 1) s).symm_apply_apply
      (Submodule.Quotient.mk w))

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
@[simp] theorem coordZero_numerator (s : ℕ) (w : LogForms R P y 0) :
    coordZero R P y hyS t ht A f e hy s (numerator R P A y t 0 s w) =
      fun i => logZeroNumeratorCoordinates R P y hyS t ht s (Submodule.Quotient.mk w) i.rev := by
  exact congrArg
    ((logZeroNumeratorCoordinates R P y hyS t ht s).trans
      (NormalPolarPrincipalPartCoordinates.reverseArray R (G 0) s))
    ((logNumeratorEquiv R P A y t f e hy ht 0 s).symm_apply_apply
      (Submodule.Quotient.mk w))

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
/-- Increasing the pole bound appends zero in both Laurent arrays. -/
theorem coord_inc (q s : ℕ) (x : PP R P A y t (q + 1) s) :
    coord R P y hyS t ht A f e hy q (s + 1) (inc R P A y t x) =
      @PolarCoefficientComplex.includePositive R _ G (fun _j => inferInstance)
        (fun j => Module.compHom (G j) (algebraMap R C)) s q
        (coord R P y hyS t ht A f e hy q s x) := by
  classical
  let w : LogForms R P y (q + 1) := Classical.choose x.property
  have hx : numerator R P A y t (q + 1) s w = x :=
    Subtype.ext (Classical.choose_spec x.property)
  let J := @PolarCoefficientComplex.includePositive R _ G (fun _j => inferInstance)
    (fun j => Module.compHom (G j) (algebraMap R C)) s q
  let F := fun z : PP R P A y t (q + 1) s =>
    coord R P y hyS t ht A f e hy q (s + 1) (inc R P A y t z)
  let H := fun z : PP R P A y t (q + 1) s => J (coord R P y hyS t ht A f e hy q s z)
  let rh := (NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) (s + 1)).prodCongr
    (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) (s + 1))
  let rl := (NormalPolarPrincipalPartCoordinates.reverseArray R (G (q + 1)) s).prodCongr
    (NormalPolarPrincipalPartCoordinates.reverseArray R (G q) s)
  let low := logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)
  have hrev : rh (Fin.cons 0 low.1, Fin.cons 0 low.2) = J (rl low) := Prod.ext
    (NormalPolarPrincipalPartCoordinates.reverseArray_cons_zero R (G (q + 1)) s
      (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).1)
    (NormalPolarPrincipalPartCoordinates.reverseArray_cons_zero R (G q) s
      (logNumeratorCoordinates R P y hyS t ht q s (Submodule.Quotient.mk w)).2)
  have hn : F (numerator R P A y t (q + 1) s w) = H (numerator R P A y t (q + 1) s w) :=
    (congrArg (coord R P y hyS t ht A f e hy q (s + 1))
      (inc_numerator R P A y t (q + 1) s w)).trans
      ((coord_numerator R P y hyS t ht A f e hy q (s + 1) (t • w)).trans
        ((congrArg rh (logNumeratorCoordinates_succ R P y hyS t ht q s w)).trans
          (hrev.trans (congrArg J (coord_numerator R P y hyS t ht A f e hy q s w)).symm)))
  exact (congrArg F hx).symm.trans (hn.trans (congrArg H hx))

set_option maxHeartbeats 1000000 in
-- The finite quotient actions require additional normalization.
/-- Increasing a degree-zero pole bound appends one zero Laurent coefficient. -/
theorem coordZero_inc (s : ℕ) (x : PP R P A y t 0 s) :
    coordZero R P y hyS t ht A f e hy (s + 1) (inc R P A y t x) =
      PolarCoefficientComplex.extend R (G 0) s (coordZero R P y hyS t ht A f e hy s x) := by
  classical
  let w : LogForms R P y 0 := Classical.choose x.property
  have hx : numerator R P A y t 0 s w = x :=
    Subtype.ext (Classical.choose_spec x.property)
  let J := PolarCoefficientComplex.extend R (G 0) s
  let F := fun z : PP R P A y t 0 s =>
    coordZero R P y hyS t ht A f e hy (s + 1) (inc R P A y t z)
  let H := fun z : PP R P A y t 0 s => J (coordZero R P y hyS t ht A f e hy s z)
  let rh := NormalPolarPrincipalPartCoordinates.reverseArray R (G 0) (s + 1)
  have hrev := NormalPolarPrincipalPartCoordinates.reverseArray_cons_zero R (G 0) s
    (logZeroNumeratorCoordinates R P y hyS t ht s (Submodule.Quotient.mk w))
  have hn : F (numerator R P A y t 0 s w) = H (numerator R P A y t 0 s w) :=
    (congrArg (coordZero R P y hyS t ht A f e hy (s + 1))
      (inc_numerator R P A y t 0 s w)).trans
      ((coordZero_numerator R P y hyS t ht A f e hy (s + 1) (t • w)).trans
        ((congrArg rh (logZeroNumeratorCoordinates_succ R P y hyS t ht s w)).trans
          (hrev.trans (congrArg J (coordZero_numerator R P y hyS t ht A f e hy s w)).symm)))
  exact (congrArg F hx).symm.trans (hn.trans (congrArg H hx))

end Projective.CommonResidue
