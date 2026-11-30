import PoleReduction.Projective.GeometricPoleNumeratorEquality

/-! # Faithfulness of actual global numerator forms at a fixed pole

Over a domain with a nonzero equation, equality of global top forms at one
fixed pole forces equality of their homogeneous numerators. The proof uses
one original chart, faithfulness of its differential volume, injectivity of
localization on functions, and homogeneous reconstruction. It does not use
any injectivity statement on de Rham cohomology.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- A single dehomogenization is faithful on each fixed integer homogeneous piece. -/
theorem dehomogenize_injective_on_homogeneous (i : Fin (n + 2)) (q : ℤ)
    (a b : Coordinates R (n + 1))
    (ha : a.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q)
    (hb : b.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q)
    (h : dehomogenize R i a = dehomogenize R i b) : a = b := by
  apply CHK.polynomialToLaurent_injective R
  rw [← Projective.normalizeLaurent_dehomogenize R i q a ha,
    ← Projective.normalizeLaurent_dehomogenize R i q b hb, h]

/-- Nonzero homogeneous equations stay nonzero in every ordinary polynomial chart. -/
theorem dehomogenize_homogeneous_ne_zero (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (i : Fin (n + 2)) :
    dehomogenize R i f ≠ 0 := by
  intro h
  apply hf0
  exact dehomogenize_injective_on_homogeneous R i (d : ℤ) f 0
    (Koszul.homogeneous_int_of_nat hf) (isWeightedHomogeneous_zero _ _ _)
    (h.trans (map_zero _).symm)

variable [IsDomain R]
variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)

include hf0

/-- The actual original chart ring is faithful on its polynomial-coordinate subring. -/
theorem complementChart_polynomialMap_injective (i : Fin (n + 2)) :
    Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) R)
      (ComplementChartRing R (n + 1) f hf i)) :=
  IsLocalization.injective (ComplementChartRing R (n + 1) f hf i)
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (dehomogenize_homogeneous_ne_zero R f hf hf0 i))

/-- At a fixed pole, the chart's literal rational coefficient determines its numerator. -/
theorem chartPolynomialPoleCoefficient_injective (i : Fin (n + 2)) (m : ℕ) :
    Function.Injective (chartPolynomialPoleCoefficient R f hf i m) := by
  let A := ComplementChartRing R (n + 1) f hf i
  let P := MvPolynomial (Fin (n + 1)) R
  let phi := algebraMap P A
  let u := IsLocalization.Away.invSelf (S := A) (dehomogenize R i f)
  have hu : u * phi (dehomogenize R i f) = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf _
  intro a b h
  apply complementChart_polynomialMap_injective R f hf hf0 i
  have h' : phi a * u ^ m = phi b * u ^ m := by
    simpa only [chartPolynomialPoleCoefficient, complementChart_invSelf] using h
  calc
    phi a = (phi a * u ^ m) * phi (dehomogenize R i f) ^ m := by
      rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    _ = (phi b * u ^ m) * phi (dehomogenize R i f) ^ m := by rw [h']
    _ = phi b := by rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]

/-- The same faithfulness holds for actual top differential forms on the chart. -/
theorem chartPolynomialPoleForm_injective (i : Fin (n + 2)) (m : ℕ) :
    Function.Injective (chartPolynomialPoleForm R f hf i m) := by
  intro a b h
  apply chartPolynomialPoleCoefficient_injective R f hf hf0 i m
  apply volumeForm_smul_injective R (ComplementChartRing R (n + 1) f hf i)
    (dehomogenize R i f)
  simpa only [chartPolynomialPoleForm, complementChartVolume_eq_volumeForm] using h

/-- Actual global numerator forms are injective on every fixed-pole homogeneous piece. -/
theorem complementGlobalNumeratorLinear_injective (hd : 0 < d) (m : ℕ) :
    Function.Injective (complementGlobalNumeratorLinear R f hf hd m) := by
  intro a b h
  apply Subtype.ext
  apply dehomogenize_injective_on_homogeneous R 0
    ((m : ℤ) * (d : ℤ) - (n + 2 : ℕ)) a.val b.val a.property b.property
  apply chartPolynomialPoleForm_injective R f hf hf0 0 m
  have he := congrArg (formMapOfHom R _ _
    (complementRestriction R (n + 1) f hf 0) (n + 1)) h
  simpa only [complementGlobalNumeratorLinear_restrict, Fin.val_zero, pow_zero, one_smul,
    complementChartPoleForm_eq_chartPolynomial] using he

end Projective.DifferentialForms
