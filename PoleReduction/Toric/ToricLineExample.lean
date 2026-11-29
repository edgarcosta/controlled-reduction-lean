import PoleReduction.Toric.LogarithmicPoleReduction
import PoleReduction.DifferentialForms.KaehlerFormMaps
import PoleReduction.DifferentialForms.TorusLocalization

/-!
# One all-pole toric-line example with an actual global primitive

For f = 1 - x on the one-dimensional torus, the numerator 1 reduces
integrally to pole one at every pole order. The displayed global primitive
has coefficients 1/j over the characteristic-zero field. This is an example,
not the general one-dimensional toric theorem.
-/

noncomputable section

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (K : Type*) [Field K]

/-- The equation 1 - x in one coordinate. -/
def toricLineEquation : MvPolynomial (Fin 1) K := 1 - MvPolynomial.X 0

/-- The actual ring K[x, 1/(x(1-x))]. -/
abbrev ToricLineRing := CHK.TorusRing K (toricLineEquation K)

local notation "A" => ToricLineRing K
local notation "F" => CHK.torusDenominator K (toricLineEquation K)
local notation "x" => CHK.torusCoordinateUnit K (toricLineEquation K)
local notation "u" => CHK.torusEquationInverse K (toricLineEquation K)

/-- The inverse used below is the inverse of 1-x. -/
theorem toricLine_inverse_equation : u * (1 - (x 0 : A)) = 1 := by
  have he : algebraMap (MvPolynomial (Fin 1) K) A (toricLineEquation K) =
      1 - (x 0 : A) := by
    change algebraMap (MvPolynomial (Fin 1) K) A (1 - MvPolynomial.X 0) = _
    rw [map_sub, map_one, <- CHK.torusCoordinateUnit_val]
  rw [<- he]
  exact CHK.torusEquationInverse_mul K (toricLineEquation K)

/-- The logarithmic derivative of the equation is -x. -/
theorem toricLine_partial_equation :
    logarithmicPartial K A F 0 (1 - (x 0 : A)) = -(x 0 : A) := by
  have hx (i : Fin 1) : (x i : A) = polynomialCoordinates K A i :=
    CHK.torusCoordinateUnit_val K (toricLineEquation K) i
  simp only [map_sub, Derivation.map_one_eq_zero, hx,
    logarithmicPartial_coordinate, ite_true, zero_sub]

/-- The derivative of (1-x)^(-m) retains its literal integer factor m. -/
theorem toricLine_partial_inverse_pow (m : Nat) :
    logarithmicPartial K A F 0 (u ^ m) = (m : A) * u ^ (m + 1) * (x 0 : A) := by
  have h := derivation_pole K A (logarithmicPartial K A F 0)
    (1 - (x 0 : A)) u 1 (toricLine_inverse_equation K) m
  simpa only [one_mul, Derivation.map_one_eq_zero, mul_zero,
    toricLine_partial_equation, mul_neg, neg_neg, zero_sub, mul_one] using h

/-- The actual one-form dx/(x(1-x)^m). -/
def toricLinePoleForm (m : Nat) : Forms K A 1 :=
  logarithmicPoleForm K A x u 1 m

/-- The actual zero-form for the j-th summand of the primitive. -/
def toricLinePrimitiveTerm (j : Nat) : Forms K A 0 :=
  HSMul.hSMul (Inv.inv (j : K)) (logarithmicSlotPrimitive K A x 0 (u ^ j))

/-- The finite global primitive sum over 1 <= j < m (the j=0 term is zero). -/
def toricLinePrimitive (m : Nat) : Forms K A 0 :=
  Finset.sum (Finset.range m) (toricLinePrimitiveTerm K)

/-- Adjacent Laurent poles differ by a coordinate multiple. -/
theorem toricLine_pole_difference (j : Nat) :
    u ^ (j + 1) - u ^ j = u ^ (j + 1) * (x 0 : A) := by
  have he := toricLine_inverse_equation K
  rw [mul_sub, mul_one] at he
  have hx : u * (x 0 : A) = u - 1 := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp he).symm
  calc
    u ^ (j + 1) - u ^ j = u ^ j * (u - 1) := by rw [pow_succ]; ring
    _ = u ^ (j + 1) * (x 0 : A) := by rw [<- hx, pow_succ]; ring

theorem toricLinePrimitiveTerm_zero : toricLinePrimitiveTerm K 0 = 0 := by
  unfold toricLinePrimitiveTerm
  rw [Nat.cast_zero, inv_zero]
  exact zero_smul K _

variable [CharZero K]

/-- Differentiating a primitive summand cancels its one scalar denominator. -/
theorem exteriorDerivative_toricLinePrimitiveTerm (j : Nat) (hj : 0 < j) :
    exteriorDerivative K A F 0 (toricLinePrimitiveTerm K j) =
      HSMul.hSMul (u ^ (j + 1) * (x 0 : A)) (logarithmicVolumeForm K A x) := by
  have hx (i : Fin 1) : (x i : A) = polynomialCoordinates K A i :=
    CHK.torusCoordinateUnit_val K (toricLineEquation K) i
  have hjK : Ne (j : K) 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
  have hc : algebraMap K A (Inv.inv (j : K)) * (j : A) = 1 := by
    calc
      _ = algebraMap K A (Inv.inv (j : K) * (j : K)) := by
        rw [map_mul, map_natCast]
      _ = 1 := by rw [mul_comm, <- div_eq_mul_inv, div_self hjK, map_one]
  rw [toricLinePrimitiveTerm, map_smul,
    exteriorDerivative_logarithmicSlotPrimitive K A F x hx,
    toricLine_partial_inverse_pow]
  rw [<- smul_assoc]
  simp only [Algebra.smul_def]
  congr 1
  calc
    _ = (algebraMap K A (Inv.inv (j : K)) * (j : A)) *
        (u ^ (j + 1) * (x 0 : A)) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Each summand is an actual primitive for two consecutive pole forms. -/
theorem exteriorDerivative_toricLinePrimitiveTerm_difference (j : Nat) (hj : 0 < j) :
    exteriorDerivative K A F 0 (toricLinePrimitiveTerm K j) =
      toricLinePoleForm K (j + 1) - toricLinePoleForm K j := by
  rw [exteriorDerivative_toricLinePrimitiveTerm K j hj]
  have hs := sub_smul (u ^ (j + 1)) (u ^ j) (logarithmicVolumeForm K A x)
  rw [toricLine_pole_difference] at hs
  simpa only [toricLinePoleForm, logarithmicPoleForm, one_mul] using hs

/-- For f=1-x and numerator 1, every pole has integral pole-one representative
and the displayed single global primitive. No claim for arbitrary f is made. -/
theorem toricLine_allPole_identity (m : Nat) (hm : 1 <= m) :
    toricLinePoleForm K m = toricLinePoleForm K 1 +
      exteriorDerivative K A F 0 (toricLinePrimitive K m) := by
  induction m, hm using Nat.le_induction with
  | base =>
      simp only [toricLinePrimitive, Finset.sum_range_one,
        toricLinePrimitiveTerm_zero, map_zero, add_zero]
  | succ m hm ih =>
      have hs : toricLinePrimitive K (m + 1) =
          toricLinePrimitive K m + toricLinePrimitiveTerm K m := by
        exact Finset.sum_range_succ _ m
      rw [hs, map_add, exteriorDerivative_toricLinePrimitiveTerm_difference K m
        (Nat.zero_lt_of_lt hm), <- add_assoc, <- ih]
      abel

end Projective.DifferentialForms
