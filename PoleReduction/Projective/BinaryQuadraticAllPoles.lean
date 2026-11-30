import PoleReduction.DifferentialForms.CoarseNumeratorClearing
import Mathlib.RingTheory.Localization.FractionRing

/-! # All pole orders for the split binary quadratic

For `f = X_0 * X_1` on the projective line, an explicit global Jacobian
syzygy kills every unbalanced monomial class over a characteristic-zero
field. Balanced monomials are denominator raises of the pole-one form.
Consequently every integral numerator stage is the pole-one stage, at
arbitrary pole order. No inverse of a pole index in the integral ring is
used, and no smoothness or prime-to-degree hypothesis is needed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial
open scoped BigOperators

namespace Projective.DifferentialForms.BinaryQuadratic

open Hypersurface
universe u
variable (R : Type u) [CommRing R]

attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- The equation of the two coordinate points in the projective line. -/
def equation : Coordinates R 1 := X 0 * X 1

theorem equation_homogeneous : (equation R).IsHomogeneous 2 :=
  (isHomogeneous_X R (0 : Fin 2)).mul (isHomogeneous_X R 1)

/-- The integral pole-one numerator. -/
def constantNumerator : complementNumeratorSpace R 0 2 1 :=
  ⟨1, Koszul.homogeneous_int_of_nat (isHomogeneous_one (Fin 2) R)⟩

/-- The homogeneous monomial numerator of a prescribed pole order. -/
def monomialNumerator (m : ℕ)
    (u : Koszul.degreeMonomials (Fin 2) ((m : ℤ) * 2 - 2)) :
    complementNumeratorSpace R 0 2 m :=
  Koszul.homogeneousMonomial R (Fin 2) _ u

/-- The exponent of the only monomial which can contribute to the global class. -/
def diagonalExponent (m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m - 1) + Finsupp.single 1 (m - 1)

@[simp]
theorem diagonalExponent_zero (m : ℕ) : diagonalExponent m 0 = m - 1 := by
  simp [diagonalExponent]

@[simp]
theorem diagonalExponent_one (m : ℕ) : diagonalExponent m 1 = m - 1 := by
  simp [diagonalExponent]

/-- The tangent Jacobian syzygy `(X_0*b, -X_1*b)`. -/
def tangentCoefficients (b : Coordinates R 1) (i : Fin 2) : Coordinates R 1 :=
  if i = 0 then X 0 * b else -(X 1 * b)

theorem tangentCoefficients_homogeneous (m : ℕ)
    (b : complementNumeratorSpace R 0 2 m) (i : Fin 2) :
    (tangentCoefficients R b.val i).IsWeightedHomogeneous (1 : Fin 2 → ℤ)
      ((m : ℤ) * 2 - 1) := by
  fin_cases i
  · change (X (0 : Fin 2) * b.val).IsWeightedHomogeneous _ _
    have h := (Koszul.homogeneous_int_of_nat (isHomogeneous_X R (0 : Fin 2))).mul b.property
    convert h using 1
    push_cast
    ring
  · change (-(X (1 : Fin 2) * b.val)).IsWeightedHomogeneous _ _
    have h := (Koszul.homogeneous_int_of_nat (isHomogeneous_X R (1 : Fin 2))).mul b.property
    convert h.neg using 1
    push_cast
    ring

/-- The vector field is tangent to the displayed quadratic. -/
theorem tangentCoefficients_equation (b : Coordinates R 1) :
    ∑ i, tangentCoefficients R b i * pderiv i (equation R) = 0 := by
  simp [tangentCoefficients, equation, Fin.sum_univ_two]
  ring

/-- Its divergence on a monomial is the difference of the two exponents. -/
theorem tangentCoefficients_divergence (u : Fin 2 →₀ ℕ) :
    numeratorDivergence R (tangentCoefficients R (monomial u 1)) =
      u 0 • monomial u 1 - u 1 • monomial u 1 := by
  change (∑ i : Fin 2, pderiv i (tangentCoefficients R (monomial u 1) i)) = _
  rw [Fin.sum_univ_two]
  change pderiv 0 (X 0 * monomial u 1) + pderiv 1 (-(X 1 * monomial u 1)) = _
  rw [map_neg, pderiv_mul, pderiv_mul, pderiv_X_self, pderiv_X_self,
    one_mul, X_mul_pderiv_monomial, X_mul_pderiv_monomial]
  abel

variable (S : Type u) [Field S] [CharZero S] [Algebra R S]

omit [CharZero S] in
/-- The actual global monomial class has equal exponent multiples. This is
the cohomological consequence of a global primitive, not torus injectivity. -/
theorem monomialClass_exponent_relation (m : ℕ)
    (u : Koszul.degreeMonomials (Fin 2) ((m : ℤ) * 2 - 2)) :
    u.val 0 • complementNumeratorClass R S (equation R) (equation_homogeneous R)
        (Nat.zero_lt_succ 1) m (monomialNumerator R m u) =
      u.val 1 • complementNumeratorClass R S (equation R) (equation_homogeneous R)
        (Nat.zero_lt_succ 1) m (monomialNumerator R m u) := by
  let b := monomialNumerator R m u
  have hdiv : complementNumeratorDivergence R (d := 2) m
      (tangentCoefficients R b.val) (tangentCoefficients_homogeneous R m b) =
      u.val 0 • b - u.val 1 • b := by
    apply Subtype.ext
    exact tangentCoefficients_divergence R u.val
  have h := complementNumeratorClass_jacobian_reduction R S (equation R)
    (equation_homogeneous R) (Nat.zero_lt_succ 1) m 0 (tangentCoefficients R b.val)
    (tangentCoefficients_homogeneous R m b) (tangentCoefficients_equation R b.val)
  rw [hdiv, map_zero, nsmul_zero, map_sub, map_nsmul, map_nsmul] at h
  exact sub_eq_zero.mp h.symm

/-- An unbalanced monomial is exact in the actual global characteristic-zero
de Rham target. The integral numerator is retained throughout. -/
theorem monomialClass_eq_zero_of_unbalanced (m : ℕ)
    (u : Koszul.degreeMonomials (Fin 2) ((m : ℤ) * 2 - 2))
    (hu : u.val 0 ≠ u.val 1) :
    complementNumeratorClass R S (equation R) (equation_homogeneous R)
      (Nat.zero_lt_succ 1) m (monomialNumerator R m u) = 0 := by
  by_contra hn
  have h := monomialClass_exponent_relation R S m u
  rw [← Nat.cast_smul_eq_nsmul S, ← Nat.cast_smul_eq_nsmul S] at h
  have he := smul_left_injective S hn h
  exact hu (Nat.cast_injective he)

/-- Raising the constant numerator to an arbitrary positive pole order. -/
def balancedNumerator (m : ℕ) (hm : 1 ≤ m) : complementNumeratorSpace R 0 2 m :=
  ⟨equation R ^ (m - 1), by
    change (equation R ^ (m - 1)).IsWeightedHomogeneous (1 : Fin 2 → ℤ)
      ((m : ℤ) * 2 - 2)
    have h := Koszul.homogeneous_int_of_nat ((equation_homogeneous R).pow (m - 1))
    convert h using 1
    have hmz : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
    push_cast
    rw [← hmz]
    ring⟩

theorem balancedNumerator_one : balancedNumerator R 1 (Nat.le_refl 1) = constantNumerator R := by
  apply Subtype.ext
  simp [balancedNumerator, constantNumerator]

theorem balancedNumerator_succ (m : ℕ) (hm : 1 ≤ m) :
    balancedNumerator R (m + 1) (by omega) =
      complementNumeratorRaise R (equation R) (equation_homogeneous R) m
        (balancedNumerator R m hm) := by
  apply Subtype.ext
  change equation R ^ (m + 1 - 1) = equation R * equation R ^ (m - 1)
  rw [Nat.add_sub_cancel]
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  exact mul_comm _ _

omit [CharZero S] in
/-- The balanced class is literally the pole-one class at every pole order. -/
theorem balancedClass_eq_constant (m : ℕ) (hm : 1 ≤ m) :
    complementNumeratorClass R S (equation R) (equation_homogeneous R) (Nat.zero_lt_succ 1)
        m (balancedNumerator R m hm) =
      complementNumeratorClass R S (equation R) (equation_homogeneous R) (Nat.zero_lt_succ 1)
        1 (constantNumerator R) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hzero : m = 0
    · subst m
      rw [balancedNumerator_one]
    · have hm' : 1 ≤ m := by omega
      rw [balancedNumerator_succ R m hm', complementNumeratorClass_raise]
      exact ih hm'

/-- A balanced degree `2*m-2` monomial is the `(m-1)`st power of the equation. -/
theorem monomialNumerator_eq_balanced (m : ℕ) (hm : 1 ≤ m)
    (u : Koszul.degreeMonomials (Fin 2) ((m : ℤ) * 2 - 2))
    (hu : u.val 0 = u.val 1) :
    monomialNumerator R m u = balancedNumerator R m hm := by
  have hdeg := u.property
  rw [Koszul.weight_one_int, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  have hu0 : u.val 0 = m - 1 := by omega
  have hu1 : u.val 1 = m - 1 := by omega
  apply Subtype.ext
  change monomial u.val 1 = (X (0 : Fin 2) * X 1 : Coordinates R 1) ^ (m - 1)
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype u.val _ (fun _ => pow_zero _),
    Fin.prod_univ_two, hu0, hu1, mul_pow]

/-- The actual global class of an arbitrary integral numerator is its diagonal
coefficient times the pole-one class. This is a formula in global de Rham
homology, with no torus restriction or injectivity assumption. -/
theorem numeratorClass_eq_diagonal_coefficient (m : ℕ)
    (b : complementNumeratorSpace R 0 2 m) :
    complementNumeratorClass R S (equation R) (equation_homogeneous R) (Nat.zero_lt_succ 1) m b =
      b.val.coeff (diagonalExponent m) •
        complementNumeratorClass R S (equation R) (equation_homogeneous R)
          (Nat.zero_lt_succ 1) 1 (constantNumerator R) := by
  let C := complementNumeratorClass R S (equation R) (equation_homogeneous R)
    (Nat.zero_lt_succ 1) 1 (constantNumerator R)
  let G := (LinearMap.toSpanSingleton R _ C).comp
    ((lcoeff R (diagonalExponent m)).comp
      (Koszul.coefficientSpace R (Fin 2) ((m : ℤ) * 2 - 2)).subtype)
  have he : complementNumeratorClass R S (equation R) (equation_homogeneous R)
      (Nat.zero_lt_succ 1) m = G := by
    apply (Koszul.homogeneousMonomialBasis R (Fin 2) ((m : ℤ) * 2 - 2)).ext
    intro u
    rw [Koszul.homogeneousMonomialBasis_apply]
    change complementNumeratorClass R S (equation R) (equation_homogeneous R)
      (Nat.zero_lt_succ 1) m (monomialNumerator R m u) =
      (monomial u.val (1 : R)).coeff (diagonalExponent m) • C
    by_cases hbalanced : u.val 0 = u.val 1
    · have hdeg := u.property
      rw [Koszul.weight_one_int, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      have hm : 1 ≤ m := by omega
      have hu0 : u.val 0 = m - 1 := by omega
      have hu1 : u.val 1 = m - 1 := by omega
      have hue : u.val = diagonalExponent m := by
        ext i
        fin_cases i <;> simp [hu0, hu1]
      rw [monomialNumerator_eq_balanced R m hm u hbalanced,
        balancedClass_eq_constant R S m hm, coeff_monomial, ite_eq_left hue, one_smul]
    · have hue : u.val ≠ diagonalExponent m := by
        intro h
        exact hbalanced (by rw [h]; simp)
      rw [monomialClass_eq_zero_of_unbalanced R S m u hbalanced,
        coeff_monomial, ite_eq_right hue, zero_smul]
  exact LinearMap.congr_fun he b

/-- Every homogeneous numerator class belongs to the integral pole-one stage,
at arbitrary pole order. -/
theorem numeratorClass_mem_pole_one (m : ℕ)
    (b : complementNumeratorSpace R 0 2 m) :
    complementNumeratorClass R S (equation R) (equation_homogeneous R) (Nat.zero_lt_succ 1) m b ∈
      complementNumeratorPoleSubmodule R S (equation R) (equation_homogeneous R)
        (Nat.zero_lt_succ 1) 1 := by
  rw [numeratorClass_eq_diagonal_coefficient R S m b]
  apply Submodule.smul_mem
  exact complementNumeratorClass_mem_poleSubmodule R S (equation R)
    (equation_homogeneous R) (Nat.zero_lt_succ 1) le_rfl (constantNumerator R)

/-- All positive integral numerator stages coincide for the actual split
binary-quadratic complement over a characteristic-zero field. -/
theorem poleSubmodule_eq_one (m : ℕ) (hm : 1 ≤ m) :
    complementNumeratorPoleSubmodule R S (equation R) (equation_homogeneous R)
        (Nat.zero_lt_succ 1) m =
      complementNumeratorPoleSubmodule R S (equation R) (equation_homogeneous R)
        (Nat.zero_lt_succ 1) 1 := by
  apply le_antisymm
  · rw [complementNumeratorPoleSubmodule_eq_range]
    rintro z ⟨b, rfl⟩
    exact numeratorClass_mem_pole_one R S m b
  · exact complementNumeratorPoleSubmodule_mono R S (equation R)
      (equation_homogeneous R) (Nat.zero_lt_succ 1) hm

/-- The sharp dimension-one exponent clears at every pole order, including
the zero stage. This includes every prime, even primes dividing the degree. -/
theorem all_poles_poleExponent_clears (p m : ℕ) :
    Clears (complementNumeratorPoleSubmodule R S (equation R)
      (equation_homogeneous R) (Nat.zero_lt_succ 1))
      (complementNumeratorPoleSubmodule R S (equation R)
        (equation_homogeneous R) (Nat.zero_lt_succ 1) 1) p m (poleExponent p 1 m) := by
  intro x hx
  rw [poleExponent_eq_zero_of_dim_le_one (Nat.le_refl 1), pow_zero, one_smul]
  rw [complementNumeratorPoleSubmodule_eq_range] at hx
  obtain ⟨b, rfl⟩ := hx
  exact numeratorClass_mem_pole_one R S m b

section Witt

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
  [PerfectRing k p]

local notation "W" => WittVector p k
local notation "F" => FractionRing W

omit [PerfectRing k p] in
/-- The actual Witt fraction field has characteristic zero. -/
theorem wittFraction_charZero : CharZero F := by
  have hW : CharZero W := charZero_of_inj_zero (fun m hm => by
    by_contra hne
    obtain ⟨u, hu⟩ := witt_natCast_factorization (K := k) (p := p) m hne
    have hn : (p : W) ^ padicValNat p m * u ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (WittVector.irreducible p).ne_zero) (Units.ne_zero u)
    exact hn (hu.symm.trans hm))
  let : CharZero W := hW
  refine ⟨fun {a b} hab => ?_⟩
  apply Nat.cast_injective (R := W)
  apply IsFractionRing.injective W F
  simpa only [map_natCast] using hab

/-- The actual Witt numerator filtration has least clearing exponent zero
into the selected Griffiths lattice at every pole order for `X_0*X_1`.
There is no restriction excluding the degree-dividing prime `p=2`. -/
theorem witt_leastClearingExponent_eq_zero (m : ℕ) :
    ∃ h : ∃ t, Clears (complementNumeratorPoleSubmodule W F (equation W)
      (equation_homogeneous W) (Nat.zero_lt_succ 1))
      (wittGriffithsNumeratorLattice F (equation W)
        (equation_homogeneous W) (Nat.zero_lt_succ 1)) p m t,
      leastClearingExponent (complementNumeratorPoleSubmodule W F (equation W)
        (equation_homogeneous W) (Nat.zero_lt_succ 1))
        (wittGriffithsNumeratorLattice F (equation W)
          (equation_homogeneous W) (Nat.zero_lt_succ 1)) p m h = 0 := by
  let : CharZero F := wittFraction_charZero (p := p) (k := k)
  have hz : Clears (complementNumeratorPoleSubmodule W F (equation W)
      (equation_homogeneous W) (Nat.zero_lt_succ 1))
      (wittGriffithsNumeratorLattice F (equation W)
        (equation_homogeneous W) (Nat.zero_lt_succ 1)) p m 0 := by
    intro x hx
    rw [pow_zero, one_smul]
    apply complementNumerator_hA3 F (equation W) (equation_homogeneous W)
      (Nat.zero_lt_succ 1) (Fact.out : p.Prime).one_lt
    have hc := all_poles_poleExponent_clears W F p m x hx
    simpa only [poleExponent_eq_zero_of_dim_le_one (n := 1) (Nat.le_refl 1),
      pow_zero, one_smul] using hc
  refine ⟨⟨0, hz⟩, ?_⟩
  exact Nat.eq_zero_of_le_zero ((leastClearingExponent_le_iff ⟨0, hz⟩).mpr hz)

end Witt

end Projective.DifferentialForms.BinaryQuadratic
