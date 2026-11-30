import PoleReduction.Projective.StandardIntersectionLaurentEmbedding

/-!
# Laurent regularity on the actual standard intersections

A degree-zero Laurent expression belongs to an actual projective standard
intersection precisely when negative powers occur only at the inverted
coordinates. The proof clears one common coordinate-product denominator and
constructs the original homogeneous-localization element.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The exponent of an actual common coordinate-product denominator. -/
def intersectionLaurentExponent (I : Finset (Fin (n + 1))) (m : Int) :
    Fin (n + 1) → Int := m • ∑ i ∈ I, Pi.single i 1

@[simp]
theorem intersectionLaurentExponent_apply (I : Finset (Fin (n + 1))) (m : Int)
    (j : Fin (n + 1)) : intersectionLaurentExponent n I m j = if j ∈ I then m else 0 := by
  classical
  simp [intersectionLaurentExponent, Pi.single_apply]

/-- The total exponent is the ordinary degree of the denominator. -/
theorem intersectionLaurentExponent_sum (I : Finset (Fin (n + 1))) (m : Int) :
    ∑ j, intersectionLaurentExponent n I m j = m * (I.card : Int) := by
  simp [intersectionLaurentExponent_apply, mul_comm]

/-- Every integer coordinate-product power is the corresponding Laurent character. -/
theorem intersectionLaurentUnit_zpow (I : Finset (Fin (n + 1))) (m : Int) :
    intersectionLaurentUnit R n I ^ m = CHK.latticeUnit R (intersectionLaurentExponent n I m) := by
  rw [intersectionLaurentExponent, CHK.latticeUnit_zsmul, CHK.latticeUnit_sum]
  rfl

/-- A common natural denominator has exactly its displayed exponent vector. -/
theorem intersectionLaurentUnit_pow (I : Finset (Fin (n + 1))) (m : Nat) :
    (intersectionLaurentUnit R n I : CHK.LaurentRing (ι := Fin (n + 1)) R) ^ m =
      AddMonoidAlgebra.single (intersectionLaurentExponent n I m) 1 := by
  have h := congrArg (fun z : (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ =>
    (z : CHK.LaurentRing (ι := Fin (n + 1)) R))
    (intersectionLaurentUnit_zpow R n I (m : Int))
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, CHK.latticeUnit] using h

/-- The reciprocal denominator has precisely the negative coordinate exponent. -/
theorem intersectionLaurentUnit_inv_pow (I : Finset (Fin (n + 1))) (m : Nat) :
    (↑(intersectionLaurentUnit R n I)⁻¹ : CHK.LaurentRing (ι := Fin (n + 1)) R) ^ m =
      AddMonoidAlgebra.single (intersectionLaurentExponent n I (-(m : Int))) 1 := by
  have h := congrArg (fun z : (CHK.LaurentRing (ι := Fin (n + 1)) R)ˣ =>
    (z : CHK.LaurentRing (ι := Fin (n + 1)) R))
    (intersectionLaurentUnit_zpow R n I (-(m : Int)))
  simpa only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, CHK.latticeUnit] using h

/-- Multiplication by one actual Laurent character shifts the homogeneous degree. -/
theorem laurentHomogeneous_single_mul (t : Fin (n + 1) → Int)
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R) (q : Int)
    (hh : LaurentHomogeneous R h q) :
    LaurentHomogeneous R (AddMonoidAlgebra.single t 1 * h) ((∑ i, t i) + q) := by
  intro v hv
  have he : h.coeff (-t + v) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using hv
  have hs := hh (-t + v) he
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hs
  omega

/-- Laurent regularity permits inverses only at the coordinates of the intersection. -/
def LaurentIntersectionRegular (I : Finset (Fin (n + 1)))
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R) : Prop :=
  ∀ v, h.coeff v ≠ 0 → ∀ j, j ∉ I → 0 ≤ v j

/-- Actual homogeneous-localization functions have degree zero in Laurent coordinates. -/
theorem standardIntersectionToLaurent_homogeneous (I : Finset (Fin (n + 1)))
    (x : StandardIntersectionRing R n I) :
    LaurentHomogeneous R (standardIntersectionToLaurent R n I x) 0 := by
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (grading R n)
    (intersectionMonomial_homogeneous R n I) x
  rw [standardIntersectionToLaurent_mk, intersectionLaurentUnit_inv_pow, mul_comm]
  have hp := polynomialToLaurent_homogeneous R b ((m * I.card : Nat) : Int)
    (Koszul.homogeneous_int_of_nat (show b.IsHomogeneous (m * I.card) by simpa using hb))
  have h := laurentHomogeneous_single_mul R n
    (intersectionLaurentExponent n I (-(m : Int))) _ _ hp
  simpa only [intersectionLaurentExponent_sum, neg_mul, Nat.cast_mul, neg_add_cancel] using h

/-- Negative powers outside the original inverted coordinate set cannot occur. -/
theorem standardIntersectionToLaurent_regular (I : Finset (Fin (n + 1)))
    (x : StandardIntersectionRing R n I) :
    LaurentIntersectionRegular R n I (standardIntersectionToLaurent R n I x) := by
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (grading R n)
    (intersectionMonomial_homogeneous R n I) x
  rw [standardIntersectionToLaurent_mk, intersectionLaurentUnit_inv_pow, mul_comm]
  intro v hv j hj
  have he : (CHK.polynomialToLaurent R b).coeff
      (-(intersectionLaurentExponent n I (-(m : Int))) + v) ≠ 0 := by
    simpa only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using hv
  have hp := polynomialToLaurent_nonnegative R b _ he j
  simpa only [Pi.add_apply, Pi.neg_apply, intersectionLaurentExponent_apply,
    ite_eq_right hj, neg_zero, zero_add] using hp

/-- Every Laurent expression regular on an intersection has a common product denominator. -/
theorem exists_intersectionLaurentClearing (I : Finset (Fin (n + 1)))
    (h : CHK.LaurentRing (ι := Fin (n + 1)) R) (hr : LaurentIntersectionRegular R n I h) :
    ∃ (m : Nat) (b : Coordinates R n),
      AddMonoidAlgebra.single (intersectionLaurentExponent n I m) 1 * h =
        CHK.polynomialToLaurent R b := by
  classical
  let m : Nat := ∑ j : Fin (n + 1), ∑ v ∈ h.coeff.support, (-v j).toNat
  let t := intersectionLaurentExponent n I m
  let h' : CHK.LaurentRing (ι := Fin (n + 1)) R := AddMonoidAlgebra.single t 1 * h
  have hp : ∀ v, h'.coeff v ≠ 0 → ∀ j, 0 ≤ v j := by
    intro v hv j
    have he : h.coeff (-t + v) ≠ 0 := by
      simpa only [h', AddMonoidAlgebra.coeff_single_mul_apply, one_mul] using hv
    by_cases hj : j ∈ I
    · have hm : (∑ w ∈ h.coeff.support, (-w j).toNat) ≤ m :=
        Finset.single_le_sum (f := fun j : Fin (n + 1) =>
          ∑ w ∈ h.coeff.support, (-w j).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have ht := CHK.clearingShift_nonnegative R h (-t + v)
        (Finsupp.mem_support_iff.mpr he) j
      change 0 ≤ ((∑ w ∈ h.coeff.support, (-w j).toNat : Nat) : Int) + (-t + v) j at ht
      simp only [Pi.add_apply, Pi.neg_apply, t, intersectionLaurentExponent_apply,
        ite_eq_left hj] at ht
      omega
    · have ht := hr (-t + v) he j hj
      simpa only [Pi.add_apply, Pi.neg_apply, t, intersectionLaurentExponent_apply,
        ite_eq_right hj, neg_zero, zero_add] using ht
  exact ⟨m, CHK.clearedPolynomial R h',
    (polynomialToLaurent_clearedPolynomial_of_nonnegative R h' hp).symm⟩

/-- The Laurent degree test detects the original polynomial homogeneous degree. -/
theorem polynomial_isHomogeneous_of_laurentHomogeneous (b : Coordinates R n) (q : Nat)
    (hh : LaurentHomogeneous R (CHK.polynomialToLaurent R b) (q : Int)) :
    b.IsHomogeneous q := by
  intro e he
  have hs := hh (fun i => (e i : Int)) (by
    rw [CHK.polynomialToLaurent_coeff]
    exact he)
  have ht : (e.degree : Int) = q := by
    simpa only [Finsupp.degree_eq_sum, Nat.cast_sum] using hs
  have hn : e.degree = q := Int.ofNat_inj.mp ht
  rw [Finsupp.degree_eq_weight_one] at hn
  change Finsupp.weight (fun _ : Fin (n + 1) => (1 : Nat)) e = q
  exact hn

/-- The image criterion uses the original homogeneous-localization ring. -/
theorem mem_range_standardIntersectionToLaurent_iff
    (I : Finset (Fin (n + 1))) (h : CHK.LaurentRing (ι := Fin (n + 1)) R) :
    h ∈ Set.range (standardIntersectionToLaurent R n I) ↔
      LaurentHomogeneous R h 0 ∧ LaurentIntersectionRegular R n I h := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨standardIntersectionToLaurent_homogeneous R n I x,
      standardIntersectionToLaurent_regular R n I x⟩
  · rintro ⟨hh, hr⟩
    obtain ⟨m, b, hb⟩ := exists_intersectionLaurentClearing R n I h hr
    have hhom : LaurentHomogeneous R (CHK.polynomialToLaurent R b)
        ((m * I.card : Nat) : Int) := by
      rw [← hb]
      have h' := laurentHomogeneous_single_mul R n (intersectionLaurentExponent n I m) h 0 hh
      simpa only [intersectionLaurentExponent_sum, add_zero, Nat.cast_mul] using h'
    have hbn := polynomial_isHomogeneous_of_laurentHomogeneous R n b (m * I.card) hhom
    refine ⟨Away.mk (grading R n) (intersectionMonomial_homogeneous R n I) m b
      (by simpa using hbn), ?_⟩
    rw [standardIntersectionToLaurent_mk, ← hb, ← intersectionLaurentUnit_pow]
    calc
      _ = h * ((intersectionLaurentUnit R n I : CHK.LaurentRing (ι := Fin (n + 1)) R) *
          ↑(intersectionLaurentUnit R n I)⁻¹) ^ m := by
            rw [mul_pow]
            ring
      _ = h := by rw [Units.mul_inv, one_pow, mul_one]

end Projective.Hypersurface

