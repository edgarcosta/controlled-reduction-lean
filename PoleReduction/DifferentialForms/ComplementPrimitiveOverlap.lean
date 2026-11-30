import PoleReduction.DifferentialForms.ComplementChartPrimitive
import PoleReduction.DifferentialForms.EulerRescaling

/-! # Compatibility of the explicit reduction primitives on actual overlaps

The transition weights are proved from the original homogeneous chart rings.
Integer coefficient degrees are retained, including their negative zero pieces.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1600000 in
-- The two original homogeneous chart rings restrict to a third localization.
/-- The explicit primitive has identical restrictions on every actual pairwise overlap. -/
theorem complementOverlap_primitive {q : ℕ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ l, (a l).IsHomogeneous q) (i j : Fin (n + 2))
    (k : ℕ) (hq : q + (n + 1) = k * d) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) n
        (complementChartReductionPrimitive R f hf i a k) =
      formMapOfHom R (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapRight R (n + 1) f hf i j) n
        (complementChartReductionPrimitive R f hf j a k) := by
  apply formMapOfHom_eulerReductionPrimitive_eq R (ComplementChartRing R (n + 1) f hf i)
    (complementOverlapLeft R (n + 1) f hf i j)
    (complementOverlapRight R (n + 1) f hf i j)
    (fun l => complementChartSpecialization R f hf i (X l))
    (fun l => complementChartSpecialization R f hf i (a l))
    (fun l => complementChartSpecialization R f hf j (X l))
    (fun l => complementChartSpecialization R f hf j (a l))
    (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf i)
      (chartEquation R (n + 1) f hf i))
    (IsLocalization.Away.invSelf (S := ComplementChartRing R (n + 1) f hf j)
      (chartEquation R (n + 1) f hf j))
    (complementOverlapScale R (n + 1) f hf i j) q d k
  · simpa only [Nat.mul_comm d k] using hq
  · intro l
    simp only [complementChartSpecialization_X]
    exact complementOverlap_coordinate R (n + 1) f hf i j l
  · intro l
    exact complementOverlap_homogeneous R n f (a l) hf (ha l) i j
  · exact complementOverlap_invSelf R (n + 1) f hf i j

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
-- Negative homogeneous pieces are zero, before any conversion to a natural degree.
/-- Primitive compatibility includes integer coefficient degrees. -/
theorem complementOverlap_primitive_int {q : ℤ} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (a : Fin (n + 2) → Coordinates R (n + 1))
    (ha : ∀ l, (a l).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) q)
    (i j : Fin (n + 2)) (k : ℕ)
    (hq : q + (n + 1 : ℕ) = (k : ℤ) * (d : ℤ)) :
    formMapOfHom R (ComplementChartRing R (n + 1) f hf i)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapLeft R (n + 1) f hf i j) n
        (complementChartReductionPrimitive R f hf i a k) =
      formMapOfHom R (ComplementChartRing R (n + 1) f hf j)
        (ComplementOverlapRing R (n + 1) f hf i j)
        (complementOverlapRight R (n + 1) f hf i j) n
        (complementChartReductionPrimitive R f hf j a k) := by
  by_cases hq0 : 0 ≤ q
  · have hqn : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    have ha' (l : Fin (n + 2)) : (a l).IsHomogeneous q.toNat :=
      Koszul.homogeneous_nat_of_int (by simpa only [hqn] using ha l)
    have he : q.toNat + (n + 1) = k * d := by
      have h : (q.toNat : ℤ) + (n + 1 : ℕ) = (k : ℤ) * (d : ℤ) := by rwa [hqn]
      exact_mod_cast h
    exact complementOverlap_primitive R f hf a ha' i j k he
  · have ha0 : a = fun _ => 0 := by
      funext l
      ext e
      change (a l).coeff e = 0
      by_contra h
      have he := ha l h
      rw [Koszul.weight_one_int] at he
      omega
    simp only [ha0, complementChartReductionPrimitive, map_zero,
      eulerReductionPrimitive_zero_coeff]

end Projective.DifferentialForms
