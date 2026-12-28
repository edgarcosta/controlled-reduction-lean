import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Arithmetic inputs for the geometric common residue theorem

If the image of a rational prime generates the maximal ideal, every natural
number prime to it is a unit. The proof only uses the local ring property:
a Bezout identity cannot have both summands in the maximal ideal.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

/-- Naturals not divisible by the chosen residue prime are integral units. -/
theorem isUnit_natCast_of_not_dvd
    {R : Type} [CommRing R] [IsLocalRing R]
    (p : Nat) [Fact (Nat.Prime p)]
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (k : Nat) (hk : Not (Dvd.dvd p k)) : IsUnit (k : R) := by
  have hp_mem : Membership.mem (IsLocalRing.maximalIdeal R) (p : R) := by
    rw [hpR]
    exact Ideal.subset_span (Set.mem_singleton (p : R))
  have hp_not_unit : Not (IsUnit (p : R)) := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hp_mem
  have hcoprime : Nat.Coprime p k :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)).mpr hk
  obtain ⟨a, b, hab⟩ := (hcoprime.cast : IsCoprime (p : R) (k : R))
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with hap | hbk
  · exact False.elim (hp_not_unit (isUnit_of_mul_isUnit_right hap))
  · exact isUnit_of_mul_isUnit_right hbk

/-- An actual fraction field of a characteristic-zero domain has characteristic zero. -/
theorem fractionField_charZero
    (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K] : CharZero K := by
  refine { cast_injective := ?_ }
  intro a b hab
  apply Nat.cast_injective (R := R)
  apply IsFractionRing.injective R K
  simpa only [map_natCast] using hab

end Projective.CommonResidue.GeometricSNC
