import PoleReduction.DifferentialForms.CommonResidue.GeometricCommonResidue

/-!
# The actual geometric common integral residue endpoints

The first four examples check the complete prescribed statements, including
both public companions and their property of the same primitive witnesses
on atlas members missing the divisor. The last four examples specialize
each endpoint simultaneously to relative dimension one (`d = 0`) and a
simple pole (`m = 1`). The coefficient assumptions derive `CharZero K`
from the fraction-field map instead of assuming it in the tests.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open Projective.FiniteOrderedCech

variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [CharZero R] [IsDiscreteValuationRing R]
  (p : Nat) [Fact (Nat.Prime p)]

example (d : Nat) (G : RelativeStrictSNCPair R (d + 1))
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (A : FiniteAdaptedAtlas G) (m : Nat) (hm : 1 <= m)
    (omega : PS G Top.top (d + 1) m) :
    exists rho : LTot G A.toFiniteAffineCover K (d + 1),
    exists tau : ETot G A.toFiniteAffineCover K d,
    exists z : DTot G A.toFiniteAffineCover d,
      T_L G A.toFiniteAffineCover K (d + 1) rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K (d + 1) rho =
        augmentGenericPole G A.toFiniteAffineCover K m omega -
          T_E G A.toFiniteAffineCover K d tau /\
      T_D G A.toFiniteAffineCover d z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K d z =
        SMul.smul ((p : K) ^ (Projective.poleExponent p (d + 1) m))
          (S G A.toFiniteAffineCover K d rho) /\
      (forall w : Fin A.card,
        (geometricAdaptedCover G A K).missesDivisor (Index.singleton w).val ->
          (geometricAdaptedCover G A K).genFirst 0 d tau (Index.singleton w) = 0) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue_on_atlas_missesDivisor
    (K := K) (p := p) (d := d) (G := G) hpR A m hm omega

example (d : Nat) (G : RelativeStrictSNCPair R (d + 1))
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (m : Nat) (hm : 1 <= m)
    (omega : PS G Top.top (d + 1) m) :
    exists A : FiniteAdaptedAtlas G,
    exists rho : LTot G A.toFiniteAffineCover K (d + 1),
    exists tau : ETot G A.toFiniteAffineCover K d,
    exists z : DTot G A.toFiniteAffineCover d,
      T_L G A.toFiniteAffineCover K (d + 1) rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K (d + 1) rho =
        augmentGenericPole G A.toFiniteAffineCover K m omega -
          T_E G A.toFiniteAffineCover K d tau /\
      T_D G A.toFiniteAffineCover d z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K d z =
        SMul.smul ((p : K) ^ (Projective.poleExponent p (d + 1) m))
          (S G A.toFiniteAffineCover K d rho) /\
      (forall w : Fin A.card,
        (geometricAdaptedCover G A K).missesDivisor (Index.singleton w).val ->
          (geometricAdaptedCover G A K).genFirst 0 d tau (Index.singleton w) = 0) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue_missesDivisor
    (K := K) (p := p) (d := d) (G := G) hpR m hm omega

example (d : Nat) (G : RelativeStrictSNCPair R (d + 1))
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (A : FiniteAdaptedAtlas G) (m : Nat) (hm : 1 <= m)
    (omega : PS G Top.top (d + 1) m) :
    exists rho : LTot G A.toFiniteAffineCover K (d + 1), exists tau :
      ETot G A.toFiniteAffineCover K d,
    exists z : DTot G A.toFiniteAffineCover d,
      T_L G A.toFiniteAffineCover K (d + 1) rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K (d + 1) rho =
        augmentGenericPole G A.toFiniteAffineCover K m omega -
          T_E G A.toFiniteAffineCover K d tau /\
      T_D G A.toFiniteAffineCover d z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K d z =
        SMul.smul ((p : K)^(Projective.poleExponent p (d + 1) m))
          (S G A.toFiniteAffineCover K d rho) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue_on_atlas
    (K := K) (p := p) (d := d) (G := G) hpR A m hm omega

example (d : Nat) (G : RelativeStrictSNCPair R (d + 1))
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (m : Nat) (hm : 1 <= m)
    (omega : PS G Top.top (d + 1) m) :
    exists A : FiniteAdaptedAtlas G,
    exists rho : LTot G A.toFiniteAffineCover K (d + 1), exists tau :
      ETot G A.toFiniteAffineCover K d,
    exists z : DTot G A.toFiniteAffineCover d,
      T_L G A.toFiniteAffineCover K (d + 1) rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K (d + 1) rho =
        augmentGenericPole G A.toFiniteAffineCover K m omega -
          T_E G A.toFiniteAffineCover K d tau /\
      T_D G A.toFiniteAffineCover d z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K d z =
        SMul.smul ((p : K)^(Projective.poleExponent p (d + 1) m))
          (S G A.toFiniteAffineCover K d rho) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue
    (K := K) (p := p) (d := d) (G := G) hpR m hm omega

/- Both boundary cases together, with the original exponent retained. -/

example (G : RelativeStrictSNCPair R 1)
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (A : FiniteAdaptedAtlas G)
    (omega : PS G Top.top 1 1) :
    exists rho : LTot G A.toFiniteAffineCover K 1,
    exists tau : ETot G A.toFiniteAffineCover K 0,
    exists z : DTot G A.toFiniteAffineCover 0,
      T_L G A.toFiniteAffineCover K 1 rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K 1 rho =
        augmentGenericPole G A.toFiniteAffineCover K 1 omega -
          T_E G A.toFiniteAffineCover K 0 tau /\
      T_D G A.toFiniteAffineCover 0 z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K 0 z =
        SMul.smul ((p : K) ^ (Projective.poleExponent p 1 1))
          (S G A.toFiniteAffineCover K 0 rho) /\
      (forall w : Fin A.card,
        (geometricAdaptedCover G A K).missesDivisor (Index.singleton w).val ->
          (geometricAdaptedCover G A K).genFirst 0 0 tau (Index.singleton w) = 0) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue_on_atlas_missesDivisor
    (K := K) (p := p) (d := 0) (G := G) hpR A 1 (Nat.le_refl 1) omega

example (G : RelativeStrictSNCPair R 1)
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (omega : PS G Top.top 1 1) :
    exists A : FiniteAdaptedAtlas G,
    exists rho : LTot G A.toFiniteAffineCover K 1,
    exists tau : ETot G A.toFiniteAffineCover K 0,
    exists z : DTot G A.toFiniteAffineCover 0,
      T_L G A.toFiniteAffineCover K 1 rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K 1 rho =
        augmentGenericPole G A.toFiniteAffineCover K 1 omega -
          T_E G A.toFiniteAffineCover K 0 tau /\
      T_D G A.toFiniteAffineCover 0 z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K 0 z =
        SMul.smul ((p : K) ^ (Projective.poleExponent p 1 1))
          (S G A.toFiniteAffineCover K 0 rho) /\
      (forall w : Fin A.card,
        (geometricAdaptedCover G A K).missesDivisor (Index.singleton w).val ->
          (geometricAdaptedCover G A K).genFirst 0 0 tau (Index.singleton w) = 0) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue_missesDivisor
    (K := K) (p := p) (d := 0) (G := G) hpR 1 (Nat.le_refl 1) omega

example (G : RelativeStrictSNCPair R 1)
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (A : FiniteAdaptedAtlas G)
    (omega : PS G Top.top 1 1) :
    exists rho : LTot G A.toFiniteAffineCover K 1, exists tau : ETot G A.toFiniteAffineCover K 0,
    exists z : DTot G A.toFiniteAffineCover 0,
      T_L G A.toFiniteAffineCover K 1 rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K 1 rho =
        augmentGenericPole G A.toFiniteAffineCover K 1 omega -
          T_E G A.toFiniteAffineCover K 0 tau /\
      T_D G A.toFiniteAffineCover 0 z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K 0 z =
        SMul.smul ((p : K)^(Projective.poleExponent p 1 1))
          (S G A.toFiniteAffineCover K 0 rho) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue_on_atlas
    (K := K) (p := p) (d := 0) (G := G) hpR A 1 (Nat.le_refl 1) omega

example (G : RelativeStrictSNCPair R 1)
    (hpR : IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R))
    (omega : PS G Top.top 1 1) :
    exists A : FiniteAdaptedAtlas G,
    exists rho : LTot G A.toFiniteAffineCover K 1, exists tau : ETot G A.toFiniteAffineCover K 0,
    exists z : DTot G A.toFiniteAffineCover 0,
      T_L G A.toFiniteAffineCover K 1 rho = 0 /\
      includeLogTotal G A.toFiniteAffineCover K 1 rho =
        augmentGenericPole G A.toFiniteAffineCover K 1 omega -
          T_E G A.toFiniteAffineCover K 0 tau /\
      T_D G A.toFiniteAffineCover 0 z = 0 /\
      genericDivisorTotal G A.toFiniteAffineCover K 0 z =
        SMul.smul ((p : K)^(Projective.poleExponent p 1 1))
          (S G A.toFiniteAffineCover K 0 rho) := by
  letI : CharZero K := fractionField_charZero R K
  exact geometric_common_integral_residue
    (K := K) (p := p) (d := 0) (G := G) hpR 1 (Nat.le_refl 1) omega

#print axioms isUnit_natCast_of_not_dvd
#print axioms fractionField_charZero
#print axioms restrictedPoleSection_restrict
#print axioms restrictedPoleCochain_mem
#print axioms restrictedPoleValue_restrict
#print axioms restrictedPoleCochain_genDelta
#print axioms restrictedPoleCochain_d

#print axioms geometric_common_integral_residue_on_atlas_missesDivisor
#print axioms geometric_common_integral_residue_missesDivisor
#print axioms geometric_common_integral_residue_on_atlas
#print axioms geometric_common_integral_residue

end Projective.CommonResidue.GeometricSNC
