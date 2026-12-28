import PoleReduction.DifferentialForms.CommonResidue.GeometricCommonResidueInputs
import PoleReduction.DifferentialForms.CommonResidue.GeometricCommonResidueUnits
import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueTotal
import PoleReduction.DifferentialForms.CommonResidue.GeometricAdaptedCover
import PoleReduction.DifferentialForms.CommonResidue.Theorem

/-!
# Common integral residue on the actual geometric pair

A global integral top form restricts to a pole-bounded, closed cochain on
any finite adapted atlas. The geometric adapted-cover laws let us apply
`AdaptedCover.commonResidue`, including its assertion that the first
primitive vanishes on members missing the divisor. The logarithmic-total
equivalence identifies its output with the actual logarithmic sections.

The two companion theorems keep all five conclusions for the same
witnesses. Each original endpoint is obtained from its companion by
forgetting only the fifth conclusion.
-/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open Projective.FiniteOrderedCech

section Augmentation

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Restrict the actual global pole section, pull to the generic fibre,
and place it in Čech degree zero of the meromorphic total. -/
def augmentGenericPole (m : Nat) (omega : PS G Top.top n m) : ETot G A K n :=
  (geometricSheafCover G A K).genHead 0 n (fun I =>
    (geometricSheafCover G A K).toGen I.val n
      (poleToE G (inter G A I.val).val n m
        (sectionRestrict G (PoleSheaf G n m) le_top omega)))

end Augmentation

section Endpoints

variable {R : Type} [CommRing R] [IsDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [hCharK : CharZero K] [hCharR : CharZero R]
  [IsDiscreteValuationRing R]
  (p : Nat) [hPrime : Fact (Nat.Prime p)]
  (d : Nat) (G : RelativeStrictSNCPair R (d + 1))

include hCharK hCharR hPrime

/-- Common integral residue on any adapted atlas, retaining the vanishing
of the Čech-degree-zero primitive on every member missing the divisor. -/
theorem geometric_common_integral_residue_on_atlas_missesDivisor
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
  classical
  let C := geometricAdaptedCover G A K
  have hunit : ∀ k : Nat, ¬ p ∣ k → IsUnit (k : R) :=
    fun k hk => isUnit_natCast_of_not_dvd p hpR k hk
  obtain ⟨r, tau, hlog, hclosed, heq, ⟨z, hz, hzclosed⟩, hmiss⟩ :=
    AdaptedCover.commonResidue C
      (geometricAdaptedCover_isAdapted G K A)
      (geometricAdaptedCover_mixed G K A)
      (geometricAdaptedCover_terminal G K A)
      p hunit d m hm
      (restrictedPoleCochain G A.toFiniteAffineCover (d + 1) m omega)
      (restrictedPoleCochain_mem G A.toFiniteAffineCover K (d + 1) m omega)
      (restrictedPoleCochain_genDelta G A.toFiniteAffineCover K (d + 1) m omega)
      (restrictedPoleCochain_d G A.toFiniteAffineCover K m omega)
  let e := includeLogTotalEquiv G A.toFiniteAffineCover K (d + 1)
  let rho : LTot G A.toFiniteAffineCover K (d + 1) := e.symm ⟨r, hlog⟩
  have hrho : includeLogTotal G A.toFiniteAffineCover K (d + 1) rho = r := by
    have he := congrArg Subtype.val (e.apply_symm_apply ⟨r, hlog⟩)
    simpa only [e, includeLogTotalEquiv_apply] using he
  have hL : T_L G A.toFiniteAffineCover K (d + 1) rho = 0 := by
    apply includeLogTotal_injective G A.toFiniteAffineCover K ((d + 1) + 1)
    calc
      includeLogTotal G A.toFiniteAffineCover K ((d + 1) + 1)
          (T_L G A.toFiniteAffineCover K (d + 1) rho) =
          T_E G A.toFiniteAffineCover K (d + 1)
            (includeLogTotal G A.toFiniteAffineCover K (d + 1) rho) :=
        (includeLogTotal_d G A.toFiniteAffineCover K (d + 1) rho).symm
      _ = T_E G A.toFiniteAffineCover K (d + 1) r :=
        congrArg (T_E G A.toFiniteAffineCover K (d + 1)) hrho
      _ = 0 := hclosed
      _ = includeLogTotal G A.toFiniteAffineCover K ((d + 1) + 1) 0 :=
        (map_zero (includeLogTotal G A.toFiniteAffineCover K ((d + 1) + 1))).symm
  refine ⟨rho, tau, z, hL, ?_, ?_, ?_, ?_⟩
  · rw [hrho]
    exact heq
  · rw [T_D_eq_divDifferential G A.toFiniteAffineCover K d]
    exact hzclosed
  · change genericDivisorTotal G A.toFiniteAffineCover K d z =
      SMul.smul ((p : K) ^ (Projective.poleExponent p (d + 1) m))
        ((geometricSheafCover G A.toFiniteAffineCover K).signedResidue 0 d r) at hz
    rw [← hrho, signedResidue_includeLogTotal] at hz
    exact hz
  · intro w hw
    exact (hmiss w hw).1

/-- Choose a finite adapted atlas and retain the same five conclusions. -/
theorem geometric_common_integral_residue_missesDivisor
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
  obtain ⟨A⟩ := exists_finiteAdaptedAtlas G
  exact ⟨A, geometric_common_integral_residue_on_atlas_missesDivisor
    K p d G hpR A m hm omega⟩

/-- The prescribed-atlas endpoint, with its original four conclusions. -/
theorem geometric_common_integral_residue_on_atlas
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
          (S G A.toFiniteAffineCover K d rho) := by
  obtain ⟨rho, tau, z, hL, hrepr, hD, hres, _⟩ :=
    geometric_common_integral_residue_on_atlas_missesDivisor K p d G hpR A m hm omega
  exact ⟨rho, tau, z, hL, hrepr, hD, hres⟩

/-- The atlas-existence endpoint, with its original four conclusions. -/
theorem geometric_common_integral_residue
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
          (S G A.toFiniteAffineCover K d rho) := by
  obtain ⟨A, rho, tau, z, hL, hrepr, hD, hres, _⟩ :=
    geometric_common_integral_residue_missesDivisor K p d G hpR m hm omega
  exact ⟨A, rho, tau, z, hL, hrepr, hD, hres⟩

end Endpoints

end Projective.CommonResidue.GeometricSNC
