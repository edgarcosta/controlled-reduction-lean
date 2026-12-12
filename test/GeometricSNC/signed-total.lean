import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueTotal

/-!
Endpoint tests for crl-mjj.5.8 against the supplied .5.5/.5.6 interfaces.
Every target is applied on an arbitrary finite affine cover, with no chart,
IsAdapted, or injectivity input. The commands display each public declaration
and its kernel axioms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n) (A : FiniteAffineCover G)
  (K : Type) [Field K] [Algebra R K]
  [IsDomain R] [IsFractionRing R K] [CharZero K]

example (r : Nat) (x : LTot G A K r) :
    T_E G A K r (includeLogTotal G A K r x) =
      includeLogTotal G A K (r + 1) (T_L G A K r x) :=
  includeLogTotal_d G A K r x

example (r : Nat) (x : LTot G A K (r + 1)) :
    T_DK G A K r (S G A K r x) =
      -(S G A K (r + 1) (T_L G A K (r + 1) x)) :=
  signedResidue_totalD G A K r x

example (r : Nat) :
    Function.Injective (genericDivisorTotal G A K r) :=
  divisorTotalGeneric_injective G A K r

example (r : Nat) (z : DTot G A r) :
    genericDivisorTotal G A K (r + 1) (T_D G A r z) =
      T_DK G A K r (genericDivisorTotal G A K r z) :=
  divisorTotalGeneric_d G A K r z

example (r : Nat) (rho : LTot G A K (r + 1))
    (hclosed : T_L G A K (r + 1) rho = 0)
    (c : K) (z : DTot G A r)
    (hz : genericDivisorTotal G A K r z =
      SMul.smul c (S G A K r rho)) :
    T_D G A r z = 0 :=
  scaled_integral_residue_closed G A K r rho hclosed c z hz

-- The concrete section totals reduce to the specified actual cover totals.
example (r : Nat) :
    ETot G A K r = (geometricSheafCover G A K).GenTotal 0 r := rfl

example (r : Nat) :
    DTot G A r = (geometricSheafCover G A K).DivTotal 0 r := rfl

example (r : Nat) :
    DTotK G A K r = (geometricSheafCover G A K).DivKTotal 0 r := rfl

example (r : Nat) :
    T_D G A r = (geometricSheafCover G A K).divDifferential 0 r :=
  T_D_eq_divDifferential G A K r

example (r : Nat) :
    Equiv (LTot G A K r)
      {x : (geometricSheafCover G A K).GenTotal 0 r |
        (geometricSheafCover G A K).TotalLogarithmic 0 r x} :=
  includeLogTotalEquiv G A K r

example (r : Nat) :
    Function.Injective (includeLogTotal G A K r) :=
  includeLogTotal_injective G A K r

example (r : Nat) :
    Set.range (includeLogTotal G A K r) =
      {x : ETot G A K r |
        (geometricSheafCover G A K).TotalLogarithmic 0 r x} :=
  includeLogTotal_image G A K r

example (r : Nat) (x : LTot G A K (r + 1)) :
    (geometricSheafCover G A K).signedResidue 0 r
      (includeLogTotal G A K (r + 1) x) = S G A K r x :=
  signedResidue_includeLogTotal G A K r x

-- The r = 0 endpoint is covered without a positive-degree assumption.
example (x : LTot G A K 1) :
    T_DK G A K 0 (S G A K 0 x) =
      -(S G A K 1 (T_L G A K 1 x)) :=
  signedResidue_totalD G A K 0 x

-- A zero scalar is permitted for an already supplied integral lift.
example (r : Nat) (rho : LTot G A K (r + 1))
    (hclosed : T_L G A K (r + 1) rho = 0)
    (z : DTot G A r)
    (hz : genericDivisorTotal G A K r z =
      SMul.smul (0 : K) (S G A K r rho)) :
    T_D G A r z = 0 :=
  scaled_integral_residue_closed G A K r rho hclosed 0 z hz

-- The component formulas have their ordinary explicitly typed index meanings.
example (a : Nat) (x : (geometricSheafCover G A K).DivTotal a 0) :
    genericDivisorDiagonal G A K a 0 x =
      (fun (I : Projective.FiniteOrderedCech.Index (Fin A.card) a) =>
        genericN G (inter G A I.val) K 0 (x I)) :=
  genericDivisorDiagonal_zero G A K a x

example (a q : Nat) (x : (geometricSheafCover G A K).DivTotal a (q + 1)) :
    genericDivisorDiagonal G A K a (q + 1) x =
      ((fun (I : Projective.FiniteOrderedCech.Index (Fin A.card) a) =>
        genericN G (inter G A I.val) K (q + 1) (x.1 I)),
        genericDivisorDiagonal G A K (a + 1) q x.2) :=
  genericDivisorDiagonal_succ G A K a q x

/-
NEGATIVE CONTROL 1 -- changing the normal-first sign to plus.
The following attempted application must fail: the supplied theorem has
conclusion lhs = -rhs, which does not unify with lhs = rhs. There is no
hypothesis making rhs vanish; a plus identity can hold in special cases,
but it is not the asserted general identity.

example (r : Nat) (x : LTot G A K (r + 1)) :
    T_DK G A K r (S G A K r x) =
      S G A K (r + 1) (T_L G A K (r + 1) x) := by
  exact signedResidue_totalD G A K r x

NEGATIVE CONTROL 2 -- requiring a FiniteAdaptedAtlas.
If the theorem's cover parameter were changed to
    (A : FiniteAdaptedAtlas G),
the arbitrary-cover application above would fail: the actual argument
    A : FiniteAffineCover G
is not an adapted atlas. An atlas theorem might be true, but its narrower
input type does not satisfy this contract. No chart or Good proof may be
inserted to repair that failed application.

NEGATIVE CONTROL 3 -- accepting injectivity as a hypothesis.
If the theorem were changed by inserting
    (hinj : Function.Injective (genericDivisorTotal G A K (r + 1))),
the endpoint application above, with exactly the original arguments, would
fail because this extra proof argument is absent. Such a theorem may be
mathematically true but is an API failure: the required implementation must
prove this injectivity internally, using divisorTotalGeneric_injective.
-/

-- An axiom-check command for every new public theorem appears below.
#check @includeLogDiagonal_zero
#print axioms includeLogDiagonal_zero
#check @includeLogDiagonal_succ
#print axioms includeLogDiagonal_succ
#check @includeLogDiagonal_injective
#print axioms includeLogDiagonal_injective
#check @includeLogTotal_injective
#print axioms includeLogTotal_injective
#check @includeLogDiagonal_logarithmic
#print axioms includeLogDiagonal_logarithmic
#check @includeLogDiagonal_range_iff
#print axioms includeLogDiagonal_range_iff
#check @includeLogTotal_image
#print axioms includeLogTotal_image
#check @includeLogTotalEquiv_apply
#print axioms includeLogTotalEquiv_apply
#check @includeLogDiagonal_d
#print axioms includeLogDiagonal_d
#check @T_D_eq_divDifferential
#print axioms T_D_eq_divDifferential
#check @includeLogTotal_d
#print axioms includeLogTotal_d
#check @residueOnIntersection_restrict
#print axioms residueOnIntersection_restrict
#check @residueOnIntersection_d
#print axioms residueOnIntersection_d
#check @residueOnIntersection_d_zero
#print axioms residueOnIntersection_d_zero
#check @divisorOnIntersectionGeneric_injective
#print axioms divisorOnIntersectionGeneric_injective
#check @divisorOnIntersectionGeneric_d
#print axioms divisorOnIntersectionGeneric_d
#check @divisorOnIntersectionGeneric_restrict
#print axioms divisorOnIntersectionGeneric_restrict
#check @residueSheafCochain_apply
#print axioms residueSheafCochain_apply
#check @residueSheafCochain_include
#print axioms residueSheafCochain_include
#check @signedResidueDiagonal_zero
#print axioms signedResidueDiagonal_zero
#check @signedResidueDiagonal_succ
#print axioms signedResidueDiagonal_succ
#check @signedResidueDiagonal_agrees
#print axioms signedResidueDiagonal_agrees
#check @signedResidue_includeLogTotal
#print axioms signedResidue_includeLogTotal
#check @genericDivisorDiagonal_zero
#print axioms genericDivisorDiagonal_zero
#check @genericDivisorDiagonal_succ
#print axioms genericDivisorDiagonal_succ
#check @genericDivisorTotal_zero_apply
#print axioms genericDivisorTotal_zero_apply
#check @signedResidue_totalD
#print axioms signedResidue_totalD
#check @divisorTotalGeneric_injective
#print axioms divisorTotalGeneric_injective
#check @divisorTotalGeneric_d
#print axioms divisorTotalGeneric_d
#check @scaled_integral_residue_closed
#print axioms scaled_integral_residue_closed

-- Additional axiom-check commands for the equivalence and total maps.
#check @includeLogTotalEquiv
#print axioms includeLogTotalEquiv
#check @includeLogTotal
#print axioms includeLogTotal
#check @S
#print axioms S
#check @genericDivisorTotal
#print axioms genericDivisorTotal


-- Remaining public definitions and named instances.
#check @logCochainFrom
#print axioms logCochainFrom
#check @logTotalFrom
#print axioms logTotalFrom
#check @LTot
#print axioms LTot
#check @ETot
#print axioms ETot
#check @DTot
#print axioms DTot
#check @DTotK
#print axioms DTotK
#check @includeLogCochain
#print axioms includeLogCochain
#check @includeLogDiagonal
#print axioms includeLogDiagonal
#check @logTotalRestrict
#print axioms logTotalRestrict
#check @logTotalDerivative
#print axioms logTotalDerivative
#check @logCechDelta
#print axioms logCechDelta
#check @logCechDerivative
#print axioms logCechDerivative
#check @logDiagonalHead
#print axioms logDiagonalHead
#check @logDiagonalDifferential
#print axioms logDiagonalDifferential
#check @T_L
#print axioms T_L
#check @T_E
#print axioms T_E
#check @T_D
#print axioms T_D
#check @T_DK
#print axioms T_DK
#check @residueSheafCochain
#print axioms residueSheafCochain
#check @signedResidueDiagonal
#print axioms signedResidueDiagonal
#check @genericDivisorDiagonal
#print axioms genericDivisorDiagonal

end Projective.CommonResidue.GeometricSNC
