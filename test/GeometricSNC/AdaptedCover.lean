import PoleReduction.DifferentialForms.CommonResidue.GeometricAdaptedCover

/-!
Endpoint for the actual adapted atlas and mixed-residue construction.
The examples apply all six targets without supplied comparison, adaptation,
or local-reduction hypotheses, and apply all three transported helpers.
The commands display each public declaration and its kernel axioms.
-/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators TensorProduct

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}
variable (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
variable [CharZero K]

example (C : AdaptedChartOn G U) {J : Type} [Fintype J] (q : Nat)
    (s : J -> Nat) (hs : forall j, 1 <= s j)
    (c : J -> R) (hc : forall j, Ne (algebraMap R K (c j)) 0)
    (eta : (j : J) -> PS G U.val (q + 1) (s j))
    (hd : Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
      (dEK G U K (q + 1) (mixedSum G U K q s c eta))) :
    exists b : (j : J) -> (k : Fin (s j - 1)) -> PS G U.val q (k.val + 1),
    exists z : J -> NS G U.val q,
    exists ell : LSK G K U (q + 1),
      And
        (logToEK G U K (q + 1) ell =
          mixedSum G U K q s c eta - dEK G U K q (mixedPrimitive G U K q s c b))
        (resK G U K q ell = Finset.univ.sum (fun j =>
          SMul.smul (Inv.inv (algebraMap R K (c j))) (genericN G U K q (z j)))) :=
  geometric_mixed_residue G U K C q s hs c hc eta hd

example (C : AdaptedChartOn G U) (f : ESK G K U 0)
    (hd : Membership.mem (LinearMap.range (logToEK G U K 1))
      (dEK G U K 0 f)) :
    Membership.mem (LinearMap.range (logToEK G U K 0)) f :=
  geometric_terminal G U K C f hd

-- The intrinsic logarithmic submodule maps through the actual inclusion.
example (C : AdaptedChartOn G U) (q : Nat)
    (w : LK R K (localChart G U C).P
      (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t q) :
    logToEK G U K q (adaptedChartLKEquiv G U C K q w) =
      adaptedChartEKEquiv G U C K q w.val :=
  adaptedChartEKEquiv_log G U C K q w

-- Logarithmic membership is transported in both directions.
example (C : AdaptedChartOn G U) (q : Nat)
    (w : EK R K (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y q) :
    Membership.mem
        (LK R K (localChart G U C).P
          (Localization.Away (localChart G U C).t)
          (localChart G U C).y (localChart G U C).t q) w <->
      Membership.mem (LinearMap.range (logToEK G U K q))
        (adaptedChartEKEquiv G U C K q w) :=
  adaptedChartEKEquiv_mem_log_iff G U C K q w

-- An integral chart numerator has the prescribed actual generic image.
example (C : AdaptedChartOn G U) (q s : Nat)
    (a : LocalM (localChart G U C) q) :
    poleGeneric G U K q s (chartPoleMap G U C q s a) =
      adaptedChartEKEquiv G U C K q
        (toK R K (localChart G U C).P
          (Localization.Away (localChart G U C).t) (localChart G U C).y q
          (divide R (localChart G U C).P
            (Localization.Away (localChart G U C).t)
            (localChart G U C).y (localChart G U C).t q s a)) :=
  adaptedChart_poleGeneric G U C K q s a

variable (A : FiniteAdaptedAtlas G)

example : AdaptedCover R K (Fin A.card) := geometricAdaptedCover G A K

example : geometricAdaptedCover G A K =
    geometricSheafCover G A.toFiniteAffineCover K := rfl

example : (geometricAdaptedCover G A K).IsAdapted :=
  geometricAdaptedCover_isAdapted G K A

example : (geometricAdaptedCover G A K).MixedDenominatorReduction :=
  geometricAdaptedCover_mixed G K A

example : (geometricAdaptedCover G A K).TerminalRegularity :=
  geometricAdaptedCover_terminal G K A

-- These commands report the kernel axiom closure of each public endpoint.
#check @geometric_mixed_residue
#print axioms geometric_mixed_residue
#check @geometric_terminal
#print axioms geometric_terminal
#check @geometricAdaptedCover
#print axioms geometricAdaptedCover
#check @geometricAdaptedCover_isAdapted
#print axioms geometricAdaptedCover_isAdapted
#check @geometricAdaptedCover_mixed
#print axioms geometricAdaptedCover_mixed
#check @geometricAdaptedCover_terminal
#print axioms geometricAdaptedCover_terminal
#check @inter_good
#print axioms inter_good

#check @poleGeneric
#print axioms poleGeneric
#check @mixedSum
#print axioms mixedSum
#check @mixedPrimitive
#print axioms mixedPrimitive
#check @adaptedChartEEquiv
#print axioms adaptedChartEEquiv
#check @adaptedChartLEquiv
#print axioms adaptedChartLEquiv
#check @adaptedChartEKEquiv
#print axioms adaptedChartEKEquiv
#check @adaptedChartLTensorEquiv
#print axioms adaptedChartLTensorEquiv
#check @adaptedChartLKEquiv
#print axioms adaptedChartLKEquiv
#check @adaptedChartNKMap
#print axioms adaptedChartNKMap
#check @positivePoleBound
#print axioms positivePoleBound

#check @poleGeneric_apply
#print axioms poleGeneric_apply
#check @poleGeneric_eq_genericPole
#print axioms poleGeneric_eq_genericPole
#check @mixedSum_zero
#print axioms mixedSum_zero
#check @mixedPrimitive_zero
#print axioms mixedPrimitive_zero
#check @mixedSum_of_isEmpty
#print axioms mixedSum_of_isEmpty
#check @mixedPrimitive_of_isEmpty
#print axioms mixedPrimitive_of_isEmpty
#check @adaptedChartEKEquiv_tmul
#print axioms adaptedChartEKEquiv_tmul
#check @adaptedChartEKEquiv_toK
#print axioms adaptedChartEKEquiv_toK
#check @adaptedChartLTensorEquiv_tmul
#print axioms adaptedChartLTensorEquiv_tmul
#check @adaptedChartNKMap_tmul
#print axioms adaptedChartNKMap_tmul
#check @adaptedChartNKMap_divToK
#print axioms adaptedChartNKMap_divToK
#check @adaptedChartEKEquiv_d
#print axioms adaptedChartEKEquiv_d
#check @adaptedChartLKEquiv_residue
#print axioms adaptedChartLKEquiv_residue
#check @adaptedChartLKEquiv_residue_coefficient
#print axioms adaptedChartLKEquiv_residue_coefficient
#check @adaptedChartEKEquiv_log
#print axioms adaptedChartEKEquiv_log
#check @adaptedChartEKEquiv_mem_log_iff
#print axioms adaptedChartEKEquiv_mem_log_iff
#check @adaptedChart_poleGeneric
#print axioms adaptedChart_poleGeneric
#check @positivePoleBound_pos
#print axioms positivePoleBound_pos
#check @positivePoleBound_pred
#print axioms positivePoleBound_pred
#check @positivePoleBound_eq
#print axioms positivePoleBound_eq
#check @positivePoleBound_zero
#print axioms positivePoleBound_zero

/-
NEGATIVE CONTRACT CONTROL 1 -- explicit chart binder.

A proposed replacement header

  theorem geometric_mixed_residue {J : Type} [Fintype J] ...

with no explicit (C : AdaptedChartOn G U) is not the required declaration.
The target requires an explicit chart argument even though C is absent
from its conclusion. Merely declaring C among section variables does not
replace this explicit public binder. The example above applies the target
to C. This is a public-signature check, not a claim that every stronger
global statement lacking a chart is mathematically false.

NEGATIVE CONTRACT CONTROL 2 -- summandwise differential hypothesis.

Replacing hd with

  forall j, Membership.mem (LinearMap.range (logToEK G U K (q + 2)))
    (dEK G U K (q + 1)
      (SMul.smul (Inv.inv (algebraMap R K (c j)))
        (poleGeneric G U K (q + 1) (s j) (eta j))))

strengthens the assumption and weakens the requested theorem. The original
hd controls only the full mixed sum; cancellation between its summands is
allowed. The modified theorem cannot discharge the required example from
its original hd. This is a contract failure, not a claim that the stronger
hypothesis is inconsistent.

NEGATIVE CONTRACT CONTROL 3 -- denominator indexed by k instead of k+1.

Replacing

  Inv.inv (algebraMap R K (c j) * ((k.val + 1 : Nat) : K))

by

  Inv.inv (algebraMap R K (c j) * (k.val : K))

changes the required primitive. At k = 0 the replacement denominator is
zero, and its inverse in K is zero. It drops the first primitive term;
it is not the accepted local reduction theorem and cannot be converted
to the requested equation by a spelling or coercion change.
-/


-- Remaining public definitions and named instances.
#check @adaptedChart_fractionFlat
#print axioms adaptedChart_fractionFlat

end Projective.CommonResidue.GeometricSNC
