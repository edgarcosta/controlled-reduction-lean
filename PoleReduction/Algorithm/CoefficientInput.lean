import Mathlib.Data.Fintype.OfMap
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finsupp.Defs
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Ordered coefficient input and Teichmuller lifts

The field enumeration is supplied as input. Lifting each coefficient preserves
its residue and the finite monomial support, for ordinary or Laurent exponents.
-/

universe u v

namespace Projective.VerifiedAlgorithm

/-- A finite field with a specified enumeration, ordered by its `Fin` indices. -/
structure CoefficientInput where
  p : Nat
  a : Nat
  [prime : Fact p.Prime]
  degree_pos : 0 < a
  k : Type u
  [field : Field k]
  [charP : CharP k p]
  enumeration : Equiv (Fin (p ^ a)) k

attribute [instance] CoefficientInput.prime CoefficientInput.field CoefficientInput.charP

instance (C : CoefficientInput) : Fintype C.k :=
  Fintype.ofEquiv (Fin (C.p ^ C.a)) C.enumeration

theorem CoefficientInput.card (C : CoefficientInput) : Nat.card C.k = C.p ^ C.a := by
  simpa using Nat.card_congr C.enumeration.symm

/-- Lift a finite coefficient family by the multiplicative Teichmuller map.
The index type can be ordinary monomials or signed Laurent exponents. -/
noncomputable def coefficientLift (C : CoefficientInput) {M : Type v}
    (f : Finsupp M C.k) : Finsupp M (WittVector C.p C.k) :=
  f.mapRange (WittVector.teichmuller C.p) (WittVector.teichmuller_zero C.p)

theorem coefficientLift_residue (C : CoefficientInput) {M : Type v}
    (f : Finsupp M C.k) :
    (forall m, WittVector.constantCoeff (coefficientLift C f m) = f m) /\
      (coefficientLift C f).support = f.support := by
  refine And.intro (fun _ => WittVector.teichmuller_coeff_zero C.p (f _)) ?_
  exact Finsupp.support_mapRange_of_injective (WittVector.teichmuller_zero C.p) f
    (fun _ _ h => congrArg WittVector.constantCoeff h)

end Projective.VerifiedAlgorithm
