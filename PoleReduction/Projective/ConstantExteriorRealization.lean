import PoleReduction.DifferentialForms.ExteriorBaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior realization of vectors with base-ring coefficients

A family of vectors over a coefficient algebra defines a base-linear map
from the exterior powers of a free base-ring module. This construction
retains the literal images of arbitrary wedges and differences of basis
vectors, so no coefficient expansion is assumed in later comparisons.
-/

noncomputable section
open scoped BigOperators

namespace Projective.DifferentialForms

universe u v w z
variable (R : Type u) (A : Type v) (M : Type w)
  [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {sigma : Type z} [Finite sigma] [LinearOrder sigma]

/-- The alternating realization of free vectors with base-ring coefficients. -/
def constantExteriorAlternating (v : sigma → M) (q : Nat) :
    (sigma → R) [⋀^Fin q]→ₗ[R] (⋀[A]^q M) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti A q (M := M)).toMultilinearMap.restrictScalars R).compLinearMap
      (fun _ => (Pi.basisFun R sigma).constr R v)
  map_eq_zero_of_eq' _ _ _ h hij :=
    (exteriorPower.ιMulti A q).map_eq_zero_of_eq _
      (congrArg ((Pi.basisFun R sigma).constr R v) h) hij

/-- Realize a free base-ring exterior form in the exterior module of a coefficient algebra. -/
def constantExteriorRealization (v : sigma → M) (q : Nat) :
    ⋀[R]^q (sigma → R) →ₗ[R] ⋀[A]^q M :=
  exteriorPower.alternatingMapLinearEquiv
    (constantExteriorAlternating R A M v q)

omit [LinearOrder sigma] in
/-- The exterior realization preserves the actual alternating generator. -/
theorem constantExteriorRealization_ιMulti (v : sigma → M) (q : Nat)
    (w : Fin q → sigma → R) :
    constantExteriorRealization R A M v q (exteriorPower.ιMulti R q w) =
      exteriorPower.ιMulti A q (fun k => (Pi.basisFun R sigma).constr R v (w k)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- Each ordered free exterior basis vector has its literal target wedge. -/
theorem constantExteriorRealization_basis (v : sigma → M) (q : Nat)
    (s : Set.powersetCard sigma q) :
    constantExteriorRealization R A M v q ((Pi.basisFun R sigma).exteriorPower q s) =
      exteriorPower.ιMulti A q (fun k => v (Set.powersetCard.ofFinEmbEquiv.symm s k)) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    constantExteriorRealization_ιMulti]
  congr 1
  exact funext fun k => Module.Basis.constr_basis _ _ _ _

omit [LinearOrder sigma] in
/-- Wedges of basis differences retain their literal vector differences. -/
theorem constantExteriorRealization_sub_anchor (v : sigma → M) (q : Nat)
    (i : sigma) (w : Fin q → sigma) :
    constantExteriorRealization R A M v q
      (exteriorPower.ιMulti R q (fun k => Pi.basisFun R sigma (w k) - Pi.basisFun R sigma i)) =
        exteriorPower.ιMulti A q (fun k => v (w k) - v i) := by
  rw [constantExteriorRealization_ιMulti]
  congr 1
  funext k
  rw [map_sub, Module.Basis.constr_basis, Module.Basis.constr_basis]

end Projective.DifferentialForms
