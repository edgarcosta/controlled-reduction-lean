import Mathlib.LinearAlgebra.DFinsupp

/-!
# Pointwise inverse laws for projective chart comparisons

These opaque laws keep cancellation of a chart equivalence separate from the
large expressions defining its sheaf-section modules. The `DFinsupp` import
ensures that their statements use the same linear-equivalence coercion as the
projective comparison module.
-/

namespace Projective.GeometricCohomology.ComparisonEvaluation

variable {R : Type*} [Semiring R]
  {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

theorem leftInverse (e : M ≃ₗ[R] N) (x : M) : e.symm (e x) = x :=
  e.left_inv x

theorem rightInverse (e : M ≃ₗ[R] N) (y : N) : e (e.symm y) = y :=
  e.right_inv y

end Projective.GeometricCohomology.ComparisonEvaluation
