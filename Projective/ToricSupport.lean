import PoleReduction.DifferentialForms.LaurentCoordinates
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic

/-!
# Finite Newton support for Laurent numerators

The Newton polytope is the real convex hull of the finite exponent support.
Multiplication of Laurent numerators adds their pole stages. In particular,
raising an already bounded pole retains the required Newton support.
-/

noncomputable section
open scoped Pointwise

namespace Projective.Toric

variable {iota R : Type*} [CommRing R]

/-- A signed lattice exponent, viewed in its real vector space. -/
def exponentPoint (u : iota -> Int) : iota -> Real := fun i => (u i : Real)

/-- The actual Newton polytope of a finite Laurent polynomial. -/
def newtonPolytope (f : AddMonoidAlgebra R (iota -> Int)) : Set (iota -> Real) :=
  convexHull Real (exponentPoint '' (f.coeff.support : Set (iota -> Int)))

/-- Every nonzero coefficient lies in the indicated dilation of the polytope. -/
def SupportedIn (Delta : Set (iota -> Real)) (m : Nat)
    (g : AddMonoidAlgebra R (iota -> Int)) : Prop :=
  forall u, Membership.mem g.coeff.support u ->
    Membership.mem (HSMul.hSMul (m : Real) Delta) (exponentPoint u)

/-- Every Laurent polynomial is supported in its own Newton polytope. -/
theorem supportedIn_newtonPolytope (f : AddMonoidAlgebra R (iota -> Int)) :
    SupportedIn (newtonPolytope f) 1 f := by
  intro u hu
  simpa only [Nat.cast_one, one_smul, newtonPolytope] using
    (subset_convexHull Real _ (Set.mem_image_of_mem exponentPoint hu))

/-- Convolution of finite Laurent supports adds their convex dilation bounds. -/
theorem supportedIn_mul {Delta : Set (iota -> Real)} (hDelta : Convex Real Delta)
    {k m : Nat} {f g : AddMonoidAlgebra R (iota -> Int)}
    (hf : SupportedIn Delta k f) (hg : SupportedIn Delta m g) :
    SupportedIn Delta (k + m) (f * g) := by
  classical
  intro v hv
  have hs := AddMonoidAlgebra.support_coeff_mul_subset f g hv
  have hmem (a b : iota -> Int) (ha : Membership.mem f.coeff.support a)
      (hb : Membership.mem g.coeff.support b) (hab : a + b = v) :
      Membership.mem (HSMul.hSMul ((k + m : Nat) : Real) Delta) (exponentPoint v) := by
    subst v
    have he : exponentPoint (a + b) = exponentPoint a + exponentPoint b := by
      funext i
      simp [exponentPoint]
    rw [he, Nat.cast_add, hDelta.add_smul (Nat.cast_nonneg k) (Nat.cast_nonneg m)]
    exact Set.add_mem_add (hf a ha) (hg b hb)
  simp only [Finset.mem_add] at hs
  aesop

/-- Multiplying coefficients by an integral scalar cannot enlarge support. -/
theorem supportedIn_smul {Delta : Set (iota -> Real)} {m : Nat}
    {g : AddMonoidAlgebra R (iota -> Int)} (hg : SupportedIn Delta m g) (c : R) :
    SupportedIn Delta m (HSMul.hSMul c g) := by
  intro u hu
  apply hg u
  exact Finsupp.support_smul (by simpa only [AddMonoidAlgebra.coeff_smul] using hu)

/-- Multiplication by a power of the equation has the expected Newton support. -/
theorem supportedIn_pow_mul {Delta : Set (iota -> Real)} (hDelta : Convex Real Delta)
    {m : Nat} {f g : AddMonoidAlgebra R (iota -> Int)}
    (hf : SupportedIn Delta 1 f) (hg : SupportedIn Delta m g) (k : Nat) :
    SupportedIn Delta (k + m) (f ^ k * g) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
      have h := supportedIn_mul hDelta hf ih
      simpa only [pow_succ, Nat.succ_add, Nat.add_comm 1, mul_left_comm f,
        mul_assoc] using h

/-- A numerator at a smaller pole can be raised to the requested bounded stage. -/
theorem supportedIn_raisePole (f g : AddMonoidAlgebra R (iota -> Int))
    {m N : Nat} (hm : m <= N) (hg : SupportedIn (newtonPolytope f) m g) :
    SupportedIn (newtonPolytope f) N (f ^ (N - m) * g) := by
  have h := supportedIn_pow_mul (convex_convexHull Real _)
    (supportedIn_newtonPolytope f) hg (N - m)
  simpa only [Nat.sub_add_cancel hm, newtonPolytope] using h

end Projective.Toric
