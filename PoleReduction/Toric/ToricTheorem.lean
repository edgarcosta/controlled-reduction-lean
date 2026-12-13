import PoleReduction.Toric.ToricPoleBound
import PoleReduction.Toric.NewtonVertices

/-!
# Toric pole reduction and integral coordinates

For a nonzero face-nondegenerate Laurent polynomial with unit vertex coefficients,
a smooth fan gives bounded representatives modulo exact forms. For prime `p`, the
pole exponent clears denominators if integers prime to `p` are units. In an integral
toric basis, the scaled coordinates are integral if the torus dimension is at most `p`.
-/

noncomputable section

namespace Projective.Toric
open DifferentialForms ToricChart

variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : Nat}
  (f : AddMonoidAlgebra R (Fin (n + 1) -> Int))

include hR hFrac hFlat hCharZero in
/-- For prime `p` and a domain `R` with characteristic-zero fraction field `K`, assume `f` is
nonzero, face-nondegenerate, has unit vertex coefficients, and integers prime to `p` are units.
Then `p ^ poleExponent p (n + 1) m` times the pole form of a numerator over `R`
supported in `m` times the Newton polytope has a representative modulo exact forms.
Its numerator also has coefficients in `R` and is supported in `(n + 1)` times that polytope. -/
theorem toric_boundedRepresentative (hf0 : Not (f = 0)) :
    forall (hf : FaceNondegenerate f)
      (hvertices : forall v, Membership.mem f.coeff.support v ->
        Membership.mem ((newtonPolytope f).extremePoints Real) (exponentPoint v) ->
        IsUnit (f.coeff v))
      (p : Nat) [Fact p.Prime] (hunit : forall k : Nat, Not (Dvd.dvd p k) -> IsUnit (k : R))
      (g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) (m : Nat)
      (hg : SupportedIn (newtonPolytope f) m g),
      exists h : AddMonoidAlgebra R (Fin (n + 1) -> Int),
        And (SupportedIn (newtonPolytope f) (n + 1) h)
        (exists xi : Forms K (LaurentComplementPresentation R K f) n,
          HSMul.hSMul ((p : K) ^ poleExponent p (n + 1) m) (laurentPoleForm R K f g m) =
            laurentPoleForm R K f h (n + 1) +
              exteriorDerivative K (LaurentComplementPresentation R K f)
                (CHK.torusDenominator K (presentationEquation R K f)) n xi) := by
  intro hf hvertices
  let F := Classical.choice (FanConstruction.smoothFan_exists R (Fin (n + 1)) f hf0)
  let c := (F.complete 0).choose
  exact toric_boundedRepresentative_of_smoothFan K f F hf c
    (hvertices (F.vertex c) (F.vertex_mem c) (F.vertex_mem_extremePoints c))

include hR hFrac hFlat hCharZero in
/-- Under the hypotheses of `toric_boundedRepresentative`, if `n + 1 <= p`, all
coordinates of a scaled pole class in the supplied `IntegralToricBasis` come from `R`.
The scaling factor is `p ^ poleExponent p (n + 1) m` for a numerator supported in
`m` times the Newton polytope. -/
theorem toric_coordinates (hf0 : Not (f = 0)) :
    forall (hf : FaceNondegenerate f)
      (hvertices : forall v, Membership.mem f.coeff.support v ->
        Membership.mem ((newtonPolytope f).extremePoints Real) (exponentPoint v) ->
        IsUnit (f.coeff v))
      (p : Nat) [Fact p.Prime] (hunit : forall k : Nat, Not (Dvd.dvd p k) -> IsUnit (k : R))
      (hnp : n + 1 <= p) {beta : Type} [Fintype beta]
      (B : IntegralToricBasis K f beta)
      (g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) (m : Nat)
      (hg : SupportedIn (newtonPolytope f) m g) (i : beta),
      exists a : R, algebraMap R K a = B.basis.repr
        (HSMul.hSMul ((p : K) ^ poleExponent p (n + 1) m) (laurentPoleClass K f g m)) i := by
  intro hf hvertices
  let F := Classical.choice (FanConstruction.smoothFan_exists R (Fin (n + 1)) f hf0)
  let c := (F.complete 0).choose
  exact toric_coordinates_of_smoothFan K f F hf c
    (hvertices (F.vertex c) (F.vertex_mem c) (F.vertex_mem_extremePoints c))

end Projective.Toric
