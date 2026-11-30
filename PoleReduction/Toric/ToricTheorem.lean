import PoleReduction.Toric.ToricPoleBound
import PoleReduction.Toric.NewtonVertices

noncomputable section

namespace Projective.Toric
open DifferentialForms ToricChart

variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : Nat}
  (f : AddMonoidAlgebra R (Fin (n + 1) -> Int))

include hR hFrac hFlat hCharZero in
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
