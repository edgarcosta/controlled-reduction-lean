import PoleReduction.Toric.ToricPoleBound
import PoleReduction.Toric.SmoothFanExistence

noncomputable section

namespace Projective.Toric
open DifferentialForms ToricChart

variable {R : Type} [CommRing R] [hR : IsDomain R]
  (K : Type) [Field K] [Algebra R K] [hFrac : IsFractionRing R K]
  [hFlat : Module.Flat R K] [hCharZero : CharZero K] {n : Nat}
  (f : AddMonoidAlgebra R (Fin (n + 1) -> Int))

include hR hFrac hFlat hCharZero in
theorem toric_boundedRepresentative (hf0 : Not (f = 0)) :
    let F := Classical.choice (FanConstruction.smoothFan_exists R (Fin (n + 1)) f hf0)
    forall (hf : FaceNondegenerate f)
      (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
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
  exact toric_boundedRepresentative_of_smoothFan K f
    (Classical.choice (FanConstruction.smoothFan_exists R (Fin (n + 1)) f hf0))

include hR hFrac hFlat hCharZero in
theorem toric_coordinates (hf0 : Not (f = 0)) :
    let F := Classical.choice (FanConstruction.smoothFan_exists R (Fin (n + 1)) f hf0)
    forall (hf : FaceNondegenerate f)
      (c : F.Cone) (hc : IsUnit (f.coeff (F.vertex c)))
      (p : Nat) [Fact p.Prime] (hunit : forall k : Nat, Not (Dvd.dvd p k) -> IsUnit (k : R))
      (hnp : n + 1 <= p) {beta : Type} [Fintype beta]
      (B : IntegralToricBasis K f beta)
      (g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) (m : Nat)
      (hg : SupportedIn (newtonPolytope f) m g) (i : beta),
      exists a : R, algebraMap R K a = B.basis.repr
        (HSMul.hSMul ((p : K) ^ poleExponent p (n + 1) m) (laurentPoleClass K f g m)) i := by
  exact toric_coordinates_of_smoothFan K f
    (Classical.choice (FanConstruction.smoothFan_exists R (Fin (n + 1)) f hf0))

end Projective.Toric
