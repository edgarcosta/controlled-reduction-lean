import PoleReduction.Projective.ProjectiveGeometricRestriction

noncomputable section

open CategoryTheory AlgebraicGeometry
open Projective Projective.Hypersurface Projective.GeometricCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

section ExactEndpoint

variable (p : Nat) [Fact p.Prime]
  (k : Type) [Field k] [Finite k] [CharP k p]
  (n : Nat) (hn : 1 ≤ n) (d : Nat) (hd : 2 ≤ d)
  (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
  [hSmooth : AlgebraicGeometry.Smooth (divisorToBase (WittVector p k) n f hf)]

include hn hd hf hSmooth

example :
    (deRhamPullback
      (pY := toBase (FractionRing (WittVector p k)) n)
      (pX := complementToBase (FractionRing (WittVector p k)) n
        (MvPolynomial.map
          (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f))
      (complementOpen (FractionRing (WittVector p k)) n
        (MvPolynomial.map
          (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f)).ι
      rfl n :
        HdR (toBase (FractionRing (WittVector p k)) n) n →ₗ[FractionRing (WittVector p k)]
          HdR (complementToBase (FractionRing (WittVector p k)) n
            (MvPolynomial.map
              (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f)) n) = 0 :=
  projective_middle_restriction p k n hn d hd f hf

end ExactEndpoint

section ResidueCharacteristicTwo

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable (k : Type) [Field k] [Finite k] [CharP k 2]

-- Here the residue characteristic divides the equation degree and equals the dimension.
example (f : Coordinates (WittVector 2 k) 2) (hf : f.IsHomogeneous 2)
    [AlgebraicGeometry.Smooth (divisorToBase (WittVector 2 k) 2 f hf)] :
    deRhamPullback
      (pY := toBase (FractionRing (WittVector 2 k)) 2)
      (pX := complementToBase (FractionRing (WittVector 2 k)) 2
        (MvPolynomial.map
          (algebraMap (WittVector 2 k) (FractionRing (WittVector 2 k))) f))
      (complementOpen (FractionRing (WittVector 2 k)) 2
        (MvPolynomial.map
          (algebraMap (WittVector 2 k) (FractionRing (WittVector 2 k))) f)).ι
      rfl 2 = 0 :=
  projective_middle_restriction 2 k 2 (by decide) 2 (by decide) f hf

end ResidueCharacteristicTwo

section DimensionOne

variable (p : Nat) [Fact p.Prime]
  (k : Type) [Field k] [Finite k] [CharP k p]

example (f : Coordinates (WittVector p k) 1) (hf : f.IsHomogeneous 2)
    [AlgebraicGeometry.Smooth (divisorToBase (WittVector p k) 1 f hf)] :
    deRhamPullback
      (pY := toBase (FractionRing (WittVector p k)) 1)
      (pX := complementToBase (FractionRing (WittVector p k)) 1
        (MvPolynomial.map
          (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f))
      (complementOpen (FractionRing (WittVector p k)) 1
        (MvPolynomial.map
          (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f)).ι
      rfl 1 = 0 :=
  projective_middle_restriction p k 1 (by decide) 2 (by decide) f hf

end DimensionOne

section ZeroEquation

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] [CharZero K]
  [IsDomain R] [IsFractionRing R K] (n q : Nat)

-- The positive-degree pullback theorem also applies when the equation is zero.
example :
    deRhamPullback
      (pY := toBase K (n + 1))
      (pX := complementToBase K (n + 1)
        (MvPolynomial.map (algebraMap R K) (0 : Coordinates R (n + 1))))
      (complementOpen K (n + 1)
        (MvPolynomial.map (algebraMap R K) (0 : Coordinates R (n + 1)))).ι
      rfl (q + 1) = 0 :=
  projective_restriction_succ_eq_zero R K n 0
    (MvPolynomial.isHomogeneous_zero (σ := Fin ((n + 1) + 1)) (R := R) 2)
    (by decide : 0 < 2) q

end ZeroEquation

section PositiveDegreeBoundaryMap

variable (R K : Type) [CommRing R] [Field K] [Algebra R K] [CharZero K]
  [IsDomain R] [IsFractionRing R K] (n q : Nat)
  {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d) (hd : 0 < d)

example :
    HomologicalComplex.homologyMap
      (tensorAmbientComplementMap R K (n + 1) f hf 0) (q + 1) = 0 :=
  tensorAmbientComplementMap_homology_succ_eq_zero R K n f hf hd q

end PositiveDegreeBoundaryMap

#print axioms Projective.GeometricCohomology.tensorAmbientComplementMap_homology_succ_eq_zero
#print axioms Projective.GeometricCohomology.projective_restriction_succ_eq_zero
#print axioms Projective.GeometricCohomology.projective_middle_restriction
