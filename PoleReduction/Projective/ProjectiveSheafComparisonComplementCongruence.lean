import PoleReduction.Projective.ProjectiveSheafComparison

/-!
# Congruence for de Rham cohomology of projective complements

The complement scheme and its structural morphism both depend on the equation.
This congruence rule lets the simplifier first rewrite the equation and then
rebuild those dependent arguments, including when using `simp only`.
-/

namespace Projective.GeometricCohomology

open CategoryTheory AlgebraicGeometry
open Projective Projective.Hypersurface

@[congr] theorem projectiveComplementHdR_congr
    (R : Type) [CommRing R] (n m : Nat) {f g : Coordinates R n} (h : f = g) :
    HdR (complementToBase R n f) m = HdR (complementToBase R n g) m := by
  cases h
  rfl

end Projective.GeometricCohomology
