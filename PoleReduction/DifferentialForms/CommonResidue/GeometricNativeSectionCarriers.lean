import PoleReduction.DifferentialForms.CommonResidue.GeometricLogMorphisms

/-!
Canonical addition across the native section carrier and its restriction of scalars.
The operation is exactly the native sheaf addition; this declaration is used locally
when elaborating mixed section aliases at the project's instance-search depth.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

@[instance_reducible]
def nativeSectionHAdd {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n) (F : G.X.Modules) (W : G.X.Opens) :
    HAdd (F.val.obj (op W)) (Sec G F W) (F.val.obj (op W)) :=
  inferInstanceAs (HAdd (F.val.obj (op W)) (F.val.obj (op W)) (F.val.obj (op W)))

@[instance_reducible]
def sectionNativeHAdd {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n) (F : G.X.Modules) (W : G.X.Opens) :
    HAdd (Sec G F W) (F.val.obj (op W)) (Sec G F W) :=
  inferInstanceAs (HAdd (Sec G F W) (Sec G F W) (Sec G F W))

end Projective.CommonResidue.GeometricSNC
