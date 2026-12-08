import PoleReduction.Toric.ToricGeometricRows

/-! Public statements of the toric pole sections, at every pole order. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open Projective Projective.ToricChart

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (m : ℕ) (g : AddMonoidAlgebra R (s → ℤ)) :
    g ∈ F.poleNumerators m ↔ Toric.SupportedIn (Toric.newtonPolytope f) m g :=
  F.mem_poleNumerators_iff m g

example (m : ℕ) :
    SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤ ≃ₗ[R] F.poleNumerators m :=
  F.toric_pole_sections m

example (m : ℕ) (z : SecR F.schemeBase (cartierTwist F.toricTwistData m) ⊤) :
    (F.toric_pole_sections m z).val =
      (F.toric_line_sections (F.newtonSupportData m)
        ((F.poleTwistToNewtonLine m).hom.app ⊤ z)).val :=
  F.toric_pole_sections_eq m z

example (m : ℕ) :
    (F.toric_pole_sections m
      ((cartierTwistSection F.toricTwistData m).val.app (op ⊤)
        (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤)))).val = f ^ m :=
  F.toric_pole_sections_one m

example : SecR F.schemeBase (cartierTwist F.toricTwistData 0) ⊤ ≃ₗ[R] F.poleNumerators 0 :=
  F.toric_pole_sections 0

example :
    (F.toric_pole_sections 0
      ((cartierTwistSection F.toricTwistData 0).val.app (op ⊤)
        (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤)))).val = 1 := by
  rw [F.toric_pole_sections_one 0, pow_zero]
