import Mathlib.AlgebraicGeometry.Modules.Tilde
import PoleReduction.DifferentialForms.CommonResidue.LogCotangent

/-!
# Evaluating an affine sheaf factorization on global sections

The sheaf morphisms and their coordinate maps remain abstract while the
composition law and naturality of the affine top-section presentation are used.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace Projective.ToricLogOverlapGlobalTransport

/-- A factorization through a tilde sheaf respects specified global coordinates. -/
theorem coordinates_of_factorization
    {A : Type} [CommRing A]
    {P : (Spec (CommRingCat.of A)).Modules} {M N : ModuleCat A}
    (e : P ≅ tilde (R := CommRingCat.of A) N)
    (a : P ⟶ tilde (R := CommRingCat.of A) M) (k : M ⟶ N)
    (he : e.hom = a ≫ tilde.map (R := CommRingCat.of A) k)
    (z : P.val.obj (op ⊤)) (w : M) (v : N)
    (ha : a.val.app (op ⊤) z = (tilde.isoTop (R := CommRingCat.of A) M).hom w)
    (hv : k w = v) :
    e.hom.val.app (op ⊤) z = (tilde.isoTop (R := CommRingCat.of A) N).hom v := by
  have h0 := congrArg
    (fun f : P ⟶ tilde (R := CommRingCat.of A) N => f.val.app (op ⊤) z) he
  have h1 : (a ≫ tilde.map (R := CommRingCat.of A) k).val.app (op ⊤) z =
      (tilde.map (R := CommRingCat.of A) k).val.app (op ⊤) (a.val.app (op ⊤) z) := rfl
  have h2 := congrArg ((tilde.map (R := CommRingCat.of A) k).val.app (op ⊤)) ha
  have h3 := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (R := CommRingCat.of A) k ⊤) w
  have h4 := congrArg ((tilde.isoTop (R := CommRingCat.of A) N).hom) hv
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

#print axioms coordinates_of_factorization

/-- The same coordinate identity with the common logarithmic module constructed
before specializing the coefficient ring and the boundary labels. -/
theorem coordinates_logForms_of_factorization
    (R A : Type) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {I : Type} (y : I → A) (q : Nat)
    {P : (Spec (CommRingCat.of A)).Modules} {N : ModuleCat A}
    (e : P ≅ tilde (R := CommRingCat.of A) N)
    (a : P ⟶ tilde (R := CommRingCat.of A)
      (ModuleCat.of A (CommonResidue.LogForms R A y q)))
    (k : ModuleCat.of A (CommonResidue.LogForms R A y q) ⟶ N)
    (he : e.hom = a ≫ tilde.map (R := CommRingCat.of A) k)
    (z : P.val.obj (op ⊤)) (w : CommonResidue.LogForms R A y q) (v : N)
    (ha : a.val.app (op ⊤) z =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (CommonResidue.LogForms R A y q))).hom w)
    (hv : k w = v) :
    e.hom.val.app (op ⊤) z = (tilde.isoTop (R := CommRingCat.of A) N).hom v := by
  exact coordinates_of_factorization (A := A) (P := P)
    (M := ModuleCat.of A (CommonResidue.LogForms R A y q)) (N := N)
    e a k he z w v ha hv

#print axioms coordinates_logForms_of_factorization

end Projective.ToricLogOverlapGlobalTransport
