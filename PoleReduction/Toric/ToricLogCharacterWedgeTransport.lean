import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Character families in the common affine exterior presentation

The generator law is used before a family of characters is substituted into
the affine comparison, keeping the section maps as parameters.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.CommonResidue

namespace Projective.ToricLogCharacterWedgeTransport

universe v

/-- A family of degree-one comparison identities gives its exterior generator
identity, including the empty family. -/
theorem wedge_family
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (A : Type) [CommRing A] [alg : Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ X) [hj : IsOpenImmersion j]
    (y : Fin (Nat.card B.J) → A) (q : Nat)
    (φ : (tilde (R := CommRingCat.of A) (ModuleCat.of A (LogCotangent R A y))).val.obj
      (op ⊤) ⟶ ((logCotangentSheaf pX B).restrict j).val.obj (op ⊤))
    (ψ : ((omegaLog pX B q).restrict j).val.obj (op ⊤) ⟶
      (tilde (R := CommRingCat.of A) (ModuleCat.of A (LogForms R A y q))).val.obj (op ⊤))
    (h : ∀ w : Fin q → LogCotangent R A y,
      ψ (sheafExteriorSection (logCotangentSheaf pX B) q
        (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)))
        (fun k => φ ((tilde.isoTop (R := CommRingCat.of A)
          (ModuleCat.of A (LogCotangent R A y))).hom (w k)))) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom (exteriorPower.ιMulti A q w))
    {K : Type} (χ : K → LogCotangent R A y)
    (σ : K → (logCotangentSheaf pX B).val.obj
      (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens))))
    (hχ : ∀ a, φ ((tilde.isoTop (R := CommRingCat.of A)
      (ModuleCat.of A (LogCotangent R A y))).hom (χ a)) = σ a)
    (u : Fin q → K) (z : ((omegaLog pX B q).restrict j).val.obj (op ⊤))
    (hz : z = sheafExteriorSection (logCotangentSheaf pX B) q
      (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens))) (fun k => σ (u k))) :
    ψ z = (tilde.isoTop (R := CommRingCat.of A)
      (ModuleCat.of A (LogForms R A y q))).hom
        (exteriorPower.ιMulti A q (fun k => χ (u k))) := by
  rw [hz]
  have hh := h (fun k => χ (u k))
  simpa only [hχ] using hh

/-- Transport the forward top-section presentation with its exterior generator
formed while the scalar and module instances are still abstract. -/
theorem tilde_isoTop_logForms_generator_hom_apply_heq
    (R A : Type) [rR : CommRing R] [rA : CommRing A] [alg : Algebra R A]
    {I : Type} (y : I → A) (q : Nat) (N : ModuleCat A)
    (hN : N = ModuleCat.of A (LogForms R A y q))
    (z : N) (w : Fin q → LogCotangent R A y)
    (hz : HEq z (exteriorPower.ιMulti A q w)) :
    HEq ((tilde.isoTop (R := CommRingCat.of A) N).hom z)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom (exteriorPower.ιMulti A q w)) := by
  cases hN
  cases hz
  rfl

#print axioms wedge_family
#print axioms tilde_isoTop_logForms_generator_hom_apply_heq

end Projective.ToricLogCharacterWedgeTransport
