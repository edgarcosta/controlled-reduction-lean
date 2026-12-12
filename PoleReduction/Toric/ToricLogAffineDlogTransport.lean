import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Logarithmic generators transported to an affine chart

The comparison is proved with the three chart isomorphisms as parameters.
The local affine logarithmic generator law and the restriction and equality
transport laws can then be supplied without unfolding the isomorphisms.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

namespace Projective.ToricLogAffineDlogTransport

universe v

private theorem moduleHom_comp_app {X : Scheme} {M N P : X.Modules}
    (a : M ⟶ N) (b : N ⟶ P) (U : X.Opensᵒᵖ) (z : M.val.obj U) :
    (a ≫ b).val.app U z = b.val.app U (a.val.app U z) := rfl

set_option backward.isDefEq.respectTransparency true in
/-- The inverse affine comparison sends a boundary logarithmic generator to
its image under restriction to the open chart. -/
theorem affineChart_inv_dlog_transport
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, ((flatPullbackBoundary B j).component
      ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z))
    (r : type_of% (logCotangentRestrictIso pX B j))
    (e : type_of% (eqToIso (congrArg
      (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp)))
    (hR : ∀ (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
        (t : LogFrame (flatPullbackBoundary B j) U.unop),
      r.inv.val.app U (logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U t) =
        logCotangentDlog pX B (op (j ''ᵁ U.unop)) (t.imageOpen B j))
    (hE : ∀ (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
        (t : LogFrame (flatPullbackBoundary B j) U.unop),
      e.inv.val.app U
        (logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (flatPullbackBoundary B j) U t) =
        logCotangentDlog (j ≫ pX) (flatPullbackBoundary B j) U t)
    (c : type_of% (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr))
    (hA : ∀ (a : Fin (Nat.card B.J)),
      c.inv.val.app (op ⊤)
        ((tilde.isoTop (R := CommRingCat.of A)
          (ModuleCat.of A (CommonResidue.LogCotangent R A y))).hom
            (CommonResidue.LogCotangent.dlog R A y a)) =
        logCotangentDlog (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (flatPullbackBoundary B j) (op ⊤)
          (logCotangentAffineFrame A (flatPullbackBoundary B j) y hy hr a))
    (cc : type_of% (logCotangentAffineChart pX B A j hp y hy hr))
    (hcc : cc = r ≪≫ e ≪≫ c) (a : Fin (Nat.card B.J)) :
    cc.inv.val.app (op ⊤)
      ((tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (CommonResidue.LogCotangent R A y))).hom
          (CommonResidue.LogCotangent.dlog R A y a)) =
      logCotangentDlog pX B (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)))
        ((logCotangentAffineFrame A (flatPullbackBoundary B j) y hy hr a).imageOpen B j) := by
  rw [hcc]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Iso.trans_inv, moduleHom_comp_app]
  set_option backward.isDefEq.respectTransparency false in
    rw (config := { transparency := .default }) [hA a, hE, hR]

#print axioms moduleHom_comp_app
#print axioms affineChart_inv_dlog_transport

end Projective.ToricLogAffineDlogTransport
