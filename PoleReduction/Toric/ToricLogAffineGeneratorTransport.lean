import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Exterior generators transported to an affine chart

The transport argument keeps the common comparison isomorphisms as parameters.
The premises are their restriction and equality-transport section laws, the
affine generator law, and the two affine-chart composition identities.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology

namespace Projective.ToricLogAffineGeneratorTransport

universe v

private theorem moduleHom_comp_app {X : Scheme} {M N P : X.Modules}
    (a : M ⟶ N) (b : N ⟶ P) (U : X.Opensᵒᵖ) (z : M.val.obj U) :
    (a ≫ b).val.app U z = b.val.app U (a.val.app U z) := rfl

private theorem moduleIso_inv_hom_app {X : Scheme} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opensᵒᵖ) (z : N.val.obj U) :
    e.hom.val.app U (e.inv.val.app U z) = z := by
  have h := congrArg (fun a : N ⟶ N => a.val.app U) e.inv_hom_id
  exact ConcreteCategory.congr_hom h z

set_option backward.isDefEq.respectTransparency true in
/-- The common affine generator law expressed using the top-section isomorphism. -/
theorem affine_top_generator
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
      ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z))
    (q : Nat) (w : Fin q → CommonResidue.LogCotangent R A y) :
    (omegaLog_affine R A B y hy hr q).hom.val.app (op ⊤)
      (sheafExteriorSection
        (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A))) B) q (op ⊤)
        (fun k => (logCotangentAffineIso R A B y hy hr).inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (CommonResidue.LogCotangent R A y))).hom (w k)))) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (CommonResidue.LogForms R A y q))).hom
          (exteriorPower.ιMulti A q w) := by
  simp only [tilde.isoTop_hom]
  convert! (omegaLog_affine_generator R A B y hy hr q ⊤ w) using 1

set_option backward.isDefEq.respectTransparency true in
/-- Transport exterior generators through the common restriction, base-map equality,
and affine comparisons. The section laws are supplied on every open, so the
specialization to the top open takes place with the comparisons still abstract. -/
theorem affineChart_generator_transport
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
    (q : Nat) (w : Fin q → CommonResidue.LogCotangent R A y)
    (r : type_of% (logCotangentRestrictIso pX B j))
    (s : type_of% (omegaLogRestrictIso pX B j q))
    (e : type_of% (eqToIso (congrArg
      (fun p => logCotangentSheaf p (flatPullbackBoundary B j)) hp)))
    (f : type_of% (eqToIso (congrArg
      (fun p => omegaLog p (flatPullbackBoundary B j) q) hp)))
    (hR : ∀ (U : (Spec (CommRingCat.of A)).Opens)
        (v : Fin q → (logCotangentSheaf pX B).val.obj (op (j ''ᵁ U))),
      s.hom.val.app (op U)
        (sheafExteriorSection (logCotangentSheaf pX B) q (op (j ''ᵁ U)) v) =
      sheafExteriorSection (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)) q (op U)
        (fun k => r.hom.val.app (op U) (v k)))
    (hE : ∀ (U : (Spec (CommRingCat.of A)).Opensᵒᵖ)
        (v : Fin q →
          (logCotangentSheaf (j ≫ pX) (flatPullbackBoundary B j)).val.obj U),
      f.hom.val.app U
        (sheafExteriorSection (logCotangentSheaf (j ≫ pX)
          (flatPullbackBoundary B j)) q U v) =
      sheafExteriorSection
        (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (flatPullbackBoundary B j)) q U
        (fun k => e.hom.val.app U (v k)))
    (c : type_of% (logCotangentAffineIso R A (flatPullbackBoundary B j) y hy hr))
    (d : type_of% (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q))
    (h : d.hom.val.app (op ⊤)
      (sheafExteriorSection
        (logCotangentSheaf (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (flatPullbackBoundary B j)) q (op ⊤)
        (fun k => c.inv.val.app (op ⊤)
          ((tilde.isoTop (R := CommRingCat.of A)
            (ModuleCat.of A (CommonResidue.LogCotangent R A y))).hom (w k)))) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (CommonResidue.LogForms R A y q))).hom
          (exteriorPower.ιMulti A q w))
    (cc : type_of% (logCotangentAffineChart pX B A j hp y hy hr))
    (dd : type_of% (omegaLog_affineChart pX B A j hp y hy hr q))
    (hcc : cc = r ≪≫ e ≪≫ c) (hdd : dd = s ≪≫ f ≪≫ d) :
    dd.hom.val.app (op ⊤)
      (sheafExteriorSection (logCotangentSheaf pX B) q
        (op (j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)))
        (fun k => cc.inv.val.app (op ⊤)
            ((tilde.isoTop (R := CommRingCat.of A)
              (ModuleCat.of A (CommonResidue.LogCotangent R A y))).hom (w k)))) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (CommonResidue.LogForms R A y q))).hom
          (exteriorPower.ιMulti A q w) := by
  rw [hcc, hdd]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Iso.trans_hom, Iso.trans_inv, moduleHom_comp_app]
  set_option backward.isDefEq.respectTransparency false in
    rw [hR]
  set_option backward.isDefEq.respectTransparency false in
    simp only [moduleIso_inv_hom_app]
  set_option backward.isDefEq.respectTransparency false in
    rw [hE]
  set_option backward.isDefEq.respectTransparency false in
    simp only [moduleIso_inv_hom_app]
  set_option backward.isDefEq.respectTransparency false in
    convert! h using 1

#print axioms moduleHom_comp_app
#print axioms moduleIso_inv_hom_app
#print axioms affine_top_generator
#print axioms affineChart_generator_transport

end Projective.ToricLogAffineGeneratorTransport
