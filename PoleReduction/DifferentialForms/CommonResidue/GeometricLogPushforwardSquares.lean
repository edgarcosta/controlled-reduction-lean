import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Transport and squares for native logarithmic pushforwards

The maps below retain the native scheme pushforward, including its equality
transport and composition isomorphism.  Exterior powers preserve the resulting
commuting squares.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

universe v w

/-- A coefficient-changing cotangent pushforward respects equality of scheme maps. -/
theorem nativeLogCotangentScalarPushforward_eqToHom
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
    (B : LabelledCartierBoundary.{0, v} X) (pY : Y ⟶ Spec (CommRingCat.of S))
    (C : LabelledCartierBoundary.{0, w} Y) (k : B.J → C.J)
    {i i' : Y ⟶ X} (h : i = i')
    (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hp' : i' ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hC : ∀ j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : ∀ j, (C.component (k j)).val = (B.component j).val.comap i') :
    logCotangentScalarPushforwardTo pX B i pY hp C k hC ≫
      eqToHom (congrArg (fun f => (Scheme.Modules.pushforward f).obj
        (logCotangentSheaf pY C)) h) =
      logCotangentScalarPushforwardTo pX B i' pY hp' C k hC' := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]

/-- Exterior pushforward respects the equality transport of the scheme map. -/
theorem nativeExteriorPushforward_eqToHom {X Y : Scheme} {i i' : Y ⟶ X}
    (h : i = i') {F : X.Modules} {H : Y.Modules}
    (m : F ⟶ (Scheme.Modules.pushforward i).obj H) (q : Nat) :
    sheafExteriorPushforward i m q ≫
      eqToHom (congrArg (fun f => (Scheme.Modules.pushforward f).obj
        (sheafExterior H q)) h) =
      sheafExteriorPushforward i'
        (m ≫ eqToHom (congrArg (fun f => (Scheme.Modules.pushforward f).obj H) h)) q := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]

/-- A native pushforward square induces its corresponding square of exterior powers. -/
theorem nativeExteriorPushforward_square {X Y Z W : Scheme}
    (i : Y ⟶ X) (g : W ⟶ Y) (j : W ⟶ Z) (f : Z ⟶ X)
    (h : g ≫ i = j ≫ f)
    {M : X.Modules} {N : Y.Modules} {P : Z.Modules} {Q : W.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward i).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj Q)
    (c : M ⟶ (Scheme.Modules.pushforward f).obj P)
    (d : P ⟶ (Scheme.Modules.pushforward j).obj Q)
    (hs : a ≫ (Scheme.Modules.pushforward i).map b ≫
        (Scheme.Modules.pushforwardComp g i).hom.app Q ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj Q) h) =
      c ≫ (Scheme.Modules.pushforward f).map d ≫
        (Scheme.Modules.pushforwardComp j f).hom.app Q)
    (q : Nat) :
    sheafExteriorPushforward i a q ≫
      (Scheme.Modules.pushforward i).map (sheafExteriorPushforward g b q) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (sheafExterior Q q) ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj
            (sheafExterior Q q)) h) ≫
            (Scheme.Modules.pushforwardComp j f).inv.app (sheafExterior Q q) =
      sheafExteriorPushforward f c q ≫
        (Scheme.Modules.pushforward f).map (sheafExteriorPushforward j d q) := by
  have hleft := congrArg
    (fun m => m ≫ eqToHom (congrArg
      (fun k => (Scheme.Modules.pushforward k).obj (sheafExterior Q q)) h))
    (sheafExteriorPushforward_comp g i a b q).symm
  have htransport := nativeExteriorPushforward_eqToHom h
    (a ≫ (Scheme.Modules.pushforward i).map b ≫
      (Scheme.Modules.pushforwardComp g i).hom.app Q) q
  have hs' :
      (a ≫ (Scheme.Modules.pushforward i).map b ≫
        (Scheme.Modules.pushforwardComp g i).hom.app Q) ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj Q) h) =
        c ≫ (Scheme.Modules.pushforward f).map d ≫
          (Scheme.Modules.pushforwardComp j f).hom.app Q := by
    simpa only [Category.assoc] using hs
  have hmiddle := congrArg (fun m => sheafExteriorPushforward (j ≫ f) m q) hs'
  have hall := hleft.trans (htransport.trans
    (hmiddle.trans (sheafExteriorPushforward_comp j f c d q)))
  let e := (Scheme.Modules.pushforwardComp j f).app (sheafExterior Q q)
  have hall' :
      (sheafExteriorPushforward i a q ≫
        (Scheme.Modules.pushforward i).map (sheafExteriorPushforward g b q) ≫
          (Scheme.Modules.pushforwardComp g i).hom.app (sheafExterior Q q)) ≫
        eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj
          (sheafExterior Q q)) h) =
      (sheafExteriorPushforward f c q ≫
        (Scheme.Modules.pushforward f).map (sheafExteriorPushforward j d q)) ≫ e.hom :=
    hall.trans (Category.assoc _ _ _).symm
  have hout := (e.comp_inv_eq).2 hall'
  exact ((Category.assoc _ _ _).trans
    (congrArg (fun z => sheafExteriorPushforward i a q ≫ z)
      (Category.assoc _ _ _))).symm.trans hout

end Projective.CommonResidue.GeometricSNC
