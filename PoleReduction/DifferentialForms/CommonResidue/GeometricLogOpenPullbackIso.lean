import PoleReduction.DifferentialForms.CommonResidue.GeometricLogPushforwardComposition

/-!
# A logarithmic pullback followed by an open restriction

This packages the native pullback composition, restriction, and equality
isomorphisms under a common definition. Its adjoint is the existing logarithmic
pushforward along the composite scheme map.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

universe v w

/-- The native open restriction of an already constructed logarithmic pullback. -/
def omegaLogOpenPullbackIso {S : Type} [CommRing S] {X Y Z : Scheme}
    (i : Y ⟶ X) (g : Z ⟶ Y) [IsOpenImmersion g]
    (pY : Y ⟶ Spec (CommRingCat.of S)) (C : LabelledCartierBoundary.{0, w} Y)
    (pZ : Z ⟶ Spec (CommRingCat.of S)) (D : LabelledCartierBoundary.{0, w} Z)
    (q : Nat) (F : X.Modules)
    (e : (Scheme.Modules.pullback i).obj F ≅ omegaLog pY C q)
    (hO : omegaLog (g ≫ pY) (flatPullbackBoundary C g) q = omegaLog pZ D q) :
    (Scheme.Modules.pullback (g ≫ i)).obj F ≅ omegaLog pZ D q :=
  Iso.trans ((Scheme.Modules.pullbackComp g i).app F).symm
    (Iso.trans ((Scheme.Modules.pullback g).mapIso e)
      (Iso.trans ((Scheme.Modules.restrictFunctorIsoPullback g).app _).symm
        (Iso.trans (omegaLogRestrictIso pY C g q) (eqToIso hO))))

set_option backward.isDefEq.respectTransparency true in
/-- The packaged native isomorphism has the prescribed coefficient-changing adjoint. -/
theorem omegaLogOpenPullbackIso_adjoint {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {X Y Z : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (i : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of S))
    (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (C : LabelledCartierBoundary.{0, w} Y) (k : B.J → C.J)
    (hC : ∀ j, (C.component (k j)).val = (B.component j).val.comap i)
    (g : Z ⟶ Y) [IsOpenImmersion g]
    (pZ : Z ⟶ Spec (CommRingCat.of S)) (hq : g ≫ pY = pZ)
    (D : LabelledCartierBoundary.{0, w} Z) (l : C.J → D.J)
    (hD : ∀ j, (D.component (l j)).val = (C.component j).val.comap g)
    (hpq : (g ≫ i) ≫ pX = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hBD : ∀ j, (D.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (hDD : flatPullbackBoundary C g = D)
    (hl : HEq (id : C.J → (flatPullbackBoundary C g).J) l)
    (q : Nat)
    (hO : omegaLog (g ≫ pY) (flatPullbackBoundary C g) q = omegaLog pZ D q)
    (e : (Scheme.Modules.pullback i).obj (omegaLog pX B q) ≅ omegaLog pY C q)
    (hm : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ e.hom =
      omegaLogScalarPushforwardTo pX B i pY hp C k hC q) :
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _
      (omegaLogOpenPullbackIso i g pY C pZ D q (omegaLog pX B q) e hO).hom =
        omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq D (l ∘ k) hBD q := by
  subst hDD
  subst hq
  cases hl
  have ht := omegaLogMixedPullback_open_transport pX B i pY hp C k hC g
    (g ≫ pY) hpq rfl (flatPullbackBoundary C g) id (fun _ => rfl) hBD rfl
    (HEq.refl _) q rfl e.hom hm
  simpa only [omegaLogOpenPullbackIso, eqToIso_refl, Iso.trans_refl,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
    eqToHom_refl, Category.comp_id] using ht

/-- The adjoint inverse of the actual composite logarithmic map is invertible. -/
theorem omegaLogOpenPullback_isIso {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {X Y Z : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (i : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of S))
    (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (C : LabelledCartierBoundary.{0, w} Y) (k : B.J → C.J)
    (hC : ∀ j, (C.component (k j)).val = (B.component j).val.comap i)
    (g : Z ⟶ Y) [IsOpenImmersion g]
    (pZ : Z ⟶ Spec (CommRingCat.of S)) (hq : g ≫ pY = pZ)
    (D : LabelledCartierBoundary.{0, w} Z) (l : C.J → D.J)
    (hD : ∀ j, (D.component (l j)).val = (C.component j).val.comap g)
    (hpq : (g ≫ i) ≫ pX = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hBD : ∀ j, (D.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (hDD : flatPullbackBoundary C g = D)
    (hl : HEq (id : C.J → (flatPullbackBoundary C g).J) l)
    (q : Nat)
    (hO : omegaLog (g ≫ pY) (flatPullbackBoundary C g) q = omegaLog pZ D q)
    (e : (Scheme.Modules.pullback i).obj (omegaLog pX B q) ≅ omegaLog pY C q)
    (hm : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ e.hom =
      omegaLogScalarPushforwardTo pX B i pY hp C k hC q) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _).symm
      (omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq D (l ∘ k) hBD q)) := by
  let E := omegaLogOpenPullbackIso i g pY C pZ D q (omegaLog pX B q) e hO
  let adj := (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv
    (omegaLog pX B q) (omegaLog pZ D q)
  have ha := omegaLogOpenPullbackIso_adjoint pX B i pY hp C k hC g pZ hq D l hD
    hpq hBD hDD hl q hO e hm
  have he : adj.symm (omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq D (l ∘ k) hBD q) =
      E.hom :=
    (congrArg adj.symm ha.symm).trans (adj.symm_apply_apply E.hom)
  exact he.symm ▸ (inferInstance : IsIso E.hom)

end Projective.CommonResidue.GeometricSNC
