import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Composition of scalar-changing and relative logarithmic pullbacks

The first map changes the coefficient ring and the second is relative to the
new coefficient ring.  The shared cotangent generator formulas and exterior
pushforward comparison identify their composite, together with its adjoint.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

universe v w x

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {X Y Z : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
  (i : Y ⟶ X) (pY : Y ⟶ Spec (CommRingCat.of S))
  (hp : i ≫ pX = pY ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (C : LabelledCartierBoundary.{0, w} Y) (k : B.J → C.J)
  (hC : ∀ j, (C.component (k j)).val = (B.component j).val.comap i)
  (g : Z ⟶ Y) (pZ : Z ⟶ Spec (CommRingCat.of S)) (hq : g ≫ pY = pZ)
  (D : LabelledCartierBoundary.{0, x} Z) (l : C.J → D.J)
  (hD : ∀ j, (D.component (l j)).val = (C.component j).val.comap g)
  (hpq : (g ≫ i) ≫ pX = pZ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
  (hBD : ∀ j, (D.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))

/-- Exterior logarithmic pushforward composes across a coefficient change. -/
theorem omegaLogMixedPushforward_comp (q : Nat) :
    omegaLogScalarPushforwardTo pX B i pY hp C k hC q ≫
      (Scheme.Modules.pushforward i).map
        (omegaLogPushforwardTo pY C g pZ hq D l hD q) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app (omegaLog pZ D q) =
      omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq D (l ∘ k) hBD q := by
  have hc := logCotangentScalarPushforwardTo_eq_comp pX B i pY C k hC
    g pZ D l hD hpq hBD
    (logCotangentScalarPushforwardTo pX B i pY hp C k hC)
    (logCotangentPushforwardTo pY C g pZ hq D l hD)
    (logCotangentScalarPushforwardTo_d pX B i pY hp C k hC)
    (logCotangentScalarPushforwardTo_dlog_affine pX B i pY hp C k hC)
    (logCotangentPushforwardTo_d pY C g pZ hq D l hD)
    (logCotangentPushforwardTo_dlog_affine pY C g pZ hq D l hD)
  unfold omegaLogScalarPushforwardTo omegaLogPushforwardTo
  exact (sheafExteriorPushforward_comp g i
    (logCotangentScalarPushforwardTo pX B i pY hp C k hC)
    (logCotangentPushforwardTo pY C g pZ hq D l hD) q).symm.trans
      (congrArg (fun m => sheafExteriorPushforward (g ≫ i) m q) hc)

/-- The same composition formula for any pullback maps with these adjoints. -/
theorem omegaLogMixedPullback_comp (q : Nat)
    (m : (Scheme.Modules.pullback i).obj (omegaLog pX B q) ⟶ omegaLog pY C q)
    (n : (Scheme.Modules.pullback g).obj (omegaLog pY C q) ⟶ omegaLog pZ D q)
    (hm : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m =
      omegaLogScalarPushforwardTo pX B i pY hp C k hC q)
    (hn : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ n =
      omegaLogPushforwardTo pY C g pZ hq D l hD q) :
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _
      ((Scheme.Modules.pullbackComp g i).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback g).map m ≫ n) =
      omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq D (l ∘ k) hBD q := by
  refine (logAdjoint_pullbackComp g i (omegaLog pX B q) (omegaLog pY C q)
    (omegaLog pZ D q) m n).trans ?_
  refine (congrArg₂ (fun a b => a ≫ (Scheme.Modules.pushforward i).map b ≫
    (Scheme.Modules.pushforwardComp g i).hom.app (omegaLog pZ D q)) hm hn).trans ?_
  exact omegaLogMixedPushforward_comp pX B i pY hp C k hC g pZ hq D l hD hpq hBD q

/-- An open restriction and boundary transport compose with a scalar-changing pullback. -/
theorem omegaLogMixedPullback_open_transport [IsOpenImmersion g]
    (hq : g ≫ pY = pZ)
    (D : LabelledCartierBoundary.{0, w} Z) (l : C.J → D.J)
    (hD : ∀ j, (D.component (l j)).val = (C.component j).val.comap g)
    (hBD : ∀ j, (D.component ((l ∘ k) j)).val = (B.component j).val.comap (g ≫ i))
    (hDD : flatPullbackBoundary C g = D)
    (hl : HEq (id : C.J → (flatPullbackBoundary C g).J) l)
    (q : Nat)
    (hO : omegaLog (g ≫ pY) (flatPullbackBoundary C g) q = omegaLog pZ D q)
    (m : (Scheme.Modules.pullback i).obj (omegaLog pX B q) ⟶ omegaLog pY C q)
    (hm : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m =
      omegaLogScalarPushforwardTo pX B i pY hp C k hC q) :
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _
      ((Scheme.Modules.pullbackComp g i).inv.app (omegaLog pX B q) ≫
        (Scheme.Modules.pullback g).map m ≫
          (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (omegaLog pY C q) ≫
            (omegaLogRestrictIso pY C g q).hom ≫ eqToHom hO) =
      omegaLogScalarPushforwardTo pX B (g ≫ i) pZ hpq D (l ∘ k) hBD q := by
  let p := omegaLogPushforwardTo pY C g pZ hq D l hD q
  let n := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm p
  have hn :
      (Scheme.Modules.restrictFunctorIsoPullback g).inv.app (omegaLog pY C q) ≫
        (omegaLogRestrictIso pY C g q).hom ≫ eqToHom hO = n := by
    rw [← Category.assoc, ← omegaLogPullbackTo_open]
    exact omegaLogPullbackTo_transport pY C g hq hDD rfl hq id l hl
      (fun _ => rfl) hD q hO
  refine (congrArg
    (fun z : (Scheme.Modules.pullback g).obj (omegaLog pY C q) ⟶ omegaLog pZ D q =>
      (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).homEquiv _ _
        ((Scheme.Modules.pullbackComp g i).inv.app (omegaLog pX B q) ≫
          (Scheme.Modules.pullback g).map m ≫ z)) hn).trans ?_
  exact omegaLogMixedPullback_comp pX B i pY hp C k hC g pZ hq D l hD hpq hBD q
    m n hm (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply p)

/-- Equal target boundaries give the same coefficient-changing map after transport. -/
theorem omegaLogScalarPushforwardTo_boundaryTransport
    {C C' : LabelledCartierBoundary.{0, w} Y} (hCC : C = C')
    (k : B.J → C.J) (k' : B.J → C'.J) (hk : HEq k k')
    (hC : ∀ j, (C.component (k j)).val = (B.component j).val.comap i)
    (hC' : ∀ j, (C'.component (k' j)).val = (B.component j).val.comap i)
    (q : Nat) (hO : omegaLog pY C q = omegaLog pY C' q) :
    omegaLogScalarPushforwardTo pX B i pY hp C k hC q ≫
      (Scheme.Modules.pushforward i).map (eqToHom hO) =
        omegaLogScalarPushforwardTo pX B i pY hp C' k' hC' q := by
  subst hCC
  cases hk
  let phi := omegaLogScalarPushforwardTo pX B i pY hp C k hC q
  change phi ≫ (Scheme.Modules.pushforward i).map (𝟙 (omegaLog pY C q)) = phi
  exact (congrArg (fun f => phi ≫ f)
    ((Scheme.Modules.pushforward i).map_id (omegaLog pY C q))).trans
      (Category.comp_id phi)

end Projective.CommonResidue.GeometricSNC
