import PoleReduction.DifferentialForms.SheafLogForms

/-!
# Global sections in an affine logarithmic presentation

The restriction and affine comparisons remain parameters while their
component identities are combined. This avoids expanding the concrete
geometric constructions when the theorem is specialized.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.CommonResidue

namespace Projective.ToricLogAffineGlobalTransport

universe v

private theorem moduleHom_comp_app {X : Scheme} {M N P : X.Modules}
    (a : M ⟶ N) (b : N ⟶ P) (U : X.Opensᵒᵖ) (z : M.val.obj U) :
    (a ≫ b).val.app U z = b.val.app U (a.val.app U z) := rfl

private theorem restrictAdjunction_section
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ j ⁻¹ᵁ U)
    (m : M.val.obj (op U)) :
    b.val.app (op V)
        (M.val.map (homOfLE ((j.image_mono h).trans (j.image_preimage_le U))).op m) =
      N.val.map (homOfLE h).op
        (((Scheme.Modules.restrictAdjunction j).homEquiv _ _ b).val.app (op U) m) := by
  change b.val.app (op V)
      (M.val.map (homOfLE ((j.image_mono h).trans (j.image_preimage_le U))).op m) =
    N.val.map (homOfLE h).op
      (b.val.app (op (j ⁻¹ᵁ U))
        (M.val.map (homOfLE (j.image_preimage_le U)).op m))
  rw [← PresheafOfModules.naturality_apply b.val (homOfLE h).op]
  change b.val.app (op V)
      (M.val.map (homOfLE ((j.image_mono h).trans (j.image_preimage_le U))).op m) =
    b.val.app (op V)
      (M.val.map (j.opensFunctor.map (homOfLE h)).op
        (M.val.map (homOfLE (j.image_preimage_le U)).op m))
  congr 1
  rw [← PresheafOfModules.map_comp_apply]
  congr 1

private theorem restrictAdjunction_eq_pullback
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N) :
    (Scheme.Modules.restrictAdjunction j).homEquiv M N b =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b) := by
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  let a := e.inv.app M ≫ b
  have h : (Scheme.Modules.restrictAdjunction j).homEquiv M N (e.hom.app M ≫ a) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N a := by
    rw [Adjunction.homEquiv_naturality_right]
    rw [show (Scheme.Modules.restrictAdjunction j).homEquiv M
        ((Scheme.Modules.pullback j).obj M) (e.hom.app M) =
        (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M from
      Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _]
    rfl
  have hc : e.hom.app M ≫ a = b := Iso.hom_inv_id_app_assoc e M b
  exact (congrArg ((Scheme.Modules.restrictAdjunction j).homEquiv M N) hc).symm.trans h

private theorem restrictPullback_global
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (U : Y.Opens) (m : M.val.obj (op ⊤)) :
    b.val.app (op U)
        (M.val.map (homOfLE (le_top : j ''ᵁ U ≤ ⊤)).op m) =
      N.val.map (homOfLE (le_top : U ≤ ⊤)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
          ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b)).val.app (op ⊤) m) := by
  have h := restrictAdjunction_section j M N b ⊤ U
    (by intro x hx; trivial) m
  rw [restrictAdjunction_eq_pullback] at h
  exact h

private theorem restrictPullback_top_of_adjoint
    {X Y : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (N : Y.Modules) (b : M.restrict j ⟶ N)
    (g : M ⟶ (Scheme.Modules.pushforward j).obj N)
    (hg : g = (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv M N
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ b))
    (m : M.val.obj (op ⊤)) :
    b.val.app (op ⊤)
        (M.val.map (homOfLE (le_top : j ''ᵁ (⊤ : Y.Opens) ≤ ⊤)).op m) =
      g.val.app (op ⊤) m := by
  have h := restrictPullback_global j M N b ⊤ m
  rw [← hg] at h
  have hi : (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op =
      𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
  rw [hi, PresheafOfModules.map_id] at h
  exact h

set_option backward.isDefEq.respectTransparency true in
/-- Combine a normalized intrinsic pullback with the independent common affine
coordinate law. The equality comparison stays abstract, with its canonical
forward projection supplied separately. -/
theorem affineChart_global_transport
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
    (q : Nat) (m : (omegaLog pX B q).val.obj (op ⊤))
    (e : type_of% (omegaLog_affineChart pX B A j hp y hy hr q))
    (a : type_of% (omegaLogRestrictIso pX B j q))
    (b : type_of% (eqToIso (congrArg
      (fun p => omegaLog p (flatPullbackBoundary B j) q) hp)))
    (hb : b.hom = eqToHom (congrArg
      (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
    (c : type_of% (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q))
    (he : e = a ≪≫ b ≪≫ c)
    (g : type_of% (omegaLogPushforwardTo pX B j
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
      (flatPullbackBoundary B j) id (fun _ => rfl) q))
    (hg : g = (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv
      (omegaLog pX B q)
      (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) (flatPullbackBoundary B j) q)
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omegaLog pX B q) ≫
        a.hom ≫ eqToHom (congrArg
          (fun p => omegaLog p (flatPullbackBoundary B j) q) hp)))
    (hc : ∀ z :
      (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (flatPullbackBoundary B j) q).val.obj (op ⊤),
      c.hom.val.app (op ⊤) z =
        (tilde.isoTop (R := CommRingCat.of A)
          (ModuleCat.of A
            (LogForms R A (I := Fin (Nat.card (flatPullbackBoundary B j).J)) y q))).hom
            (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q z)) :
    e.hom.val.app (op ⊤)
      ((omegaLog pX B q).val.map
        (homOfLE (le_top : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op m) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom
          (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q
            (g.val.app (op ⊤) m)) := by
  rw [he]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Iso.trans_hom]
  set_option backward.isDefEq.respectTransparency false in
    rw [← Category.assoc, moduleHom_comp_app]
  have hg' : g = (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv
      (omegaLog pX B q)
      (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) (flatPullbackBoundary B j) q)
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omegaLog pX B q) ≫
        a.hom ≫ b.hom) := by
    rw [hb]
    exact hg
  have ht := restrictPullback_top_of_adjoint j (omegaLog pX B q)
    (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) (flatPullbackBoundary B j) q)
    (a.hom ≫ b.hom) g hg' m
  set_option backward.isDefEq.respectTransparency false in
    rw [ht]
  set_option backward.isDefEq.respectTransparency false in
    exact hc _

#print axioms moduleHom_comp_app
#print axioms restrictAdjunction_section
#print axioms restrictAdjunction_eq_pullback
#print axioms restrictPullback_global
#print axioms restrictPullback_top_of_adjoint
#print axioms affineChart_global_transport

end Projective.ToricLogAffineGlobalTransport
