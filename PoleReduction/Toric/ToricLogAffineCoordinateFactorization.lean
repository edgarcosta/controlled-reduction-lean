import PoleReduction.Toric.ToricLogAffineGlobalTransport
import PoleReduction.Toric.ToricLogOverlapGlobalTransport

/-!
# Affine coordinates for a factored logarithmic comparison

The common affine coordinate law is proved before specializing the scheme,
ring, and boundary. A subsequent module map may then be applied by naturality.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Projective.GeometricCohomology Projective.CommonResidue

namespace Projective.ToricLogAffineCoordinateFactorization

universe v

private theorem affineSections_hom
    (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (B : LabelledCartierBoundary.{0, v} (Spec (CommRingCat.of A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, (B.component ((Finite.equivFin B.J).symm a)).val.ideal
      ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z))
    (q : Nat)
    (z : (omegaLog (Spec.map (CommRingCat.ofHom (algebraMap R A))) B q).val.obj (op ⊤)) :
    (omegaLog_affine R A B y hy hr q).hom.val.app (op ⊤) z =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom
          (omegaLogAffineSections R A B y hy hr q z) := by
  let K := ModuleCat.of A (LogForms R A y q)
  let e := tilde.isoTop (R := CommRingCat.of A) K
  let a := (omegaLog_affine R A B y hy hr q).hom.val.app (op ⊤) z
  have h : e.hom (e.inv a) = a := e.toLinearEquiv.apply_symm_apply a
  exact h.symm

private theorem normalized_open
    {R : Type} [CommRing R] {X Y : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (j : Y ⟶ X) [IsOpenImmersion j]
    (pY : Y ⟶ Spec (CommRingCat.of R)) (hp : j ≫ pX = pY) (q : Nat) :
    omegaLogPushforwardTo pX B j pY hp (flatPullbackBoundary B j) id (fun _ => rfl) q =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app (omegaLog pX B q) ≫
          (omegaLogRestrictIso pX B j q).hom ≫
            eqToHom (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp)) := by
  subst hp
  simp only [eqToHom_refl, Category.comp_id]
  exact omegaLogPushforwardTo_open pX B j q


private theorem affineChart_global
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
    (q : Nat) (m : (omegaLog pX B q).val.obj (op ⊤)) :
    (omegaLog_affineChart pX B A j hp y hy hr q).hom.val.app (op ⊤)
      ((omegaLog pX B q).val.map
        (homOfLE (le_top : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op m) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (LogForms R A y q))).hom
          (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q
            ((omegaLogPushforwardTo pX B j
              (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
              (flatPullbackBoundary B j) id (fun _ => rfl) q).val.app (op ⊤) m)) := by
  set_option backward.isDefEq.respectTransparency true in
    exact Projective.ToricLogAffineGlobalTransport.affineChart_global_transport
      pX B A j hp y hy hr q m
      (omegaLog_affineChart pX B A j hp y hy hr q)
      (omegaLogRestrictIso pX B j q)
      (eqToIso (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
      (eqToIso.hom (congrArg (fun p => omegaLog p (flatPullbackBoundary B j) q) hp))
      (omegaLog_affine R A (flatPullbackBoundary B j) y hy hr q) rfl
      (omegaLogPushforwardTo pX B j
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
        (flatPullbackBoundary B j) id (fun _ => rfl) q)
      (normalized_open (R := R) (X := X)
        (Y := Spec (CommRingCat.of A)) pX B j
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp q)
      (affineSections_hom R A (flatPullbackBoundary B j) y hy hr q)

/-- A morphism factoring through the common affine logarithmic presentation
sends a global form to its prescribed affine module coordinates. -/
theorem factorization_global
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, ((flatPullbackBoundary B j).component
      ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z)) (q : Nat)
    {N : ModuleCat A}
    (e : (omegaLog pX B q).restrict j ≅ tilde (R := CommRingCat.of A) N)
    (k : ModuleCat.of A (LogForms R A y q) ⟶ N)
    (he : e.hom = (omegaLog_affineChart pX B A j hp y hy hr q).hom ≫
      tilde.map (R := CommRingCat.of A) k)
    (m : (omegaLog pX B q).val.obj (op ⊤)) (v : N)
    (hv : k
      (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q
        ((omegaLogPushforwardTo pX B j
          (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
          (flatPullbackBoundary B j) id (fun _ => rfl) q).val.app (op ⊤) m)) = v) :
    e.hom.val.app (op ⊤)
      ((omegaLog pX B q).val.map
        (homOfLE (le_top : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op m) =
      (tilde.isoTop (R := CommRingCat.of A) N).hom v := by
  exact ToricLogOverlapGlobalTransport.coordinates_logForms_of_factorization
    R A y q (P := (omegaLog pX B q).restrict j) (N := N) e
    (omegaLog_affineChart pX B A j hp y hy hr q).hom k he
    ((omegaLog pX B q).val.map
      (homOfLE (le_top : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op m)
    (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q
      ((omegaLogPushforwardTo pX B j
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
        (flatPullbackBoundary B j) id (fun _ => rfl) q).val.app (op ⊤) m)) v
    (affineChart_global pX B A j hp y hy hr q m) hv

/-- The affine coordinate law also applies to any explicitly identified
representative of the restricted global section. -/
theorem factorization_global_of_restriction
    {R : Type} [CommRing R] {X : Scheme}
    (pX : X ⟶ Spec (CommRingCat.of R)) (B : LabelledCartierBoundary.{0, v} X)
    (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hp : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (y : Fin (Nat.card B.J) → A)
    (hy : ∀ a, ((flatPullbackBoundary B j).component
      ((Finite.equivFin B.J).symm a)).val.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv (y a)})
    (hr : ∀ a, Function.Injective (fun z => y a * z)) (q : Nat)
    {N : ModuleCat A}
    (e : (omegaLog pX B q).restrict j ≅ tilde (R := CommRingCat.of A) N)
    (k : ModuleCat.of A (LogForms R A y q) ⟶ N)
    (he : e.hom = (omegaLog_affineChart pX B A j hp y hy hr q).hom ≫
      tilde.map (R := CommRingCat.of A) k)
    (m : (omegaLog pX B q).val.obj (op ⊤))
    (z : ((omegaLog pX B q).restrict j).val.obj (op ⊤))
    (hz : z = (omegaLog pX B q).val.map
      (homOfLE (le_top : j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op m)
    (v : N)
    (hv : k
      (omegaLogAffineSections R A (flatPullbackBoundary B j) y hy hr q
        ((omegaLogPushforwardTo pX B j
          (Spec.map (CommRingCat.ofHom (algebraMap R A))) hp
          (flatPullbackBoundary B j) id (fun _ => rfl) q).val.app (op ⊤) m)) = v) :
    e.hom.val.app (op ⊤) z =
      (tilde.isoTop (R := CommRingCat.of A) N).hom v := by
  exact (congrArg (e.hom.val.app (op ⊤)) hz).trans
    (factorization_global pX B A j hp y hy hr q e k he m v hv)

#print axioms normalized_open
#print axioms affineSections_hom
#print axioms affineChart_global
#print axioms factorization_global
#print axioms factorization_global_of_restriction

end Projective.ToricLogAffineCoordinateFactorization
