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

set_option backward.isDefEq.respectTransparency false in
example :
    (F.toric_pole_sections 0
      ((cartierTwistSection F.toricTwistData 0).val.app (op ⊤)
        (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤)))).val = 1 := by
  rw [F.toric_pole_sections_one 0, pow_zero]


/-! The pinned public interfaces and all boundary cases of the row construction. -/

open CategoryTheory.Limits
open scoped Pointwise

attribute [local instance] Abelian.hasFiniteBiproducts

local instance (X : Scheme) (U : X.Opens) :
    CommRing ((SheafOfModules.unit X.ringCatSheaf).val.obj (op U)) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

example (m : Nat) :
    LinearEquiv (RingHom.id R)
      (SecR F.schemeBase (cartierTwist F.toricTwistData m) Top.top)
      (AddMonoidAlgebra.supported R R
        {u : s -> Int | Membership.mem
          (HSMul.hSMul (m : Real) (Toric.newtonPolytope f)) (Toric.exponentPoint u)}) :=
  F.toric_pole_sections m

example (m : Nat) :
    ((F.toric_pole_sections m)
        ((cartierTwistSection F.toricTwistData m).val.app (Opposite.op Top.top) 1) :
      AddMonoidAlgebra R (s -> Int)) = f ^ m :=
  F.toric_pole_sections_one m

example (m : Nat)
    (sigma : SecR F.schemeBase (cartierTwist F.toricTwistData m) Top.top) :
    algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        ((F.toric_pole_sections m sigma : AddMonoidAlgebra R (s -> Int))) =
      algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f) (f ^ m) *
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
          ((F.torusComplement.appIso Top.top).hom
            ((F.poleTwistTorusFrame m).hom.val.app
              (Opposite.op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
              ((cartierTwist F.toricTwistData m).val.map
                (homOfLE le_top).op sigma))) :=
  F.toric_pole_sections_torusComplement m sigma

example (sigma : SecR F.schemeBase (cartierTwist F.toricTwistData 0) Top.top) :
    algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        ((F.toric_pole_sections 0 sigma : AddMonoidAlgebra R (s -> Int))) =
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplement.appIso Top.top).hom
          ((F.poleTwistTorusFrame 0).hom.val.app
            (Opposite.op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
            ((cartierTwist F.toricTwistData 0).val.map
              (homOfLE le_top).op sigma))) := by
  simpa only [pow_zero, map_one, one_mul] using
    F.toric_pole_sections_torusComplement 0 sigma

example (j m : Nat) :
    CategoryTheory.Iso
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData m))
      (biproduct (fun _ : Set.powersetCard s j =>
        F.lineSheaf (F.newtonSupportData m))) :=
  F.toricLogTwistBiproductIso j m

example (j : Nat) :
    sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData 0) ≅
      biproduct (fun _ : Set.powersetCard s j => F.lineSheaf (F.newtonSupportData 0)) :=
  F.toricLogTwistBiproductIso j 0

example (m : Nat) :
    sheafTensor (omegaLog F.schemeBase F.toricLogBoundary 0)
        (cartierTwist F.toricTwistData m) ≅
      biproduct (fun _ : Set.powersetCard s 0 => F.lineSheaf (F.newtonSupportData m)) :=
  F.toricLogTwistBiproductIso 0 m

example (j : Nat) :
    sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData j) ≅
      biproduct (fun _ : Set.powersetCard s j => F.lineSheaf (F.newtonSupportData j)) :=
  F.toricLogTwistBiproductIso j j

example :
    sheafTensor (omegaLog F.schemeBase F.toricLogBoundary 0)
        (cartierTwist F.toricTwistData 0) ≅
      biproduct (fun _ : Set.powersetCard s 0 => F.lineSheaf (F.newtonSupportData 0)) :=
  F.toricLogTwistBiproductIso 0 0

example (j m : Nat) (h : Fintype.card s < j) :
    IsZero (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
      (cartierTwist F.toricTwistData m)) :=
  F.toricLogTwist_isZero j m h

example (j m : Nat) (h : Fintype.card s < j) :
    IsZero (biproduct (fun _ : Set.powersetCard s j =>
      F.lineSheaf (F.newtonSupportData m))) :=
  (F.toricLogTwist_isZero j m h).of_iso (F.toricLogTwistBiproductIso j m).symm

example (j : Nat) (h : Fintype.card s < j) :
    IsZero (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
      (cartierTwist F.toricTwistData 0)) :=
  F.toricLogTwist_isZero j 0 h

example (j : Nat) (h : Fintype.card s < j) :
    IsZero (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
      (cartierTwist F.toricTwistData j)) :=
  F.toricLogTwist_isZero j j h

example (j : Nat) (S : Set.powersetCard s j) :
    (omegaLog F.schemeBase F.toricLogBoundary j).val.obj (Opposite.op Top.top) :=
  F.toricLogWedge j S

example (j : Nat) (S : Set.powersetCard s j) :
    F.toricLogWedge j S =
      F.characterGlobalWedge j (fun a => (Pi.basisFun ℤ s)
        (ToricRowsSupport.characterExteriorIndices s j S a)) := rfl

example (S : Set.powersetCard s 0) :
    (omegaLog_zero F.schemeBase F.toricLogBoundary).hom.val.app (op Top.top)
      (F.toricLogWedge 0 S) =
        (1 : F.schemeGlueData.glued.presheaf.obj (op Top.top)) :=
  F.toricLogWedge_zero S

example (j m : Nat)
    (S : Set.powersetCard s j) (U : Opposite F.schemeGlueData.glued.Opens)
    (l : (F.lineSheaf (F.newtonSupportData m)).val.obj U) :
    (F.toricLogTwistBiproductIso j m).inv.val.app U
        ((biproduct.ι (fun _ : Set.powersetCard s j =>
          F.lineSheaf (F.newtonSupportData m)) S).val.app U l) =
      sheafTensorSection (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData m) U
        ((omegaLog F.schemeBase F.toricLogBoundary j).val.map (homOfLE le_top).op
          (F.toricLogWedge j S))
        ((F.poleTwistToNewtonLine m).inv.val.app U l) :=
  F.toricLogTwistBiproductIso_inv_injection j m S U l

example (j : Nat)
    (S : Set.powersetCard s j) (U : Opposite F.schemeGlueData.glued.Opens)
    (l : (F.lineSheaf (F.newtonSupportData 0)).val.obj U) :
    (F.toricLogTwistBiproductIso j 0).inv.val.app U
        ((biproduct.ι (fun _ : Set.powersetCard s j =>
          F.lineSheaf (F.newtonSupportData 0)) S).val.app U l) =
      sheafTensorSection (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData 0) U
        ((omegaLog F.schemeBase F.toricLogBoundary j).val.map (homOfLE le_top).op
          (F.toricLogWedge j S))
        ((F.poleTwistToNewtonLine 0).inv.val.app U l) :=
  F.toricLogTwistBiproductIso_inv_injection j 0 S U l

example (m : Nat)
    (S : Set.powersetCard s 0) (U : Opposite F.schemeGlueData.glued.Opens)
    (l : (F.lineSheaf (F.newtonSupportData m)).val.obj U) :
    (F.toricLogTwistBiproductIso 0 m).inv.val.app U
        ((biproduct.ι (fun _ : Set.powersetCard s 0 =>
          F.lineSheaf (F.newtonSupportData m)) S).val.app U l) =
      sheafTensorSection (omegaLog F.schemeBase F.toricLogBoundary 0)
        (cartierTwist F.toricTwistData m) U
        ((omegaLog F.schemeBase F.toricLogBoundary 0).val.map (homOfLE le_top).op
          (F.toricLogWedge 0 S))
        ((F.poleTwistToNewtonLine m).inv.val.app U l) :=
  F.toricLogTwistBiproductIso_inv_injection 0 m S U l

example (j : Nat)
    (S : Set.powersetCard s j) (U : Opposite F.schemeGlueData.glued.Opens)
    (l : (F.lineSheaf (F.newtonSupportData j)).val.obj U) :
    (F.toricLogTwistBiproductIso j j).inv.val.app U
        ((biproduct.ι (fun _ : Set.powersetCard s j =>
          F.lineSheaf (F.newtonSupportData j)) S).val.app U l) =
      sheafTensorSection (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData j) U
        ((omegaLog F.schemeBase F.toricLogBoundary j).val.map (homOfLE le_top).op
          (F.toricLogWedge j S))
        ((F.poleTwistToNewtonLine j).inv.val.app U l) :=
  F.toricLogTwistBiproductIso_inv_injection j j S U l

example (j r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary j)
        (cartierTwist F.toricTwistData j))) r) :=
  F.toric_bounded_row_vanishing j r hr

example (r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary 0)
        (cartierTwist F.toricTwistData 0))) r) :=
  F.toric_bounded_row_vanishing 0 r hr

example {Q : Finset (s -> Int)} (a : F.CartierSupportData Q) (c : F.Cone)
    (z : SecR F.schemeBase (F.lineSheaf a) Top.top) :
    algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        ((F.toric_line_sections a z).val) =
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection a c).app F.torusComplementOpen.val
            ((F.lineSheaf a).val.map (homOfLE le_top).op z))) *
      algebraMap (AddMonoidAlgebra R (s -> Int)) (Localization.Away f)
        (AddMonoidAlgebra.single (a.q c) 1) :=
  F.geometricRows_line_sections_torusComplement a c z

#print axioms SmoothFan.toric_pole_sections
#print axioms SmoothFan.toric_pole_sections_one
#print axioms SmoothFan.toric_pole_sections_torusComplement
#print axioms SmoothFan.toricLogTwistBiproductIso
#print axioms SmoothFan.toricLogTwist_isZero
#print axioms SmoothFan.toricLogWedge
#print axioms SmoothFan.toricLogWedge_zero
#print axioms SmoothFan.toricLogTwistBiproductIso_inv_injection
#print axioms SmoothFan.toric_bounded_row_vanishing
#print axioms SmoothFan.geometricRows_line_sections_torusComplement
