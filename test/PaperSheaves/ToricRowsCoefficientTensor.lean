import PoleReduction.Toric.GeometricRowsSupport.CoefficientTensor

/-! Tests for the generic supporting constructions only. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open Projective.GeometricCohomology.ToricRowsSupport
open scoped TensorProduct

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R] {X : Scheme}

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) (j : Nat) :
    characterExteriorSource pX s j =
      (Scheme.Modules.pullback pX).obj
        (tilde (R := CommRingCat.of R)
          (ModuleCat.of R (R ⊗[ℤ] (⋀[ℤ]^j (s → ℤ))))) := rfl

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : X.Modules) :
    sheafTensor (characterExteriorSource pX s j) N ≅
      ⨁ (fun _ : Set.powersetCard s j => N) :=
  characterExteriorTensorBiproductIso pX s j N

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : X.Modules) (h : Fintype.card s < j) :
    IsZero (sheafTensor (characterExteriorSource pX s j) N) :=
  characterExteriorTensor_isZero pX s j N h

example (pX : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules) :
    sheafTensor (characterExteriorSource pX Empty 0) N ≅
      ⨁ (fun _ : Set.powersetCard Empty 0 => N) :=
  characterExteriorTensorBiproductIso pX Empty 0 N

example (pX : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules) :
    IsZero (sheafTensor (characterExteriorSource pX Empty 1) N) :=
  characterExteriorTensor_isZero pX Empty 1 N (by decide)

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : X.Modules) (S : Set.powersetCard s j)
    (U : X.Opensᵒᵖ) (n : N.val.obj U) :
    (characterExteriorTensorBiproductIso pX s j N).inv.val.app U
      ((biproduct.ι (fun _ : Set.powersetCard s j => N) S).val.app U n) =
        sheafTensorSection (characterExteriorSource pX s j) N U
          (characterBasisSection pX s j S U) n :=
  characterExteriorTensorBiproductIso_inv_injection pX s j N S U n

example (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (s : Type) [Fintype s]
    (j : Nat) (S : Set.powersetCard s j) (U : Opposite X.Opens) :
    characterBasisSection pX s j S U =
      (characterExteriorSource pX s j).val.map (homOfLE le_top).op
        (characterSourceGlobalSection pX s j (characterCoefficientBasis R s j S)) :=
  characterBasisSection_eq_restrict pX s j S U

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (S : Set.powersetCard s 0) (U : X.Opensᵒᵖ) :
    characterBasisSection pX s 0 S U =
      (characterExteriorSource pX s 0).val.map (homOfLE le_top).op
        (characterSourceGlobalSection pX s 0 (characterCoefficientBasis R s 0 S)) :=
  characterBasisSection_eq_restrict pX s 0 S U

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j m : Nat) (N : Nat → X.Modules) :
    sheafTensor (characterExteriorSource pX s j) (N m) ≅
      ⨁ (fun _ : Set.powersetCard s j => N m) :=
  characterExteriorTensorBiproductIso pX s j (N m)

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : Nat → X.Modules) :
    sheafTensor (characterExteriorSource pX s j) (N 0) ≅
      ⨁ (fun _ : Set.powersetCard s j => N 0) :=
  characterExteriorTensorBiproductIso pX s j (N 0)

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (m : Nat) (N : Nat → X.Modules) :
    sheafTensor (characterExteriorSource pX s 0) (N m) ≅
      ⨁ (fun _ : Set.powersetCard s 0 => N m) :=
  characterExteriorTensorBiproductIso pX s 0 (N m)

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : Nat → X.Modules) :
    sheafTensor (characterExteriorSource pX s j) (N j) ≅
      ⨁ (fun _ : Set.powersetCard s j => N j) :=
  characterExteriorTensorBiproductIso pX s j (N j)

example (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j m : Nat) (N : Nat → X.Modules) (h : Fintype.card s < j) :
    IsZero (sheafTensor (characterExteriorSource pX s j) (N m)) :=
  characterExteriorTensor_isZero pX s j (N m) h

#print axioms characterBasisSection_eq_restrict
#print axioms characterBasisSection
#print axioms characterBasisSection_restrict
#print axioms characterExteriorTensorBiproductIso
#print axioms characterExteriorTensorBiproductIso_inv_injection
#print axioms characterExteriorTensor_isZero
