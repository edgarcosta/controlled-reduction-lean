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
