import PoleReduction.Toric.GeometricRowsSupport.CharacterSource

/-! Tests for the constructed geometric coefficient source only. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Projective.GeometricCohomology.ToricRowsSupport
open scoped TensorProduct

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))

example (V : ModuleCat R) (N : X.Modules) :
    Function.Bijective (fun f : coefficientSheaf pX V ⟶ N =>
      coefficientSheafGenerator pX V ≫ (coefficientSectionsFunctor pX).map f) :=
  coefficientSheaf_generator_bijective pX V N

example (s : Type) [Fintype s] (j : Nat) :
    characterExteriorSource pX s j ≅
      biproduct (fun _ : Set.powersetCard s j =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :=
  characterExteriorSourceBiproductIso pX s j

example (s : Type) [Fintype s] (j : Nat) (S : Set.powersetCard s j) :
    characterCoefficientBasis R s j S = (1 : R) ⊗ₜ[ℤ]
      exteriorPower.ιMulti ℤ j
        (fun a => (Pi.basisFun ℤ s) (characterExteriorIndices s j S a)) := by
  rw [characterCoefficientBasis_apply, characterIntegralExteriorBasis_apply]

example (s : Type) [Fintype s] (j : Nat) (h : Fintype.card s < j) :
    IsZero (characterExteriorSource pX s j) :=
  characterExteriorSource_isZero pX s j h

example : IsZero (characterExteriorSource pX Empty 1) :=
  characterExteriorSource_isZero pX Empty 1 (by decide)

example : characterExteriorSource pX Empty 0 ≅
    biproduct (fun _ : Set.powersetCard Empty 0 =>
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :=
  characterExteriorSourceBiproductIso pX Empty 0
