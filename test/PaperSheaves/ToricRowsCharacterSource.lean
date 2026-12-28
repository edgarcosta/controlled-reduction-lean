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

open Projective.GeometricCohomology

example (s : Type) [Fintype s] (j : Nat) :
    LinearMap (RingHom.id R) (characterCoefficientModule R s j)
      (SecR pX (characterExteriorSource pX s j) Top.top) :=
  characterSourceGlobalSection pX s j

example (s : Type) [Fintype s] :
    LinearMap (RingHom.id R) (characterCoefficientModule R s 0)
      (SecR pX (characterExteriorSource pX s 0) Top.top) :=
  characterSourceGlobalSection pX s 0

example (s : Type) [Fintype s] (j : Nat) (v : characterCoefficientModule R s j) :
    characterSourceGlobalSection pX s j v =
      coefficientSheafGenerator pX (characterCoefficientModule R s j) v :=
  characterSourceGlobalSection_apply pX s j v

example (s : Type) [Fintype s] (j : Nat) (S : Set.powersetCard s j) :
    characterSourceGlobalSection pX s j (characterCoefficientBasis R s j S) =
      coefficientSheafGenerator pX (characterCoefficientModule R s j)
        ((1 : R) ⊗ₜ[ℤ] characterIntegralExteriorBasis s j S) := by
  rw [characterSourceGlobalSection_apply, characterCoefficientBasis_apply]

example (s : Type) [Fintype s] (j : Nat) (h : Fintype.card s < j)
    (v : characterCoefficientModule R s j) :
    characterSourceGlobalSection pX s j v = 0 := by
  have hz : (𝟙 (characterExteriorSource pX s j)) = 0 :=
    (characterExteriorSource_isZero pX s j h).eq_of_src _ _
  exact congrArg (fun k : characterExteriorSource pX s j ⟶
      characterExteriorSource pX s j =>
    k.val.app (Opposite.op Top.top) (characterSourceGlobalSection pX s j v)) hz

#print axioms characterSourceGlobalSection
#print axioms characterSourceGlobalSection_apply
#print axioms characterCoefficientBasis
#print axioms characterCoefficientBasis_apply
#print axioms characterIntegralExteriorBasis_apply
#print axioms characterExteriorSourceBasisIso
#print axioms characterExteriorSourceBiproductIso
#print axioms characterIndex_isEmpty
#print axioms characterExteriorSource_isZero
