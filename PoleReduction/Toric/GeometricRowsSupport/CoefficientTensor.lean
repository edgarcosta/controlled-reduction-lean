import PoleReduction.Toric.GeometricRowsSupport.TensorBiproduct
import PoleReduction.Toric.GeometricRowsSupport.CharacterSource

/-!
# Tensor rows for the constructed character coefficient source

These results concern the pullback-of-tilde coefficient sheaf. They do not
identify that sheaf with intrinsic logarithmic differentials.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Projective.GeometricCohomology.ToricRowsSupport

variable {R : Type} [CommRing R] {X : Scheme}

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Tensoring the constructed character coefficient source with an arbitrary
actual module sheaf gives a finite biproduct of that sheaf. -/
def characterExteriorTensorBiproductIso
    (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : X.Modules) :
    sheafTensor (characterExteriorSource pX s j) N ≅
      ⨁ (fun _ : Set.powersetCard s j => N) :=
  rowTensorIso (characterExteriorSourceBiproductIso pX s j) (Iso.refl N) ≪≫
    sheafTensorFiniteFreeIso (Set.powersetCard s j) N

/-- The basis section obtained from the constructed coefficient-source
biproduct isomorphism. No logarithmic character interpretation is asserted. -/
def characterBasisSection
    (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (S : Set.powersetCard s j) (U : X.Opensᵒᵖ) :
    (characterExteriorSource pX s j).val.obj U :=
  (characterExteriorSourceBiproductIso pX s j).inv.val.app U
    (rowFreeBasisSection (Set.powersetCard s j) S U)

theorem characterExteriorTensorBiproductIso_inv_injection
    (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : X.Modules) (S : Set.powersetCard s j)
    (U : X.Opensᵒᵖ) (n : N.val.obj U) :
    (characterExteriorTensorBiproductIso pX s j N).inv.val.app U
      ((biproduct.ι (fun _ : Set.powersetCard s j => N) S).val.app U n) =
        sheafTensorSection (characterExteriorSource pX s j) N U
          (characterBasisSection pX s j S U) n := by
  change (sheafTensorMap (characterExteriorSourceBiproductIso pX s j).inv
      (𝟙 N)).val.app U
    ((sheafTensorFiniteFreeIso (Set.powersetCard s j) N).inv.val.app U
      ((biproduct.ι (fun _ : Set.powersetCard s j => N) S).val.app U n)) = _
  rw [sheafTensorFiniteFreeIso_inv_injection, rowTensorMap_section]
  rfl

theorem characterBasisSection_restrict
    (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (S : Set.powersetCard s j) {U V : X.Opensᵒᵖ}
    (h : U ⟶ V) :
    (characterExteriorSource pX s j).val.map h
      (characterBasisSection pX s j S U) =
        characterBasisSection pX s j S V := by
  unfold characterBasisSection
  rw [← PresheafOfModules.naturality_apply, rowFreeBasisSection_restrict]

theorem characterExteriorTensor_isZero
    (pX : X ⟶ Spec (CommRingCat.of R)) (s : Type) [Fintype s]
    (j : Nat) (N : X.Modules) (h : Fintype.card s < j) :
    IsZero (sheafTensor (characterExteriorSource pX s j) N) := by
  classical
  let := characterIndex_isEmpty s j h
  have hz : IsZero (⨁ (fun _ : Set.powersetCard s j => N)) := by
    rw [IsZero.iff_id_eq_zero, ← biproduct.total]
    simp
  exact hz.of_iso (characterExteriorTensorBiproductIso pX s j N)

end Projective.GeometricCohomology.ToricRowsSupport
