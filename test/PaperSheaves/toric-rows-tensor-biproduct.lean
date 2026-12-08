import PoleReduction.Toric.GeometricRowsSupport.TensorBiproduct

/-! Tests for the generic finite-free tensor component only. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.GeometricCohomology
open Projective.GeometricCohomology.ToricRowsSupport

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Scheme}

example (I : Type) [Fintype I] (N : X.Modules) :
    sheafTensor (⨁ fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) N ≅
      ⨁ (fun _ : I => N) :=
  sheafTensorFiniteFreeIso I N

example (N : X.Modules) :
    IsZero (sheafTensor (rowFreeSheaf (X := X) Empty) N) := by
  have hz : IsZero (⨁ fun _ : Empty => N) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← biproduct.total]
    simp
  exact hz.of_iso (sheafTensorFiniteFreeIso Empty N)

example (I : Type) [Fintype I] (N : X.Modules) (i : I)
    (U : X.Opensᵒᵖ) (n : N.val.obj U) :
    (sheafTensorFiniteFreeIso I N).inv.val.app U
        ((biproduct.ι (fun _ : I => N) i).val.app U n) =
      sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I i U) n :=
  sheafTensorFiniteFreeIso_inv_injection I N i U n
