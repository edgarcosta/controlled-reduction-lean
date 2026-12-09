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

example (I : Type) [Fintype I] (N : X.Modules) (i : I)
    (U : X.Opensᵒᵖ) (a : (rowFreeSheaf (X := X) I).val.obj U) (n : N.val.obj U) :
    (biproduct.π (fun _ : I => N) i).val.app U
        ((sheafTensorFiniteFreeIso I N).hom.val.app U
          (sheafTensorSection (rowFreeSheaf I) N U a n)) =
      (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        i).val.app U a • n :=
  sheafTensorFiniteFreeIso_hom_section I N i U a n

example (I : Type) [Fintype I] (N : X.Modules) (i : I)
    {U V : X.Opensᵒᵖ} (h : U ⟶ V) (n : N.val.obj U) :
    (sheafTensor (rowFreeSheaf I) N).val.map h
        ((sheafTensorFiniteFreeIso I N).inv.val.app U
          ((biproduct.ι (fun _ : I => N) i).val.app U n)) =
      (sheafTensorFiniteFreeIso I N).inv.val.app V
        ((biproduct.ι (fun _ : I => N) i).val.app V (N.val.map h n)) :=
  sheafTensorFiniteFreeIso_inv_injection_restrict I N i h n

example (N : X.Modules) :
    sheafTensor (rowFreeSheaf (X := X) (Fin 0)) N ≅
      ⨁ (fun _ : Fin 0 => N) :=
  sheafTensorFiniteFreeIso (Fin 0) N

example (N : X.Modules) :
    sheafTensor (rowFreeSheaf (X := X) (Fin 1)) N ≅
      ⨁ (fun _ : Fin 1 => N) :=
  sheafTensorFiniteFreeIso (Fin 1) N

#print axioms rowTensorIso
#print axioms rowTensorMap_section
#print axioms rowFreeBasisSection
#print axioms rowFreeBasisSection_restrict
#print axioms sheafTensorFiniteFreeIso
#print axioms sheafTensorFiniteFreeIso_hom_section
#print axioms sheafTensorFiniteFreeIso_inv_injection
#print axioms sheafTensorFiniteFreeIso_inv_injection_restrict
