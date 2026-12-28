import PoleReduction.DifferentialForms.SheafTensor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tensor products with finite free module sheaves

The maps use the bilinear universal property of the actual sheafified tensor.
Their formulas hold on every open subset, including an empty finite index.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped BigOperators TensorProduct

namespace Projective.GeometricCohomology.ToricRowsSupport

variable {X : Scheme}

local instance (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

attribute [local instance] Abelian.hasFiniteBiproducts

def rowTensorIso {M M' N N' : X.Modules} (e : M ≅ M') (f : N ≅ N') :
    sheafTensor M N ≅ sheafTensor M' N' where
  hom := sheafTensorMap e.hom f.hom
  inv := sheafTensorMap e.inv f.inv
  hom_inv_id := by
    rw [← sheafTensorMap_comp, e.hom_inv_id, f.hom_inv_id, sheafTensorMap_id]
  inv_hom_id := by
    rw [← sheafTensorMap_comp, e.inv_hom_id, f.inv_hom_id, sheafTensorMap_id]

theorem rowTensorMap_section {M M' N N' : X.Modules}
    (a : M ⟶ M') (b : N ⟶ N') (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorMap a b).val.app U (sheafTensorSection M N U m n) =
      sheafTensorSection M' N' U (a.val.app U m) (b.val.app U n) := by
  exact (congrArg (fun k => k.app U (TensorProduct.tmul _ m n))
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).unit.naturality
        (PresheafOfModulesOfCommRing.Monoidal.tensorHom a.val b.val))).symm

theorem rowTensor_hom_ext (M N : X.Modules) {P : X.Modules}
    (a b : sheafTensor M N ⟶ P)
    (h : ∀ U m n, a.val.app U (sheafTensorSection M N U m n) =
      b.val.app U (sheafTensorSection M N U m n)) : a = b := by
  apply (sheafTensorBilinearEquiv M N P).injective
  apply Subtype.ext
  funext U
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro n
  rw [sheafTensorBilinearEquiv_apply, sheafTensorBilinearEquiv_apply]
  exact h U m n

theorem row_hom_sum_app {I : Type} (S : Finset I) {M N : X.Modules}
    (f : I → (M ⟶ N)) (U : X.Opensᵒᵖ) (x : M.val.obj U) :
    (∑ i ∈ S, f i).val.app U x = ∑ i ∈ S, (f i).val.app U x := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact congrArg (fun z => (f a).val.app U x + z) ih

theorem row_biproduct_section_sum {I : Type} [Fintype I] (M : I → X.Modules)
    (U : X.Opensᵒᵖ) (x : (⨁ M).val.obj U) :
    ∑ i, (biproduct.ι M i).val.app U ((biproduct.π M i).val.app U x) = x := by
  have h := congrArg (fun k : (⨁ M) ⟶ ⨁ M => k.val.app U x)
    (biproduct.total (f := M))
  rw [row_hom_sum_app] at h
  exact h

variable (I : Type) [Fintype I]

local instance : DecidableEq I := Classical.decEq I

abbrev rowFreeSheaf (I : Type) [Fintype I] : X.Modules :=
  ⨁ (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))

def rowFreeBasisSection (i : I) (U : X.Opensᵒᵖ) :
    (rowFreeSheaf (X := X) I).val.obj U :=
  (biproduct.ι (fun _ : I =>
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U (1 : X.presheaf.obj U)

theorem rowFreeBasisSection_restrict (i : I) {U V : X.Opensᵒᵖ} (h : U ⟶ V) :
    (rowFreeSheaf (X := X) I).val.map h (rowFreeBasisSection I i U) =
      rowFreeBasisSection I i V := by
  unfold rowFreeBasisSection
  rw [← PresheafOfModules.naturality_apply]
  change (biproduct.ι (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app V
      (X.presheaf.map h 1) = _
  rw [map_one]

def rowTensorBasisInjection (N : X.Modules) (i : I) :
    N ⟶ sheafTensor (rowFreeSheaf I) N where
  val :=
    { app := fun U => ModuleCat.ofHom
        (Y := (sheafTensor (rowFreeSheaf I) N).val.obj U)
        ((sheafTensorBilinearEquiv (rowFreeSheaf I) N _ (𝟙 _)).1 U
          (rowFreeBasisSection I i U))
      naturality := fun {U V} h => by
        ext n
        change sheafTensorSection (rowFreeSheaf I) N V
            (rowFreeBasisSection I i V) (N.val.map h n) =
          (sheafTensor (rowFreeSheaf I) N).val.map h
            (sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I i U) n)
        rw [sheafTensorSection_restrict, rowFreeBasisSection_restrict] }

theorem rowTensorBasisInjection_section (N : X.Modules) (i : I) (U : X.Opensᵒᵖ)
    (n : N.val.obj U) :
    (rowTensorBasisInjection I N i).val.app U n =
      sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I i U) n := rfl

def rowTensorCoefficientBilinear (N : X.Modules) (i : I) :
    SheafBilinear (rowFreeSheaf I) N N :=
  ⟨fun U => (LinearMap.lsmul (X.presheaf.obj U) (N.val.obj U)).comp
      (show (rowFreeSheaf I).val.obj U →ₗ[X.presheaf.obj U] X.presheaf.obj U from
        (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
          i).val.app U |>.hom), by
    intro U V h a n
    change N.val.map h
        ((biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
          i).val.app U a • n) =
      (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        i).val.app V ((rowFreeSheaf I).val.map h a) • N.val.map h n
    rw [N.val.map_smul]
    congr 1
    exact (PresheafOfModules.naturality_apply
      (biproduct.π (fun _ : I =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val h a).symm⟩

def rowTensorCoefficient (N : X.Modules) (i : I) :
    sheafTensor (rowFreeSheaf I) N ⟶ N :=
  (sheafTensorBilinearEquiv (rowFreeSheaf I) N N).symm
    (rowTensorCoefficientBilinear I N i)

theorem rowTensorCoefficient_section (N : X.Modules) (i : I) (U : X.Opensᵒᵖ)
    (a : (rowFreeSheaf I).val.obj U) (n : N.val.obj U) :
    (rowTensorCoefficient I N i).val.app U
        (sheafTensorSection (rowFreeSheaf I) N U a n) =
      (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        i).val.app U a • n := by
  rw [← sheafTensorBilinearEquiv_apply]
  unfold rowTensorCoefficient
  rw [Equiv.apply_symm_apply]
  rfl

def rowTensorToBiproduct (N : X.Modules) :
    sheafTensor (rowFreeSheaf I) N ⟶ ⨁ (fun _ : I => N) :=
  biproduct.lift (rowTensorCoefficient I N)

theorem rowTensorToBiproduct_projection (N : X.Modules) (i : I) :
    rowTensorToBiproduct I N ≫ biproduct.π (fun _ : I => N) i =
      rowTensorCoefficient I N i :=
  biproduct.lift_π _ _

def rowBiproductToTensor (N : X.Modules) :
    (⨁ fun _ : I => N) ⟶ sheafTensor (rowFreeSheaf I) N :=
  biproduct.desc (rowTensorBasisInjection I N)

theorem rowBiproductToTensor_injection (N : X.Modules) (i : I) :
    biproduct.ι (fun _ : I => N) i ≫ rowBiproductToTensor I N =
      rowTensorBasisInjection I N i :=
  biproduct.ι_desc _ _

theorem rowFreeBasisSection_projection (i k : I) (U : X.Opensᵒᵖ) :
    (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
      i).val.app U (rowFreeBasisSection I k U) =
      if k = i then (1 : X.presheaf.obj U) else 0 := by
  classical
  unfold rowFreeBasisSection
  change ((biproduct.ι (fun _ : I =>
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) k ≫
    biproduct.π (fun _ : I =>
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U)
      (1 : X.presheaf.obj U) = _
  by_cases h : k = i
  · subst k
    rw [biproduct.ι_π_self, ite_eq_left rfl]
    rfl
  · rw [biproduct.ι_π_ne _ h, ite_eq_right h]
    rfl

theorem rowTensorBasisInjection_coefficient (N : X.Modules) (i k : I) :
    rowTensorBasisInjection I N k ≫ rowTensorCoefficient I N i =
      if k = i then 𝟙 N else 0 := by
  classical
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext n
  change (rowTensorCoefficient I N i).val.app U
      (sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I k U) n) = _
  rw [rowTensorCoefficient_section, rowFreeBasisSection_projection]
  by_cases h : k = i
  · rw [ite_eq_left h, ite_eq_left h, one_smul]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_smul]
    rfl

theorem rowBiproductToTensor_toBiproduct (N : X.Modules) :
    rowBiproductToTensor I N ≫ rowTensorToBiproduct I N = 𝟙 _ := by
  classical
  apply biproduct.hom_ext'
  intro k
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, rowTensorToBiproduct_projection, Category.id_comp]
  rw [← Category.assoc, rowBiproductToTensor_injection,
    rowTensorBasisInjection_coefficient, biproduct.ι_π]
  split_ifs with h
  · subst k
    rfl
  · rfl

theorem rowTensorToBiproduct_section (N : X.Modules) (i : I) (U : X.Opensᵒᵖ)
    (a : (rowFreeSheaf I).val.obj U) (n : N.val.obj U) :
    (biproduct.π (fun _ : I => N) i).val.app U
        ((rowTensorToBiproduct I N).val.app U
          (sheafTensorSection (rowFreeSheaf I) N U a n)) =
      (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        i).val.app U a • n := by
  change ((rowTensorToBiproduct I N ≫ biproduct.π (fun _ : I => N) i).val.app U)
      (sheafTensorSection (rowFreeSheaf I) N U a n) = _
  rw [rowTensorToBiproduct_projection, rowTensorCoefficient_section]

theorem rowBiproductToTensor_section (N : X.Modules) (U : X.Opensᵒᵖ)
    (x : (⨁ fun _ : I => N).val.obj U) :
    (rowBiproductToTensor I N).val.app U x =
      ∑ i, sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I i U)
        ((biproduct.π (fun _ : I => N) i).val.app U x) := by
  calc
    _ = (rowBiproductToTensor I N).val.app U
        (∑ i, (biproduct.ι (fun _ : I => N) i).val.app U
          ((biproduct.π (fun _ : I => N) i).val.app U x)) :=
      congrArg ((rowBiproductToTensor I N).val.app U)
        (row_biproduct_section_sum (fun _ : I => N) U x).symm
    _ = ∑ i, (rowBiproductToTensor I N).val.app U
        ((biproduct.ι (fun _ : I => N) i).val.app U
          ((biproduct.π (fun _ : I => N) i).val.app U x)) := map_sum _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change ((biproduct.ι (fun _ : I => N) i ≫ rowBiproductToTensor I N).val.app U)
        ((biproduct.π (fun _ : I => N) i).val.app U x) = _
      rw [rowBiproductToTensor_injection, rowTensorBasisInjection_section]

theorem rowFreeSection_basis_sum (U : X.Opensᵒᵖ)
    (a : (rowFreeSheaf (X := X) I).val.obj U) :
    ∑ i, (biproduct.π (fun _ : I =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U a •
      rowFreeBasisSection I i U = a := by
  calc
    _ = ∑ i, (biproduct.ι (fun _ : I =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U
      ((biproduct.π (fun _ : I =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U a) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold rowFreeBasisSection
      rw [← (biproduct.ι (fun _ : I =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U |>.hom.map_smul]
      apply congrArg ((biproduct.ι (fun _ : I =>
        (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U)
      change (show X.presheaf.obj U from
        (biproduct.π (fun _ : I =>
          (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U a) *
            (1 : X.presheaf.obj U) = _
      exact mul_one _
    _ = a := row_biproduct_section_sum _ U a

theorem rowTensorSection_basis_sum (N : X.Modules) (U : X.Opensᵒᵖ)
    (a : (rowFreeSheaf I).val.obj U) (n : N.val.obj U) :
    ∑ i, sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I i U)
        ((biproduct.π (fun _ : I =>
          (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U a • n) =
      sheafTensorSection (rowFreeSheaf I) N U a n := by
  let T := (sheafTensorBilinearEquiv (rowFreeSheaf I) N _ (𝟙 _)).1 U
  let c (i : I) : X.presheaf.obj U :=
    (biproduct.π (fun _ : I =>
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i).val.app U a
  change (∑ i, T (rowFreeBasisSection I i U) (c i • n)) = T a n
  calc
    _ = ∑ i, T (c i • rowFreeBasisSection I i U) n := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(T (rowFreeBasisSection I i U)).map_smul,
        T.map_smul (c i) (rowFreeBasisSection I i U)]
      rfl
    _ = T (∑ i, c i • rowFreeBasisSection I i U) n := by
      rw [map_sum]
      simp only [LinearMap.sum_apply]
    _ = T a n := by rw [rowFreeSection_basis_sum]

theorem rowTensorToBiproduct_toTensor (N : X.Modules) :
    rowTensorToBiproduct I N ≫ rowBiproductToTensor I N = 𝟙 _ := by
  apply rowTensor_hom_ext
  intro U a n
  change (rowBiproductToTensor I N).val.app U
    ((rowTensorToBiproduct I N).val.app U
      (sheafTensorSection (rowFreeSheaf I) N U a n)) =
    sheafTensorSection (rowFreeSheaf I) N U a n
  rw [rowBiproductToTensor_section]
  simp only [rowTensorToBiproduct_section]
  exact rowTensorSection_basis_sum I N U a n

/-- Tensoring a finite free module sheaf with `N` gives the corresponding biproduct of `N`. -/
def sheafTensorFiniteFreeIso (N : X.Modules) :
    sheafTensor (⨁ fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) N ≅
      ⨁ (fun _ : I => N) where
  hom := rowTensorToBiproduct I N
  inv := rowBiproductToTensor I N
  hom_inv_id := rowTensorToBiproduct_toTensor I N
  inv_hom_id := rowBiproductToTensor_toBiproduct I N

/-- The forward map multiplies each coefficient by the second tensor factor. -/
theorem sheafTensorFiniteFreeIso_hom_section (N : X.Modules) (i : I) (U : X.Opensᵒᵖ)
    (a : (rowFreeSheaf I).val.obj U) (n : N.val.obj U) :
    (biproduct.π (fun _ : I => N) i).val.app U
        ((sheafTensorFiniteFreeIso I N).hom.val.app U
          (sheafTensorSection (rowFreeSheaf I) N U a n)) =
      (biproduct.π (fun _ : I => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        i).val.app U a • n :=
  rowTensorToBiproduct_section I N i U a n

/-- An injected section is sent back to its tensor with the corresponding basis section. -/
theorem sheafTensorFiniteFreeIso_inv_injection (N : X.Modules) (i : I) (U : X.Opensᵒᵖ)
    (n : N.val.obj U) :
    (sheafTensorFiniteFreeIso I N).inv.val.app U
        ((biproduct.ι (fun _ : I => N) i).val.app U n) =
      sheafTensorSection (rowFreeSheaf I) N U (rowFreeBasisSection I i U) n := by
  change ((biproduct.ι (fun _ : I => N) i ≫ rowBiproductToTensor I N).val.app U) n = _
  rw [rowBiproductToTensor_injection, rowTensorBasisInjection_section]

/-- The inverse basis formula commutes with the actual restriction maps. -/
theorem sheafTensorFiniteFreeIso_inv_injection_restrict (N : X.Modules) (i : I)
    {U V : X.Opensᵒᵖ} (h : U ⟶ V) (n : N.val.obj U) :
    (sheafTensor (rowFreeSheaf I) N).val.map h
        ((sheafTensorFiniteFreeIso I N).inv.val.app U
          ((biproduct.ι (fun _ : I => N) i).val.app U n)) =
      (sheafTensorFiniteFreeIso I N).inv.val.app V
        ((biproduct.ι (fun _ : I => N) i).val.app V (N.val.map h n)) := by
  rw [sheafTensorFiniteFreeIso_inv_injection, sheafTensorFiniteFreeIso_inv_injection,
    sheafTensorSection_restrict, rowFreeBasisSection_restrict]

end Projective.GeometricCohomology.ToricRowsSupport
