import PoleReduction.DifferentialForms.SheafExteriorOperations.Core
import PoleReduction.DifferentialForms.ExteriorBaseChange
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.BaseChange

/-! Tensor and exterior tilde comparisons descend from localization on principal opens. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Projective.GeometricCohomology

variable {A : Type} [CommRing A]

local instance (M : (Spec (CommRingCat.of A)).Modules)
    (U : (Spec (CommRingCat.of A)).Opensᵒᵖ) :
    Module ((Spec (CommRingCat.of A)).presheaf.obj U) (M.val.obj U) :=
  (M.val.obj U).isModule

abbrev tildeBasicRing (f : A) : Type :=
  (Spec (CommRingCat.of A)).presheaf.obj (op (PrimeSpectrum.basicOpen f))

abbrev tildeBasicSections (M : ModuleCat A) (f : A) : Type :=
  (tilde (R := CommRingCat.of A) M).val.obj (op (PrimeSpectrum.basicOpen f))

local instance (U : (Spec (CommRingCat.of A)).Opens) :
    Algebra A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).obj.obj (op U)))

local instance (f : A) : IsLocalization.Away f (tildeBasicRing f) :=
  inferInstanceAs (IsLocalization.Away f
    ((Spec.structureSheaf A).obj.obj (op (PrimeSpectrum.basicOpen f))))

local instance (M : (Spec (CommRingCat.of A)).Modules)
    (U : (Spec (CommRingCat.of A)).Opens) : Module A (M.val.obj (op U)) :=
  inferInstanceAs (Module A ((modulesSpecToSheaf.obj M).obj.obj (op U)))

local instance (M : (Spec (CommRingCat.of A)).Modules)
    (U : (Spec (CommRingCat.of A)).Opens) :
    IsScalarTower A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (M.val.obj (op U)) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev tildeBasicToOpen (M : ModuleCat A) (f : A) : M →ₗ[A] tildeBasicSections M f :=
  (tilde.toOpen (R := CommRingCat.of A) M (PrimeSpectrum.basicOpen f)).hom

local instance (M : ModuleCat A) (f : A) :
    IsLocalizedModule.Away f (tildeBasicToOpen M f) :=
  letI h (R : CommRingCat) (K : ModuleCat R) (r : R) :
      IsLocalizedModule.Away r (tilde.toOpen (R := R) K (PrimeSpectrum.basicOpen r)).hom :=
    inferInstance
  h (CommRingCat.of A) M f

def tildeBasicEquiv (M : ModuleCat A) (f : A) :
    tildeBasicRing f ⊗[A] M ≃ₗ[tildeBasicRing f] tildeBasicSections M f :=
  (IsLocalizedModule.isBaseChange (Submonoid.powers f) (tildeBasicRing f)
    (tildeBasicToOpen M f)).equiv

@[simp]
theorem tildeBasicEquiv_tmul (M : ModuleCat A) (f : A) (a : tildeBasicRing f) (m : M) :
    tildeBasicEquiv M f (a ⊗ₜ[A] m) = a • tildeBasicToOpen M f m :=
  IsBaseChange.equiv_tmul _ _ _

@[simp]
theorem tildeBasicEquiv_symm_toOpen (M : ModuleCat A) (f : A) (m : M) :
    (tildeBasicEquiv M f).symm (tildeBasicToOpen M f m) = 1 ⊗ₜ[A] m := by
  apply (tildeBasicEquiv M f).injective
  simp

def tensorTildeBasicEquiv (M N : ModuleCat A) (f : A) :
    tildeBasicSections M f ⊗[tildeBasicRing f] tildeBasicSections N f ≃ₗ[tildeBasicRing f]
      tildeBasicSections (ModuleCat.of A (M ⊗[A] N)) f :=
  (TensorProduct.congr (tildeBasicEquiv M f).symm (tildeBasicEquiv N f).symm).trans
    ((TensorProduct.AlgebraTensorModule.distribBaseChange A (tildeBasicRing f) M N).symm.trans
      (tildeBasicEquiv (ModuleCat.of A (M ⊗[A] N)) f))

@[simp]
theorem tensorTildeBasicEquiv_tmul (M N : ModuleCat A) (f : A) (m : M) (n : N) :
    tensorTildeBasicEquiv M N f
      (tilde.toOpen (R := CommRingCat.of A) M (PrimeSpectrum.basicOpen f) m ⊗ₜ[tildeBasicRing f]
        tilde.toOpen (R := CommRingCat.of A) N (PrimeSpectrum.basicOpen f) n) =
      tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) (PrimeSpectrum.basicOpen
      f) (m ⊗ₜ[A] n) := by
  change tensorTildeBasicEquiv M N f (tildeBasicToOpen M f m ⊗ₜ[tildeBasicRing f]
    tildeBasicToOpen N f n) = tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n)
  simp only [tensorTildeBasicEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    tildeBasicEquiv_symm_toOpen, TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  simpa only [one_mul, one_smul] using
    tildeBasicEquiv_tmul (ModuleCat.of A (M ⊗[A] N)) f 1 (m ⊗ₜ[A] n)

def exteriorTildeBasicEquiv (M : ModuleCat A) (q : Nat) (f : A) :
    (⋀[tildeBasicRing f]^q (tildeBasicSections M f)) ≃ₗ[tildeBasicRing f]
      tildeBasicSections (M.exteriorPower q) f :=
  (show (⋀[tildeBasicRing f]^q (tildeBasicSections M f)) ≃ₗ[tildeBasicRing f]
      (⋀[tildeBasicRing f]^q (tildeBasicRing f ⊗[A] M)) from LinearEquiv.ofLinearMap
    (exteriorPower.map q (tildeBasicEquiv M f).symm.toLinearMap)
    (exteriorPower.map q (tildeBasicEquiv M f).toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have h : (tildeBasicEquiv M f).symm.toLinearMap.comp
          (tildeBasicEquiv M f).toLinearMap = LinearMap.id := by ext x; simp
      rw [h, exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp]
      have h : (tildeBasicEquiv M f).toLinearMap.comp
          (tildeBasicEquiv M f).symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, exteriorPower.map_id])).trans
    ((Projective.ExteriorBaseChange.equiv A (tildeBasicRing f) M q).trans
      (tildeBasicEquiv (M.exteriorPower q) f))

@[simp]
theorem exteriorTildeBasicEquiv_ιMulti (M : ModuleCat A) (q : Nat) (f : A) (v : Fin q → M) :
    exteriorTildeBasicEquiv M q f
      (exteriorPower.ιMulti (tildeBasicRing f) q
        (fun i => tilde.toOpen (R := CommRingCat.of A) M (PrimeSpectrum.basicOpen f) (v i))) =
      tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) (PrimeSpectrum.basicOpen f)
      (exteriorPower.ιMulti A q v) := by
  change exteriorTildeBasicEquiv M q f
      (exteriorPower.ιMulti (tildeBasicRing f) q (fun i => tildeBasicToOpen M f (v i))) =
    tildeBasicToOpen (M.exteriorPower q) f (exteriorPower.ιMulti A q v)
  change tildeBasicEquiv (M.exteriorPower q) f
    (Projective.ExteriorBaseChange.equiv A (tildeBasicRing f) M q
      (exteriorPower.map q (tildeBasicEquiv M f).symm.toLinearMap
        (exteriorPower.ιMulti (tildeBasicRing f) q (fun i => tildeBasicToOpen M f (v i))))) = _
  rw [exteriorPower.map_apply_ιMulti]
  simp only [Function.comp_def, LinearEquiv.coe_coe, tildeBasicEquiv_symm_toOpen,
    Projective.ExteriorBaseChange.equiv_ιMulti_one]
  convert tildeBasicEquiv_tmul (M.exteriorPower q) f 1 (exteriorPower.ιMulti A q v) using 1
  simp only [one_smul]

private def basicExtend (M : (Spec (CommRingCat.of A)).PresheafOfModules)
    (N : (Spec (CommRingCat.of A)).Modules)
    (a : ∀ f : A, M.obj (op (PrimeSpectrum.basicOpen f)) →ₗ[tildeBasicRing f]
      N.val.obj (op (PrimeSpectrum.basicOpen f)))
    (ha : ∀ (f g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) x,
      N.val.map (homOfLE h).op (a f x) = a g (M.map (homOfLE h).op x)) :
    M ⟶ N.val := by
  let b : (inducedFunctor (PrimeSpectrum.basicOpen (R := A))).op ⋙ M.presheaf ⟶
      (inducedFunctor (PrimeSpectrum.basicOpen (R := A))).op ⋙ N.val.presheaf :=
    { app f := AddCommGrpCat.ofHom (a f.unop).toAddMonoidHom
      naturality {f g} i := by
        ext x
        exact (ha f.unop g.unop i.unop.hom.le x).symm }
  let c := TopCat.Sheaf.restrictHomEquivHom M.presheaf
    ((SheafOfModules.toSheaf _).obj N) PrimeSpectrum.isBasis_basic_opens b
  have hc (f : A) : c.app (op (PrimeSpectrum.basicOpen f)) = b.app (op f) :=
    TopCat.Sheaf.extend_hom_app _ _ _ _ f
  refine { app := fun U => ModuleCat.ofHom {
      toFun := c.app U
      map_add' := (c.app U).hom.map_add
      map_smul' := ?_ }
           naturality := fun {U V} i => by ext x; exact congrArg (fun k => k x) (c.naturality i) }
  intro r x
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro y hy
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hyf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hy U.unop.2
  refine ⟨PrimeSpectrum.basicOpen f, hfU, hyf, ?_⟩
  have hn (z : M.obj U) :
      N.val.map (homOfLE hfU).op (c.app U z) =
        a f (M.map (homOfLE hfU).op z) := by
    have h := congrArg (fun k => k z) (c.naturality (homOfLE hfU).op)
    change c.app (op (PrimeSpectrum.basicOpen f)) (M.map _ z) = N.val.map _ (c.app U z) at h
    rw [hc] at h
    exact h.symm
  change N.val.map (homOfLE hfU).op (c.app U (r • x)) =
    N.val.map (homOfLE hfU).op (r • (show N.val.obj U from c.app U x))
  rw [hn, PresheafOfModules.map_smul, LinearMap.map_smul, PresheafOfModules.map_smul, hn]


private theorem basicExtend_app (M : (Spec (CommRingCat.of A)).PresheafOfModules)
    (N : (Spec (CommRingCat.of A)).Modules)
    (a : ∀ f : A, M.obj (op (PrimeSpectrum.basicOpen f)) →ₗ[tildeBasicRing f]
      N.val.obj (op (PrimeSpectrum.basicOpen f)))
    (ha : ∀ (f g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) x,
      N.val.map (homOfLE h).op (a f x) = a g (M.map (homOfLE h).op x)) (f : A) (x) :
    (basicExtend M N a ha).app (op (PrimeSpectrum.basicOpen f)) x = a f x := by
  unfold basicExtend
  change (TopCat.Sheaf.restrictHomEquivHom M.presheaf
    ((SheafOfModules.toSheaf _).obj N) PrimeSpectrum.isBasis_basic_opens _).app
    (op (PrimeSpectrum.basicOpen f)) x = _
  rw [TopCat.Sheaf.extend_hom_app]
  rfl

private def specRestrict (M : (Spec (CommRingCat.of A)).Modules)
    {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U) :
    M.val.obj (op U) →ₗ[A] M.val.obj (op V) :=
  ((modulesSpecToSheaf.obj M).obj.map (homOfLE h).op).hom

private theorem basicLinear_ext (M : ModuleCat A) (f : A)
    (N : (Spec (CommRingCat.of A)).Modules) (U : (Spec (CommRingCat.of A)).Opens)
    (hU : U ≤ PrimeSpectrum.basicOpen f)
    (a b : tildeBasicSections M f →ₗ[A] N.val.obj (op U))
    (h : ∀ m, a (tildeBasicToOpen M f m) = b (tildeBasicToOpen M f m)) : a = b := by
  apply IsLocalizedModule.ext (Submonoid.powers f) (tildeBasicToOpen M f)
  · intro z
    rw [Module.End.isUnit_iff]
    obtain ⟨n, hn⟩ := z.property
    have hu := ((IsLocalization.Away.algebraMap_isUnit (S := tildeBasicRing f) f).map
      ((Spec (CommRingCat.of A)).presheaf.map (homOfLE hU).op).hom).pow n
    rw [← hn]
    have hv : IsUnit (algebraMap A
        ((Spec (CommRingCat.of A)).presheaf.obj (op U)) (f ^ n)) := by
      convert hu using 1
      rw [map_pow]
      rfl
    exact hv.smul_bijective
  · ext m
    exact h m

private def tensorBasicBilinear (M N : ModuleCat A) (f : A) :
    tildeBasicSections M f →ₗ[A] tildeBasicSections N f →ₗ[A]
      tildeBasicSections (ModuleCat.of A (M ⊗[A] N)) f :=
  ((TensorProduct.mk (tildeBasicRing f) (tildeBasicSections M f) (tildeBasicSections N f)).compr₂
    (tensorTildeBasicEquiv M N f).toLinearMap).restrictScalars₁₂ A A

private theorem tensorBasic_natural (M N : ModuleCat A) (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (x : tildeBasicSections M f) (y : tildeBasicSections N f) :
    specRestrict (tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))) h
        (tensorBasicBilinear M N f x y) =
      tensorBasicBilinear M N g
        (specRestrict (tilde (R := CommRingCat.of A) M) h x)
        (specRestrict (tilde (R := CommRingCat.of A) N) h y) := by
  let P := tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))
  let a := (tensorBasicBilinear M N f).compr₂ (specRestrict P h)
  have hx (m : M) : ∀ y,
      a (tildeBasicToOpen M f m) y =
        tensorBasicBilinear M N g
          (specRestrict (tilde (R := CommRingCat.of A) M) h (tildeBasicToOpen M f m))
          (specRestrict (tilde (R := CommRingCat.of A) N) h y) := by
    suffices he : a (tildeBasicToOpen M f m) =
        (tensorBasicBilinear M N g
          (specRestrict (tilde (R := CommRingCat.of A) M) h (tildeBasicToOpen M f m))).comp
          (specRestrict (tilde (R := CommRingCat.of A) N) h) from LinearMap.congr_fun he
    apply basicLinear_ext N f P (PrimeSpectrum.basicOpen g) h
    intro n
    change specRestrict P h
        (tensorTildeBasicEquiv M N f (tildeBasicToOpen M f m ⊗ₜ[tildeBasicRing f]
          tildeBasicToOpen N f n)) = _
    erw [tensorTildeBasicEquiv_tmul]
    change P.val.map (homOfLE h).op
        (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) _ (m ⊗ₜ[A] n)) = _
    have res (K : ModuleCat A) (z : K) :
        specRestrict (tilde (R := CommRingCat.of A) K) h (tildeBasicToOpen K f z) =
          tildeBasicToOpen K g z := rfl
    change specRestrict P h (tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n)) =
      tensorBasicBilinear M N g
        (specRestrict (tilde (R := CommRingCat.of A) M) h (tildeBasicToOpen M f m))
        (specRestrict (tilde (R := CommRingCat.of A) N) h (tildeBasicToOpen N f n))
    rw [res, res, res]
    exact (tensorTildeBasicEquiv_tmul M N g m n).symm
  have he (y : tildeBasicSections N f) :
      (a.flip y) = ((tensorBasicBilinear M N g).flip
        (specRestrict (tilde (R := CommRingCat.of A) N) h y)).comp
          (specRestrict (tilde (R := CommRingCat.of A) M) h) := by
    apply basicLinear_ext M f P (PrimeSpectrum.basicOpen g) h
    exact fun m => hx m y
  exact LinearMap.congr_fun (he y) x

private def tensorTildeHomPresheaf (M N : ModuleCat A) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj
      (tilde (R := CommRingCat.of A) M).val (tilde (R := CommRingCat.of A) N).val ⟶
        (tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val :=
  basicExtend _ _ (fun f => (tensorTildeBasicEquiv M N f).toLinearMap) (by
    intro f g h x
    induction x using TensorProduct.inductionOn with
    | tmul m n => exact tensorBasic_natural M N f g h m n
    | add x y hx hy =>
      simp only [map_add, hx, hy])

def sheafTensorTildeHom (M N : ModuleCat A) :
    sheafTensor (tilde (R := CommRingCat.of A) M) (tilde (R := CommRingCat.of A) N) ⟶
      tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) :=
  (sheafTensorHomEquiv _ _ _).symm (tensorTildeHomPresheaf M N)

theorem sheafTensorTildeHom_basic (M N : ModuleCat A) (f : A)
    (m : tildeBasicSections M f) (n : tildeBasicSections N f) :
    (sheafTensorTildeHom M N).val.app (op (PrimeSpectrum.basicOpen f))
      (sheafTensorSection (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N) (op (PrimeSpectrum.basicOpen f)) m n) =
        tensorTildeBasicEquiv M N f (m ⊗ₜ[tildeBasicRing f] n) := by
  rw [← sheafTensorBilinearEquiv_apply]
  change ((sheafTensorHomEquiv _ _ _)
    ((sheafTensorHomEquiv _ _ _).symm (tensorTildeHomPresheaf M N))).app _ _ = _
  rw [Equiv.apply_symm_apply]
  exact basicExtend_app _ _ _ _ f _

private abbrev tildeToOpenLinear (M : ModuleCat A) (U : (Spec (CommRingCat.of A)).Opens) :
    M →ₗ[A] (tilde (R := CommRingCat.of A) M).val.obj (op U) :=
  (tilde.toOpen (R := CommRingCat.of A) M U).hom

private def tildeLift {M : ModuleCat A} (N : (Spec (CommRingCat.of A)).Modules)
    (a : M →ₗ[A] N.val.obj (op ⊤)) : tilde (R := CommRingCat.of A) M ⟶ N :=
  tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom a) ≫ N.fromTildeΓ

private theorem tildeLift_toOpen {M : ModuleCat A} (N : (Spec (CommRingCat.of A)).Modules)
    (a : M →ₗ[A] N.val.obj (op ⊤)) (U : (Spec (CommRingCat.of A)).Opens) (m : M) :
    (tildeLift N a).val.app (op U) (tildeToOpenLinear M U m) =
      N.val.map (homOfLE (le_top : U ≤ ⊤)).op (a m) := by
  have h := tilde.toOpen_map_app (R := CommRingCat.of A) (ModuleCat.ofHom a) U
  have k := Scheme.Modules.toOpen_fromTildeΓ_app (R := CommRingCat.of A) N U
  change (N.fromTildeΓ).val.app (op U)
    ((tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom a)).val.app (op U) (tildeToOpenLinear
      M U m)) = _
  have h' := congrArg (fun f => f m) h
  change (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom a)).val.app (op U)
      (tildeToOpenLinear M U m) = _ at h'
  rw [h']
  exact congrArg (fun f => f (a m)) k

private def tensorTildeGlobal (M N : ModuleCat A) :
    M ⊗[A] N →ₗ[A]
      (sheafTensor (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N)).val.obj (op ⊤) :=
  TensorProduct.lift
    ((((sheafTensorBilinearEquiv _ _ _ (𝟙 _)).1 (op ⊤)).restrictScalars₁₂ A A).comp
      (tildeToOpenLinear M ⊤) |>.compl₂ (tildeToOpenLinear N ⊤))

def sheafTensorTildeInv (M N : ModuleCat A) :
    tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) ⟶
      sheafTensor (tilde (R := CommRingCat.of A) M) (tilde (R := CommRingCat.of A) N) :=
  tildeLift _ (tensorTildeGlobal M N)

theorem sheafTensorTildeInv_section (M N : ModuleCat A)
    (U : (Spec (CommRingCat.of A)).Opens) (m : M) (n : N) :
    (sheafTensorTildeInv M N).val.app (op U)
        (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) U (m ⊗ₜ[A] n)) =
      sheafTensorSection _ _ (op U)
        (tilde.toOpen (R := CommRingCat.of A) M U m)
        (tilde.toOpen (R := CommRingCat.of A) N U n) := by
  change (tildeLift _ (tensorTildeGlobal M N)).val.app (op U)
    (tildeToOpenLinear (ModuleCat.of A (M ⊗[A] N)) U (m ⊗ₜ[A] n)) = _
  rw [tildeLift_toOpen]
  change (sheafTensor _ _).val.map (homOfLE (le_top : U ≤ ⊤)).op
    (sheafTensorSection _ _ (op ⊤) _ _) = _
  rw [sheafTensorSection_restrict]
  rfl

theorem sheafTensorTildeHom_section (M N : ModuleCat A)
    (U : (Spec (CommRingCat.of A)).Opens) (m : M) (n : N) :
    (sheafTensorTildeHom M N).val.app (op U)
      (sheafTensorSection _ _ (op U)
        (tilde.toOpen (R := CommRingCat.of A) M U m)
        (tilde.toOpen (R := CommRingCat.of A) N U n)) =
    tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) U (m ⊗ₜ[A] n) := by
  apply TopCat.Presheaf.IsSheaf.section_ext (tilde (R := CommRingCat.of A)
    (ModuleCat.of A (M ⊗[A] N))).isSheaf
  intro x hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
  refine ⟨PrimeSpectrum.basicOpen f, hfU, hxf, ?_⟩
  change (tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val.map (homOfLE hfU).op
    ((sheafTensorTildeHom M N).val.app (op U) _) = _
  rw [← PresheafOfModules.naturality_apply, sheafTensorSection_restrict]
  change (sheafTensorTildeHom M N).val.app (op (PrimeSpectrum.basicOpen f))
    (sheafTensorSection _ _ _ (tildeBasicToOpen M f m) (tildeBasicToOpen N f n)) =
      tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n)
  rw [sheafTensorTildeHom_basic]
  exact tensorTildeBasicEquiv_tmul M N f m n

theorem sheafTensorTilde_hom_ext (M N : ModuleCat A)
    {P : (Spec (CommRingCat.of A)).Modules}
    (a b : sheafTensor (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N) ⟶ P)
    (h : ∀ (f : A) (m : M) (n : N),
      a.val.app (op (PrimeSpectrum.basicOpen f))
        (sheafTensorSection _ _ _ (tildeBasicToOpen M f m) (tildeBasicToOpen N f n)) =
      b.val.app (op (PrimeSpectrum.basicOpen f))
        (sheafTensorSection _ _ _ (tildeBasicToOpen M f m) (tildeBasicToOpen N f n))) : a = b := by
  have hb (f : A) (x : tildeBasicSections M f) (y : tildeBasicSections N f) :
      a.val.app (op (PrimeSpectrum.basicOpen f)) (sheafTensorSection _ _ _ x y) =
      b.val.app (op (PrimeSpectrum.basicOpen f)) (sheafTensorSection _ _ _ x y) := by
    let ba := ((sheafTensorBilinearEquiv _ _ _ a).1 (op (PrimeSpectrum.basicOpen
      f))).restrictScalars₁₂ A A
    let bb := ((sheafTensorBilinearEquiv _ _ _ b).1 (op (PrimeSpectrum.basicOpen
      f))).restrictScalars₁₂ A A
    have he (m : M) : ba (tildeBasicToOpen M f m) = bb (tildeBasicToOpen M f m) := by
      apply basicLinear_ext N f P (PrimeSpectrum.basicOpen f) le_rfl
      exact fun n => h f m n
    have he' : ba.flip y = bb.flip y := by
      apply basicLinear_ext M f P (PrimeSpectrum.basicOpen f) le_rfl
      exact fun m => LinearMap.congr_fun (he m) y
    exact LinearMap.congr_fun he' x
  apply (sheafTensorBilinearEquiv _ _ _).injective
  apply Subtype.ext
  funext U
  ext x y
  rw [sheafTensorBilinearEquiv_apply, sheafTensorBilinearEquiv_apply]
  apply TopCat.Presheaf.IsSheaf.section_ext P.isSheaf
  intro z hz
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hzf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz U.unop.2
  refine ⟨PrimeSpectrum.basicOpen f, hfU, hzf, ?_⟩
  change P.val.map (homOfLE hfU).op (a.val.app U _) =
    P.val.map (homOfLE hfU).op (b.val.app U _)
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply,
    sheafTensorSection_restrict]
  exact hb f _ _

def sheafTensorTildeIso (M N : ModuleCat A) :
    sheafTensor (tilde (R := CommRingCat.of A) M) (tilde (R := CommRingCat.of A) N) ≅
      tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) where
  hom := sheafTensorTildeHom M N
  inv := sheafTensorTildeInv M N
  hom_inv_id := by
    apply sheafTensorTilde_hom_ext M N
    intro f m n
    change (sheafTensorTildeInv M N).val.app _ ((sheafTensorTildeHom M N).val.app _ _) = _
    erw [sheafTensorTildeHom_section, sheafTensorTildeInv_section]
    rfl
  inv_hom_id := by
    apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _ |>.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      change (sheafTensorTildeHom M N).val.app (op ⊤)
        ((sheafTensorTildeInv M N).val.app (op ⊤)
          (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) ⊤ (m ⊗ₜ[A] n))) =
          tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) ⊤ (m ⊗ₜ[A] n)
      rw [sheafTensorTildeInv_section, sheafTensorTildeHom_section]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem sheafTensorTildeIso_hom_section (M N : ModuleCat A)
    (U : (Spec (CommRingCat.of A)).Opens) (m : M) (n : N) :
    (sheafTensorTildeIso M N).hom.val.app (op U)
      (sheafTensorSection _ _ (op U)
        (tilde.toOpen (R := CommRingCat.of A) M U m)
        (tilde.toOpen (R := CommRingCat.of A) N U n)) =
    tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) U (m ⊗ₜ[A] n) :=
  sheafTensorTildeHom_section M N U m n

theorem sheafTensorTildeIso_inv_section (M N : ModuleCat A)
    (U : (Spec (CommRingCat.of A)).Opens) (m : M) (n : N) :
    (sheafTensorTildeIso M N).inv.val.app (op U)
        (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N)) U (m ⊗ₜ[A] n)) =
      sheafTensorSection _ _ (op U)
        (tilde.toOpen (R := CommRingCat.of A) M U m)
        (tilde.toOpen (R := CommRingCat.of A) N U n) :=
  sheafTensorTildeInv_section M N U m n

private theorem basicMultilinear_ext (M : ModuleCat A) (q : Nat) (f : A)
    (N : (Spec (CommRingCat.of A)).Modules) (U : (Spec (CommRingCat.of A)).Opens)
    (hU : U ≤ PrimeSpectrum.basicOpen f)
    (a b : MultilinearMap A (fun _ : Fin q => tildeBasicSections M f) (N.val.obj (op U)))
    (h : ∀ v : Fin q → M, a (fun i => tildeBasicToOpen M f (v i)) =
      b (fun i => tildeBasicToOpen M f (v i))) : a = b := by
  ext v
  choose n m hm using fun i => IsLocalizedModule.Away.surj (tildeBasicToOpen M f) f (v i)
  have hu : IsUnit (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) f) := by
    convert (IsLocalization.Away.algebraMap_isUnit (S := tildeBasicRing f) f).map
      ((Spec (CommRingCat.of A)).presheaf.map (homOfLE hU).op).hom using 1
    rfl
  apply (hu.pow (∑ i, n i)).smul_left_cancel.mp
  rw [← Finset.prod_pow_eq_pow_sum]
  change (∏ i, algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) f ^ n i) • a v =
    (∏ i, algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op U)) f ^ n i) • b v
  have ha := a.map_smul_univ (fun i => f ^ n i) v
  have hb := b.map_smul_univ (fun i => f ^ n i) v
  have he : (fun i => f ^ n i • v i) = fun i => tildeBasicToOpen M f (m i) := funext hm
  rw [he] at ha hb
  have hh := (ha.symm.trans (h m)).trans hb
  simp only [← map_pow]
  rw [← map_prod]
  simpa only [IsScalarTower.algebraMap_smul] using hh

private def exteriorBasicAlternating (M : ModuleCat A) (q : Nat) (f : A) :
    tildeBasicSections M f [⋀^Fin q]→ₗ[A] tildeBasicSections (M.exteriorPower q) f where
  toMultilinearMap :=
    (((exteriorTildeBasicEquiv M q f).toLinearMap.compAlternatingMap
      (exteriorPower.ιMulti (tildeBasicRing f) q)).toMultilinearMap).restrictScalars A
  map_eq_zero_of_eq' v i j hv hij := by
    change exteriorTildeBasicEquiv M q f (exteriorPower.ιMulti (tildeBasicRing f) q v) = 0
    rw [(exteriorPower.ιMulti (tildeBasicRing f) q).map_eq_zero_of_eq v hv hij, map_zero]

private theorem exteriorBasic_natural (M : ModuleCat A) (q : Nat) (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (v : Fin q → tildeBasicSections M f) :
    specRestrict (tilde (R := CommRingCat.of A) (M.exteriorPower q)) h
        (exteriorBasicAlternating M q f v) =
      exteriorBasicAlternating M q g
        (fun i => specRestrict (tilde (R := CommRingCat.of A) M) h (v i)) := by
  let P := tilde (R := CommRingCat.of A) (M.exteriorPower q)
  have he : (specRestrict P h).compMultilinearMap
      (exteriorBasicAlternating M q f).toMultilinearMap =
      (exteriorBasicAlternating M q g).toMultilinearMap.compLinearMap
        (fun _ => specRestrict (tilde (R := CommRingCat.of A) M) h) := by
    apply basicMultilinear_ext M q f P (PrimeSpectrum.basicOpen g) h
    intro w
    change specRestrict P h (exteriorTildeBasicEquiv M q f
      (exteriorPower.ιMulti (tildeBasicRing f) q (fun i => tildeBasicToOpen M f (w i)))) = _
    erw [exteriorTildeBasicEquiv_ιMulti]
    change tildeBasicToOpen (M.exteriorPower q) g (exteriorPower.ιMulti A q w) =
      exteriorTildeBasicEquiv M q g (exteriorPower.ιMulti (tildeBasicRing g) q
        (fun i => tildeBasicToOpen M g (w i)))
    exact (exteriorTildeBasicEquiv_ιMulti M q g w).symm
  exact MultilinearMap.congr_fun he v

private def exteriorTildeHomPresheaf (M : ModuleCat A) (q : Nat) :
    exteriorPresheaf (tilde (R := CommRingCat.of A) M).val q ⟶
      (tilde (R := CommRingCat.of A) (M.exteriorPower q)).val :=
  basicExtend _ _ (fun f => (exteriorTildeBasicEquiv M q f).toLinearMap) (by
    intro f g h x
    have hx : x ∈ Submodule.span (tildeBasicRing f)
        (Set.range (exteriorPower.ιMulti (tildeBasicRing f) q (M := tildeBasicSections M f))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨v, rfl⟩ := hx
      have hr : (exteriorPresheaf (tilde (R := CommRingCat.of A) M).val q).map
          (homOfLE h).op (exteriorPower.ιMulti (tildeBasicRing f) q v) =
          exteriorPower.ιMulti (tildeBasicRing g) q
            (fun i => (tilde (R := CommRingCat.of A) M).val.map (homOfLE h).op (v i)) := by
        change exteriorPower.alternatingMapLinearEquiv _ (exteriorPower.ιMulti _ _ v) = _
        exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
      rw [hr]
      exact exteriorBasic_natural M q f g h v
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx =>
      rw [map_smul, PresheafOfModules.map_smul, PresheafOfModules.map_smul]
      change _ • _ = exteriorTildeBasicEquiv M q g (_ • _)
      rw [map_smul, hx]
      rfl)

def sheafExteriorTildeHom (M : ModuleCat A) (q : Nat) :
    sheafExterior (tilde (R := CommRingCat.of A) M) q ⟶
      tilde (R := CommRingCat.of A) (M.exteriorPower q) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (Spec (CommRingCat.of A)).ringCatSheaf.obj)).symm
    (exteriorTildeHomPresheaf M q)

theorem sheafExteriorTildeHom_basic (M : ModuleCat A) (q : Nat) (f : A)
    (v : Fin q → tildeBasicSections M f) :
    (sheafExteriorTildeHom M q).val.app (op (PrimeSpectrum.basicOpen f))
      (sheafExteriorSection (tilde (R := CommRingCat.of A) M) q
        (op (PrimeSpectrum.basicOpen f)) v) =
      exteriorTildeBasicEquiv M q f (exteriorPower.ιMulti (tildeBasicRing f) q v) := by
  let e := PresheafOfModules.sheafificationHomEquiv
    (𝟙 (Spec (CommRingCat.of A)).ringCatSheaf.obj)
    (P := exteriorPresheaf (tilde (R := CommRingCat.of A) M).val q)
    (F := tilde (R := CommRingCat.of A) (M.exteriorPower q))
  have he : e (sheafExteriorTildeHom M q) = exteriorTildeHomPresheaf M q :=
    e.apply_symm_apply _
  have he' := congrArg (fun t => t.app (op (PrimeSpectrum.basicOpen f))
    (exteriorPower.ιMulti (tildeBasicRing f) q v)) he
  change (sheafExteriorTildeHom M q).val.app _ _ = _ at he'
  exact he'.trans (basicExtend_app _ _ _ _ f _)

private def exteriorTildeGlobal (M : ModuleCat A) (q : Nat) :
    M.exteriorPower q →ₗ[A] (sheafExterior (tilde (R := CommRingCat.of A) M) q).val.obj (op ⊤) :=
  exteriorPower.alternatingMapLinearEquiv
    { toMultilinearMap :=
        (((sheafExteriorAlternatingEquiv (tilde (R := CommRingCat.of A) M) _ q (𝟙 _)).1
          (op ⊤)).toMultilinearMap.restrictScalars A).compLinearMap
            (fun _ => tildeToOpenLinear M ⊤)
      map_eq_zero_of_eq' _v _i _j hv hij :=
        (((sheafExteriorAlternatingEquiv (tilde (R := CommRingCat.of A) M) _ q (𝟙 _)).1
          (op ⊤))).map_eq_zero_of_eq _ (congrArg (tildeToOpenLinear M ⊤) hv) hij }

def sheafExteriorTildeInv (M : ModuleCat A) (q : Nat) :
    tilde (R := CommRingCat.of A) (M.exteriorPower q) ⟶
      sheafExterior (tilde (R := CommRingCat.of A) M) q :=
  tildeLift _ (exteriorTildeGlobal M q)

theorem sheafExteriorTildeInv_section (M : ModuleCat A) (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :
    (sheafExteriorTildeInv M q).val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U (exteriorPower.ιMulti A q v)) =
      sheafExteriorSection (tilde (R := CommRingCat.of A) M) q (op U)
        (fun i => tilde.toOpen (R := CommRingCat.of A) M U (v i)) := by
  change (tildeLift _ (exteriorTildeGlobal M q)).val.app (op U)
    (tildeToOpenLinear (M.exteriorPower q) U (exteriorPower.ιMulti A q v)) = _
  rw [tildeLift_toOpen]
  unfold exteriorTildeGlobal
  erw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (sheafExterior _ q).val.map (homOfLE (le_top : U ≤ ⊤)).op
    (sheafExteriorSection _ q (op ⊤) _) = _
  rw [sheafExteriorSection_restrict]
  rfl

theorem sheafExteriorTildeHom_section (M : ModuleCat A) (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :
    (sheafExteriorTildeHom M q).val.app (op U)
      (sheafExteriorSection (tilde (R := CommRingCat.of A) M) q (op U)
        (fun i => tilde.toOpen (R := CommRingCat.of A) M U (v i))) =
    tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U (exteriorPower.ιMulti A q v) := by
  apply TopCat.Presheaf.IsSheaf.section_ext (tilde (R := CommRingCat.of A) (M.exteriorPower
      q)).isSheaf
  intro x hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
  refine ⟨PrimeSpectrum.basicOpen f, hfU, hxf, ?_⟩
  change (tilde (R := CommRingCat.of A) (M.exteriorPower q)).val.map (homOfLE hfU).op
    ((sheafExteriorTildeHom M q).val.app (op U) _) = _
  rw [← PresheafOfModules.naturality_apply, sheafExteriorSection_restrict]
  change (sheafExteriorTildeHom M q).val.app (op (PrimeSpectrum.basicOpen f))
    (sheafExteriorSection _ q _ (fun i => tildeBasicToOpen M f (v i))) =
      tildeBasicToOpen (M.exteriorPower q) f (exteriorPower.ιMulti A q v)
  rw [sheafExteriorTildeHom_basic]
  exact exteriorTildeBasicEquiv_ιMulti M q f v

theorem sheafExteriorTilde_hom_ext (M : ModuleCat A) (q : Nat)
    {P : (Spec (CommRingCat.of A)).Modules}
    (a b : sheafExterior (tilde (R := CommRingCat.of A) M) q ⟶ P)
    (h : ∀ (f : A) (v : Fin q → M),
      a.val.app (op (PrimeSpectrum.basicOpen f))
        (sheafExteriorSection _ q _ (fun i => tildeBasicToOpen M f (v i))) =
      b.val.app (op (PrimeSpectrum.basicOpen f))
        (sheafExteriorSection _ q _ (fun i => tildeBasicToOpen M f (v i)))) : a = b := by
  have hb (f : A) (v : Fin q → tildeBasicSections M f) :
      a.val.app (op (PrimeSpectrum.basicOpen f)) (sheafExteriorSection _ q _ v) =
      b.val.app (op (PrimeSpectrum.basicOpen f)) (sheafExteriorSection _ q _ v) := by
    let ba := ((sheafExteriorAlternatingEquiv _ _ q a).1
      (op (PrimeSpectrum.basicOpen f))).toMultilinearMap.restrictScalars A
    let bb := ((sheafExteriorAlternatingEquiv _ _ q b).1
      (op (PrimeSpectrum.basicOpen f))).toMultilinearMap.restrictScalars A
    have he : ba = bb := by
      apply basicMultilinear_ext M q f P (PrimeSpectrum.basicOpen f) le_rfl
      exact fun v => h f v
    exact MultilinearMap.congr_fun he v
  apply sheafExterior_hom_ext
  intro U v
  apply TopCat.Presheaf.IsSheaf.section_ext P.isSheaf
  intro z hz
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hzf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz U.unop.2
  refine ⟨PrimeSpectrum.basicOpen f, hfU, hzf, ?_⟩
  change P.val.map (homOfLE hfU).op (a.val.app U _) =
    P.val.map (homOfLE hfU).op (b.val.app U _)
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply,
    sheafExteriorSection_restrict]
  exact hb f _

def sheafExteriorTildeIso (M : ModuleCat A) (q : Nat) :
    sheafExterior (tilde (R := CommRingCat.of A) M) q ≅
      tilde (R := CommRingCat.of A) (M.exteriorPower q) where
  hom := sheafExteriorTildeHom M q
  inv := sheafExteriorTildeInv M q
  hom_inv_id := by
    apply sheafExteriorTilde_hom_ext M q
    intro f v
    change (sheafExteriorTildeInv M q).val.app _ ((sheafExteriorTildeHom M q).val.app _ _) = _
    erw [sheafExteriorTildeHom_section, sheafExteriorTildeInv_section]
    rfl
  inv_hom_id := by
    apply (tilde.adjunction (R := CommRingCat.of A)).homEquiv _ _ |>.injective
    apply ModuleCat.exteriorPower.hom_ext
    apply ModuleCat.AlternatingMap.ext
    intro v
    change (sheafExteriorTildeHom M q).val.app (op ⊤)
      ((sheafExteriorTildeInv M q).val.app (op ⊤)
        (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) ⊤
          (exteriorPower.ιMulti A q v))) =
      tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) ⊤ (exteriorPower.ιMulti A q v)
    rw [sheafExteriorTildeInv_section, sheafExteriorTildeHom_section]

theorem sheafExteriorTildeIso_hom_section (M : ModuleCat A) (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :
    (sheafExteriorTildeIso M q).hom.val.app (op U)
      (sheafExteriorSection (tilde (R := CommRingCat.of A) M) q (op U)
        (fun i => tilde.toOpen (R := CommRingCat.of A) M U (v i))) =
    tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U (exteriorPower.ιMulti A q v) :=
  sheafExteriorTildeHom_section M q U v

theorem sheafExteriorTildeIso_inv_section (M : ModuleCat A) (q : Nat)
    (U : (Spec (CommRingCat.of A)).Opens) (v : Fin q → M) :
    (sheafExteriorTildeIso M q).inv.val.app (op U)
      (tilde.toOpen (R := CommRingCat.of A) (M.exteriorPower q) U (exteriorPower.ιMulti A q v)) =
      sheafExteriorSection (tilde (R := CommRingCat.of A) M) q (op U)
        (fun i => tilde.toOpen (R := CommRingCat.of A) M U (v i)) :=
  sheafExteriorTildeInv_section M q U v

private theorem tildeMap_toOpen {M N : ModuleCat A} (a : M ⟶ N)
    (U : (Spec (CommRingCat.of A)).Opens) (m : M) :
    (tilde.map (R := CommRingCat.of A) a).val.app (op U) (tildeToOpenLinear M U m) =
      tildeToOpenLinear N U (a m) :=
  congrArg (fun f => f m) (tilde.toOpen_map_app (R := CommRingCat.of A) a U)

private theorem tensorMap_section {X : Scheme} {M M' N N' : X.Modules}
    (a : M ⟶ M') (b : N ⟶ N') (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorMap a b).val.app U (sheafTensorSection M N U m n) =
      sheafTensorSection M' N' U (a.val.app U m) (b.val.app U n) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := adj.unit.naturality
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom a.val b.val)
  exact (congrArg (fun t => t.app U (m ⊗ₜ[X.presheaf.obj U] n)) h).symm

theorem sheafTensorTildeIso_natural {M M' N N' : ModuleCat A} (a : M ⟶ M') (b : N ⟶ N') :
    sheafTensorMap (tilde.map (R := CommRingCat.of A) a) (tilde.map (R := CommRingCat.of A) b) ≫
      (sheafTensorTildeIso M' N').hom =
    (sheafTensorTildeIso M N).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a.hom b.hom)) := by
  apply sheafTensorTilde_hom_ext M N
  intro f m n
  change (sheafTensorTildeIso M' N').hom.val.app _
    ((sheafTensorMap (tilde.map (R := CommRingCat.of A) a) (tilde.map (R := CommRingCat.of A)
      b)).val.app _ _) =
      (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a.hom
      b.hom))).val.app _
        ((sheafTensorTildeIso M N).hom.val.app _ _)
  rw [tensorMap_section]
  erw [tildeMap_toOpen a, tildeMap_toOpen b, sheafTensorTildeIso_hom_section,
    sheafTensorTildeIso_hom_section, tildeMap_toOpen]
  rfl

theorem sheafExteriorTildeIso_natural {M N : ModuleCat A} (a : M ⟶ N) (q : Nat) :
    sheafExteriorMap (tilde.map (R := CommRingCat.of A) a) q ≫ (sheafExteriorTildeIso N q).hom =
      (sheafExteriorTildeIso M q).hom ≫ tilde.map (R := CommRingCat.of A)
        (ModuleCat.ofHom (exteriorPower.map q a.hom)) := by
  apply sheafExteriorTilde_hom_ext M q
  intro f v
  change (sheafExteriorTildeIso N q).hom.val.app _
    ((sheafExteriorMap (tilde.map (R := CommRingCat.of A) a) q).val.app _ _) =
      (tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (exteriorPower.map q a.hom))).val.app _
        ((sheafExteriorTildeIso M q).hom.val.app _ _)
  rw [sheafExteriorMap_section]
  simp only [tildeMap_toOpen]
  erw [sheafExteriorTildeIso_hom_section, sheafExteriorTildeIso_hom_section, tildeMap_toOpen]
  change tildeToOpenLinear (N.exteriorPower q) (PrimeSpectrum.basicOpen f) _ =
    tildeToOpenLinear (N.exteriorPower q) (PrimeSpectrum.basicOpen f)
      (exteriorPower.map q a.hom (exteriorPower.ιMulti A q v))
  rw [exteriorPower.map_apply_ιMulti]
  rfl

theorem sheafExteriorTildeIso_zero (M : ModuleCat A) :
    (sheafExteriorTildeIso M 0).hom ≫
      tilde.map (R := CommRingCat.of A) (exteriorPower.zeroEquiv A M).toModuleIso.hom ≫
      (tildeSelf (R := CommRingCat.of A)).hom =
        (sheafExteriorZeroIso (tilde (R := CommRingCat.of A) M)).hom := by
  apply sheafExteriorTilde_hom_ext M 0
  intro f v
  change (tildeSelf (R := CommRingCat.of A)).hom.val.app _
    ((tilde.map (R := CommRingCat.of A) (exteriorPower.zeroEquiv A M).toModuleIso.hom).val.app _
      ((sheafExteriorTildeIso M 0).hom.val.app _ _)) = _
  erw [sheafExteriorTildeIso_hom_section, tildeMap_toOpen]
  rw [sheafExteriorZeroIso_section]
  change tildeToOpenLinear (ModuleCat.of A A) (PrimeSpectrum.basicOpen f)
    (exteriorPower.zeroEquiv A M (exteriorPower.ιMulti A 0 v)) = (1 : tildeBasicRing f)
  rw [exteriorPower.zeroEquiv_ιMulti]
  change algebraMap A (tildeBasicRing f) 1 = 1
  exact map_one _

theorem sheafExteriorTildeIso_one (M : ModuleCat A) :
    (sheafExteriorTildeIso M 1).hom ≫
      tilde.map (R := CommRingCat.of A) (exteriorPower.oneEquiv A M).toModuleIso.hom =
        (sheafExteriorOneIso (tilde (R := CommRingCat.of A) M)).hom := by
  apply sheafExteriorTilde_hom_ext M 1
  intro f v
  change (tilde.map (R := CommRingCat.of A) (exteriorPower.oneEquiv A M).toModuleIso.hom).val.app _
    ((sheafExteriorTildeIso M 1).hom.val.app _ _) = _
  erw [sheafExteriorTildeIso_hom_section, tildeMap_toOpen]
  rw [sheafExteriorOneIso_section]
  change tildeToOpenLinear M (PrimeSpectrum.basicOpen f)
    (exteriorPower.oneEquiv A M (exteriorPower.ιMulti A 1 v)) = _
  rw [exteriorPower.oneEquiv_ιMulti]

theorem tensorTildeBasicEquiv_restrict (M N : ModuleCat A) (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (x : tildeBasicSections M f ⊗[tildeBasicRing f] tildeBasicSections N f) :
    (tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val.map (homOfLE h).op
        (tensorTildeBasicEquiv M N f x) =
      tensorTildeBasicEquiv M N g
        ((PresheafOfModulesOfCommRing.Monoidal.tensorObj
          (tilde (R := CommRingCat.of A) M).val (tilde (R := CommRingCat.of A) N).val).map
            (homOfLE h).op x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => exact tensorBasic_natural M N f g h m n
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorTildeBasicEquiv_symm_restrict (M N : ModuleCat A) (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (x : tildeBasicSections (ModuleCat.of A (M ⊗[A] N)) f) :
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj
      (tilde (R := CommRingCat.of A) M).val (tilde (R := CommRingCat.of A) N).val).map
        (homOfLE h).op ((tensorTildeBasicEquiv M N f).symm x) =
      (tensorTildeBasicEquiv M N g).symm
        ((tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val.map
          (homOfLE h).op x) := by
  apply (tensorTildeBasicEquiv M N g).injective
  rw [← tensorTildeBasicEquiv_restrict, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem exteriorTildeBasicEquiv_restrict (M : ModuleCat A) (q : Nat) (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (x : ⋀[tildeBasicRing f]^q (tildeBasicSections M f)) :
    (tilde (R := CommRingCat.of A) (M.exteriorPower q)).val.map (homOfLE h).op
        (exteriorTildeBasicEquiv M q f x) =
      exteriorTildeBasicEquiv M q g
        ((exteriorPresheaf (tilde (R := CommRingCat.of A) M).val q).map (homOfLE h).op x) := by
  have hn := PresheafOfModules.naturality_apply (exteriorTildeHomPresheaf M q) (homOfLE h).op x
  unfold exteriorTildeHomPresheaf at hn
  erw [basicExtend_app, basicExtend_app] at hn
  exact hn.symm

theorem exteriorTildeBasicEquiv_symm_restrict (M : ModuleCat A) (q : Nat) (f g : A)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (x : tildeBasicSections (M.exteriorPower q) f) :
    (exteriorPresheaf (tilde (R := CommRingCat.of A) M).val q).map (homOfLE h).op
        ((exteriorTildeBasicEquiv M q f).symm x) =
      (exteriorTildeBasicEquiv M q g).symm
        ((tilde (R := CommRingCat.of A) (M.exteriorPower q)).val.map (homOfLE h).op x) := by
  apply (exteriorTildeBasicEquiv M q g).injective
  rw [← exteriorTildeBasicEquiv_restrict, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

def tildeBasicInv (f : A) : tildeBasicRing f := IsLocalization.Away.invSelf f

theorem tensorTildeBasicEquiv_fraction (M N : ModuleCat A) (f : A) (m : M) (n : N)
    (i j : Nat) :
    tensorTildeBasicEquiv M N f
      ((tildeBasicInv f ^ i • tildeBasicToOpen M f m) ⊗ₜ[tildeBasicRing f]
        (tildeBasicInv f ^ j • tildeBasicToOpen N f n)) =
      tildeBasicInv f ^ (i + j) • tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n) := by
  erw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_smul, map_smul, ← mul_smul, ← pow_add]
  erw [tensorTildeBasicEquiv_tmul]
  rfl

theorem tensorTildeBasicEquiv_symm_fraction (M N : ModuleCat A) (f : A) (m : M) (n : N)
    (k : Nat) :
    (tensorTildeBasicEquiv M N f).symm
      (tildeBasicInv f ^ k • tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n)) =
      (tildeBasicInv f ^ k • tildeBasicToOpen M f m) ⊗ₜ[tildeBasicRing f]
        tildeBasicToOpen N f n := by
  apply (tensorTildeBasicEquiv M N f).injective
  rw [LinearEquiv.apply_symm_apply]
  simpa only [Nat.add_zero, pow_zero, one_smul] using
    (tensorTildeBasicEquiv_fraction M N f m n k 0).symm

theorem exteriorTildeBasicEquiv_fraction (M : ModuleCat A) (q : Nat) (f : A)
    (v : Fin q → M) (n : Fin q → Nat) :
    exteriorTildeBasicEquiv M q f
      (exteriorPower.ιMulti (tildeBasicRing f) q
        (fun i => tildeBasicInv f ^ n i • tildeBasicToOpen M f (v i))) =
      tildeBasicInv f ^ (∑ i, n i) •
        tildeBasicToOpen (M.exteriorPower q) f (exteriorPower.ιMulti A q v) := by
  rw [AlternatingMap.map_smul_univ, map_smul, Finset.prod_pow_eq_pow_sum]
  erw [exteriorTildeBasicEquiv_ιMulti]
  rfl

theorem exteriorTildeBasicEquiv_symm_fraction (M : ModuleCat A) (q : Nat) (f : A)
    (v : Fin q → M) (k : Nat) :
    (exteriorTildeBasicEquiv M q f).symm
      (tildeBasicInv f ^ k • tildeBasicToOpen (M.exteriorPower q) f (exteriorPower.ιMulti A q v)) =
      tildeBasicInv f ^ k • exteriorPower.ιMulti (tildeBasicRing f) q
        (fun i => tildeBasicToOpen M f (v i)) := by
  apply (exteriorTildeBasicEquiv M q f).injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  erw [exteriorTildeBasicEquiv_ιMulti]
  rfl

theorem sheafTensorTildeIso_hom_fraction (M N : ModuleCat A) (f : A) (m : M) (n : N)
    (i j : Nat) :
    (sheafTensorTildeIso M N).hom.val.app (op (PrimeSpectrum.basicOpen f))
      (sheafTensorSection (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N) (op (PrimeSpectrum.basicOpen f))
        (tildeBasicInv f ^ i • tildeBasicToOpen M f m)
        (tildeBasicInv f ^ j • tildeBasicToOpen N f n)) =
      tildeBasicInv f ^ (i + j) • tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n) := by
  change (sheafTensorTildeHom M N).val.app _ _ = _
  rw [sheafTensorTildeHom_basic]
  exact tensorTildeBasicEquiv_fraction M N f m n i j

theorem sheafTensorTildeIso_inv_fraction (M N : ModuleCat A) (f : A) (m : M) (n : N)
    (k : Nat) :
    (sheafTensorTildeIso M N).inv.val.app (op (PrimeSpectrum.basicOpen f))
      (tildeBasicInv f ^ k • tildeBasicToOpen (ModuleCat.of A (M ⊗[A] N)) f (m ⊗ₜ[A] n)) =
      sheafTensorSection (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N) (op (PrimeSpectrum.basicOpen f))
        (tildeBasicInv f ^ k • tildeBasicToOpen M f m) (tildeBasicToOpen N f n) := by
  rw [map_smul]
  erw [sheafTensorTildeIso_inv_section]
  let b := (sheafTensorBilinearEquiv (tilde (R := CommRingCat.of A) M)
    (tilde (R := CommRingCat.of A) N) _ (𝟙 _)).1 (op (PrimeSpectrum.basicOpen f))
  exact (LinearMap.congr_fun (b.map_smul (tildeBasicInv f ^ k)
    (tildeBasicToOpen M f m)) (tildeBasicToOpen N f n)).symm

theorem sheafExteriorTildeIso_hom_fraction (M : ModuleCat A) (q : Nat) (f : A)
    (v : Fin q → M) (n : Fin q → Nat) :
    (sheafExteriorTildeIso M q).hom.val.app (op (PrimeSpectrum.basicOpen f))
      (sheafExteriorSection (tilde (R := CommRingCat.of A) M) q
        (op (PrimeSpectrum.basicOpen f))
        (fun i => tildeBasicInv f ^ n i • tildeBasicToOpen M f (v i))) =
      tildeBasicInv f ^ (∑ i, n i) •
        tildeBasicToOpen (M.exteriorPower q) f (exteriorPower.ιMulti A q v) := by
  change (sheafExteriorTildeHom M q).val.app _ _ = _
  rw [sheafExteriorTildeHom_basic]
  exact exteriorTildeBasicEquiv_fraction M q f v n

theorem sheafExteriorTildeIso_inv_fraction (M : ModuleCat A) (q : Nat) (f : A)
    (v : Fin q → M) (k : Nat) :
    (sheafExteriorTildeIso M q).inv.val.app (op (PrimeSpectrum.basicOpen f))
      (tildeBasicInv f ^ k • tildeBasicToOpen (M.exteriorPower q) f (exteriorPower.ιMulti A q v)) =
      tildeBasicInv f ^ k • sheafExteriorSection (tilde (R := CommRingCat.of A) M) q
        (op (PrimeSpectrum.basicOpen f)) (fun i => tildeBasicToOpen M f (v i)) := by
  rw [map_smul]
  erw [sheafExteriorTildeIso_inv_section]
  rfl

theorem tildeBasicInv_mul (f : A) :
    algebraMap A (tildeBasicRing f) f * tildeBasicInv f = 1 :=
  IsLocalization.Away.mul_invSelf f

theorem sheafTensorTildeIso_inv_natural {M M' N N' : ModuleCat A} (a : M ⟶ M') (b : N ⟶ N') :
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a.hom b.hom)) ≫
      (sheafTensorTildeIso M' N').inv =
    (sheafTensorTildeIso M N).inv ≫
      sheafTensorMap (tilde.map (R := CommRingCat.of A) a) (tilde.map (R := CommRingCat.of A)
      b) := by
  apply (cancel_epi (sheafTensorTildeIso M N).hom).1
  rw [← Category.assoc, ← sheafTensorTildeIso_natural, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem sheafExteriorTildeIso_inv_natural {M N : ModuleCat A} (a : M ⟶ N) (q : Nat) :
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (exteriorPower.map q a.hom)) ≫
      (sheafExteriorTildeIso N q).inv =
    (sheafExteriorTildeIso M q).inv ≫ sheafExteriorMap (tilde.map (R := CommRingCat.of A) a) q := by
  apply (cancel_epi (sheafExteriorTildeIso M q).hom).1
  rw [← Category.assoc, ← sheafExteriorTildeIso_natural, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem sheafTensorTildeIso_id (M N : ModuleCat A) :
    sheafTensorMap (tilde.map (R := CommRingCat.of A) (𝟙 M))
      (tilde.map (R := CommRingCat.of A) (𝟙 N)) ≫ (sheafTensorTildeIso M N).hom =
        (sheafTensorTildeIso M N).hom := by
  rw [tilde.map_id, tilde.map_id, sheafTensorMap_id, Category.id_comp]

theorem sheafExteriorTildeIso_id (M : ModuleCat A) (q : Nat) :
    sheafExteriorMap (tilde.map (R := CommRingCat.of A) (𝟙 M)) q ≫
      (sheafExteriorTildeIso M q).hom = (sheafExteriorTildeIso M q).hom := by
  rw [tilde.map_id, sheafExteriorMap_id, Category.id_comp]

theorem sheafTensorTildeIso_comp {M M' M'' N N' N'' : ModuleCat A}
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'') :
    sheafTensorMap (tilde.map (R := CommRingCat.of A) a) (tilde.map (R := CommRingCat.of A) b) ≫
      sheafTensorMap (tilde.map (R := CommRingCat.of A) a') (tilde.map (R := CommRingCat.of A) b') ≫
      (sheafTensorTildeIso M'' N'').hom =
    (sheafTensorTildeIso M N).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a.hom b.hom)) ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a'.hom b'.hom)) := by
  rw [sheafTensorTildeIso_natural, ← Category.assoc, sheafTensorTildeIso_natural, Category.assoc]

theorem sheafExteriorTildeIso_comp {M N P : ModuleCat A} (a : M ⟶ N) (b : N ⟶ P) (q : Nat) :
    sheafExteriorMap (tilde.map (R := CommRingCat.of A) a) q ≫
      sheafExteriorMap (tilde.map (R := CommRingCat.of A) b) q ≫ (sheafExteriorTildeIso P q).hom =
    (sheafExteriorTildeIso M q).hom ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (exteriorPower.map q a.hom)) ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (exteriorPower.map q b.hom)) := by
  rw [sheafExteriorTildeIso_natural, ← Category.assoc, sheafExteriorTildeIso_natural,
      Category.assoc]

theorem sheafTensorTildeIso_inv_comp {M M' M'' N N' N'' : ModuleCat A}
    (a : M ⟶ M') (b : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ N'') :
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a.hom b.hom)) ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (TensorProduct.map a'.hom b'.hom)) ≫
      (sheafTensorTildeIso M'' N'').inv =
    (sheafTensorTildeIso M N).inv ≫
      sheafTensorMap (tilde.map (R := CommRingCat.of A) a) (tilde.map (R := CommRingCat.of A) b) ≫
      sheafTensorMap (tilde.map (R := CommRingCat.of A) a') (tilde.map (R := CommRingCat.of A)
      b') := by
  rw [sheafTensorTildeIso_inv_natural, ← Category.assoc,
    sheafTensorTildeIso_inv_natural, Category.assoc]

theorem sheafExteriorTildeIso_inv_comp {M N P : ModuleCat A} (a : M ⟶ N) (b : N ⟶ P) (q : Nat) :
    tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (exteriorPower.map q a.hom)) ≫
      tilde.map (R := CommRingCat.of A) (ModuleCat.ofHom (exteriorPower.map q b.hom)) ≫
      (sheafExteriorTildeIso P q).inv =
    (sheafExteriorTildeIso M q).inv ≫
      sheafExteriorMap (tilde.map (R := CommRingCat.of A) a) q ≫
      sheafExteriorMap (tilde.map (R := CommRingCat.of A) b) q := by
  rw [sheafExteriorTildeIso_inv_natural, ← Category.assoc,
    sheafExteriorTildeIso_inv_natural, Category.assoc]

theorem sheafTensorTildeIso_restrict (M N : ModuleCat A)
    {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U)
    (x : (sheafTensor (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).val.obj (op U)) :
    (tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val.map (homOfLE h).op
      ((sheafTensorTildeIso M N).hom.val.app (op U) x) =
    (sheafTensorTildeIso M N).hom.val.app (op V)
      ((sheafTensor (tilde (R := CommRingCat.of A) M)
        (tilde (R := CommRingCat.of A) N)).val.map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply (sheafTensorTildeIso M N).hom.val
    (homOfLE h).op x).symm

theorem sheafTensorTildeIso_inv_restrict (M N : ModuleCat A)
    {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U)
    (x : (tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val.obj (op U)) :
    (sheafTensor (tilde (R := CommRingCat.of A) M)
      (tilde (R := CommRingCat.of A) N)).val.map (homOfLE h).op
      ((sheafTensorTildeIso M N).inv.val.app (op U) x) =
    (sheafTensorTildeIso M N).inv.val.app (op V)
      ((tilde (R := CommRingCat.of A) (ModuleCat.of A (M ⊗[A] N))).val.map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply (sheafTensorTildeIso M N).inv.val
    (homOfLE h).op x).symm

theorem sheafExteriorTildeIso_restrict (M : ModuleCat A) (q : Nat)
    {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U)
    (x : (sheafExterior (tilde (R := CommRingCat.of A) M) q).val.obj (op U)) :
    (tilde (R := CommRingCat.of A) (M.exteriorPower q)).val.map (homOfLE h).op
      ((sheafExteriorTildeIso M q).hom.val.app (op U) x) =
    (sheafExteriorTildeIso M q).hom.val.app (op V)
      ((sheafExterior (tilde (R := CommRingCat.of A) M) q).val.map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply (sheafExteriorTildeIso M q).hom.val
    (homOfLE h).op x).symm

theorem sheafExteriorTildeIso_inv_restrict (M : ModuleCat A) (q : Nat)
    {U V : (Spec (CommRingCat.of A)).Opens} (h : V ≤ U)
    (x : (tilde (R := CommRingCat.of A) (M.exteriorPower q)).val.obj (op U)) :
    (sheafExterior (tilde (R := CommRingCat.of A) M) q).val.map (homOfLE h).op
      ((sheafExteriorTildeIso M q).inv.val.app (op U) x) =
    (sheafExteriorTildeIso M q).inv.val.app (op V)
      ((tilde (R := CommRingCat.of A) (M.exteriorPower q)).val.map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply (sheafExteriorTildeIso M q).inv.val
    (homOfLE h).op x).symm

end Projective.GeometricCohomology
