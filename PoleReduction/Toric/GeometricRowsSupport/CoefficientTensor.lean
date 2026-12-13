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

/-! ## Canonical global generators of the character basis -/

local instance (pX : X ⟶ Spec (CommRingCat.of R)) :
    (SheafOfModules.pushforward.{0} pX.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction pX).isRightAdjoint

private theorem coefficientBasis_tildeFinsupp_injection {I : Type} (i : I) :
    (tilde.functor (CommRingCat.of R)).map
        (ModuleCat.ofHom (Finsupp.lsingle i (R := R) (M := R))) ≫
        (tildeFinsupp (R := CommRingCat.of R) I).hom =
      SheafOfModules.ιFree i := by
  let : (tilde.functor (CommRingCat.of R)).IsLeftAdjoint :=
    (tilde.adjunction (R := CommRingCat.of R)).isLeftAdjoint
  let H : IsColimit ((tilde.functor (CommRingCat.of R)).mapCocone
      (ModuleCat.finsuppCocone R R I)) :=
    isColimitOfPreserves (tilde.functor (CommRingCat.of R))
    (ModuleCat.finsuppCoconeIsColimit (CommRingCat.of R) (CommRingCat.of R) I)
  let e : (Discrete.functor fun (_ : I) ↦ ModuleCat.of (CommRingCat.of R) (CommRingCat.of R)) ⋙
      tilde.functor (CommRingCat.of R) ≅
        Discrete.functor fun _ ↦ SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf :=
    Discrete.natIso (fun _ ↦ tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm _).symm H)
    (coproductIsCoproduct _) (Discrete.mk i)
  change (𝟙 _ ≫ (tilde.functor (CommRingCat.of R)).map
      (ModuleCat.ofHom (Finsupp.lsingle i (R := R) (M := R)))) ≫
        (tildeFinsupp (R := CommRingCat.of R) I).hom =
      SheafOfModules.ιFree i at h
  simpa only [Category.id_comp] using h

private theorem coefficientBasis_generator_eq_unit
    (pX : X ⟶ Spec (CommRingCat.of R)) (V : ModuleCat R) :
    coefficientSheafGenerator pX V =
      ((tilde.adjunction (R := CommRingCat.of R)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction pX)).unit.app V := by
  unfold coefficientSheafGenerator coefficientSheafHomEquiv
  change (tilde.adjunction (R := CommRingCat.of R)).homEquiv V _
    ((Scheme.Modules.pullbackPushforwardAdjunction pX).homEquiv
      ((tilde.functor (CommRingCat.of R)).obj V) _ (𝟙 _)) = _
  rw [Adjunction.homEquiv_id, Adjunction.homEquiv_unit]
  exact (Adjunction.comp_unit_app _ _ _).symm

private theorem coefficientBasis_generator_naturality
    (pX : X ⟶ Spec (CommRingCat.of R)) {V W : ModuleCat R} (g : V ⟶ W) :
    coefficientSheafGenerator pX V ≫
        (coefficientSectionsFunctor pX).map
          ((Scheme.Modules.pullback pX).map ((tilde.functor _).map g)) =
      g ≫ coefficientSheafGenerator pX W := by
  rw [coefficientBasis_generator_eq_unit, coefficientBasis_generator_eq_unit]
  exact (((tilde.adjunction (R := CommRingCat.of R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction pX)).unit.naturality g).symm

private theorem coefficientBasis_injection (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) {I : Type} (b : Module.Basis I R V) (i : I) :
    (Scheme.Modules.pullback pX).map
        ((tilde.functor (CommRingCat.of R)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton R V (b i)))) ≫
        (coefficientSheafBasisIso pX V b).hom =
      SheafOfModules.pullbackObjUnitToUnit pX.toRingCatSheafHom ≫
        SheafOfModules.ιFree i := by
  let g : ModuleCat.of R R ⟶ V :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R V (b i))
  have hg : g ≫ b.repr.toModuleIso.hom =
      ModuleCat.ofHom (Finsupp.lsingle i (R := R) (M := R)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change b.repr (r • b i) = Finsupp.single i r
    rw [map_smul, b.repr_self, Finsupp.smul_single_one]
  have ht : (tilde.functor (CommRingCat.of R)).map g ≫
      ((tilde.functor (CommRingCat.of R)).map b.repr.toModuleIso.hom ≫
        (tildeFinsupp (R := CommRingCat.of R) I).hom) =
        SheafOfModules.ιFree i := by
    rw [← Functor.map_comp_assoc, hg, coefficientBasis_tildeFinsupp_injection]
  change (Scheme.Modules.pullback pX).map ((tilde.functor _).map g) ≫
      ((Scheme.Modules.pullback pX).map
        ((tilde.functor _).map b.repr.toModuleIso.hom ≫
          (tildeFinsupp I).hom) ≫
        (SheafOfModules.pullbackObjFreeIso pX.toRingCatSheafHom I).hom) = _
  rw [← Functor.map_comp_assoc, ht]
  exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
    pX.toRingCatSheafHom i

private def coefficientBasis_unitMap (pX : X ⟶ Spec (CommRingCat.of R)) :
    coefficientSheaf pX (ModuleCat.of R R) ⟶
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  SheafOfModules.pullbackObjUnitToUnit pX.toRingCatSheafHom

private theorem coefficientBasis_unit_generator (pX : X ⟶ Spec (CommRingCat.of R)) :
    (coefficientBasis_unitMap pX).val.app (op ⊤)
        (coefficientSheafGenerator pX (ModuleCat.of R R) (1 : R)) =
      (1 : X.presheaf.obj (op ⊤)) := by
  let a := coefficientBasis_unitMap pX
  have h := coefficientSheafHomEquiv_generator pX (ModuleCat.of R R)
    (SheafOfModules.unit X.ringCatSheaf) a
  have ha : (Scheme.Modules.pullbackPushforwardAdjunction pX).homEquiv _ _ a =
      SheafOfModules.unitToPushforwardObjUnit pX.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have he := ConcreteCategory.congr_hom h (1 : R)
  change _ = a.val.app (op ⊤)
    (coefficientSheafGenerator pX (ModuleCat.of R R) (1 : R)) at he
  rw [← he]
  unfold coefficientSheafHomEquiv
  change (tilde.adjunction (R := CommRingCat.of R)).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction pX).homEquiv _ _ a) (1 : R) = _
  erw [ha, Adjunction.homEquiv_unit]
  change pX.appTop ((tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R R) ⊤)
    (1 : R)) = _
  have h1 : (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R R) ⊤) (1 : R) =
      (1 : (Spec (CommRingCat.of R)).presheaf.obj (op ⊤)) := by
    exact StructureSheaf.const_one (R := R) (A := R) _
  rw [h1, map_one]

private theorem coefficientBasis_hom_generator (pX : X ⟶ Spec (CommRingCat.of R))
    (V : ModuleCat R) {I : Type} (b : Module.Basis I R V) (i : I) :
    (coefficientSheafBasisIso pX V b).hom.val.app (op Top.top)
      (coefficientSheafGenerator pX V (b i)) =
        (SheafOfModules.ιFree (R := X.ringCatSheaf) i).val.app (op Top.top)
          (1 : X.presheaf.obj (op Top.top)) := by
  have hu := coefficientBasis_unit_generator pX
  let g : ModuleCat.of R R ⟶ V :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R V (b i))
  let e := coefficientSheafBasisIso pX V b
  let G := coefficientSectionsFunctor pX
  have h := congrArg (fun k => k ≫ G.map e.hom) (coefficientBasis_generator_naturality pX g)
  rw [Category.assoc, ← G.map_comp] at h
  rw [coefficientBasis_injection pX V b i] at h
  have h1 := ConcreteCategory.congr_hom h (1 : R)
  change (SheafOfModules.ιFree (R := X.ringCatSheaf) i).val.app (op Top.top)
      ((coefficientBasis_unitMap pX).val.app (op Top.top)
        (coefficientSheafGenerator pX (ModuleCat.of R R) (1 : R))) =
    e.hom.val.app (op Top.top) (coefficientSheafGenerator pX V ((1 : R) • b i)) at h1
  rw [hu, one_smul] at h1
  exact h1.symm

private theorem characterBasisSection_top (pX : X ⟶ Spec (CommRingCat.of R))
    (s : Type) [Fintype s] (j : Nat) (S : Set.powersetCard s j) :
    characterBasisSection pX s j S (op Top.top) =
      characterSourceGlobalSection pX s j (characterCoefficientBasis R s j S) := by
  let e := characterExteriorSourceBasisIso pX s j
  let B := fun _ : Set.powersetCard s j =>
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  have hi : biproduct.ι B S ≫ (biproduct.isoCoproduct B).hom =
      SheafOfModules.ιFree S := by
    rw [biproduct.isoCoproduct_hom, biproduct.ι_desc]
    rfl
  have hb := coefficientBasis_hom_generator pX (characterCoefficientModule R s j)
    (characterCoefficientBasis R s j) S
  change e.hom.val.app (op Top.top)
    (characterSourceGlobalSection pX s j (characterCoefficientBasis R s j S)) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf) S).val.app (op Top.top)
        (1 : X.presheaf.obj (op Top.top)) at hb
  change e.inv.val.app (op Top.top)
      ((biproduct.ι B S ≫ (biproduct.isoCoproduct B).hom).val.app (op Top.top)
        (1 : X.presheaf.obj (op Top.top))) = _
  rw [hi]
  exact (congrArg (e.inv.val.app (op Top.top)) hb.symm).trans
    (congrArg (fun k : characterExteriorSource pX s j ⟶
      characterExteriorSource pX s j =>
    k.val.app (op Top.top)
      (characterSourceGlobalSection pX s j (characterCoefficientBasis R s j S)))
        e.hom_inv_id)

/-- The coefficient wedge basis is the restriction of the canonical global section. -/
theorem characterBasisSection_eq_restrict
    (pX : Quiver.Hom X (Spec (CommRingCat.of R))) (s : Type) [Fintype s] (j : Nat)
    (S : Set.powersetCard s j) (U : Opposite X.Opens) :
    characterBasisSection pX s j S U =
      (characterExteriorSource pX s j).val.map (homOfLE le_top).op
        (characterSourceGlobalSection pX s j (characterCoefficientBasis R s j S)) := by
  rw [← characterBasisSection_restrict pX s j S (homOfLE le_top).op,
    characterBasisSection_top]

end Projective.GeometricCohomology.ToricRowsSupport
