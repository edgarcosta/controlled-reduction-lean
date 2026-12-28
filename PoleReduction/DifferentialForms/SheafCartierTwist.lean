import PoleReduction.DifferentialForms.SheafCartierData
import PoleReduction.DifferentialForms.SheafTensor

/-! Reciprocal Cartier twists use the duals of the actual ideal sheaf powers. -/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Projective.GeometricCohomology

universe u

variable {X : Scheme.{u}}

local instance (U : X.Opens) :
    CommRing ((SheafOfModules.unit X.ringCatSheaf).val.obj (op U)) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

local instance (M : X.Modules) (V : X.Opens) :
    Module (X.presheaf.obj (op V)) (M.val.obj (op V)) :=
  (M.val.obj (op V)).isModule

-- The public tensor API fixes Scheme.{0}; these operations retain the universe
-- of the Cartier input while using the same sheafification construction.
private def twistTensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)

private def twistBilinear (M N P : X.Modules) :=
  { b : forall U : Opposite X.Opens,
      LinearMap (RingHom.id (X.presheaf.obj U)) (M.val.obj U)
        (LinearMap (RingHom.id (X.presheaf.obj U)) (N.val.obj U) (P.val.obj U)) //
    forall {U V : Opposite X.Opens} (i : Quiver.Hom U V)
      (m : M.val.obj U) (n : N.val.obj U),
      P.val.map i (b U m n) = b V (M.val.map i m) (N.val.map i n) }

private def twistTensorBilinearEquiv (M N P : X.Modules) :
    Equiv (Quiver.Hom (twistTensor M N) P) (twistBilinear M N P) :=
  Equiv.trans (PresheafOfModules.sheafificationHomEquiv
    (CategoryStruct.id X.ringCatSheaf.obj))
    { toFun := fun f => Subtype.mk
        (fun U => (TensorProduct.lift.equiv (RingHom.id _) _ _ _).symm (f.app U).hom)
        (fun i m n => (PresheafOfModules.naturality_apply f i
          (TensorProduct.tmul _ m n)).symm)
      invFun := fun b =>
        { app := fun U => ModuleCat.ofHom (TensorProduct.lift (b.val U))
          naturality := by
            intro U V i
            apply ModuleCat.MonoidalCategory.tensor_ext
            intro m n
            exact (b.property i m n).symm }
      left_inv := fun f => by
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro m n
        rfl
      right_inv := fun b => by
        apply Subtype.ext
        funext U
        apply LinearMap.ext
        intro m
        apply LinearMap.ext
        intro n
        rfl }

private def twistTensorMap {M M' N N' : X.Modules}
    (f : Quiver.Hom M M') (g : Quiver.Hom N N') :
    Quiver.Hom (twistTensor M N) (twistTensor M' N') :=
  (PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom f.val g.val)

private theorem twistTensorMap_id (M N : X.Modules) :
    twistTensorMap (CategoryStruct.id M) (CategoryStruct.id N) =
      CategoryStruct.id (twistTensor M N) := by
  have h : PresheafOfModulesOfCommRing.Monoidal.tensorHom
      (CategoryStruct.id M.val) (CategoryStruct.id N.val) = CategoryStruct.id
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val) := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    rfl
  unfold twistTensorMap
  rw [show (CategoryStruct.id M : Quiver.Hom M M).val = CategoryStruct.id M.val from rfl,
    show (CategoryStruct.id N : Quiver.Hom N N).val = CategoryStruct.id N.val from rfl, h]
  exact CategoryTheory.Functor.map_id _ _

private theorem twistTensorMap_comp {M M' M'' N N' N'' : X.Modules}
    (f : Quiver.Hom M M') (f' : Quiver.Hom M' M'')
    (g : Quiver.Hom N N') (g' : Quiver.Hom N' N'') :
    twistTensorMap (CategoryStruct.comp f f') (CategoryStruct.comp g g') =
      CategoryStruct.comp (twistTensorMap f g) (twistTensorMap f' g') := by
  unfold twistTensorMap
  rw [<- Functor.map_comp]
  congr 1
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  rfl

private abbrev dualFamily (M : X.Modules) (U : X.Opens) :=
  forall V : {V : X.Opens // V <= U},
    Module.Dual (X.presheaf.obj (op V.val)) (M.val.obj (op V.val))

private instance dualFamilyModule (M : X.Modules) (U : X.Opens) :
    Module (X.presheaf.obj (op U)) (dualFamily M U) := by
  letI : forall V : {V : X.Opens // V <= U},
      Module (X.presheaf.obj (op U))
        (Module.Dual (X.presheaf.obj (op V.val)) (M.val.obj (op V.val))) :=
    fun V => Module.compHom _ (X.presheaf.map (homOfLE V.property).op).hom
  exact Pi.module _ _ _

private theorem restrict_comp {U V W : X.Opens} (h : V <= U) (i : W <= V)
    (a : X.presheaf.obj (op U)) :
    X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE (i.trans h)).op a := by
  rw [<- CommRingCat.comp_apply, <- X.presheaf.map_comp]
  rfl

private def dualSections (M : X.Modules) (U : X.Opens) :
    Submodule (X.presheaf.obj (op U)) (dualFamily M U) where
  carrier := {f | forall (V : X.Opens) (hV : V <= U) (W : X.Opens) (hW : W <= U)
      (i : W <= V) (a : M.val.obj (op V)),
    f (Subtype.mk W hW) (M.val.map (homOfLE i).op a) =
      X.presheaf.map (homOfLE i).op (f (Subtype.mk V hV) a)}
  zero_mem' := by
    intro V hV W hW i a
    change (0 : X.presheaf.obj (op W)) = X.presheaf.map (homOfLE i).op 0
    simp
  add_mem' := by
    intro f g hf hg V hV W hW i a
    change f (Subtype.mk W hW) _ + g (Subtype.mk W hW) _ = _
    rw [hf V hV W hW i a, hg V hV W hW i a]
    exact (map_add _ _ _).symm
  smul_mem' := by
    intro r f hf V hV W hW i a
    change X.presheaf.map (homOfLE hW).op r * f (Subtype.mk W hW) _ =
      X.presheaf.map (homOfLE i).op
        (X.presheaf.map (homOfLE hV).op r * f (Subtype.mk V hV) a)
    rw [map_mul, restrict_comp, hf V hV W hW i a]

private def dualRestrict (M : X.Modules) {U V : X.Opens} (i : V <= U) :
    AddMonoidHom (dualSections M U) (dualSections M V) where
  toFun f := Subtype.mk (fun W => f.val (Subtype.mk W.val (W.property.trans i)))
    (fun W hW Z hZ h a => f.property W (hW.trans i) Z (hZ.trans i) h a)
  map_zero' := rfl
  map_add' _ _ := rfl

private def dualAbelianPresheaf (M : X.Modules) :
    Functor (Opposite X.Opens) AddCommGrpCat where
  obj U := AddCommGrpCat.of (dualSections M U.unop)
  map i := AddCommGrpCat.ofHom (dualRestrict M (leOfHom i.unop))
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    apply Subtype.ext
    funext W
    rfl
  map_comp i j := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    apply Subtype.ext
    funext W
    rfl

private instance (M : X.Modules) (U : Opposite X.Opens) :
    Module (X.ringCatSheaf.obj.obj U) ((dualAbelianPresheaf M).obj U) :=
  inferInstanceAs (Module (X.presheaf.obj U) (dualSections M U.unop))

private def dualPresheaf (M : X.Modules) : X.PresheafOfModules :=
  PresheafOfModules.ofPresheaf (dualAbelianPresheaf M) (by
    intro U V i r f
    apply Subtype.ext
    funext W
    apply LinearMap.ext
    intro a
    change X.presheaf.map (homOfLE (W.property.trans (leOfHom i.unop))).op r * _ =
      X.presheaf.map (homOfLE W.property).op (X.presheaf.map i r) * _
    exact congrArg (fun z => z * f.val (Subtype.mk W.val _) a)
      (restrict_comp (leOfHom i.unop) W.property (show X.presheaf.obj U from r)).symm)

private def dualMap {M N : X.Modules} (f : Quiver.Hom M N) :
    Quiver.Hom (dualPresheaf N) (dualPresheaf M) where
  app U := ModuleCat.ofHom
    { toFun := fun a => Subtype.mk
        (fun V => (a.val V).comp (f.val.app (op V.val)).hom)
        (by
          intro V hV W hW i x
          change a.val (Subtype.mk W hW) (f.val.app _ (M.val.map (homOfLE i).op x)) = _
          rw [PresheafOfModules.naturality_apply]
          exact a.property V hV W hW i (f.val.app _ x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext V
    rfl

private abbrev idealInclusion (I : X.IdealSheafData) : Quiver.Hom I.subscheme X :=
  CategoryStruct.comp I.subschemeIso.hom I.gluedTo

private def idealQuotientMap (I : X.IdealSheafData) :
    Quiver.Hom (SheafOfModules.unit X.ringCatSheaf)
      ((Scheme.Modules.pushforward (idealInclusion I)).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) where
  val :=
    { app := fun U => ModuleCat.ofHom
        (X := (SheafOfModules.unit X.ringCatSheaf).val.obj U)
        (Y := ((Scheme.Modules.pushforward (idealInclusion I)).obj
          (SheafOfModules.unit I.subscheme.ringCatSheaf)).val.obj U)
        { toFun := fun a => (idealInclusion I).app U.unop a
          map_add' := map_add _
          map_smul' := fun r a => by
            change X.presheaf.obj U at r a
            change (idealInclusion I).app U.unop ((r : X.presheaf.obj U) * (a : X.presheaf.obj U)) =
              (idealInclusion I).app U.unop r * (idealInclusion I).app U.unop a
            exact map_mul _ r a }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact (congrArg (fun f => (CommRingCat.Hom.hom f) a)
          ((idealInclusion I).c.naturality i)) }

private def cartierIdeal (D : EffectiveCartierData X) : X.Modules :=
  Subobject.underlying.obj (Limits.kernelSubobject (idealQuotientMap D.val))

private def cartierIdealPower (D : EffectiveCartierData X) : Nat -> X.Modules :=
  Nat.rec (SheafOfModules.unit X.ringCatSheaf)
    (fun _ M => twistTensor (cartierIdeal D) M)

private def dualUnitEquiv (U : X.Opens) :
    LinearEquiv (RingHom.id (X.presheaf.obj (op U)))
      (dualSections (SheafOfModules.unit X.ringCatSheaf) U) (X.presheaf.obj (op U)) where
  toFun f := f.val (Subtype.mk U le_rfl) (1 : X.presheaf.obj (op U))
  invFun a := Subtype.mk
    (fun V =>
      { toFun := fun b => by
          change X.presheaf.obj (op V.val) at b
          exact X.presheaf.map (homOfLE V.property).op a * b
        map_add' := by
          intro b c
          change X.presheaf.obj (op V.val) at b c
          exact mul_add _ _ _
        map_smul' := by
          intro r b
          change X.presheaf.obj (op V.val) at b
          change _ * (r * b) = r * (_ * b)
          ring })
    (by
      intro V hV W hW i b
      change X.presheaf.obj (op V) at b
      change X.presheaf.map (homOfLE hW).op a * X.presheaf.map (homOfLE i).op b =
        X.presheaf.map (homOfLE i).op
          (X.presheaf.map (homOfLE hV).op a * b)
      rw [map_mul, restrict_comp])
  left_inv f := by
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro a
    change X.presheaf.obj (op V.val) at a
    change X.presheaf.map (homOfLE V.property).op
      (f.val (Subtype.mk U le_rfl) (1 : X.presheaf.obj (op U))) * a = f.val V a
    have h := f.property U le_rfl V.val V.property V.property (1 : X.presheaf.obj (op U))
    change f.val V (X.presheaf.map (homOfLE V.property).op 1) = _ at h
    rw [map_one] at h
    rw [<- h, mul_comm]
    simpa using ((f.val V).map_smul a (1 : X.presheaf.obj (op V.val))).symm
  right_inv a := by
    change X.presheaf.map (homOfLE le_rfl).op a * 1 = a
    simp
  map_add' := fun _ _ => rfl
  map_smul' := by
    intro r f
    change X.presheaf.map (homOfLE le_rfl).op r * _ = r * _
    have h := X.presheaf.map_id (op U)
    change X.presheaf.map (CategoryStruct.id (op U)) r * _ = _
    rw [h]
    rfl

private def dualUnitIso :
    CategoryTheory.Iso (dualPresheaf (SheafOfModules.unit X.ringCatSheaf))
      (SheafOfModules.unit X.ringCatSheaf).val :=
  PresheafOfModules.isoMk
    (fun U => (dualUnitEquiv U.unop).toModuleIso)
    (by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change f.val (Subtype.mk V.unop (leOfHom i.unop)) (1 : X.presheaf.obj V) =
        X.presheaf.map i (f.val (Subtype.mk U.unop le_rfl) (1 : X.presheaf.obj U))
      have h := f.property U.unop le_rfl V.unop (leOfHom i.unop)
        (leOfHom i.unop) (1 : X.presheaf.obj U)
      change f.val (Subtype.mk V.unop _) (X.presheaf.map i 1) = _ at h
      have he : (homOfLE (leOfHom i.unop)).op = i := Subsingleton.elim _ _
      rw [he, map_one] at h
      exact h)

/-- The reciprocal twist is the sheafified dual of the actual ideal's tensor power. -/
def cartierTwist (D : EffectiveCartierData X) (m : Nat) : X.Modules :=
  (PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).obj
    (dualPresheaf (cartierIdealPower D m))

/-- Evaluation at the unit identifies the zeroth twist with the structure sheaf. -/
def cartierTwist_zero (D : EffectiveCartierData X) :
    CategoryTheory.Iso (cartierTwist D 0) (SheafOfModules.unit X.ringCatSheaf) :=
  CategoryTheory.Iso.trans
    ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).mapIso
      dualUnitIso)
    ((asIso (PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id X.ringCatSheaf.obj)).counit).app
        (SheafOfModules.unit X.ringCatSheaf))

private def idealSection (D : EffectiveCartierData X) (U : Opposite X.Opens) :
    LinearMap (RingHom.id (X.presheaf.obj U))
      ((cartierIdeal D).val.obj U) (X.presheaf.obj U) :=
  (Limits.kernelSubobject (idealQuotientMap D.val)).arrow.val.app U |>.hom

private def idealPowerStep (D : EffectiveCartierData X) (m : Nat) :
    Quiver.Hom (cartierIdealPower D (m + 1)) (cartierIdealPower D m) :=
  (twistTensorBilinearEquiv (cartierIdeal D) (cartierIdealPower D m)
    (cartierIdealPower D m)).symm
      (Subtype.mk
        (fun U => (LinearMap.lsmul (X.presheaf.obj U)
          ((cartierIdealPower D m).val.obj U)).comp (idealSection D U))
        (by
          intro U V i a b
          change (cartierIdealPower D m).val.map i (SMul.smul (idealSection D U a) b) =
            SMul.smul (idealSection D V ((cartierIdeal D).val.map i a))
              ((cartierIdealPower D m).val.map i b)
          erw [PresheafOfModules.map_smul]
          have h := PresheafOfModules.naturality_apply
            (Limits.kernelSubobject (idealQuotientMap D.val)).arrow.val i a
          change idealSection D V ((cartierIdeal D).val.map i a) =
            X.presheaf.map i (idealSection D U a) at h
          rw [h]
          rfl))

/-- Successor maps are dual to the inclusions of successive ideal powers. -/
def cartierTwistSucc (D : EffectiveCartierData X) (m : Nat) :
    Quiver.Hom (cartierTwist D m) (cartierTwist D (m + 1)) :=
  (PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
    (dualMap (idealPowerStep D m))

/-- The section starts at degree zero and follows the successive ideal inclusions. -/
def cartierTwistSection (D : EffectiveCartierData X) : forall m : Nat,
    Quiver.Hom (SheafOfModules.unit X.ringCatSheaf) (cartierTwist D m) :=
  Nat.rec (cartierTwist_zero D).inv
    (fun m s => CategoryStruct.comp s (cartierTwistSucc D m))

@[simp]
theorem cartierTwistSection_zero (D : EffectiveCartierData X) :
    cartierTwistSection D 0 = (cartierTwist_zero D).inv := rfl

theorem cartierTwistSection_succ (D : EffectiveCartierData X) (m : Nat) :
    cartierTwistSection D (m + 1) =
      CategoryStruct.comp (cartierTwistSection D m) (cartierTwistSucc D m) := rfl

private def tensorUnitIso (M : X.Modules) :
    CategoryTheory.Iso (twistTensor (SheafOfModules.unit X.ringCatSheaf) M) M :=
  CategoryTheory.Iso.trans
    ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).mapIso
      (PresheafOfModulesOfCommRing.isoMk
        (fun U => (TensorProduct.lid (X.presheaf.obj U) (M.val.obj U)).toModuleIso)
        (by
          intro U V i
          apply ModuleCat.MonoidalCategory.tensor_ext
          intro a b
          exact (M.val.map_smul i a b).symm)))
    ((asIso (PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id X.ringCatSheaf.obj)).counit).app M)

private def tensorIso {M M' N N' : X.Modules}
    (e : CategoryTheory.Iso M M') (f : CategoryTheory.Iso N N') :
    CategoryTheory.Iso (twistTensor M N) (twistTensor M' N') where
  hom := twistTensorMap e.hom f.hom
  inv := twistTensorMap e.inv f.inv
  hom_inv_id := by
    rw [<- twistTensorMap_comp, e.hom_inv_id, f.hom_inv_id, twistTensorMap_id]
  inv_hom_id := by
    rw [<- twistTensorMap_comp, e.inv_hom_id, f.inv_hom_id, twistTensorMap_id]

private def dualIso {M N : X.Modules} (e : CategoryTheory.Iso M N) :
    CategoryTheory.Iso (dualPresheaf M) (dualPresheaf N) where
  hom := dualMap e.inv
  inv := dualMap e.hom
  hom_inv_id := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro a
    change f.val V (e.inv.val.app _ (e.hom.val.app _ a)) = f.val V a
    have h := congrArg (fun f : Quiver.Hom M M => f.val.app (op V.val) a) e.hom_inv_id
    exact congrArg (f.val V) h
  inv_hom_id := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro a
    change f.val V (e.hom.val.app _ (e.inv.val.app _ a)) = f.val V a
    have h := congrArg (fun f : Quiver.Hom N N => f.val.app (op V.val) a) e.inv_hom_id
    exact congrArg (f.val V) h

private theorem emptyQuotientMap (X : Scheme.{u}) :
    idealQuotientMap (zeroCartierData X).val = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let I := (zeroCartierData X).val
  let : IsEmpty I.subscheme :=
    inferInstanceAs (IsEmpty (Top.top : X.IdealSheafData).subscheme)
  have he : (TopologicalSpace.Opens.map (idealInclusion I).base).obj U.unop = Bot.bot :=
    Subsingleton.elim _ _
  let : Subsingleton (I.subscheme.presheaf.obj
      (op ((TopologicalSpace.Opens.map (idealInclusion I).base).obj U.unop))) :=
    CommRingCat.subsingleton_of_isTerminal (I.subscheme.sheaf.isTerminalOfEqEmpty he)
  change (idealInclusion I).app U.unop a = 0
  exact Subsingleton.elim _ _

private def emptyIdealIso (X : Scheme.{u}) :
    CategoryTheory.Iso (cartierIdeal (zeroCartierData X))
      (SheafOfModules.unit X.ringCatSheaf) :=
  CategoryTheory.Iso.trans (Limits.kernelSubobjectIso _)
    (CategoryTheory.Iso.trans (Limits.kernelIsoOfEq (emptyQuotientMap X))
      Limits.kernelZeroIsoSource)

private def emptyIdealPowerIso (X : Scheme.{u}) : forall m : Nat,
    CategoryTheory.Iso (cartierIdealPower (zeroCartierData X) m)
      (SheafOfModules.unit X.ringCatSheaf) :=
  Nat.rec (CategoryTheory.Iso.refl _)
    (fun _ e => CategoryTheory.Iso.trans (tensorIso (emptyIdealIso X) e) (tensorUnitIso _))

/-- Evaluation identifies every reciprocal power of the unit ideal with the structure sheaf. -/
def cartierTwist_empty (X : Scheme.{u}) (m : Nat) :
    CategoryTheory.Iso (cartierTwist (zeroCartierData X) m)
      (SheafOfModules.unit X.ringCatSheaf) :=
  CategoryTheory.Iso.trans
    ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).mapIso
      (dualIso (emptyIdealPowerIso X m)))
    (cartierTwist_zero (zeroCartierData X))


/-- The actual Cartier ideal, realized as the kernel of the quotient sheaf map. -/
abbrev cartierIdealModule (D : EffectiveCartierData X) : X.Modules := cartierIdeal D

instance cartierIdealModuleSectionsModule (D : EffectiveCartierData X) (U : X.Opens) :
    Module (X.presheaf.obj (op U)) ((cartierIdealModule D).val.obj (op U)) :=
  ((cartierIdealModule D).val.obj (op U)).isModule

private theorem idealInclusion_eq (I : X.IdealSheafData) :
    idealInclusion I = ((Scheme.IdealSheafData.subschemeFunctor X).obj (op I)).hom := by
  dsimp only [Scheme.IdealSheafData.subschemeFunctor, Over.mk_hom]
  exact (Scheme.Hom.copyBase_eq _ _ _).symm

private def idealSectionsKernelIso (D : EffectiveCartierData X) (U : X.Opens) :
    CategoryTheory.Iso
      (ModuleCat.of (X.presheaf.obj (op U)) ((cartierIdeal D).val.obj (op U)))
      (ModuleCat.of (X.presheaf.obj (op U))
        ((idealQuotientMap D.val).val.app (op U)).hom.ker) :=
  CategoryTheory.Iso.trans
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso
      (Limits.kernelSubobjectIso (idealQuotientMap D.val)))
    (CategoryTheory.Iso.trans
      (Limits.PreservesKernel.iso (SheafOfModules.evaluation X.ringCatSheaf (op U))
        (idealQuotientMap D.val))
      (ModuleCat.kernelIsoKer _))

private theorem idealSectionsKernel_eq (D : EffectiveCartierData X) (U : X.affineOpens) :
    ((idealQuotientMap D.val).val.app (op U.1)).hom.ker =
      (D.val.ideal U : Submodule (X.presheaf.obj (op U.1)) (X.presheaf.obj (op U.1))) := by
  ext a
  change (idealInclusion D.val).app U.1 a = 0 <-> Membership.mem (D.val.ideal U) a
  rw [idealInclusion_eq]
  have hk : RingHom.ker
      ((((Scheme.IdealSheafData.subschemeFunctor X).obj (op D.val)).hom).app U.1).hom =
      D.val.ideal U := by
        dsimp only [Scheme.IdealSheafData.subschemeFunctor, Over.mk_hom]
        rw [<- Scheme.Hom.ker_apply]
        simp
  change Membership.mem (RingHom.ker _) a <-> _
  rw [hk]

/-- Affine sections of the kernel module are the given ideal, with its actual inclusion. -/
def cartierIdealSections (D : EffectiveCartierData X) (U : X.affineOpens) :
    LinearEquiv (RingHom.id (X.presheaf.obj (op U.1)))
      ((cartierIdealModule D).val.obj (op U.1)) (D.val.ideal U) :=
  (idealSectionsKernelIso D U.1).toLinearEquiv.trans
    (show LinearEquiv (RingHom.id (X.presheaf.obj (op U.1))) _ _ from
      LinearEquiv.ofEq _ _ (idealSectionsKernel_eq D U))

private def regularGeneratorMap (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t}) :
    LinearMap (RingHom.id (X.presheaf.obj (op U.1)))
      (X.presheaf.obj (op U.1)) (D.val.ideal U) :=
  (LinearMap.toSpanSingleton _ _ t).codRestrict _ (by
    intro a
    rw [ht]
    exact Ideal.mem_span_singleton'.mpr (Exists.intro a rfl))

/-- A regular equation frames the actual ideal sections by multiplication. -/
def cartierIdealFrame (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    LinearEquiv (RingHom.id (X.presheaf.obj (op U.1)))
      (X.presheaf.obj (op U.1)) ((cartierIdealModule D).val.obj (op U.1)) :=
  (LinearEquiv.ofBijective (regularGeneratorMap D U t ht)
    (And.intro
      (by
        intro a b h
        apply hreg
        simpa only [regularGeneratorMap, LinearMap.codRestrict_apply,
          LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using congrArg Subtype.val h)
      (by
        intro a
        have ha := a.property
        have ha' : Membership.mem (Ideal.span {t}) a.val :=
          Eq.mp (congrArg (fun J => Membership.mem J a.val) ht) ha
        have ha'' := Ideal.mem_span_singleton'.mp ha'
        choose b hb using ha''
        exact Exists.intro b (Subtype.ext hb)))).trans (cartierIdealSections D U).symm

theorem cartierIdealFrame_coe (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (a : X.presheaf.obj (op U.1)) :
    (cartierIdealSections D U (cartierIdealFrame D U t ht hreg a)).val = t * a := by
  simp only [cartierIdealFrame, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change a * t = t * a
  exact mul_comm _ _


/-- The inclusion of the actual kernel ideal on an open set. -/
def cartierIdealInclusion (D : EffectiveCartierData X) (U : X.Opens) :
    LinearMap (RingHom.id (X.presheaf.obj (op U)))
      ((cartierIdealModule D).val.obj (op U)) (X.presheaf.obj (op U)) :=
  idealSection D (op U)

theorem cartierIdealSections_coe (D : EffectiveCartierData X) (U : X.affineOpens)
    (a : (cartierIdealModule D).val.obj (op U.1)) :
    (cartierIdealSections D U a).val = cartierIdealInclusion D U.1 a := by
  change ((idealSectionsKernelIso D U.1).hom a).val = idealSection D (op U.1) a
  let F := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  let q := idealQuotientMap D.val
  have h : CategoryStruct.comp
      (CategoryTheory.Iso.trans (F.mapIso (Limits.kernelSubobjectIso q))
        (CategoryTheory.Iso.trans (Limits.PreservesKernel.iso F q)
          (ModuleCat.kernelIsoKer (F.map q)))).hom
      (ModuleCat.ofHom (F.map q).hom.ker.subtype) =
      F.map (Limits.kernelSubobject q).arrow := by
    simp [CategoryTheory.Iso.trans_hom, Category.assoc, <- Functor.map_comp,
      Limits.kernelSubobject_arrow]
  exact ConcreteCategory.congr_hom h a


theorem cartierIdealSections_restrict (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (a : (cartierIdealModule D).val.obj (op U.1)) :
    (cartierIdealSections D V ((cartierIdealModule D).val.map (homOfLE h).op a)).val =
      X.presheaf.map (homOfLE h).op (cartierIdealSections D U a).val := by
  rw [cartierIdealSections_coe, cartierIdealSections_coe]
  exact PresheafOfModules.naturality_apply
    (Limits.kernelSubobject (idealQuotientMap D.val)).arrow.val (homOfLE h).op a

/-- An affine restriction keeps the equation principal and regular. -/
theorem cartierIdealEquation_restrict (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (op U.1))
    (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    And (D.val.ideal V = Ideal.span {X.presheaf.map (homOfLE h).op t})
      (Function.Injective (fun a : X.presheaf.obj (op V.1) =>
        X.presheaf.map (homOfLE h).op t * a)) := by
  refine And.intro ?_ ?_
  next =>
    rw [<- D.val.map_ideal h, ht, Ideal.map_span]
    simp only [Set.image_singleton]
    rfl
  next =>
    let f := (X.presheaf.map (homOfLE h).op).hom
    have hf : f.Flat := by
      simpa [f, Scheme.Hom.appLE] using
        (CategoryStruct.id X).flat_appLE U.2 V.2
          (show V.1 <= (TopologicalSpace.Opens.map (CategoryStruct.id X).base).obj U.1 by
            simpa using h)
    let := f.toAlgebra
    let : Module.Flat (X.presheaf.obj (op U.1)) (X.presheaf.obj (op V.1)) := hf
    have ht' : IsRegular t := (Commute.isRegular_iff (fun a => mul_comm t a)).mpr hreg
    have hr := Module.Flat.isSMulRegular_of_isRegular
      (M := X.presheaf.obj (op V.1)) ht'
    simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hr

private def idealOverFrameHom (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    Quiver.Hom (SheafOfModules.unit (X.ringCatSheaf.over U.1))
      ((cartierIdealModule D).over U.1) where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := fun a => SMul.smul a
            ((cartierIdealModule D).val.map W.unop.hom.op
              (cartierIdealFrame D U t ht hreg 1))
          map_add' := fun a b => add_smul a b _
          map_smul' := fun r a => mul_smul r a _ }
      naturality := by
        intro W V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        symm
        change (cartierIdealModule D).val.map i.unop.left.op
            (SMul.smul a ((cartierIdealModule D).val.map W.unop.hom.op _)) = _
        erw [PresheafOfModules.map_smul]
        rw [<- PresheafOfModules.map_comp_apply]
        have hi : CategoryStruct.comp W.unop.hom.op i.unop.left.op = V.unop.hom.op := by
          rw [<- op_comp]
          exact congrArg Quiver.Hom.op i.unop.w
        rw [hi]
        rfl }

private theorem idealOverFrameHom_coe (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (W : Over U.1) (hW : IsAffineOpen W.left)
    (a : (SheafOfModules.unit (X.ringCatSheaf.over U.1)).val.obj (op W)) :
    (cartierIdealSections D (Subtype.mk W.left hW)
      ((idealOverFrameHom D U t ht hreg).val.app (op W) a)).val =
        (show X.presheaf.obj (op W.left) from a) * X.presheaf.map W.hom.op t := by
  change X.presheaf.obj (op W.left) at a
  change (cartierIdealSections D (Subtype.mk W.left hW)
    (SMul.smul a ((cartierIdealModule D).val.map W.hom.op
      (cartierIdealFrame D U t ht hreg 1)))).val = _
  erw [map_smul]
  change a * (cartierIdealSections D (Subtype.mk W.left hW)
    ((cartierIdealModule D).val.map W.hom.op (cartierIdealFrame D U t ht hreg 1))).val = _
  have hr := cartierIdealSections_restrict D U (Subtype.mk W.left hW) (leOfHom W.hom)
    (cartierIdealFrame D U t ht hreg 1)
  have hj : homOfLE (show W.left <= U.1 from leOfHom W.hom) = W.hom := Subsingleton.elim _ _
  erw [hj] at hr
  rw [hr]
  rw [cartierIdealFrame_coe, mul_one]

private theorem idealOverFrameHom_affine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (W : Over U.1) (hW : IsAffineOpen W.left) :
    Function.Bijective ((idealOverFrameHom D U t ht hreg).val.app (op W)) := by
  let V : X.affineOpens := Subtype.mk W.left hW
  have hv := cartierIdealEquation_restrict D U V (leOfHom W.hom) t ht hreg
  have hj : homOfLE (show W.left <= U.1 from leOfHom W.hom) = W.hom := Subsingleton.elim _ _
  erw [hj] at hv
  refine And.intro ?_ ?_
  next =>
    intro a b hab
    apply hv.2
    have he := congrArg (fun z => (cartierIdealSections D V z).val) hab
    rw [idealOverFrameHom_coe, idealOverFrameHom_coe] at he
    simpa only [mul_comm] using he
  next =>
    intro y
    let a := (cartierIdealFrame D V (X.presheaf.map W.hom.op t) hv.1 hv.2).symm y
    refine Exists.intro a ?_
    apply (cartierIdealSections D V).injective
    apply Subtype.ext
    rw [idealOverFrameHom_coe]
    have hy := cartierIdealFrame_coe D V (X.presheaf.map W.hom.op t) hv.1 hv.2 a
    have hya : cartierIdealFrame D V (X.presheaf.map W.hom.op t) hv.1 hv.2 a = y :=
      LinearEquiv.apply_symm_apply _ y
    rw [hya] at hy
    exact (mul_comm _ _).trans hy.symm


private instance (U : X.Opens) :
    IsOpenImmersion (CategoryTheory.over U.toScheme X) := by
  rw [Scheme.Opens.over_def]
  infer_instance

private theorem affineOverObject (U : X.Opens) (V : U.toScheme.affineOpens) :
    IsAffineOpen ((U.overEquivalence.inverse.obj V.1).left) := by
  exact V.2.image_of_isOpenImmersion (CategoryTheory.over U.toScheme X)

private theorem idealOverFrameHom_isIso (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    IsIso (idealOverFrameHom D U t ht hreg) := by
  let F := (Scheme.Modules.overEquiv U.1).functor
  let S := SheafOfModules.toSheaf.{u} U.1.toScheme.ringCatSheaf
  let : S.ReflectsIsomorphisms :=
    inferInstanceAs
      (SheafOfModules.toSheaf.{u} U.1.toScheme.ringCatSheaf).ReflectsIsomorphisms
  have hb : TopologicalSpace.Opens.IsBasis
      (Set.range (fun V : U.1.toScheme.affineOpens => V.1)) := by
    convert U.1.toScheme.isBasis_affineOpens using 1
    ext W
    simp
  have hi : IsIso (S.map (F.map (idealOverFrameHom D U t ht hreg))) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact idealOverFrameHom_affine D U t ht hreg
      (U.1.overEquivalence.inverse.obj V.1) (affineOverObject U.1 V)
  have : IsIso (F.map (idealOverFrameHom D U t ht hreg)) :=
    isIso_of_reflects_iso _ S
  exact isIso_of_reflects_iso _ F

/-- A regular affine equation trivializes the actual ideal sheaf on that open. -/
def cartierIdealOnAffine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U.1))
      ((cartierIdealModule D).over U.1) := by
  letI := idealOverFrameHom_isIso D U t ht hreg
  exact asIso (idealOverFrameHom D U t ht hreg)


/-- The actual ideal is a rank-one free module sheaf near each point. -/
theorem cartierIdealLocallyTrivial (D : EffectiveCartierData X) (x : X) :
    Exists fun U : X.affineOpens => And (Membership.mem U.1 x)
      (Nonempty (CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U.1))
        ((cartierIdealModule D).over U.1))) := by
  choose U hx t ht hreg using D.property x
  exact Exists.intro U (And.intro hx (Nonempty.intro (cartierIdealOnAffine D U t ht hreg)))

section RestrictionSheafification
variable {T : TopCat.{u}} (R : T.Sheaf RingCat.{u})

private abbrev overPresheaf (U : TopologicalSpace.Opens T) :
    PresheafOfModules R.obj -> PresheafOfModules (R.over U).obj :=
  (PresheafOfModules.pushforward (F := Over.forget U)
    (CategoryStruct.id (R.over U).obj)).obj

private def sheafificationOverHom (U : TopologicalSpace.Opens T) (P : PresheafOfModules R.obj) :
    Quiver.Hom
      ((PresheafOfModules.sheafification
        (CategoryStruct.id (R.over U).obj)).obj (overPresheaf R U P))
      (((PresheafOfModules.sheafification
        (CategoryStruct.id R.obj)).obj P).over U) :=
  (PresheafOfModules.sheafificationHomEquiv
    (CategoryStruct.id (R.over U).obj)).symm
    ((PresheafOfModules.pushforward (F := Over.forget U)
      (CategoryStruct.id (R.over U).obj)).map
        ((PresheafOfModules.sheafificationAdjunction
          (CategoryStruct.id R.obj)).unit.app P))

private theorem sheafificationOverHom_isIso (U : TopologicalSpace.Opens T)
    (P : PresheafOfModules R.obj) :
    IsIso (sheafificationOverHom R U P) := by
  let K := Opens.grothendieckTopology T
  let J := K.over U
  let F := Over.forget U
  let S := SheafOfModules.toSheaf.{u} (R.over U)
  let : S.ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} (R.over U)).ReflectsIsomorphisms
  let e := (F.pushforwardContinuousSheafificationCompatibility AddCommGrpCat J K).app P.presheaf
  have he : S.map (sheafificationOverHom R U P) = e.hom := by
    dsimp only [S]
    unfold sheafificationOverHom
    erw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
    have hq : (PresheafOfModules.toPresheaf.{u} (R.over U).obj).map
        ((PresheafOfModules.pushforward (F := Over.forget U)
          (CategoryStruct.id (R.over U).obj)).map
            ((PresheafOfModules.sheafificationAdjunction.{u}
              (CategoryStruct.id R.obj)).unit.app P)) =
        F.op.whiskerLeft (toSheafify K P.presheaf) := rfl
    erw [hq]
    apply (Equiv.symm_apply_eq _).mpr
    erw [Adjunction.homEquiv_unit]
    exact (F.toSheafify_pullbackSheafificationCompatibility AddCommGrpCat J K P.presheaf).symm
  have : IsIso (S.map (sheafificationOverHom R U P)) := by
    rw [he]
    exact CategoryTheory.Iso.isIso_hom e
  exact isIso_of_reflects_iso _ S

end RestrictionSheafification

private abbrev overRing (U : X.Opens) := (Over.forget U).op.comp X.presheaf

private def overTensor (U : X.Opens)
    (M N : SheafOfModules (X.ringCatSheaf.over U)) :
    SheafOfModules (X.ringCatSheaf.over U) :=
  (PresheafOfModules.sheafification
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := overRing U) M.val N.val)

private def tensorOverPresheafIso (M N : X.Modules) (U : X.Opens) :
    CategoryTheory.Iso
      (overPresheaf X.ringCatSheaf U
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val))
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := overRing U)
        (M.over U).val (N.over U).val) :=
  PresheafOfModules.isoMk (fun W => CategoryTheory.Iso.refl _)
    (by
      intro W V i
      let : CommRing ((X.ringCatSheaf.over U).obj.obj W) :=
        inferInstanceAs (CommRing (X.presheaf.obj (op W.unop.left)))
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro a b
      rfl)

private def tensorRestrictionIso (M N : X.Modules) (U : X.Opens) :
    CategoryTheory.Iso ((twistTensor M N).over U) (overTensor U (M.over U) (N.over U)) := by
  let P := PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val
  letI := sheafificationOverHom_isIso X.ringCatSheaf U P
  exact CategoryTheory.Iso.trans
    (asIso (sheafificationOverHom X.ringCatSheaf U P)).symm
    ((PresheafOfModules.sheafification
      (CategoryStruct.id (X.ringCatSheaf.over U).obj)).mapIso (tensorOverPresheafIso M N U))

private def overTensorIso {U : X.Opens}
    {M M' N N' : SheafOfModules (X.ringCatSheaf.over U)}
    (e : CategoryTheory.Iso M M') (f : CategoryTheory.Iso N N') :
    CategoryTheory.Iso (overTensor U M N) (overTensor U M' N') :=
  (PresheafOfModules.sheafification
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)).mapIso
      (MonoidalCategory.tensorIso (C := PresheafOfModulesOfCommRing (overRing U))
        ((SheafOfModules.forget _).mapIso e) ((SheafOfModules.forget _).mapIso f))

private def overTensorUnitIso (U : X.Opens) (M : SheafOfModules (X.ringCatSheaf.over U)) :
    CategoryTheory.Iso (overTensor U (SheafOfModules.unit (X.ringCatSheaf.over U)) M) M :=
  CategoryTheory.Iso.trans
    ((PresheafOfModules.sheafification
      (CategoryStruct.id (X.ringCatSheaf.over U).obj)).mapIso
        (MonoidalCategory.leftUnitor (C := PresheafOfModulesOfCommRing (overRing U)) M.val))
    ((asIso (PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id (X.ringCatSheaf.over U).obj)).counit).app M)

private def idealPowerOnAffine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    forall m : Nat, CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U.1))
      ((cartierIdealPower D m).over U.1) :=
  Nat.rec (CategoryTheory.Iso.refl _)
    (fun m e => CategoryTheory.Iso.trans
      (overTensorUnitIso U.1 (SheafOfModules.unit (X.ringCatSheaf.over U.1))).symm
      (CategoryTheory.Iso.trans (overTensorIso (cartierIdealOnAffine D U t ht hreg) e)
        (tensorRestrictionIso (cartierIdeal D) (cartierIdealPower D m) U.1).symm))

private def localCoordinates (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= U) :
    LinearMap (RingHom.id (X.presheaf.obj (op V))) (M.val.obj (op V))
      (X.presheaf.obj (op V)) :=
  (e.inv.val.app (op (Over.mk (homOfLE h)))).hom

private def localGenerator (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= U) : M.val.obj (op V) :=
  e.hom.val.app (op (Over.mk (homOfLE h))) (1 : X.presheaf.obj (op V))

private theorem localCoordinates_natural (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (hV : V <= U) (W : X.Opens) (hW : W <= U) (i : W <= V)
    (x : M.val.obj (op V)) :
    localCoordinates M U e W hW (M.val.map (homOfLE i).op x) =
      X.presheaf.map (homOfLE i).op (localCoordinates M U e V hV x) := by
  let j : Quiver.Hom (Over.mk (homOfLE hW)) (Over.mk (homOfLE hV)) :=
    Over.homMk (homOfLE i) (Subsingleton.elim _ _)
  exact PresheafOfModules.naturality_apply e.inv.val j.op x

private theorem localGenerator_natural (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (hV : V <= U) (W : X.Opens) (hW : W <= U) (i : W <= V) :
    M.val.map (homOfLE i).op (localGenerator M U e V hV) = localGenerator M U e W hW := by
  let j : Quiver.Hom (Over.mk (homOfLE hW)) (Over.mk (homOfLE hV)) :=
    Over.homMk (homOfLE i) (Subsingleton.elim _ _)
  have h := PresheafOfModules.naturality_apply e.hom.val j.op (1 : X.presheaf.obj (op V))
  change e.hom.val.app (op (Over.mk (homOfLE hW)))
    (X.presheaf.map (homOfLE i).op (1 : X.presheaf.obj (op V))) = _ at h
  rw [map_one] at h
  exact h.symm

private theorem localCoordinates_generator (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= U) :
    localCoordinates M U e V h (localGenerator M U e V h) = 1 := by
  exact congrArg
    (fun f : Quiver.Hom (SheafOfModules.unit (X.ringCatSheaf.over U))
        (SheafOfModules.unit (X.ringCatSheaf.over U)) =>
      f.val.app (op (Over.mk (homOfLE h))) (1 : X.presheaf.obj (op V))) e.hom_inv_id

private theorem localCoordinates_cancel (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= U) (x : M.val.obj (op V)) :
    SMul.smul (localCoordinates M U e V h x) (localGenerator M U e V h) = x := by
  have hx := congrArg
    (fun f : Quiver.Hom (M.over U) (M.over U) =>
      f.val.app (op (Over.mk (homOfLE h))) x) e.inv_hom_id
  have hl := (e.hom.val.app (op (Over.mk (homOfLE h)))).hom.map_smul
    (localCoordinates M U e V h x) (1 : X.presheaf.obj (op V))
  change e.hom.val.app (op (Over.mk (homOfLE h)))
    (localCoordinates M U e V h x * (1 : X.presheaf.obj (op V))) =
    SMul.smul (localCoordinates M U e V h x) (localGenerator M U e V h) at hl
  rw [mul_one] at hl
  exact hl.symm.trans hx


private def dualLocalEquiv (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (B : X.Opens) (hB : B <= U) :
    LinearEquiv (RingHom.id (X.presheaf.obj (op B))) (dualSections M B)
      (X.presheaf.obj (op B)) where
  toFun f := f.val (Subtype.mk B le_rfl) (localGenerator M U e B hB)
  invFun a := Subtype.mk
    (fun V =>
      { toFun := fun x => X.presheaf.map (homOfLE V.property).op a *
          localCoordinates M U e V.val (V.property.trans hB) x
        map_add' := by
          intro x y
          rw [map_add, mul_add]
        map_smul' := by
          intro r x
          rw [map_smul]
          change _ * (r * _) = r * (_ * _)
          ring })
    (by
      intro V hV W hW i x
      change X.presheaf.map (homOfLE hW).op a *
          localCoordinates M U e W (hW.trans hB) (M.val.map (homOfLE i).op x) = _
      change _ = X.presheaf.map (homOfLE i).op
        (X.presheaf.map (homOfLE hV).op a * localCoordinates M U e V (hV.trans hB) x)
      rw [localCoordinates_natural M U e V (hV.trans hB) W (hW.trans hB) i x,
        map_mul, restrict_comp])
  left_inv f := by
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro x
    change X.presheaf.map (homOfLE V.property).op
        (f.val (Subtype.mk B le_rfl) (localGenerator M U e B hB)) *
        localCoordinates M U e V.val (V.property.trans hB) x = f.val V x
    have hn := f.property B le_rfl V.val V.property V.property
      (localGenerator M U e B hB)
    rw [localGenerator_natural M U e B hB V.val (V.property.trans hB) V.property] at hn
    rw [<- hn, mul_comm]
    have hl := (f.val V).map_smul (localCoordinates M U e V.val (V.property.trans hB) x)
      (localGenerator M U e V.val (V.property.trans hB))
    exact hl.symm.trans (congrArg (f.val V)
      (localCoordinates_cancel M U e V.val (V.property.trans hB) x))
  right_inv a := by
    change X.presheaf.map (homOfLE le_rfl).op a *
      localCoordinates M U e B hB (localGenerator M U e B hB) = a
    rw [localCoordinates_generator]
    simp
  map_add' := fun _ _ => rfl
  map_smul' := by
    intro r f
    change X.presheaf.map (homOfLE le_rfl).op r * _ = r * _
    have h := X.presheaf.map_id (op B)
    change X.presheaf.map (CategoryStruct.id (op B)) r * _ = _
    rw [h]
    rfl

private def dualLocalIso (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U)) :
    CategoryTheory.Iso (overPresheaf X.ringCatSheaf U (dualPresheaf M))
      (SheafOfModules.unit (X.ringCatSheaf.over U)).val :=
  PresheafOfModules.isoMk
    (fun W => (dualLocalEquiv M U e W.unop.left (leOfHom W.unop.hom)).toModuleIso)
    (by
      intro W V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change f.val (Subtype.mk V.unop.left (leOfHom i.unop.left))
          (localGenerator M U e V.unop.left (leOfHom V.unop.hom)) =
        X.presheaf.map i.unop.left.op
          (f.val (Subtype.mk W.unop.left le_rfl)
            (localGenerator M U e W.unop.left (leOfHom W.unop.hom)))
      have hn := f.property W.unop.left le_rfl V.unop.left (leOfHom i.unop.left)
        (leOfHom i.unop.left) (localGenerator M U e W.unop.left (leOfHom W.unop.hom))
      rw [localGenerator_natural M U e W.unop.left (leOfHom W.unop.hom)
        V.unop.left (leOfHom V.unop.hom) (leOfHom i.unop.left)] at hn
      exact hn)


private def sheafificationFrameIso (P : X.PresheafOfModules) (U : X.Opens)
    (E : CategoryTheory.Iso (overPresheaf X.ringCatSheaf U P)
      (SheafOfModules.unit (X.ringCatSheaf.over U)).val) :
    CategoryTheory.Iso
      (((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).obj P).over U)
      (SheafOfModules.unit (X.ringCatSheaf.over U)) := by
  letI := sheafificationOverHom_isIso X.ringCatSheaf U P
  exact CategoryTheory.Iso.trans
    (asIso (sheafificationOverHom X.ringCatSheaf U P)).symm
    (CategoryTheory.Iso.trans
      ((PresheafOfModules.sheafification
        (CategoryStruct.id (X.ringCatSheaf.over U).obj)).mapIso E)
      ((asIso (PresheafOfModules.sheafificationAdjunction
        (CategoryStruct.id (X.ringCatSheaf.over U).obj)).counit).app
          (SheafOfModules.unit (X.ringCatSheaf.over U))))

/-- Evaluation in a regular affine frame identifies each reciprocal twist with the unit. -/
def cartierTwist_affine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) (m : Nat) :
    CategoryTheory.Iso ((cartierTwist D m).over U.1)
      (SheafOfModules.unit (X.ringCatSheaf.over U.1)) :=
  sheafificationFrameIso (dualPresheaf (cartierIdealPower D m)) U.1
    (dualLocalIso (cartierIdealPower D m) U.1 (idealPowerOnAffine D U t ht hreg m))

/-- The tensor powers of the actual kernel ideal. -/
abbrev cartierIdealPowerModule (D : EffectiveCartierData X) (m : Nat) : X.Modules :=
  cartierIdealPower D m

/-- The frame obtained by tensoring the regular ideal generator. -/
def cartierIdealPowerFrame (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) (m : Nat) :
    CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U.1))
      ((cartierIdealPowerModule D m).over U.1) :=
  idealPowerOnAffine D U t ht hreg m

/-- Compatible local linear functionals on an actual ideal tensor power. -/
abbrev cartierTwistLocalFunctional (D : EffectiveCartierData X) (m : Nat) (U : X.Opens) :=
  dualSections (cartierIdealPower D m) U

/-- A local functional gives a section through the sheafification unit. -/
def cartierTwistOfFunctional (D : EffectiveCartierData X) (m : Nat) (U : X.Opens)
    (f : cartierTwistLocalFunctional D m U) : (cartierTwist D m).val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id X.ringCatSheaf.obj)).unit.app
      (dualPresheaf (cartierIdealPower D m))).app (op U) f

private theorem sheafificationOverHom_unit (U : X.Opens) (P : X.PresheafOfModules) :
    CategoryStruct.comp
      ((PresheafOfModules.sheafificationAdjunction
        (CategoryStruct.id (X.ringCatSheaf.over U).obj)).unit.app
          (overPresheaf X.ringCatSheaf U P))
      ((Functor.comp (SheafOfModules.forget (X.ringCatSheaf.over U))
        (PresheafOfModules.restrictScalars
          (CategoryStruct.id (X.ringCatSheaf.over U).obj))).map
          (sheafificationOverHom X.ringCatSheaf U P)) =
      (PresheafOfModules.pushforward (F := Over.forget U)
        (CategoryStruct.id (X.ringCatSheaf.over U).obj)).map
          ((PresheafOfModules.sheafificationAdjunction
            (CategoryStruct.id X.ringCatSheaf.obj)).unit.app P) := by
  erw [<- Adjunction.homEquiv_unit,
    PresheafOfModules.sheafificationAdjunction_homEquiv_apply]
  exact Equiv.apply_symm_apply _ _

private theorem sheafificationFrameIso_hom (P : X.PresheafOfModules) (U : X.Opens)
    (E : CategoryTheory.Iso (overPresheaf X.ringCatSheaf U P)
      (SheafOfModules.unit (X.ringCatSheaf.over U)).val) :
    letI := sheafificationOverHom_isIso X.ringCatSheaf U P
    (sheafificationFrameIso P U E).hom =
      CategoryStruct.comp (inv (sheafificationOverHom X.ringCatSheaf U P))
        (CategoryStruct.comp
          ((PresheafOfModules.sheafification
            (CategoryStruct.id (X.ringCatSheaf.over U).obj)).map E.hom)
          ((PresheafOfModules.sheafificationAdjunction
            (CategoryStruct.id (X.ringCatSheaf.over U).obj)).counit.app
              (SheafOfModules.unit (X.ringCatSheaf.over U)))) := by
  let := sheafificationOverHom_isIso X.ringCatSheaf U P
  rfl

private theorem sheafificationFrameIso_evaluation (P : X.PresheafOfModules) (U : X.Opens)
    (E : CategoryTheory.Iso (overPresheaf X.ringCatSheaf U P)
      (SheafOfModules.unit (X.ringCatSheaf.over U)).val) :
    CategoryStruct.comp
      ((PresheafOfModules.pushforward (F := Over.forget U)
        (CategoryStruct.id (X.ringCatSheaf.over U).obj)).map
          ((PresheafOfModules.sheafificationAdjunction
            (CategoryStruct.id X.ringCatSheaf.obj)).unit.app P))
      ((Functor.comp (SheafOfModules.forget (X.ringCatSheaf.over U))
        (PresheafOfModules.restrictScalars (CategoryStruct.id (X.ringCatSheaf.over U).obj))).map
          (sheafificationFrameIso P U E).hom) = E.hom := by
  let L := PresheafOfModules.sheafification
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let G := Functor.comp (SheafOfModules.forget (X.ringCatSheaf.over U))
    (PresheafOfModules.restrictScalars (CategoryStruct.id (X.ringCatSheaf.over U).obj))
  let A : Adjunction L G := PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let := sheafificationOverHom_isIso X.ringCatSheaf U P
  let H := asIso (sheafificationOverHom X.ringCatSheaf U P)
  have hc : CategoryStruct.comp H.hom (sheafificationFrameIso P U E).hom =
      (A.homEquiv _ _).symm E.hom := by
    rw [sheafificationFrameIso_hom, Adjunction.homEquiv_counit]
    simp only [H, asIso_hom, IsIso.hom_inv_id_assoc]
    rfl
  have hr : CategoryStruct.comp (A.unit.app (overPresheaf X.ringCatSheaf U P))
      (G.map (CategoryStruct.comp H.hom (sheafificationFrameIso P U E).hom)) =
        E.hom := by
    erw [<- Adjunction.homEquiv_unit, hc, Equiv.apply_symm_apply]
  erw [Functor.map_comp, <- Category.assoc,
    sheafificationOverHom_unit] at hr
  exact hr

theorem cartierTwist_affine_evaluation (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (m : Nat) (B : Over U.1) (f : cartierTwistLocalFunctional D m B.left) :
    (cartierTwist_affine D U t ht hreg m).hom.val.app (op B)
        (cartierTwistOfFunctional D m B.left f) =
      f.val (Subtype.mk B.left le_rfl)
        ((cartierIdealPowerFrame D U t ht hreg m).hom.val.app (op B)
          (1 : X.presheaf.obj (op B.left))) := by
  have h := sheafificationFrameIso_evaluation (dualPresheaf (cartierIdealPower D m)) U.1
    (dualLocalIso (cartierIdealPower D m) U.1 (idealPowerOnAffine D U t ht hreg m))
  exact congrArg (fun g => g.app (op B) f) h

private theorem sheafificationFrameIso_unique (P : X.PresheafOfModules) (U : X.Opens)
    (E : CategoryTheory.Iso (overPresheaf X.ringCatSheaf U P)
      (SheafOfModules.unit (X.ringCatSheaf.over U)).val)
    (g : Quiver.Hom
      (((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).obj P).over U)
      (SheafOfModules.unit (X.ringCatSheaf.over U)))
    (hg : CategoryStruct.comp
      ((PresheafOfModules.pushforward (F := Over.forget U)
        (CategoryStruct.id (X.ringCatSheaf.over U).obj)).map
          ((PresheafOfModules.sheafificationAdjunction
            (CategoryStruct.id X.ringCatSheaf.obj)).unit.app P))
      ((Functor.comp (SheafOfModules.forget (X.ringCatSheaf.over U))
        (PresheafOfModules.restrictScalars
          (CategoryStruct.id (X.ringCatSheaf.over U).obj))).map g) =
          E.hom) : g = (sheafificationFrameIso P U E).hom := by
  let G := Functor.comp (SheafOfModules.forget (X.ringCatSheaf.over U))
    (PresheafOfModules.restrictScalars (CategoryStruct.id (X.ringCatSheaf.over U).obj))
  let q := (PresheafOfModules.pushforward (F := Over.forget U)
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)).map
      ((PresheafOfModules.sheafificationAdjunction
        (CategoryStruct.id X.ringCatSheaf.obj)).unit.app P)
  have he : CategoryStruct.comp q (G.map (sheafificationFrameIso P U E).hom) = E.hom :=
    sheafificationFrameIso_evaluation P U E
  let : IsIso (CategoryStruct.comp q (G.map (sheafificationFrameIso P U E).hom)) := by
    rw [he]
    exact CategoryTheory.Iso.isIso_hom E
  let : IsIso q :=
    IsIso.of_isIso_comp_right q (G.map (sheafificationFrameIso P U E).hom)
  apply G.map_injective
  exact (cancel_epi q).mp (hg.trans he.symm)

/-- Evaluation on the actual ideal-power generator determines the affine normalization. -/
theorem cartierTwist_affine_unique (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) (m : Nat)
    (g : Quiver.Hom ((cartierTwist D m).over U.1)
      (SheafOfModules.unit (X.ringCatSheaf.over U.1)))
    (hg : forall (B : Over U.1) (f : cartierTwistLocalFunctional D m B.left),
      g.val.app (op B) (cartierTwistOfFunctional D m B.left f) =
        f.val (Subtype.mk B.left le_rfl)
          ((cartierIdealPowerFrame D U t ht hreg m).hom.val.app (op B)
            (1 : X.presheaf.obj (op B.left)))) :
    g = (cartierTwist_affine D U t ht hreg m).hom := by
  apply sheafificationFrameIso_unique (dualPresheaf (cartierIdealPower D m)) U.1
    (dualLocalIso (cartierIdealPower D m) U.1 (idealPowerOnAffine D U t ht hreg m)) g
  apply PresheafOfModules.hom_ext
  intro B
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact hg B.unop f

local instance (U : X.Opens) (M : SheafOfModules (X.ringCatSheaf.over U))
    (W : Opposite (Over U)) : Module ((overRing U).obj W) (M.val.obj W) :=
  (M.val.obj W).isModule

private def twistTensorSection (M N : X.Modules) (W : Opposite X.Opens)
    (a : M.val.obj W) (b : N.val.obj W) : (twistTensor M N).val.obj W :=
  ((PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id X.ringCatSheaf.obj)).unit.app
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)).app W
        (TensorProduct.tmul (X.presheaf.obj W) a b)

private def overTensorSection (U : X.Opens)
    (M N : SheafOfModules (X.ringCatSheaf.over U)) (W : Opposite (Over U))
    (a : M.val.obj W) (b : N.val.obj W) : (overTensor U M N).val.obj W :=
  ((PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)).unit.app
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := overRing U) M.val N.val)).app W
        (TensorProduct.tmul ((overRing U).obj W) a b)

private theorem tensorRestrictionIso_inv_section (M N : X.Modules) (U : X.Opens) (B : Over U)
    (a : M.val.obj (op B.left)) (b : N.val.obj (op B.left)) :
    (tensorRestrictionIso M N U).inv.val.app (op B)
        (overTensorSection U (M.over U) (N.over U) (op B) a b) =
      twistTensorSection M N (op B.left) a b := by
  let P := PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val
  let T := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := overRing U)
    (M.over U).val (N.over U).val
  let E := tensorOverPresheafIso M N U
  let L := PresheafOfModules.sheafification
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let A := PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let z : T.obj (op B) := TensorProduct.tmul (X.presheaf.obj (op B.left)) a b
  have hn := congrArg (fun f => f.app (op B) z) (A.unit.naturality E.inv)
  have hp := congrArg (fun f => f.app (op B) (E.inv.app (op B) z))
    (sheafificationOverHom_unit U P)
  change (sheafificationOverHom X.ringCatSheaf U P).val.app (op B)
      ((L.map E.inv).val.app (op B) ((A.unit.app T).app (op B) z)) = _
  change (A.unit.app (overPresheaf X.ringCatSheaf U P)).app (op B) (E.inv.app (op B) z) =
    (L.map E.inv).val.app (op B) ((A.unit.app T).app (op B) z) at hn
  rw [<- hn]
  exact hp

private theorem localCounitInv_unit (U : X.Opens)
    (M : SheafOfModules (X.ringCatSheaf.over U)) (W : Opposite (Over U)) (x : M.val.obj W) :
    (inv ((PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id (X.ringCatSheaf.over U).obj)).counit.app M)).val.app W x =
    ((PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id (X.ringCatSheaf.over U).obj)).unit.app M.val).app W x := by
  let A := PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let c := A.counit.app M
  apply
    ((asIso ((SheafOfModules.evaluation (X.ringCatSheaf.over U) W).map c)).toLinearEquiv).injective
  have hi := congrArg (fun k : Quiver.Hom M M => k.val.app W x) (IsIso.inv_hom_id c)
  have ht := congrArg (fun k => k.app W x) (A.right_triangle_components M)
  exact hi.trans ht.symm

private theorem overTensorUnitIso_inv_section (U : X.Opens)
    (M : SheafOfModules (X.ringCatSheaf.over U)) (W : Opposite (Over U)) (x : M.val.obj W) :
    (overTensorUnitIso U M).inv.val.app W x =
      overTensorSection U (SheafOfModules.unit (X.ringCatSheaf.over U)) M W
        (1 : (overRing U).obj W) x := by
  let A := PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let L := PresheafOfModules.sheafification
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  let q := (MonoidalCategory.leftUnitor
    (C := PresheafOfModulesOfCommRing (overRing U)) M.val).inv
  have hn := congrArg (fun f => f.app W x) (A.unit.naturality q)
  simp only [overTensorUnitIso, CategoryTheory.Iso.trans_inv, Functor.mapIso_inv,
    CategoryTheory.Iso.app_inv, asIso_inv, NatIso.isIso_inv_app]
  change (L.map q).val.app W ((inv (A.counit.app M)).val.app W x) = _
  rw [localCounitInv_unit]
  exact hn.symm

private theorem overTensorIso_hom_section {U : X.Opens}
    {M M' N N' : SheafOfModules (X.ringCatSheaf.over U)}
    (e : CategoryTheory.Iso M M') (f : CategoryTheory.Iso N N') (W : Opposite (Over U))
    (a : M.val.obj W) (b : N.val.obj W) :
    (overTensorIso e f).hom.val.app W (overTensorSection U M N W a b) =
      overTensorSection U M' N' W (e.hom.val.app W a) (f.hom.val.app W b) := by
  let A := PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id (X.ringCatSheaf.over U).obj)
  have hn := A.unit.naturality
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := overRing U) e.hom.val f.hom.val)
  exact (congrArg (fun g => g.app W (TensorProduct.tmul ((overRing U).obj W) a b)) hn).symm

private theorem tensorFrame_section (M N : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (f : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U))
    (B : Over U) :
    (CategoryTheory.Iso.trans
        (overTensorUnitIso U (SheafOfModules.unit (X.ringCatSheaf.over U))).symm
        (CategoryTheory.Iso.trans (overTensorIso e f)
          (tensorRestrictionIso M N U).symm)).hom.val.app
          (op B) (1 : X.presheaf.obj (op B.left)) =
      twistTensorSection M N (op B.left)
        (e.hom.val.app (op B) (1 : X.presheaf.obj (op B.left)))
        (f.hom.val.app (op B) (1 : X.presheaf.obj (op B.left))) := by
  change (tensorRestrictionIso M N U).inv.val.app (op B)
    ((overTensorIso e f).hom.val.app (op B)
      ((overTensorUnitIso U (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app
        (op B) (1 : X.presheaf.obj (op B.left)))) = _
  rw [overTensorUnitIso_inv_section, overTensorIso_hom_section,
    tensorRestrictionIso_inv_section]

private theorem twistTensorSection_smul_smul (M N : X.Modules) (W : Opposite X.Opens)
    (r s : X.presheaf.obj W) (a : M.val.obj W) (b : N.val.obj W) :
    twistTensorSection M N W (HSMul.hSMul r a) (HSMul.hSMul s b) =
      HSMul.hSMul (r * s) (twistTensorSection M N W a b) := by
  unfold twistTensorSection
  erw [TensorProduct.smul_tmul_smul]
  exact (((PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id X.ringCatSheaf.obj)).unit.app
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val)).app W).hom.map_smul
        (r * s) (TensorProduct.tmul (X.presheaf.obj W) a b)

private theorem idealPowerFrame_succ_section (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (m : Nat) (B : Over U.1) :
    (idealPowerOnAffine D U t ht hreg (m + 1)).hom.val.app (op B)
        (1 : X.presheaf.obj (op B.left)) =
      twistTensorSection (cartierIdeal D) (cartierIdealPower D m) (op B.left)
        ((cartierIdealOnAffine D U t ht hreg).hom.val.app (op B)
          (1 : X.presheaf.obj (op B.left)))
        ((idealPowerOnAffine D U t ht hreg m).hom.val.app (op B)
          (1 : X.presheaf.obj (op B.left))) :=
  tensorFrame_section (cartierIdeal D) (cartierIdealPower D m) U.1
    (cartierIdealOnAffine D U t ht hreg) (idealPowerOnAffine D U t ht hreg m) B

private theorem idealFrameGenerator_change (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (op U.1)) (t' : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t}) (ht' : D.val.ideal V = Ideal.span {t'})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (hreg' : Function.Injective (fun a : X.presheaf.obj (op V.1) => t' * a))
    (hv : X.presheaf.map (homOfLE h).op t = v.val * t') :
    (cartierIdealOnAffine D U t ht hreg).hom.val.app (op (Over.mk (homOfLE h)))
        (1 : X.presheaf.obj (op V.1)) =
      HSMul.hSMul v.val ((cartierIdealOnAffine D V t' ht' hreg').hom.val.app
        (op (Over.mk (CategoryStruct.id V.1))) (1 : X.presheaf.obj (op V.1))) := by
  let gU := (cartierIdealOnAffine D U t ht hreg).hom.val.app (op (Over.mk (homOfLE h)))
    (1 : X.presheaf.obj (op V.1))
  let gV := (cartierIdealOnAffine D V t' ht' hreg').hom.val.app
    (op (Over.mk (CategoryStruct.id V.1))) (1 : X.presheaf.obj (op V.1))
  have hu : (cartierIdealSections D V gU).val = X.presheaf.map (homOfLE h).op t := by
    change (cartierIdealSections D V
      ((idealOverFrameHom D U t ht hreg).val.app (op (Over.mk (homOfLE h)))
        (1 : X.presheaf.obj (op V.1)))).val = _
    simpa only [one_mul, Over.mk_left, Over.mk_hom] using idealOverFrameHom_coe D U t ht hreg
      (Over.mk (homOfLE h)) V.2 (1 : X.presheaf.obj (op V.1))
  have hv' : (cartierIdealSections D V gV).val = t' := by
    change (cartierIdealSections D V
      ((idealOverFrameHom D V t' ht' hreg').val.app (op (Over.mk (CategoryStruct.id V.1)))
        (1 : X.presheaf.obj (op V.1)))).val = _
    simpa using idealOverFrameHom_coe D V t' ht' hreg'
      (Over.mk (CategoryStruct.id V.1)) V.2 (1 : X.presheaf.obj (op V.1))
  apply (cartierIdealSections D V).injective
  apply Subtype.ext
  calc
    (cartierIdealSections D V gU).val = X.presheaf.map (homOfLE h).op t := hu
    _ = v.val * t' := hv
    _ = v.val * (cartierIdealSections D V gV).val := by rw [hv']
    _ = (cartierIdealSections D V (HSMul.hSMul v.val gV)).val :=
      (congrArg Subtype.val ((cartierIdealSections D V).map_smul v.val gV)).symm

private theorem idealPowerFrame_change (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (op U.1)) (t' : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t}) (ht' : D.val.ideal V = Ideal.span {t'})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (hreg' : Function.Injective (fun a : X.presheaf.obj (op V.1) => t' * a))
    (hv : X.presheaf.map (homOfLE h).op t = v.val * t') (m : Nat) :
    (idealPowerOnAffine D U t ht hreg m).hom.val.app (op (Over.mk (homOfLE h)))
        (1 : X.presheaf.obj (op V.1)) =
      HSMul.hSMul (v.val ^ m) ((idealPowerOnAffine D V t' ht' hreg' m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1))) (1 : X.presheaf.obj (op V.1))) := by
  induction m with
  | zero =>
    change (1 : X.presheaf.obj (op V.1)) = HSMul.hSMul (v.val ^ 0) (1 : X.presheaf.obj (op V.1))
    simp
  | succ m ih =>
    rw [idealPowerFrame_succ_section D U t ht hreg m (Over.mk (homOfLE h)),
      idealPowerFrame_succ_section D V t' ht' hreg' m (Over.mk (CategoryStruct.id V.1)),
      idealFrameGenerator_change D U V h t t' v ht ht' hreg hreg' hv, ih,
      twistTensorSection_smul_smul, pow_succ']
    rfl

private theorem twistOfFunctional_surjective (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) (m : Nat) :
    Function.Surjective (cartierTwistOfFunctional D m U.1) := by
  let B : Over U.1 := Over.mk (CategoryStruct.id U.1)
  let e := cartierTwist_affine D U t ht hreg m
  let c := ((SheafOfModules.evaluation (X.ringCatSheaf.over U.1) (op B)).mapIso e).toLinearEquiv
  intro y
  let a : X.presheaf.obj (op U.1) := c y
  let f := (dualLocalEquiv (cartierIdealPower D m) U.1
    (idealPowerOnAffine D U t ht hreg m) U.1 le_rfl).symm a
  refine Exists.intro f ?_
  apply c.injective
  have he := cartierTwist_affine_evaluation D U t ht hreg m B f
  exact he.trans (LinearEquiv.apply_symm_apply
    (dualLocalEquiv (cartierIdealPower D m) U.1
      (idealPowerOnAffine D U t ht hreg m) U.1 le_rfl) a)

private theorem affine_restrict_numerator (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) (m : Nat)
    (s : (cartierTwist D m).val.obj (op U.1)) :
    (cartierTwist_affine D U t ht hreg m).hom.val.app (op (Over.mk (homOfLE h)))
        ((cartierTwist D m).val.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE h).op
        ((cartierTwist_affine D U t ht hreg m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) s) := by
  let j : Quiver.Hom (Over.mk (homOfLE h)) (Over.mk (CategoryStruct.id U.1)) :=
    Over.homMk (homOfLE h) (Subsingleton.elim _ _)
  exact PresheafOfModules.naturality_apply (cartierTwist_affine D U t ht hreg m).hom.val j.op s

/-- Inverse frames restrict with the inverse unit power on their numerators. -/
theorem cartierTwist_affine_transition (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.1 <= U.1) (t : X.presheaf.obj (op U.1)) (t' : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t}) (ht' : D.val.ideal V = Ideal.span {t'})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (hreg' : Function.Injective (fun a : X.presheaf.obj (op V.1) => t' * a))
    (hv : X.presheaf.map (homOfLE h).op t = v.val * t') (m : Nat)
    (a : X.presheaf.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine D V t' ht' hreg' m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist D m).val.map (homOfLE h).op
          ((cartierTwist_affine D U t ht hreg m).inv.val.app
            (op (Over.mk (CategoryStruct.id U.1))) a))) =
      v.inv ^ m * X.presheaf.map (homOfLE h).op a := by
  let BU : Over U.1 := Over.mk (CategoryStruct.id U.1)
  let BV : Over V.1 := Over.mk (CategoryStruct.id V.1)
  let BH : Over U.1 := Over.mk (homOfLE h)
  let eU := cartierTwist_affine D U t ht hreg m
  let eV := cartierTwist_affine D V t' ht' hreg' m
  let sU := eU.inv.val.app (op BU) a
  let sV := (cartierTwist D m).val.map (homOfLE h).op sU
  let cV : X.presheaf.obj (op V.1) := eV.hom.val.app (op BV) sV
  have ha : eU.hom.val.app (op BH) sV = X.presheaf.map (homOfLE h).op a := by
    have hn := affine_restrict_numerator D U V h t ht hreg m sU
    have hi := congrArg (fun k : Quiver.Hom
      (SheafOfModules.unit (X.ringCatSheaf.over U.1))
      (SheafOfModules.unit (X.ringCatSheaf.over U.1)) => k.val.app (op BU) a) eU.inv_hom_id
    exact hn.trans (congrArg (fun z => X.presheaf.map (homOfLE h).op z) hi)
  choose f hf using twistOfFunctional_surjective D V t' ht' hreg' m sV
  have hu := cartierTwist_affine_evaluation D U t ht hreg m BH f
  have hv' := cartierTwist_affine_evaluation D V t' ht' hreg' m BV f
  dsimp only [BH, BV, Over.mk_left] at hu hv'
  erw [hf] at hu hv'
  have hg := idealPowerFrame_change D U V h t t' v ht ht' hreg hreg' hv m
  have he := congrArg (f.val (Subtype.mk V.1 le_rfl)) hg
  have hl := (f.val (Subtype.mk V.1 le_rfl)).map_smul (v.val ^ m)
    ((idealPowerOnAffine D V t' ht' hreg' m).hom.val.app (op BV)
      (1 : X.presheaf.obj (op V.1)))
  have hr : X.presheaf.map (homOfLE h).op a = v.val ^ m * cV :=
    (ha.symm.trans hu).trans ((he.trans hl).trans
      (congrArg (fun z => v.val ^ m * z) hv'.symm))
  have hp : v.inv ^ m * v.val ^ m = 1 := by
    rw [<- mul_pow, v.inv_val, one_pow]
  change cV = v.inv ^ m * X.presheaf.map (homOfLE h).op a
  calc
    cV = 1 * cV := (one_mul _).symm
    _ = (v.inv ^ m * v.val ^ m) * cV := by rw [hp]
    _ = v.inv ^ m * (v.val ^ m * cV) := mul_assoc _ _ _
    _ = v.inv ^ m * X.presheaf.map (homOfLE h).op a :=
      congrArg (fun z => v.inv ^ m * z) hr.symm


private theorem twistTensorBilinearEquiv_apply (M N P : X.Modules)
    (f : Quiver.Hom (twistTensor M N) P) (W : Opposite X.Opens)
    (a : M.val.obj W) (b : N.val.obj W) :
    (twistTensorBilinearEquiv M N P f).val W a b =
      f.val.app W (twistTensorSection M N W a b) := rfl

private theorem idealPowerStep_section (D : EffectiveCartierData X) (m : Nat)
    (W : Opposite X.Opens) (a : (cartierIdeal D).val.obj W)
    (b : (cartierIdealPower D m).val.obj W) :
    (idealPowerStep D m).val.app W
        (twistTensorSection (cartierIdeal D) (cartierIdealPower D m) W a b) =
      HSMul.hSMul (idealSection D W a) b := by
  erw [<- twistTensorBilinearEquiv_apply]
  unfold idealPowerStep
  exact congrArg (fun z : twistBilinear (cartierIdeal D) (cartierIdealPower D m)
    (cartierIdealPower D m) => z.val W a b)
      ((twistTensorBilinearEquiv (cartierIdeal D) (cartierIdealPower D m)
        (cartierIdealPower D m)).apply_symm_apply _)

private theorem idealFrameGenerator_inclusion (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) :
    idealSection D (op U.1) ((cartierIdealOnAffine D U t ht hreg).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1))) = t := by
  let g := (cartierIdealOnAffine D U t ht hreg).hom.val.app
    (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1))
  have hc : (cartierIdealSections D U g).val = t := by
    change (cartierIdealSections D U
      ((idealOverFrameHom D U t ht hreg).val.app (op (Over.mk (CategoryStruct.id U.1)))
        (1 : X.presheaf.obj (op U.1)))).val = _
    simpa using idealOverFrameHom_coe D U t ht hreg
      (Over.mk (CategoryStruct.id U.1)) U.2 (1 : X.presheaf.obj (op U.1))
  exact (cartierIdealSections_coe D U g).symm.trans hc

private theorem idealPowerStep_generator (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a)) (m : Nat) :
    (idealPowerStep D m).val.app (op U.1)
        ((idealPowerOnAffine D U t ht hreg (m + 1)).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1))) =
      HSMul.hSMul t ((idealPowerOnAffine D U t ht hreg m).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1))) := by
  have h1 := idealPowerFrame_succ_section D U t ht hreg m
    (Over.mk (CategoryStruct.id U.1))
  have h2 := idealPowerStep_section D m (op U.1)
    ((cartierIdealOnAffine D U t ht hreg).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1)))
    ((idealPowerOnAffine D U t ht hreg m).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1)))
  have h3 := congrArg (fun r : X.presheaf.obj (op U.1) => HSMul.hSMul r
    ((idealPowerOnAffine D U t ht hreg m).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1))))
        (idealFrameGenerator_inclusion D U t ht hreg)
  exact (congrArg ((idealPowerStep D m).val.app (op U.1)) h1).trans (h2.trans h3)

private theorem cartierTwistSucc_functional (D : EffectiveCartierData X) (U : X.Opens)
    (m : Nat) (f : cartierTwistLocalFunctional D m U) :
    (cartierTwistSucc D m).val.app (op U) (cartierTwistOfFunctional D m U f) =
      cartierTwistOfFunctional D (m + 1) U ((dualMap (idealPowerStep D m)).app (op U) f) := by
  have h := (PresheafOfModules.sheafificationAdjunction
    (CategoryStruct.id X.ringCatSheaf.obj)).unit.naturality (dualMap (idealPowerStep D m))
  exact (congrArg (fun g => g.app (op U) f) h).symm

/-- The successor map multiplies an affine numerator by the Cartier equation. -/
theorem cartierTwistSucc_affine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (op U.1)) :
    (show X.presheaf.obj (op U.1) from
      (cartierTwist_affine D U t ht hreg (m + 1)).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) ((cartierTwistSucc D m).val.app (op U.1) a)) =
      t * (show X.presheaf.obj (op U.1) from
        (cartierTwist_affine D U t ht hreg m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) a) := by
  choose f hf using twistOfFunctional_surjective D U t ht hreg m a
  subst a
  have hn := cartierTwistSucc_functional D U.1 m f
  have he := cartierTwist_affine_evaluation D U t ht hreg (m + 1)
    (Over.mk (CategoryStruct.id U.1)) ((dualMap (idealPowerStep D m)).app (op U.1) f)
  have hs := cartierTwist_affine_evaluation D U t ht hreg m
    (Over.mk (CategoryStruct.id U.1)) f
  refine (congrArg ((cartierTwist_affine D U t ht hreg (m + 1)).hom.val.app
    (op (Over.mk (CategoryStruct.id U.1)))) hn).trans (he.trans ?_)
  change f.val (Subtype.mk U.1 le_rfl) ((idealPowerStep D m).val.app (op U.1)
      ((idealPowerOnAffine D U t ht hreg (m + 1)).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) (1 : X.presheaf.obj (op U.1)))) = _
  exact (congrArg (f.val (Subtype.mk U.1 le_rfl))
    (idealPowerStep_generator D U t ht hreg m)).trans
      (((f.val (Subtype.mk U.1 le_rfl)).map_smul t _).trans
        (congrArg (fun z : X.presheaf.obj (op U.1) => t * z) hs.symm))


private theorem cartierTwist_zero_functional (D : EffectiveCartierData X) (U : X.Opens)
    (f : cartierTwistLocalFunctional D 0 U) :
    (cartierTwist_zero D).hom.val.app (op U) (cartierTwistOfFunctional D 0 U f) =
      f.val (Subtype.mk U le_rfl) (1 : X.presheaf.obj (op U)) := by
  let A := PresheafOfModules.sheafificationAdjunction (CategoryStruct.id X.ringCatSheaf.obj)
  let E := dualUnitIso (X := X)
  have h : (cartierTwist_zero D).hom =
      (A.homEquiv (dualPresheaf (SheafOfModules.unit X.ringCatSheaf))
        (SheafOfModules.unit X.ringCatSheaf)).symm E.hom := by
    rw [Adjunction.homEquiv_counit]
    rfl
  have hn := congrArg (A.homEquiv (dualPresheaf (SheafOfModules.unit X.ringCatSheaf))
    (SheafOfModules.unit X.ringCatSheaf)) h
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at hn
  exact congrArg (fun g => g.app (op U) f) hn

private theorem affine_zero_hom_apply (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (x : (cartierTwist D 0).val.obj (op U.1)) :
    (cartierTwist_affine D U t ht hreg 0).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) x =
      (cartierTwist_zero D).hom.val.app (op U.1) x := by
  choose f hf using twistOfFunctional_surjective D U t ht hreg 0 x
  subst x
  exact (cartierTwist_affine_evaluation D U t ht hreg 0
    (Over.mk (CategoryStruct.id U.1)) f).trans
      (cartierTwist_zero_functional D U.1 f).symm

/-- The iterated section has numerator t^m in the reciprocal affine frame. -/
theorem cartierTwistSection_affine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (m : Nat) (a : X.presheaf.obj (op U.1)) :
    (show X.presheaf.obj (op U.1) from
      (cartierTwist_affine D U t ht hreg m).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1)))
        ((cartierTwistSection D m).val.app (op U.1) a)) = t ^ m * a := by
  induction m with
  | zero =>
    rw [cartierTwistSection_zero, pow_zero, affine_zero_hom_apply]
    have hi := congrArg (fun k : Quiver.Hom (SheafOfModules.unit X.ringCatSheaf)
      (SheafOfModules.unit X.ringCatSheaf) => k.val.app (op U.1) a)
        (cartierTwist_zero D).inv_hom_id
    change (cartierTwist_zero D).hom.val.app (op U.1)
      ((cartierTwist_zero D).inv.val.app (op U.1) a) = a at hi
    exact hi.trans (one_mul a).symm
  | succ m ih =>
    rw [cartierTwistSection_succ]
    change (cartierTwist_affine D U t ht hreg (m + 1)).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1)))
      ((cartierTwistSucc D m).val.app (op U.1) ((cartierTwistSection D m).val.app (op U.1) a)) = _
    exact (cartierTwistSucc_affine D U t ht hreg m
      ((cartierTwistSection D m).val.app (op U.1) a)).trans
        ((congrArg (fun z : X.presheaf.obj (op U.1) => t * z) ih).trans
          (by rw [pow_succ', mul_assoc]))

private def basisModuleTransformation (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (d : forall i, LinearMap (RingHom.id (X.presheaf.obj (op (B i))))
      (M.val.obj (op (B i))) (N.val.obj (op (B i))))
    (hn : forall i j (h : B j <= B i) (x : M.val.obj (op (B i))),
      N.val.map (homOfLE h).op (d i x) = d j (M.val.map (homOfLE h).op x)) :
    NatTrans (Functor.comp (inducedFunctor B).op M.val.presheaf)
      (Functor.comp (inducedFunctor B).op N.val.presheaf) where
  app i := AddCommGrpCat.ofHom (d i.unop).toAddMonoidHom
  naturality i j f := by
    apply AddCommGrpCat.hom_ext
    ext x
    exact (hn i.unop j.unop f.unop.hom.le x).symm

private def basisModuleHom (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (d : forall i, LinearMap (RingHom.id (X.presheaf.obj (op (B i))))
      (M.val.obj (op (B i))) (N.val.obj (op (B i))))
    (hn : forall i j (h : B j <= B i) (x : M.val.obj (op (B i))),
      N.val.map (homOfLE h).op (d i x) = d j (M.val.map (homOfLE h).op x)) :
    Quiver.Hom M N := by
  let g := TopCat.Sheaf.restrictHomEquivHom M.val.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) hB
    (basisModuleTransformation M N B d hn)
  have hg (i : I) : g.app (op (B i)) = AddCommGrpCat.ofHom (d i).toAddMonoidHom :=
    TopCat.Sheaf.extend_hom_app _ _ hB _ i
  have hl (U : X.Opens) (r : X.presheaf.obj (op U)) (x : M.val.obj (op U)) :
      g.app (op U) (HSMul.hSMul r x) =
        HSMul.hSMul r (show N.val.obj (op U) from g.app (op U) x) := by
    apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
    intro p hp
    choose V hmem hpV hVU using
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB hp
    choose i hi using hmem
    subst V
    refine Exists.intro (B i) (Exists.intro hVU (And.intro hpV ?_))
    have h1 := ConcreteCategory.congr_hom (g.naturality (homOfLE hVU).op)
      (HSMul.hSMul r x)
    have h2 := ConcreteCategory.congr_hom (g.naturality (homOfLE hVU).op) x
    change g.app (op (B i)) (M.val.map (homOfLE hVU).op (HSMul.hSMul r x)) =
      N.val.map (homOfLE hVU).op (g.app (op U) (HSMul.hSMul r x)) at h1
    change g.app (op (B i)) (M.val.map (homOfLE hVU).op x) =
      N.val.map (homOfLE hVU).op (g.app (op U) x) at h2
    change N.val.map (homOfLE hVU).op (g.app (op U) (HSMul.hSMul r x)) = _
    rw [<- h1, hg]
    erw [M.val.map_smul, (d i).map_smul, N.val.map_smul]
    rw [hg] at h2
    exact congrArg (fun z => HSMul.hSMul (X.presheaf.map (homOfLE hVU).op r) z) h2
  refine SheafOfModules.Hom.mk
    { app := fun U => ModuleCat.ofHom
        { toFun := g.app U
          map_add' := fun x y => (g.app U).hom.map_add x y
          map_smul' := hl U.unop }
      naturality := ?_ }
  intro U V f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (g.naturality f) x

private theorem basisModuleHom_app (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (d : forall i, LinearMap (RingHom.id (X.presheaf.obj (op (B i))))
      (M.val.obj (op (B i))) (N.val.obj (op (B i))))
    (hn : forall i j (h : B j <= B i) (x : M.val.obj (op (B i))),
      N.val.map (homOfLE h).op (d i x) = d j (M.val.map (homOfLE h).op x))
    (i : I) (x : M.val.obj (op (B i))) :
    (basisModuleHom M N B hB d hn).val.app (op (B i)) x = d i x :=
  congrArg (fun g => g x) (TopCat.Sheaf.extend_hom_app M.val.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) hB
    (basisModuleTransformation M N B d hn) i)

private def basisModuleIso (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (e : forall i, LinearEquiv (RingHom.id (X.presheaf.obj (op (B i))))
      (M.val.obj (op (B i))) (N.val.obj (op (B i))))
    (hn : forall i j (h : B j <= B i) (x : M.val.obj (op (B i))),
      N.val.map (homOfLE h).op (e i x) = e j (M.val.map (homOfLE h).op x)) :
    CategoryTheory.Iso M N := by
  let g := basisModuleHom M N B hB (fun i => (e i).toLinearMap) hn
  let S := SheafOfModules.toSheaf X.ringCatSheaf
  let : S.ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).ReflectsIsomorphisms
  have hi : IsIso (S.map g) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hB
    intro i
    rw [ConcreteCategory.isIso_iff_bijective]
    have hg : (S.map g).hom.app (op (B i)) =
        AddCommGrpCat.ofHom (e i).toLinearMap.toAddMonoidHom := by
      apply AddCommGrpCat.hom_ext
      ext x
      exact basisModuleHom_app M N B hB (fun i => (e i).toLinearMap) hn i x
    rw [hg]
    exact (e i).bijective
  have : IsIso g := isIso_of_reflects_iso g S
  exact asIso g

private theorem regularEquationUnit {R : Type u} [CommRing R] (t s : R)
    (hs : Function.Injective (fun a : R => s * a))
    (hspan : Ideal.span {t} = Ideal.span {s}) :
    Exists fun v : Units R => t = v.val * s := by
  have ht : Membership.mem (Ideal.span {s}) t :=
    Eq.mp (congrArg (fun I : Ideal R => Membership.mem I t) hspan)
    (Ideal.subset_span (Set.mem_singleton t))
  have hs' : Membership.mem (Ideal.span {t}) s :=
    Eq.mp (congrArg (fun I : Ideal R => Membership.mem I s) hspan.symm)
    (Ideal.subset_span (Set.mem_singleton s))
  choose a ha using Ideal.mem_span_singleton.mp ht
  choose b hb using Ideal.mem_span_singleton.mp hs'
  have hab : a * b = 1 := hs (by dsimp only; rw [<- mul_assoc, <- ha, <- hb, mul_one])
  let v : Units R := { val := a, inv := b, val_inv := hab, inv_val := (mul_comm b a).trans hab }
  exact Exists.intro v (ha.trans (mul_comm s a))

private structure CartierChart (D : EffectiveCartierData X) where
  chartOpen : X.affineOpens
  equation : X.presheaf.obj (op chartOpen.1)
  principal : D.val.ideal chartOpen = Ideal.span {equation}
  regular : Function.Injective (fun a : X.presheaf.obj (op chartOpen.1) => equation * a)

private def cartierChartBasis (D : EffectiveCartierData X) (c : CartierChart D) : X.Opens :=
  c.chartOpen.1

private theorem cartierChartBasis_isBasis (D : EffectiveCartierData X) :
    TopologicalSpace.Opens.IsBasis (Set.range (cartierChartBasis D)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U p hp
  choose V hpV t ht hr using D.property p
  choose W hW hpW hWV using exists_isAffineOpen_mem_and_subset
    (X := X) (U := min U V.1) (x := p) (And.intro hp hpV)
  let A : X.affineOpens := Subtype.mk W hW
  have hAV : A.1 <= V.1 := fun _ hx => (hWV hx).2
  have h := cartierIdealEquation_restrict D V A hAV t ht hr
  let c : CartierChart D :=
    { chartOpen := A, equation := X.presheaf.map (homOfLE hAV).op t,
      principal := h.1, regular := h.2 }
  exact Exists.intro W (And.intro (Exists.intro c rfl)
    (And.intro hpW (fun _ hx => (hWV hx).1)))

private def tensorLocalFrame (M N : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (f : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U)) :
    CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U))
      ((twistTensor M N).over U) :=
  CategoryTheory.Iso.trans
    (overTensorUnitIso U (SheafOfModules.unit (X.ringCatSheaf.over U))).symm
    (CategoryTheory.Iso.trans (overTensorIso e f) (tensorRestrictionIso M N U).symm)

private theorem tensorLocalFrame_coordinates (M N : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (f : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U))
    (V : X.Opens) (h : V <= U) (a : M.val.obj (op V)) (b : N.val.obj (op V)) :
    localCoordinates (twistTensor M N) U (tensorLocalFrame M N U e f) V h
        (twistTensorSection M N (op V) a b) =
      localCoordinates M U e V h a * localCoordinates N U f V h b := by
  have ha := localCoordinates_cancel M U e V h a
  have hb := localCoordinates_cancel N U f V h b
  change HSMul.hSMul (localCoordinates M U e V h a) (localGenerator M U e V h) = a at ha
  change HSMul.hSMul (localCoordinates N U f V h b) (localGenerator N U f V h) = b at hb
  have ht := twistTensorSection_smul_smul M N (op V)
    (localCoordinates M U e V h a) (localCoordinates N U f V h b)
    (localGenerator M U e V h) (localGenerator N U f V h)
  rw [ha, hb] at ht
  have hg := tensorFrame_section M N U e f (Over.mk (homOfLE h))
  change localGenerator (twistTensor M N) U (tensorLocalFrame M N U e f) V h =
    twistTensorSection M N (op V) (localGenerator M U e V h) (localGenerator N U f V h) at hg
  rw [<- hg] at ht
  have hl := congrArg (localCoordinates (twistTensor M N) U
    (tensorLocalFrame M N U e f) V h) ht
  rw [map_smul, localCoordinates_generator] at hl
  exact hl.trans (mul_one _)

private theorem twistTensorSection_restrict (M N : X.Modules) {U V : X.Opens}
    (h : V <= U) (a : M.val.obj (op U)) (b : N.val.obj (op U)) :
    (twistTensor M N).val.map (homOfLE h).op (twistTensorSection M N (op U) a b) =
      twistTensorSection M N (op V) (M.val.map (homOfLE h).op a)
        (N.val.map (homOfLE h).op b) := by
  exact (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id X.ringCatSheaf.obj)).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val))
    (homOfLE h).op (TensorProduct.tmul (X.presheaf.obj (op U)) a b)).symm

private def basisFrameIso (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (eM : forall i, CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over (B i)))
      (M.over (B i)))
    (eN : forall i, CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over (B i)))
      (N.over (B i)))
    (hg : forall i j (h : B j <= B i),
      localCoordinates M (B j) (eM j) (B j) le_rfl
          (M.val.map (homOfLE h).op (localGenerator M (B i) (eM i) (B i) le_rfl)) =
        localCoordinates N (B j) (eN j) (B j) le_rfl
          (N.val.map (homOfLE h).op (localGenerator N (B i) (eN i) (B i) le_rfl))) :
    CategoryTheory.Iso M N := by
  letI (V : X.Opens) : SMul (X.ringCatSheaf.obj.obj (op V)) (X.presheaf.obj (op V)) :=
    inferInstanceAs (SMul (X.presheaf.obj (op V)) (X.presheaf.obj (op V)))
  let e (i : I) := CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over (B i))
      (op (Over.mk (CategoryStruct.id (B i))))).mapIso
        (CategoryTheory.Iso.trans (eM i).symm (eN i)))
  have hd (i : I) (x : M.val.obj (op (B i))) :
      e i x = HSMul.hSMul (localCoordinates M (B i) (eM i) (B i) le_rfl x)
        (localGenerator N (B i) (eN i) (B i) le_rfl) := by
    let c := localCoordinates M (B i) (eM i) (B i) le_rfl x
    change (eN i).hom.val.app (op (Over.mk (CategoryStruct.id (B i)))) c = _
    have hl := ((eN i).hom.val.app (op (Over.mk (CategoryStruct.id (B i))))).hom.map_smul
      c (1 : X.presheaf.obj (op (B i)))
    change (eN i).hom.val.app (op (Over.mk (CategoryStruct.id (B i))))
      (show X.presheaf.obj (op (B i)) from c * 1) =
      HSMul.hSMul c (localGenerator N (B i) (eN i) (B i) le_rfl) at hl
    rw [mul_one] at hl
    exact hl
  apply basisModuleIso M N B hB e
  intro i j h x
  let c := localCoordinates M (B i) (eM i) (B i) le_rfl x
  have hx := localCoordinates_cancel M (B i) (eM i) (B i) le_rfl x
  have hr := congrArg (fun z => localCoordinates M (B j) (eM j) (B j) le_rfl
    (M.val.map (homOfLE h).op z)) hx
  change localCoordinates M (B j) (eM j) (B j) le_rfl
    (M.val.map (homOfLE h).op (HSMul.hSMul c
      (localGenerator M (B i) (eM i) (B i) le_rfl))) = _ at hr
  rw [M.val.map_smul, map_smul, hg] at hr
  have hc : Function.Injective (localCoordinates N (B j) (eN j) (B j) le_rfl) :=
    (CategoryTheory.Iso.toLinearEquiv ((SheafOfModules.evaluation (X.ringCatSheaf.over (B j))
      (op (Over.mk (CategoryStruct.id (B j))))).mapIso (eN j).symm)).injective
  apply hc
  change X.presheaf.map (homOfLE h).op c *
    localCoordinates N (B j) (eN j) (B j) le_rfl
      (N.val.map (homOfLE h).op (localGenerator N (B i) (eN i) (B i) le_rfl)) = _ at hr
  have hdi := hd i x
  have hdj := hd j (M.val.map (homOfLE h).op x)
  calc
    _ = X.presheaf.map (homOfLE h).op c *
        localCoordinates N (B j) (eN j) (B j) le_rfl
          (N.val.map (homOfLE h).op (localGenerator N (B i) (eN i) (B i) le_rfl)) := by
      erw [hdi, N.val.map_smul, map_smul]
      rfl
    _ = _ := hr
    _ = _ := by
      erw [hdj, map_smul, localCoordinates_generator]
      exact (mul_one _).symm

private def twistProductFrame (D : EffectiveCartierData X) (m n : Nat) (c : CartierChart D) :=
  tensorLocalFrame (cartierTwist D m) (cartierTwist D n) c.chartOpen.1
    (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
    (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular n).symm

private theorem twistProductFrame_transition (D : EffectiveCartierData X) (m n : Nat)
    (c d : CartierChart D) (h : d.chartOpen.1 <= c.chartOpen.1) :
    localCoordinates (twistTensor (cartierTwist D m) (cartierTwist D n)) d.chartOpen.1
        (twistProductFrame D m n d) d.chartOpen.1 le_rfl
        ((twistTensor (cartierTwist D m) (cartierTwist D n)).val.map (homOfLE h).op
          (localGenerator _ c.chartOpen.1 (twistProductFrame D m n c) c.chartOpen.1 le_rfl)) =
      localCoordinates (cartierTwist D (m + n)) d.chartOpen.1
        (cartierTwist_affine D d.chartOpen d.equation d.principal d.regular (m + n)).symm
        d.chartOpen.1 le_rfl
        ((cartierTwist D (m + n)).val.map (homOfLE h).op
          (localGenerator _ c.chartOpen.1
            (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular (m + n)).symm
            c.chartOpen.1 le_rfl)) := by
  have he := cartierIdealEquation_restrict D c.chartOpen d.chartOpen h
    c.equation c.principal c.regular
  choose v hv using regularEquationUnit
    (X.presheaf.map (homOfLE h).op c.equation) d.equation d.regular
    (he.1.symm.trans d.principal)
  have hm := cartierTwist_affine_transition D c.chartOpen d.chartOpen h
    c.equation d.equation v c.principal d.principal c.regular d.regular hv m 1
  have hn := cartierTwist_affine_transition D c.chartOpen d.chartOpen h
    c.equation d.equation v c.principal d.principal c.regular d.regular hv n 1
  have hp := cartierTwist_affine_transition D c.chartOpen d.chartOpen h
    c.equation d.equation v c.principal d.principal c.regular d.regular hv (m + n) 1
  have hg := tensorFrame_section (cartierTwist D m) (cartierTwist D n) c.chartOpen.1
    (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
    (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular n).symm
    (Over.mk (CategoryStruct.id c.chartOpen.1))
  change localGenerator _ c.chartOpen.1 (twistProductFrame D m n c)
    c.chartOpen.1 le_rfl = _ at hg
  rw [hg]
  dsimp only [Over.mk_left]
  erw [twistTensorSection_restrict]
  change localCoordinates _ d.chartOpen.1 (tensorLocalFrame _ _ d.chartOpen.1 _ _)
    d.chartOpen.1 le_rfl _ = _
  rw [tensorLocalFrame_coordinates]
  let am : X.presheaf.obj (op d.chartOpen.1) :=
    localCoordinates (cartierTwist D m) d.chartOpen.1
      (cartierTwist_affine D d.chartOpen d.equation d.principal d.regular m).symm
      d.chartOpen.1 le_rfl ((cartierTwist D m).val.map (homOfLE h).op
        ((cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).inv.val.app
          (op (Over.mk (CategoryStruct.id c.chartOpen.1)))
            (1 : X.presheaf.obj (op c.chartOpen.1))))
  let an : X.presheaf.obj (op d.chartOpen.1) :=
    localCoordinates (cartierTwist D n) d.chartOpen.1
      (cartierTwist_affine D d.chartOpen d.equation d.principal d.regular n).symm
      d.chartOpen.1 le_rfl ((cartierTwist D n).val.map (homOfLE h).op
        ((cartierTwist_affine D c.chartOpen c.equation c.principal c.regular n).inv.val.app
          (op (Over.mk (CategoryStruct.id c.chartOpen.1)))
            (1 : X.presheaf.obj (op c.chartOpen.1))))
  let ap : X.presheaf.obj (op d.chartOpen.1) :=
    localCoordinates (cartierTwist D (m + n)) d.chartOpen.1
      (cartierTwist_affine D d.chartOpen d.equation d.principal d.regular (m + n)).symm
      d.chartOpen.1 le_rfl ((cartierTwist D (m + n)).val.map (homOfLE h).op
        (localGenerator _ c.chartOpen.1
          (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular (m + n)).symm
          c.chartOpen.1 le_rfl))
  let q : X.presheaf.obj (op d.chartOpen.1) := X.presheaf.map (homOfLE h).op 1
  change am = v.inv ^ m * q at hm
  change an = v.inv ^ n * q at hn
  change ap = v.inv ^ (m + n) * q at hp
  change am * an = ap
  have hprod : am * an = (v.inv ^ m * q) * (v.inv ^ n * q) :=
    (congrArg (fun z : X.presheaf.obj (op d.chartOpen.1) => z * an) hm).trans
      (congrArg (fun z : X.presheaf.obj (op d.chartOpen.1) => (v.inv ^ m * q) * z) hn)
  have hpow : (v.inv ^ m * q) * (v.inv ^ n * q) = v.inv ^ (m + n) * q := by
    have hq : q = 1 := (X.presheaf.map (homOfLE h).op).hom.map_one
    rw [hq, mul_one, mul_one, mul_one, pow_add]
  exact hprod.trans (hpow.trans hp.symm)

/-- Multiplication of reciprocal frames identifies the tensor product with the sum twist. -/
def cartierTwist_tensor (D : EffectiveCartierData X) (m n : Nat) :
    CategoryTheory.Iso (twistTensor (cartierTwist D m) (cartierTwist D n))
      (cartierTwist D (m + n)) :=
  basisFrameIso _ _ (cartierChartBasis D) (cartierChartBasis_isBasis D)
    (twistProductFrame D m n)
    (fun c => (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular (m + n)).symm)
    (twistProductFrame_transition D m n)

private theorem basisModuleIso_hom_apply (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (e : forall i, LinearEquiv (RingHom.id (X.presheaf.obj (op (B i))))
      (M.val.obj (op (B i))) (N.val.obj (op (B i))))
    (hn : forall i j (h : B j <= B i) (x : M.val.obj (op (B i))),
      N.val.map (homOfLE h).op (e i x) = e j (M.val.map (homOfLE h).op x))
    (i : I) (x : M.val.obj (op (B i))) :
    (basisModuleIso M N B hB e hn).hom.val.app (op (B i)) x = e i x :=
  basisModuleHom_app M N B hB (fun i => (e i).toLinearMap) hn i x

private theorem basisFrameIso_hom_apply (M N : X.Modules) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (eM : forall i, CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over (B i)))
      (M.over (B i)))
    (eN : forall i, CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over (B i)))
      (N.over (B i)))
    (hg : forall i j (h : B j <= B i),
      localCoordinates M (B j) (eM j) (B j) le_rfl
          (M.val.map (homOfLE h).op (localGenerator M (B i) (eM i) (B i) le_rfl)) =
        localCoordinates N (B j) (eN j) (B j) le_rfl
          (N.val.map (homOfLE h).op (localGenerator N (B i) (eN i) (B i) le_rfl)))
    (i : I) (x : M.val.obj (op (B i))) :
    localCoordinates N (B i) (eN i) (B i) le_rfl
        ((basisFrameIso M N B hB eM eN hg).hom.val.app (op (B i)) x) =
      localCoordinates M (B i) (eM i) (B i) le_rfl x := by
  unfold basisFrameIso
  erw [basisModuleIso_hom_apply]
  change (eN i).inv.val.app (op (Over.mk (CategoryStruct.id (B i))))
    ((eN i).hom.val.app (op (Over.mk (CategoryStruct.id (B i))))
      ((eM i).inv.val.app (op (Over.mk (CategoryStruct.id (B i)))) x)) = _
  exact congrArg (fun k : Quiver.Hom
    (SheafOfModules.unit (X.ringCatSheaf.over (B i)))
    (SheafOfModules.unit (X.ringCatSheaf.over (B i))) =>
      k.val.app (op (Over.mk (CategoryStruct.id (B i))))
        ((eM i).inv.val.app (op (Over.mk (CategoryStruct.id (B i)))) x)) (eN i).hom_inv_id

/-- Tensor multiplication multiplies the two affine numerators. -/
theorem cartierTwist_tensor_affine (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (m n : Nat) (a : (cartierTwist D m).val.obj (op U.1))
    (b : (cartierTwist D n).val.obj (op U.1)) :
    (show X.presheaf.obj (op U.1) from
      (cartierTwist_affine D U t ht hreg (m + n)).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1)))
        ((cartierTwist_tensor D m n).hom.val.app (op U.1)
          (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U.1) a b))) =
      (show X.presheaf.obj (op U.1) from
        (cartierTwist_affine D U t ht hreg m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) a) *
      (show X.presheaf.obj (op U.1) from
        (cartierTwist_affine D U t ht hreg n).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) b) := by
  let c : CartierChart D := { chartOpen := U, equation := t, principal := ht, regular := hreg }
  have h := basisFrameIso_hom_apply _ _ (cartierChartBasis D) (cartierChartBasis_isBasis D)
    (twistProductFrame D m n)
    (fun c => (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular (m + n)).symm)
    (twistProductFrame_transition D m n) c
    (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U.1) a b)
  exact h.trans (tensorLocalFrame_coordinates (cartierTwist D m) (cartierTwist D n) U.1
    (cartierTwist_affine D U t ht hreg m).symm
    (cartierTwist_affine D U t ht hreg n).symm U.1 le_rfl a b)


variable {Y : Scheme.{u}}

private def globalSectionHom (M : X.Modules) (s : M.val.obj (op Top.top)) :
    Quiver.Hom (SheafOfModules.unit X.ringCatSheaf) M where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := fun a => HSMul.hSMul (show X.presheaf.obj W from a)
            (M.val.map (homOfLE (le_top : W.unop <= Top.top)).op s)
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun _ _ => mul_smul _ _ _ }
      naturality := by
        intro W V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        symm
        change M.val.map i (HSMul.hSMul (show X.presheaf.obj W from a)
          (M.val.map (homOfLE (le_top : W.unop <= Top.top)).op s)) = _
        erw [M.val.map_smul]
        rw [<- PresheafOfModules.map_comp_apply]
        have hi : CategoryStruct.comp (homOfLE (le_top : W.unop <= Top.top)).op i =
            (homOfLE (le_top : V.unop <= Top.top)).op := Subsingleton.elim _ _
        rw [hi]
        rfl }

private def unitGlobalEquiv (M : X.Modules) :
    Equiv (Quiver.Hom (SheafOfModules.unit X.ringCatSheaf) M) (M.val.obj (op Top.top)) where
  toFun f := f.val.app (op Top.top) (1 : X.presheaf.obj (op Top.top))
  invFun s := globalSectionHom M s
  left_inv f := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change HSMul.hSMul (show X.presheaf.obj W from a)
      (M.val.map (homOfLE (le_top : W.unop <= Top.top)).op
        (f.val.app (op Top.top) (1 : X.presheaf.obj (op Top.top)))) = f.val.app W a
    rw [<- PresheafOfModules.naturality_apply f.val (homOfLE (le_top : W.unop <= Top.top)).op]
    have h1 : X.presheaf.map (homOfLE (le_top : W.unop <= Top.top)).op
        (1 : X.presheaf.obj (op Top.top)) = (1 : X.presheaf.obj W) := map_one _
    change HSMul.hSMul (show X.presheaf.obj W from a) (f.val.app W
      (X.presheaf.map (homOfLE (le_top : W.unop <= Top.top)).op
        (1 : X.presheaf.obj (op Top.top)))) = _
    rw [h1]
    have hm := (f.val.app W).hom.map_smul (show X.presheaf.obj W from a)
      (1 : X.presheaf.obj W)
    change f.val.app W ((show X.presheaf.obj W from a) * (1 : X.presheaf.obj W)) = _ at hm
    rw [mul_one] at hm
    exact hm.symm
  right_inv s := by
    have h : (homOfLE (le_top : (Top.top : X.Opens) <= Top.top)).op =
        CategoryStruct.id (op (Top.top : X.Opens)) := Subsingleton.elim _ _
    simp only [globalSectionHom, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, one_smul, M.val.map_id]
    rfl

private def unitToPushforwardUnit (f : Quiver.Hom X Y) :
    Quiver.Hom (SheafOfModules.unit Y.ringCatSheaf)
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) where
  val :=
    { app := fun W => ModuleCat.ofHom
        (X := (SheafOfModules.unit Y.ringCatSheaf).val.obj W)
        (Y := ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)).val.obj W)
        { toFun := fun a => f.app W.unop a
          map_add' := map_add _
          map_smul' := fun r a => by
            change Y.presheaf.obj W at r a
            change f.app W.unop (r * a) = f.app W.unop r * f.app W.unop a
            exact map_mul _ r a }
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact congrArg (fun k => (CommRingCat.Hom.hom k) a) (f.c.naturality i) }

private def unitPullbackHom (f : Quiver.Hom X Y) :
    Quiver.Hom ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
      (SheafOfModules.unit X.ringCatSheaf) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (unitToPushforwardUnit f)

private theorem unitPullbackHom_adjoint (f : Quiver.Hom X Y) :
    CategoryStruct.comp
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit Y.ringCatSheaf))
      ((Scheme.Modules.pushforward f).map (unitPullbackHom f)) =
    unitToPushforwardUnit f := by
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (unitPullbackHom f) = _
  exact Equiv.apply_symm_apply _ _

private theorem unitPullbackHom_isIso (f : Quiver.Hom X Y) : IsIso (unitPullbackHom f) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  have hbij : Function.Bijective (fun (g : Quiver.Hom (SheafOfModules.unit X.ringCatSheaf) M) =>
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (CategoryStruct.comp (unitPullbackHom f) g)) := by
    have heq : (fun (g : Quiver.Hom (SheafOfModules.unit X.ringCatSheaf) M) =>
        unitGlobalEquiv ((Scheme.Modules.pushforward f).obj M)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
            (CategoryStruct.comp (unitPullbackHom f) g))) =
        (fun g => unitGlobalEquiv M g) := by
      funext g
      rw [Adjunction.homEquiv_naturality_right]
      have ha := unitPullbackHom_adjoint f
      change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (unitPullbackHom f) =
        unitToPushforwardUnit f at ha
      rw [ha]
      change g.val.app (op ((TopologicalSpace.Opens.map f.base).obj Top.top)) (f.app Top.top 1) =
        g.val.app (op Top.top) (1 : X.presheaf.obj (op Top.top))
      have h1 : f.app Top.top (1 : Y.presheaf.obj (op Top.top)) =
          (1 : X.presheaf.obj (op ((TopologicalSpace.Opens.map f.base).obj Top.top))) := map_one _
      rw [h1]
      rfl
    have hcomp : Function.Bijective (fun g => unitGlobalEquiv ((Scheme.Modules.pushforward f).obj M)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
          (CategoryStruct.comp (unitPullbackHom f) g))) := by
      rw [heq]
      exact (unitGlobalEquiv M).bijective
    exact
      ((unitGlobalEquiv ((Scheme.Modules.pushforward f).obj M)).bijective.of_comp_iff' _).mp hcomp
  exact (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _
    _).bijective.of_comp_iff' _).mp hbij

private def unitPullbackIso (f : Quiver.Hom X Y) :
    CategoryTheory.Iso ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
      (SheafOfModules.unit X.ringCatSheaf) := by
  letI := unitPullbackHom_isIso f
  exact asIso (unitPullbackHom f)

private def pulledFrameSection (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    ((Scheme.Modules.pullback f).obj M).val.obj (op V) :=
  ((Scheme.Modules.pullback f).obj M).val.map (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)
      (e.hom.val.app (op (Over.mk (CategoryStruct.id U)))
        (1 : Y.presheaf.obj (op U))))

private def sectionFrameHom (M : X.Modules) (U : X.Opens) (s : M.val.obj (op U)) :
    Quiver.Hom (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U) where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := fun a => HSMul.hSMul (show X.presheaf.obj (op W.unop.left) from a)
            (M.val.map W.unop.hom.op s)
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun _ _ => mul_smul _ _ _ }
      naturality := by
        intro W V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        symm
        change M.val.map i.unop.left.op
          (HSMul.hSMul (show X.presheaf.obj (op W.unop.left) from a)
            (M.val.map W.unop.hom.op s)) = _
        erw [M.val.map_smul]
        rw [<- PresheafOfModules.map_comp_apply]
        have hi : CategoryStruct.comp W.unop.hom.op i.unop.left.op = V.unop.hom.op := by
          rw [<- op_comp]
          exact congrArg Quiver.Hom.op i.unop.w
        rw [hi]
        rfl }

private theorem sectionFrameHom_apply (M : X.Modules) (U : X.Opens) (s : M.val.obj (op U))
    (W : Over U) (a : X.presheaf.obj (op W.left)) :
    (sectionFrameHom M U s).val.app (op W) a = HSMul.hSMul a (M.val.map W.hom.op s) := rfl

private def pulledFrameHom (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    Quiver.Hom (SheafOfModules.unit (X.ringCatSheaf.over V))
      (((Scheme.Modules.pullback f).obj M).over V) :=
  sectionFrameHom _ V (pulledFrameSection f M U e V h)

private abbrev inclusion {Z : Scheme.{u}} (U : Z.Opens) : Quiver.Hom U.toScheme Z :=
  CategoryTheory.over U.toScheme Z

private instance {Z : Scheme.{u}} (U : Z.Opens) : IsOpenImmersion (inclusion U) := by
  rw [inclusion, Scheme.Opens.over_def]
  infer_instance

private def pullbackOverIso (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    CategoryTheory.Iso
      ((Scheme.Modules.overEquiv V).functor.obj (((Scheme.Modules.pullback f).obj M).over V))
      ((Scheme.Modules.pullback (f.resLE U V h)).obj
        ((Scheme.Modules.overEquiv U).functor.obj (M.over U))) := by
  have he : CategoryStruct.comp (inclusion V) f =
      CategoryStruct.comp (f.resLE U V h) (inclusion U) := by simp [inclusion]
  exact CategoryTheory.Iso.trans ((Scheme.Modules.overFunctorEquiv V).app
      ((Scheme.Modules.pullback f).obj M))
    (CategoryTheory.Iso.trans
      ((Scheme.Modules.restrictFunctorIsoPullback (inclusion V)).app
        ((Scheme.Modules.pullback f).obj M))
      (CategoryTheory.Iso.trans ((Scheme.Modules.pullbackComp (inclusion V) f).app M)
        (CategoryTheory.Iso.trans ((Scheme.Modules.pullbackCongr he).app M)
          (CategoryTheory.Iso.trans ((Scheme.Modules.pullbackComp
            (f.resLE U V h) (inclusion U)).app M).symm
            ((Scheme.Modules.pullback (f.resLE U V h)).mapIso
              (CategoryTheory.Iso.trans
                ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).app M).symm
                ((Scheme.Modules.overFunctorEquiv U).app M).symm))))))

private def overUnitIso (U : X.Opens) :
    CategoryTheory.Iso ((Scheme.Modules.overEquiv U).functor.obj
      (SheafOfModules.unit (X.ringCatSheaf.over U)))
      (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  CategoryTheory.Iso.refl _

private def pulledFrameIso (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over V))
      (((Scheme.Modules.pullback f).obj M).over V) := by
  let F := (Scheme.Modules.overEquiv V).functor
  let P := Scheme.Modules.pullback (f.resLE U V h)
  let Q := CategoryTheory.Iso.trans (overUnitIso U).symm
    ((Scheme.Modules.overEquiv U).functor.mapIso e)
  let A : CategoryTheory.Iso (F.obj (SheafOfModules.unit (X.ringCatSheaf.over V)))
      (F.obj (((Scheme.Modules.pullback f).obj M).over V)) :=
    CategoryTheory.Iso.trans (overUnitIso V)
      (CategoryTheory.Iso.trans (unitPullbackIso (f.resLE U V h)).symm
        (CategoryTheory.Iso.trans (P.mapIso Q) (pullbackOverIso f M U V h).symm))
  exact F.preimageIso A

private theorem pullbackComp_unit {Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Y Z) (M : Z.Modules) (U : Z.Opens)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).val.app
        (op ((TopologicalSpace.Opens.map (CategoryStruct.comp f g).base).obj U))
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (CategoryStruct.comp f g)).unit.app M).val.app (op U) a) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)).val.app
        (op ((TopologicalSpace.Opens.map g.base).obj U))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) a) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (CategoryStruct.comp f g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  exact (congrArg (fun k => k.val.app (op U) a) h).symm

private theorem pullbackComp_hom_unit {Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Y Z) (M : Z.Modules) (U : Z.Opens)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).val.app
        (op ((TopologicalSpace.Opens.map (CategoryStruct.comp f g).base).obj U))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback g).obj M)).val.app
          (op ((TopologicalSpace.Opens.map g.base).obj U))
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) a)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (CategoryStruct.comp f g)).unit.app M).val.app (op U) a := by
  rw [<- pullbackComp_unit f g M U a]
  exact congrArg (fun k : Quiver.Hom ((Scheme.Modules.pullback (CategoryStruct.comp f g)).obj M)
      ((Scheme.Modules.pullback (CategoryStruct.comp f g)).obj M) =>
    k.val.app (op ((TopologicalSpace.Opens.map (CategoryStruct.comp f g).base).obj U))
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (CategoryStruct.comp f g)).unit.app M).val.app (op U) a))
    ((Scheme.Modules.pullbackComp f g).app M).inv_hom_id

private theorem restriction_unit (j : Quiver.Hom X Y) [IsOpenImmersion j] (M : Y.Modules) :
    CategoryStruct.comp ((Scheme.Modules.restrictAdjunction j).unit.app M)
      ((Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M)) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

private theorem pullbackCongr_unit {f1 f2 : Quiver.Hom X Y} (he : f1 = f2)
    (M : Y.Modules) (U : Y.Opens) (W : X.Opens)
    (h1 : W <= (TopologicalSpace.Opens.map f1.base).obj U)
    (h2 : W <= (TopologicalSpace.Opens.map f2.base).obj U)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackCongr he).hom.app M).val.app (op W)
        (((Scheme.Modules.pullback f1).obj M).val.map (homOfLE h1).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f1).unit.app M).val.app (op U) a)) =
      ((Scheme.Modules.pullback f2).obj M).val.map (homOfLE h2).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f2).unit.app M).val.app (op U) a) := by
  subst he
  rfl

private theorem over_restrict_unit {Z : Scheme.{u}} (U : Z.Opens) (M : Z.Modules)
    (s : M.val.obj (op U)) (W : U.toScheme.Opens)
    (hWU : W <= (TopologicalSpace.Opens.map (inclusion U).base).obj U) :
    ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).hom.app M).val.app (op W)
      (((Scheme.Modules.overFunctorEquiv U).hom.app M).val.app (op W)
        (M.val.map (U.overEquivalence.inverse.obj W).hom.op s)) =
    ((Scheme.Modules.pullback (inclusion U)).obj M).val.map (homOfLE hWU).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (inclusion U)).unit.app M).val.app
        (op U) s) := by
  have hru := congrArg (fun k => k.val.app (op U) s) (restriction_unit (inclusion U) M)
  have hru' : ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).hom.app M).val.app
      (op ((TopologicalSpace.Opens.map (inclusion U).base).obj U))
      (M.val.map (homOfLE ((inclusion U).image_preimage_le U)).op s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (inclusion U)).unit.app M).val.app
      (op U) s := hru
  rw [<- hru']
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).hom.app M).val
    (homOfLE hWU).op (M.val.map (homOfLE ((inclusion U).image_preimage_le U)).op s)
  rw [<- hnat]
  congr 1
  change M.val.map (U.overEquivalence.inverse.obj W).hom.op s =
    M.val.map ((inclusion U).opensFunctor.map (homOfLE hWU)).op
      (M.val.map (homOfLE ((inclusion U).image_preimage_le U)).op s)
  rw [<- PresheafOfModules.map_comp_apply]
  congr 1

private def pulledCompareHom (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    Quiver.Hom
      ((Scheme.Modules.pullback (f.resLE U V h)).obj
        ((Scheme.Modules.overEquiv U).functor.obj (M.over U)))
      ((Scheme.Modules.pullback (CategoryStruct.comp (f.resLE U V h) (inclusion U))).obj M) :=
  CategoryStruct.comp
    ((Scheme.Modules.pullback (f.resLE U V h)).map ((Scheme.Modules.overFunctorEquiv U).hom.app M))
    (CategoryStruct.comp
      ((Scheme.Modules.pullback (f.resLE U V h)).map
        ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).hom.app M))
      ((Scheme.Modules.pullbackComp (f.resLE U V h) (inclusion U)).hom.app M))

private instance pulledCompareHom_isIso (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    IsIso (pulledCompareHom f M U V h) := by
  unfold pulledCompareHom
  infer_instance

private theorem pullbackOverIso_comp_compare (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (he : CategoryStruct.comp (inclusion V) f = CategoryStruct.comp (f.resLE U V h) (inclusion U)) :
    CategoryStruct.comp (pullbackOverIso f M U V h).hom (pulledCompareHom f M U V h) =
      CategoryStruct.comp
        ((Scheme.Modules.overFunctorEquiv V).hom.app ((Scheme.Modules.pullback f).obj M))
        (CategoryStruct.comp
          ((Scheme.Modules.restrictFunctorIsoPullback (inclusion V)).hom.app
            ((Scheme.Modules.pullback f).obj M))
          (CategoryStruct.comp ((Scheme.Modules.pullbackComp (inclusion V) f).hom.app M)
            ((Scheme.Modules.pullbackCongr he).hom.app M))) := by
  let g := f.resLE U V h
  simp only [pullbackOverIso, pulledCompareHom, CategoryTheory.Iso.trans_hom,
    CategoryTheory.Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, CategoryTheory.Iso.app_hom,
    CategoryTheory.Iso.app_inv, Category.assoc]
  have h1 : CategoryStruct.comp
      ((Scheme.Modules.pullback g).map ((Scheme.Modules.overFunctorEquiv U).inv.app M))
      ((Scheme.Modules.pullback g).map ((Scheme.Modules.overFunctorEquiv U).hom.app M)) =
      CategoryStruct.id _ := by
    rw [<- CategoryTheory.Functor.map_comp, CategoryTheory.Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  have h2 : CategoryStruct.comp
      ((Scheme.Modules.pullback g).map
        ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).inv.app M))
      ((Scheme.Modules.pullback g).map
        ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).hom.app M)) =
      CategoryStruct.id _ := by
    rw [<- CategoryTheory.Functor.map_comp, CategoryTheory.Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  rw [<- Category.assoc
    ((Scheme.Modules.pullback g).map ((Scheme.Modules.overFunctorEquiv U).inv.app M)),
    h1, Category.id_comp,
    <- Category.assoc ((Scheme.Modules.pullback g).map
      ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).inv.app M)),
    h2, Category.id_comp,
    CategoryTheory.Iso.inv_hom_id_app, Category.comp_id]

private theorem pulledFrame_lhs (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (hW_gU : (TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top <=
      (TopologicalSpace.Opens.map (CategoryStruct.comp (f.resLE U V h) (inclusion U)).base).obj U) :
    (pulledCompareHom f M U V h).val.app
    (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top))
      (((Scheme.Modules.pullbackPushforwardAdjunction (f.resLE U V h)).unit.app
        ((Scheme.Modules.overEquiv U).functor.obj (M.over U))).val.app (op Top.top)
        (((Scheme.Modules.overEquiv U).functor.map e.hom).val.app (op Top.top)
          (1 : U.toScheme.presheaf.obj (op Top.top)))) =
    ((Scheme.Modules.pullback (CategoryStruct.comp (f.resLE U V h) (inclusion U))).obj M).val.map
      (homOfLE hW_gU).op
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (CategoryStruct.comp (f.resLE U V h) (inclusion U))).unit.app M).val.app (op U)
        (e.hom.val.app (op (Over.mk (CategoryStruct.id U))) (1 : Y.presheaf.obj (op U)))) := by
  let g := f.resLE U V h
  let FU := (Scheme.Modules.overEquiv U).functor
  let Wtop : V.toScheme.Opens := (TopologicalSpace.Opens.map g.base).obj Top.top
  let sU : M.val.obj (op U) :=
    e.hom.val.app (op (Over.mk (CategoryStruct.id U))) (1 : Y.presheaf.obj (op U))
  let alpha := CategoryStruct.comp ((Scheme.Modules.overFunctorEquiv U).hom.app M)
    ((Scheme.Modules.restrictFunctorIsoPullback (inclusion U)).hom.app M)
  have hPhi : pulledCompareHom f M U V h =
    CategoryStruct.comp ((Scheme.Modules.pullback g).map alpha)
      ((Scheme.Modules.pullbackComp g (inclusion U)).hom.app M) := by
    dsimp [pulledCompareHom, alpha]
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hPhi]
  change ((Scheme.Modules.pullbackComp g (inclusion U)).hom.app M).val.app (op Wtop)
    (((Scheme.Modules.pullback g).map alpha).val.app (op Wtop)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (FU.obj (M.over U))).val.app (op Top.top)
        ((FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top))))) = _
  have hnat := congrArg (fun k => k.val.app (op Top.top)
      ((FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top))))
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality alpha)
  change ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      ((Scheme.Modules.pullback (inclusion U)).obj M)).val.app (op Top.top)
      (alpha.val.app (op Top.top)
        ((FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top)))) =
    ((Scheme.Modules.pullback g).map alpha).val.app (op Wtop)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (FU.obj (M.over U))).val.app (op Top.top)
        ((FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top)))) at hnat
  rw [<- hnat]
  have hTopU : (Top.top : U.toScheme.Opens) <=
    (TopologicalSpace.Opens.map (inclusion U).base).obj U :=
    fun x _ => x.2
  have heTop : (FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top)) =
      M.val.map (U.overEquivalence.inverse.obj Top.top).hom.op sU := by
    let jU : Quiver.Hom (U.overEquivalence.inverse.obj Top.top) (Over.mk (CategoryStruct.id U)) :=
      Over.homMk (U.overEquivalence.inverse.obj Top.top).hom (by simp)
    have hne := PresheafOfModules.naturality_apply e.hom.val jU.op (1 : Y.presheaf.obj (op U))
    change e.hom.val.app (op (U.overEquivalence.inverse.obj Top.top))
        (Y.presheaf.map (U.overEquivalence.inverse.obj Top.top).hom.op
          (1 : Y.presheaf.obj (op U))) =
      M.val.map (U.overEquivalence.inverse.obj Top.top).hom.op sU at hne
    rw [map_one] at hne
    exact hne
  have halpha : alpha.val.app (op Top.top)
      ((FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top))) =
      ((Scheme.Modules.pullback (inclusion U)).obj M).val.map (homOfLE hTopU).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (inclusion U)).unit.app M).val.app
          (op U) sU) := by
    rw [heTop]
    exact over_restrict_unit U M sU Top.top hTopU
  rw [halpha]
  have hnat_u := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      ((Scheme.Modules.pullback (inclusion U)).obj M)).val
    (homOfLE hTopU).op
    (((Scheme.Modules.pullbackPushforwardAdjunction (inclusion U)).unit.app M).val.app (op U) sU)
  change ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      ((Scheme.Modules.pullback (inclusion U)).obj M)).val.app (op Top.top)
      (((Scheme.Modules.pullback (inclusion U)).obj M).val.map (homOfLE hTopU).op _) =
    ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (inclusion U)).obj M)).val.map
      ((TopologicalSpace.Opens.map g.base).map (homOfLE hTopU)).op _ at hnat_u
  rw [hnat_u]
  have hnat_c := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackComp g (inclusion U)).hom.app M).val
    ((TopologicalSpace.Opens.map g.base).map (homOfLE hTopU)).op
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      ((Scheme.Modules.pullback (inclusion U)).obj M)).val.app
      (op ((TopologicalSpace.Opens.map (inclusion U).base).obj U))
      (((Scheme.Modules.pullbackPushforwardAdjunction (inclusion U)).unit.app M).val.app (op U) sU))
  erw [hnat_c, pullbackComp_hom_unit g (inclusion U) M U sU]
  rfl

private theorem pulledFrame_rhs (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (he : CategoryStruct.comp (inclusion V) f = CategoryStruct.comp (f.resLE U V h) (inclusion U))
    (hW_gU : (TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top <=
      (TopologicalSpace.Opens.map (CategoryStruct.comp (f.resLE U V h) (inclusion U)).base).obj U) :
    (pulledCompareHom f M U V h).val.app
        (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top))
      ((pullbackOverIso f M U V h).hom.val.app
        (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top))
        (((Scheme.Modules.overEquiv V).functor.map (pulledFrameHom f M U e V h)).val.app
          (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top))
          (1 : V.toScheme.presheaf.obj
            (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top))))) =
    ((Scheme.Modules.pullback (CategoryStruct.comp (f.resLE U V h) (inclusion U))).obj M).val.map
      (homOfLE hW_gU).op
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (CategoryStruct.comp (f.resLE U V h) (inclusion U))).unit.app M).val.app (op U)
        (e.hom.val.app (op (Over.mk (CategoryStruct.id U))) (1 : Y.presheaf.obj (op U)))) := by
  let g := f.resLE U V h
  let FV := (Scheme.Modules.overEquiv V).functor
  let Wtop : V.toScheme.Opens := (TopologicalSpace.Opens.map g.base).obj Top.top
  let sU : M.val.obj (op U) :=
    e.hom.val.app (op (Over.mk (CategoryStruct.id U))) (1 : Y.presheaf.obj (op U))
  have hW_Vf : Wtop <=
    (TopologicalSpace.Opens.map (CategoryStruct.comp (inclusion V) f).base).obj U := by
    rw [he]; exact hW_gU
  have hW_V : Wtop <= (TopologicalSpace.Opens.map (inclusion V).base).obj V := fun x _ => x.2
  rw [<- ModuleCat.comp_apply, <- PresheafOfModules.comp_app,
    <- SheafOfModules.comp_val, pullbackOverIso_comp_compare f M U V h he]
  have hv1 : (FV.map (pulledFrameHom f M U e V h)).val.app (op Wtop)
      (1 : V.toScheme.presheaf.obj (op Wtop)) =
      ((Scheme.Modules.pullback f).obj M).val.map (V.overEquivalence.inverse.obj Wtop).hom.op
        (pulledFrameSection f M U e V h) := by
    have h0 : (FV.map (pulledFrameHom f M U e V h)).val.app (op Wtop)
        (1 : V.toScheme.presheaf.obj (op Wtop)) =
        HSMul.hSMul (1 : X.presheaf.obj (op (V.overEquivalence.inverse.obj Wtop).left))
          (((Scheme.Modules.pullback f).obj M).val.map (V.overEquivalence.inverse.obj Wtop).hom.op
            (pulledFrameSection f M U e V h)) := rfl
    rw [h0, one_smul]
  change ((Scheme.Modules.pullbackCongr he).hom.app M).val.app (op Wtop)
    (((Scheme.Modules.pullbackComp (inclusion V) f).hom.app M).val.app (op Wtop)
      (((Scheme.Modules.restrictFunctorIsoPullback (inclusion V)).hom.app
        ((Scheme.Modules.pullback f).obj M)).val.app (op Wtop)
        (((Scheme.Modules.overFunctorEquiv V).hom.app
          ((Scheme.Modules.pullback f).obj M)).val.app (op Wtop)
          ((FV.map (pulledFrameHom f M U e V h)).val.app (op Wtop)
            (1 : V.toScheme.presheaf.obj (op Wtop)))))) = _
  rw [hv1, over_restrict_unit V ((Scheme.Modules.pullback f).obj M)
    (pulledFrameSection f M U e V h) Wtop hW_V]
  unfold pulledFrameSection
  have hnat_u := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction (inclusion V)).unit.app
      ((Scheme.Modules.pullback f).obj M)).val
    (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) sU)
  change ((Scheme.Modules.pullbackPushforwardAdjunction (inclusion V)).unit.app
      ((Scheme.Modules.pullback f).obj M)).val.app (op V)
      (((Scheme.Modules.pullback f).obj M).val.map (homOfLE h).op _) =
    ((Scheme.Modules.pullback (inclusion V)).obj ((Scheme.Modules.pullback f).obj M)).val.map
      ((TopologicalSpace.Opens.map (inclusion V).base).map (homOfLE h)).op _ at hnat_u
  rw [hnat_u, <- PresheafOfModules.map_comp_apply]
  have hcomp_hom :
      CategoryStruct.comp ((TopologicalSpace.Opens.map (inclusion V).base).map (homOfLE h)).op
        (homOfLE hW_V).op = (homOfLE hW_Vf).op := Subsingleton.elim _ _
  rw [hcomp_hom]
  have hstep1 : ((Scheme.Modules.pullbackComp (inclusion V) f).hom.app M).val.app (op Wtop)
      (((Scheme.Modules.pullback (inclusion V)).obj ((Scheme.Modules.pullback f).obj M)).val.map
        (homOfLE hW_Vf).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (inclusion V)).unit.app
          ((Scheme.Modules.pullback f).obj M)).val.app
          (op ((TopologicalSpace.Opens.map f.base).obj U))
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) sU))) =
      ((Scheme.Modules.pullback (CategoryStruct.comp (inclusion V) f)).obj M).val.map
      (homOfLE hW_Vf).op
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (CategoryStruct.comp (inclusion V) f)).unit.app M).val.app (op U) sU) := by
    have hnat_c := PresheafOfModules.naturality_apply
      ((Scheme.Modules.pullbackComp (inclusion V) f).hom.app M).val
      (homOfLE hW_Vf).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (inclusion V)).unit.app
        ((Scheme.Modules.pullback f).obj M)).val.app
        (op ((TopologicalSpace.Opens.map f.base).obj U))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) sU))
    exact hnat_c.trans (congrArg
      (((Scheme.Modules.pullback (CategoryStruct.comp (inclusion V) f)).obj M).val.map
        (homOfLE hW_Vf).op)
      (pullbackComp_hom_unit (inclusion V) f M U sU))
  exact (congrArg (((Scheme.Modules.pullbackCongr he).hom.app M).val.app (op Wtop)) hstep1).trans
    (pullbackCongr_unit he M U Wtop hW_Vf hW_gU sU)

private theorem pulledFrameIso_map_hom (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    (Scheme.Modules.overEquiv V).functor.map (pulledFrameIso f M U e V h).hom =
      CategoryStruct.comp (unitPullbackIso (f.resLE U V h)).inv
        (CategoryStruct.comp
          ((Scheme.Modules.pullback (f.resLE U V h)).map
            ((Scheme.Modules.overEquiv U).functor.map e.hom))
          (pullbackOverIso f M U V h).inv) := by
  change (Scheme.Modules.overEquiv V).functor.map
    ((Scheme.Modules.overEquiv V).functor.preimage _) = _
  rw [(Scheme.Modules.overEquiv V).functor.map_preimage]
  simp only [overUnitIso, CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.refl_hom,
    CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.refl_inv, Category.id_comp,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem pulledFrameIso_unit_rhs (f : Quiver.Hom X Y) (M : Y.Modules) (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    let g := f.resLE U V h
    let Wtop : V.toScheme.Opens := (TopologicalSpace.Opens.map g.base).obj Top.top
    unitGlobalEquiv ((Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pullback g).obj ((Scheme.Modules.overEquiv U).functor.obj (M.over U))))
      (CategoryStruct.comp (unitToPushforwardUnit g)
        ((Scheme.Modules.pushforward g).map
          (CategoryStruct.comp
            ((Scheme.Modules.overEquiv V).functor.map (pulledFrameHom f M U e V h))
            (pullbackOverIso f M U V h).hom))) =
      (pullbackOverIso f M U V h).hom.val.app (op Wtop)
        (((Scheme.Modules.overEquiv V).functor.map (pulledFrameHom f M U e V h)).val.app (op Wtop)
          (1 : V.toScheme.presheaf.obj (op Wtop))) :=
  congrArg (fun z : V.toScheme.presheaf.obj
    (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top)) =>
    (pullbackOverIso f M U V h).hom.val.app
    (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top))
      (((Scheme.Modules.overEquiv V).functor.map (pulledFrameHom f M U e V h)).val.app
        (op ((TopologicalSpace.Opens.map (f.resLE U V h).base).obj Top.top)) z))
    ((f.resLE U V h).app Top.top).hom.map_one

private theorem pulledFrameIso_hom_eq (f : Quiver.Hom X Y) (M : Y.Modules)
    (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    (pulledFrameIso f M U e V h).hom = pulledFrameHom f M U e V h := by
  let g := f.resLE U V h
  let FV := (Scheme.Modules.overEquiv V).functor
  let FU := (Scheme.Modules.overEquiv U).functor
  have he : CategoryStruct.comp (inclusion V) f = CategoryStruct.comp g (inclusion U) := by
    simp [inclusion, g]
  apply FV.map_injective
  rw [pulledFrameIso_map_hom]
  rw [<- cancel_epi (unitPullbackIso g).hom, CategoryTheory.Iso.hom_inv_id_assoc]
  rw [<- cancel_mono (pullbackOverIso f M U V h).hom, Category.assoc,
    CategoryTheory.Iso.inv_hom_id, Category.comp_id]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply (unitGlobalEquiv _).injective
  have hL : unitGlobalEquiv _ (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _)
      ((Scheme.Modules.pullback g).map (FU.map e.hom))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (FU.obj (M.over U))).val.app (op Top.top)
        ((FU.map e.hom).val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top))) := by
    rw [Adjunction.homEquiv_unit]
    have hn := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality (FU.map e.hom)
    exact (congrArg
      (fun k => k.val.app (op Top.top) (1 : U.toScheme.presheaf.obj (op Top.top))) hn).symm
  rw [hL, Category.assoc, Adjunction.homEquiv_naturality_right]
  have ha := unitPullbackHom_adjoint g
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ (unitPullbackIso g).hom =
    unitToPushforwardUnit g at ha
  rw [ha, pulledFrameIso_unit_rhs]
  let Wtop : V.toScheme.Opens := (TopologicalSpace.Opens.map g.base).obj Top.top
  have : IsIso (pulledCompareHom f M U V h) := pulledCompareHom_isIso f M U V h
  have h_inj : forall x y : ((Scheme.Modules.pullback g).obj (FU.obj (M.over U))).val.obj (op Wtop),
      (pulledCompareHom f M U V h).val.app (op Wtop) x =
        (pulledCompareHom f M U V h).val.app (op Wtop) y -> x = y :=
    fun _ _ hxy => (((SheafOfModules.evaluation V.toScheme.ringCatSheaf (op Wtop)).mapIso
      (asIso (pulledCompareHom f M U V h))).toLinearEquiv).injective hxy
  apply h_inj
  have hW_gU : Wtop <=
    (TopologicalSpace.Opens.map (CategoryStruct.comp g (inclusion U)).base).obj U :=
    fun x _ => (g.base x).2
  exact (pulledFrame_lhs f M U e V h hW_gU).trans (pulledFrame_rhs f M U e V h he hW_gU).symm

private theorem pulledFrameIso_normalization (f : Quiver.Hom X Y) (M : Y.Modules)
    (U : Y.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (Y.ringCatSheaf.over U)) (M.over U))
    (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U) :
    (pulledFrameIso f M U e V h).hom.val.app (op (Over.mk (CategoryStruct.id V)))
        (1 : X.presheaf.obj (op V)) = pulledFrameSection f M U e V h := by
  rw [pulledFrameIso_hom_eq]
  have h0 := sectionFrameHom_apply ((Scheme.Modules.pullback f).obj M) V
    (pulledFrameSection f M U e V h) (Over.mk (CategoryStruct.id V))
    (1 : X.presheaf.obj (op V))
  change (sectionFrameHom _ V (pulledFrameSection f M U e V h)).val.app
    (op (Over.mk (CategoryStruct.id V))) (1 : X.presheaf.obj (op V)) = _
  rw [h0, one_smul]
  change ((Scheme.Modules.pullback f).obj M).val.map (CategoryStruct.id V).op
    (pulledFrameSection f M U e V h) = _
  rw [op_id, PresheafOfModules.map_id]
  rfl


/-- A Cartier frame gives a frame of the pulled-back line sheaf on each smaller source open. -/
def cartierTwist_pullbackFrame {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (U : Y.affineOpens)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (m : Nat) (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over V))
      (((Scheme.Modules.pullback f).obj (cartierTwist D m)).over V) :=
  pulledFrameIso f (cartierTwist D m) U.1 (cartierTwist_affine D U t ht hreg m).symm V h

/-- The pulled-back frame sends 1 to the restricted adjunction-unit image of the original frame. -/
theorem cartierTwist_pullbackFrame_unit {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (U : Y.affineOpens)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (m : Nat) (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (cartierTwist_pullbackFrame f D U t ht hreg m V h).hom.val.app
        (op (Over.mk (CategoryStruct.id V))) (1 : X.presheaf.obj (op V)) =
      ((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE h).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cartierTwist D m)).val.app
          (op U.1) ((cartierTwist_affine D U t ht hreg m).inv.val.app
            (op (Over.mk (CategoryStruct.id U.1))) (1 : Y.presheaf.obj (op U.1)))) :=
  pulledFrameIso_normalization f (cartierTwist D m) U.1
    (cartierTwist_affine D U t ht hreg m).symm V h


private theorem ideal_comap_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : Quiver.Hom X Y) :
    (I.comap f).ideal (Subtype.mk Top.top (isAffineOpen_top X)) =
      (I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom := by
  apply le_antisymm
  next =>
    have h : I.comap f <= Scheme.IdealSheafData.ofIdealTop
        ((I.ideal (Subtype.mk Top.top (isAffineOpen_top Y))).map f.appTop.hom) := by
      rw [<- Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      convert! (Ideal.le_comap_map (I := I.ideal (Subtype.mk Top.top (isAffineOpen_top Y)))
        (f := f.appTop.hom)) using 1
      simp
    simpa using h (Subtype.mk Top.top (isAffineOpen_top X))
  next =>
    rw [Ideal.map_le_iff_le_comap]
    have h := I.le_map_comap f
    have hh := h (Subtype.mk Top.top (isAffineOpen_top Y))
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hh
    exact hh

private theorem ideal_comap_open_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (I.comap (inclusion U.1)).ideal
        (show U.1.toScheme.affineOpens from Subtype.mk Top.top (isAffineOpen_top U.1.toScheme)) =
      (I.ideal U).map U.1.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hIso : (inclusion U.1).appIso (Top.top : U.1.toScheme.Opens) = Iso.refl _ :=
    X.ofRestrict_appIso _ _
  rw [hIso]
  simp only [Iso.refl_inv]
  have himage : (inclusion U.1).opensFunctor.obj Top.top = U.1 :=
    U.1.isOpenEmbedding_obj_top
  convert! (I.map_ideal
    (U := Subtype.mk ((inclusion U.1).opensFunctor.obj Top.top)
      ((isAffineOpen_top U.1.toScheme).image_of_isOpenImmersion
        (inclusion U.1)))
    (V := U) (show (Subtype.mk _ _ : X.affineOpens) <= U from himage.le)).symm using 1

private theorem ideal_comap_affine {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : Quiver.Hom X Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ideal_comap_top (I.comap (inclusion U.1)) (f.resLE U V e)
  have he : CategoryStruct.comp (f.resLE U V e) (inclusion U.1) =
      CategoryStruct.comp (inclusion V.1) f := by simp [inclusion]
  rw [<- Scheme.IdealSheafData.comap_comp, he,
    Scheme.IdealSheafData.comap_comp, ideal_comap_open_top, ideal_comap_open_top] at h
  have hh := congrArg (Ideal.map V.1.topIso.hom.hom) h
  simp only [Ideal.map_map, <- CommRingCat.hom_comp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, CommRingCat.hom_id, Ideal.map_id] at hh
  exact hh


private theorem pulledEquation_regular {R : Type u} [CommRing R] (t s : R)
    (hs : Function.Injective (fun a : R => s * a))
    (hspan : Ideal.span {t} = Ideal.span {s}) :
    Function.Injective (fun a : R => t * a) := by
  choose v hv using regularEquationUnit t s hs hspan
  intro a b hab
  apply hs
  have hz : v.inv * (t * a) = v.inv * (t * b) := congrArg (fun z => v.inv * z) hab
  simpa only [hv, <- mul_assoc, v.inv_val, one_mul] using hz

private structure PullbackCartierChart {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) where
  target : CartierChart D
  sourceOpen : X.affineOpens
  liesOver : sourceOpen.1 <= (TopologicalSpace.Opens.map f.base).obj target.chartOpen.1
  principal : (D.val.comap f).ideal sourceOpen =
    Ideal.span {(f.appLE target.chartOpen sourceOpen liesOver).hom target.equation}
  regular : Function.Injective (fun a : X.presheaf.obj (op sourceOpen.1) =>
    (f.appLE target.chartOpen sourceOpen liesOver).hom target.equation * a)

private def pullbackCartierBasis {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (c : PullbackCartierChart f D hD) : X.Opens := c.sourceOpen.1

private theorem pullbackCartierBasis_isBasis {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) :
    TopologicalSpace.Opens.IsBasis (Set.range (pullbackCartierBasis f D hD)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U p hp
  choose A hpA t ht hr using D.property (f p)
  choose B hpB s hs hsreg using hD p
  choose V hV hpV hsub using exists_isAffineOpen_mem_and_subset
    (X := X) (U := min U (min B.1 ((TopologicalSpace.Opens.map f.base).obj A.1)))
    (x := p) (And.intro hp (And.intro hpB hpA))
  let VA : X.affineOpens := Subtype.mk V hV
  have hVB : VA.1 <= B.1 := fun _ hx => (hsub hx).2.1
  have hVA : VA.1 <= (TopologicalSpace.Opens.map f.base).obj A.1 :=
    fun _ hx => (hsub hx).2.2
  have hs' := cartierIdealEquation_restrict (Subtype.mk (D.val.comap f) hD)
    B VA hVB s hs hsreg
  have ht' : (D.val.comap f).ideal VA = Ideal.span {(f.appLE A VA hVA).hom t} := by
    rw [ideal_comap_affine D.val f A VA hVA, ht, Ideal.map_span]
    simp only [Set.image_singleton]
  let c : PullbackCartierChart f D hD :=
    { target := { chartOpen := A, equation := t, principal := ht, regular := hr }
      sourceOpen := VA
      liesOver := hVA
      principal := ht'
      regular := pulledEquation_regular _ _ hs'.2 (ht'.symm.trans hs'.1) }
  exact Exists.intro V (And.intro (Exists.intro c rfl)
    (And.intro hpV (fun _ hx => (hsub hx).1)))

private def pullSection {Y : Scheme.{u}} (f : Quiver.Hom X Y) (M : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (s : M.val.obj (op U)) : ((Scheme.Modules.pullback f).obj M).val.obj (op V) :=
  ((Scheme.Modules.pullback f).obj M).val.map (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) s)

private theorem pullSection_smul {Y : Scheme.{u}} (f : Quiver.Hom X Y) (M : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (a : Y.presheaf.obj (op U)) (s : M.val.obj (op U)) :
    pullSection f M U V h (HSMul.hSMul a s) =
      HSMul.hSMul ((f.appLE U V h).hom a) (pullSection f M U V h s) := by
  unfold pullSection
  have hs := (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app
    (op U)).hom.map_smul a s
  change ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U)
      (HSMul.hSMul a s) = HSMul.hSMul (f.app U a)
        (show ((Scheme.Modules.pullback f).obj M).val.obj
          (op ((TopologicalSpace.Opens.map f.base).obj U)) from
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) s) at hs
  rw [hs]
  erw [PresheafOfModules.map_smul]
  rfl

private theorem pullSection_restrict {Y : Scheme.{u}} (f : Quiver.Hom X Y) (M : Y.Modules)
    (U U' : Y.Opens) (V V' : X.Opens)
    (hU : U' <= U) (hV : V' <= V)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (h' : V' <= (TopologicalSpace.Opens.map f.base).obj U') (s : M.val.obj (op U)) :
    ((Scheme.Modules.pullback f).obj M).val.map (homOfLE hV).op
      (pullSection f M U V h s) =
    pullSection f M U' V' h' (M.val.map (homOfLE hU).op s) := by
  unfold pullSection
  have hn := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val (homOfLE hU).op s
  change ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U')
      (M.val.map (homOfLE hU).op s) =
    ((Scheme.Modules.pullback f).obj M).val.map
      ((TopologicalSpace.Opens.map f.base).map (homOfLE hU)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) s) at hn
  rw [hn, <- PresheafOfModules.map_comp_apply, <- PresheafOfModules.map_comp_apply]
  rfl

private def frameSectionEquiv (M N : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (f : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U)) :
    LinearEquiv (RingHom.id (X.presheaf.obj (op U))) (M.val.obj (op U)) (N.val.obj (op U)) :=
  CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over U)
      (op (Over.mk (CategoryStruct.id U)))).mapIso (CategoryTheory.Iso.trans e.symm f))

private theorem frameSectionEquiv_apply (M N : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (f : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U))
    (x : M.val.obj (op U)) :
    frameSectionEquiv M N U e f x =
      HSMul.hSMul (localCoordinates M U e U le_rfl x) (localGenerator N U f U le_rfl) := by
  let c := localCoordinates M U e U le_rfl x
  change f.hom.val.app (op (Over.mk (CategoryStruct.id U))) c = _
  have hl := (f.hom.val.app (op (Over.mk (CategoryStruct.id U)))).hom.map_smul
    c (1 : X.presheaf.obj (op U))
  change f.hom.val.app (op (Over.mk (CategoryStruct.id U)))
      (show X.presheaf.obj (op U) from c * 1) =
    HSMul.hSMul c (localGenerator N U f U le_rfl) at hl
  rw [mul_one] at hl
  exact hl

private theorem frameSectionEquiv_generator (M N : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (f : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U)) :
    frameSectionEquiv M N U e f (localGenerator M U e U le_rfl) =
      localGenerator N U f U le_rfl := by
  rw [frameSectionEquiv_apply, localCoordinates_generator, one_smul]

private theorem frameSectionEquiv_restrict (M N : X.Modules) (U V : X.Opens) (h : V <= U)
    (eU : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (M.over U))
    (fU : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over U)) (N.over U))
    (eV : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over V)) (M.over V))
    (fV : CategoryTheory.Iso (SheafOfModules.unit (X.ringCatSheaf.over V)) (N.over V))
    (a : X.presheaf.obj (op V))
    (hM : M.val.map (homOfLE h).op (localGenerator M U eU U le_rfl) =
      HSMul.hSMul a (localGenerator M V eV V le_rfl))
    (hN : N.val.map (homOfLE h).op (localGenerator N U fU U le_rfl) =
      HSMul.hSMul a (localGenerator N V fV V le_rfl))
    (x : M.val.obj (op U)) :
    N.val.map (homOfLE h).op (frameSectionEquiv M N U eU fU x) =
      frameSectionEquiv M N V eV fV (M.val.map (homOfLE h).op x) := by
  let c := localCoordinates M U eU U le_rfl x
  have hx : HSMul.hSMul c (localGenerator M U eU U le_rfl) = x :=
    localCoordinates_cancel M U eU U le_rfl x
  calc
    _ = HSMul.hSMul (X.presheaf.map (homOfLE h).op c)
        (HSMul.hSMul a (localGenerator N V fV V le_rfl)) := by
      rw [frameSectionEquiv_apply]
      erw [N.val.map_smul]
      rw [hN]
      rfl
    _ = frameSectionEquiv M N V eV fV
        (HSMul.hSMul (X.presheaf.map (homOfLE h).op c)
          (HSMul.hSMul a (localGenerator M V eV V le_rfl))) := by
      rw [map_smul, map_smul, frameSectionEquiv_generator]
    _ = frameSectionEquiv M N V eV fV (M.val.map (homOfLE h).op x) := by
      rw [<- hM]
      erw [<- M.val.map_smul]
      rw [hx]

private theorem reciprocalGenerator_change (D : EffectiveCartierData X)
    (c d : CartierChart D) (h : d.chartOpen.1 <= c.chartOpen.1)
    (v : Units (X.presheaf.obj (op d.chartOpen.1)))
    (hv : X.presheaf.map (homOfLE h).op c.equation = v.val * d.equation) (m : Nat) :
    (cartierTwist D m).val.map (homOfLE h).op
      (localGenerator _ c.chartOpen.1
        (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
        c.chartOpen.1 le_rfl) =
      HSMul.hSMul (v.inv ^ m) (localGenerator _ d.chartOpen.1
        (cartierTwist_affine D d.chartOpen d.equation d.principal d.regular m).symm
        d.chartOpen.1 le_rfl) := by
  let e := cartierTwist_affine D d.chartOpen d.equation d.principal d.regular m
  apply (CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over d.chartOpen.1)
      (op (Over.mk (CategoryStruct.id d.chartOpen.1)))).mapIso e)).injective
  have hc := cartierTwist_affine_transition D c.chartOpen d.chartOpen h
    c.equation d.equation v c.principal d.principal c.regular d.regular hv m 1
  calc
    _ = v.inv ^ m := by
      change (cartierTwist_affine D d.chartOpen d.equation d.principal d.regular m).hom.val.app
        (op (Over.mk (CategoryStruct.id d.chartOpen.1)))
        ((cartierTwist D m).val.map (homOfLE h).op
          ((cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).inv.val.app
            (op (Over.mk (CategoryStruct.id c.chartOpen.1)))
            (1 : X.presheaf.obj (op c.chartOpen.1)))) = _
      simpa only [map_one, mul_one] using hc
    _ = _ := by
      change v.inv ^ m = localCoordinates _ d.chartOpen.1 e.symm d.chartOpen.1 le_rfl
        (HSMul.hSMul (v.inv ^ m) (localGenerator _ d.chartOpen.1 e.symm d.chartOpen.1 le_rfl))
      rw [map_smul, localCoordinates_generator]
      exact (mul_one _).symm

private def pulledChartFrame {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c : PullbackCartierChart f D hD) :=
  cartierTwist_pullbackFrame f D c.target.chartOpen c.target.equation c.target.principal
    c.target.regular m c.sourceOpen.1 c.liesOver

private def comapChart {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (c : PullbackCartierChart f D hD) : CartierChart (Subtype.mk (D.val.comap f) hD) :=
  { chartOpen := c.sourceOpen
    equation := (f.appLE c.target.chartOpen c.sourceOpen c.liesOver).hom c.target.equation
    principal := c.principal
    regular := c.regular }

private def comapChartFrame {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c : PullbackCartierChart f D hD) :=
  (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) c.sourceOpen
    (comapChart f D hD c).equation c.principal c.regular m).symm

private theorem pulledChartFrame_generator {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c : PullbackCartierChart f D hD) :
    localGenerator _ c.sourceOpen.1 (pulledChartFrame f D hD m c) c.sourceOpen.1 le_rfl =
      pullSection f (cartierTwist D m) c.target.chartOpen.1 c.sourceOpen.1 c.liesOver
        (localGenerator _ c.target.chartOpen.1
          (cartierTwist_affine D c.target.chartOpen c.target.equation c.target.principal
            c.target.regular m).symm c.target.chartOpen.1 le_rfl) :=
  cartierTwist_pullbackFrame_unit f D c.target.chartOpen c.target.equation c.target.principal
    c.target.regular m c.sourceOpen.1 c.liesOver

private theorem pulledChartFrame_change {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c d : PullbackCartierChart f D hD)
    (hU : d.target.chartOpen.1 <= c.target.chartOpen.1) (hV : d.sourceOpen.1 <= c.sourceOpen.1)
    (v : Units (Y.presheaf.obj (op d.target.chartOpen.1)))
    (hv : Y.presheaf.map (homOfLE hU).op c.target.equation = v.val * d.target.equation) :
    ((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE hV).op
      (localGenerator _ c.sourceOpen.1 (pulledChartFrame f D hD m c) c.sourceOpen.1 le_rfl) =
      HSMul.hSMul ((f.appLE d.target.chartOpen d.sourceOpen d.liesOver).hom (v.inv ^ m))
        (localGenerator _ d.sourceOpen.1 (pulledChartFrame f D hD m d) d.sourceOpen.1 le_rfl) := by
  rw [pulledChartFrame_generator, pulledChartFrame_generator,
    pullSection_restrict f (cartierTwist D m) c.target.chartOpen.1 d.target.chartOpen.1
      c.sourceOpen.1 d.sourceOpen.1 hU hV c.liesOver d.liesOver,
    reciprocalGenerator_change D c.target d.target hU v hv m, pullSection_smul]

private theorem comapChartFrame_change {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c d : PullbackCartierChart f D hD)
    (hU : d.target.chartOpen.1 <= c.target.chartOpen.1) (hV : d.sourceOpen.1 <= c.sourceOpen.1)
    (v : Units (Y.presheaf.obj (op d.target.chartOpen.1)))
    (hv : Y.presheaf.map (homOfLE hU).op c.target.equation = v.val * d.target.equation) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE hV).op
      (localGenerator _ c.sourceOpen.1 (comapChartFrame f D hD m c) c.sourceOpen.1 le_rfl) =
      HSMul.hSMul ((f.appLE d.target.chartOpen d.sourceOpen d.liesOver).hom (v.inv ^ m))
        (localGenerator _ d.sourceOpen.1 (comapChartFrame f D hD m d) d.sourceOpen.1 le_rfl) := by
  let phi := (f.appLE d.target.chartOpen d.sourceOpen d.liesOver).hom
  let w := Units.map phi.toMonoidHom v
  have hvX : X.presheaf.map (homOfLE hV).op
      ((f.appLE c.target.chartOpen c.sourceOpen c.liesOver).hom c.target.equation) =
      w.val * (f.appLE d.target.chartOpen d.sourceOpen d.liesOver).hom d.target.equation := by
    change X.presheaf.map (homOfLE hV).op
      ((f.appLE c.target.chartOpen c.sourceOpen c.liesOver).hom c.target.equation) = _
    calc
      _ = (f.appLE c.target.chartOpen d.sourceOpen (hV.trans c.liesOver)).hom c.target.equation :=
        congrArg (fun k => k.hom c.target.equation) (f.appLE_map c.liesOver (homOfLE hV).op)
      _ = phi (Y.presheaf.map (homOfLE hU).op c.target.equation) :=
        (congrArg (fun k => k.hom c.target.equation)
          (f.map_appLE d.liesOver (homOfLE hU).op)).symm
      _ = _ := by rw [hv, map_mul]; rfl
  have ht := reciprocalGenerator_change (Subtype.mk (D.val.comap f) hD)
    (comapChart f D hD c) (comapChart f D hD d) hV w hvX m
  have hw : w.inv ^ m = phi (v.inv ^ m) := (map_pow phi v.inv m).symm
  rw [hw] at ht
  exact ht

private theorem pullbackCartierChart_at {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (c : CartierChart D) (U : X.Opens) (p : X) (hp : Membership.mem U p)
    (hc : Membership.mem c.chartOpen.1 (f p)) :
    Exists fun k : PullbackCartierChart f D hD => And (k.target = c)
      (And (Membership.mem k.sourceOpen.1 p) (k.sourceOpen.1 <= U)) := by
  choose B hpB s hs hsreg using hD p
  choose V hV hpV hsub using exists_isAffineOpen_mem_and_subset
    (X := X) (U := min U (min B.1 ((TopologicalSpace.Opens.map f.base).obj c.chartOpen.1)))
    (x := p) (And.intro hp (And.intro hpB hc))
  let VA : X.affineOpens := Subtype.mk V hV
  have hVB : VA.1 <= B.1 := fun _ hx => (hsub hx).2.1
  have hVA : VA.1 <= (TopologicalSpace.Opens.map f.base).obj c.chartOpen.1 :=
    fun _ hx => (hsub hx).2.2
  have hs' := cartierIdealEquation_restrict (Subtype.mk (D.val.comap f) hD)
    B VA hVB s hs hsreg
  have ht' : (D.val.comap f).ideal VA =
      Ideal.span {(f.appLE c.chartOpen VA hVA).hom c.equation} := by
    rw [ideal_comap_affine D.val f c.chartOpen VA hVA, c.principal, Ideal.map_span]
    simp only [Set.image_singleton]
  let k : PullbackCartierChart f D hD :=
    { target := c
      sourceOpen := VA
      liesOver := hVA
      principal := ht'
      regular := pulledEquation_regular _ _ hs'.2 (ht'.symm.trans hs'.1) }
  exact Exists.intro k (And.intro rfl (And.intro hpV (fun _ hx => (hsub hx).1)))

private def pullbackChartEquiv {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c : PullbackCartierChart f D hD) :=
  frameSectionEquiv ((Scheme.Modules.pullback f).obj (cartierTwist D m))
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m) c.sourceOpen.1
    (pulledChartFrame f D hD m c) (comapChartFrame f D hD m c)

private theorem pullbackChartEquiv_nested {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c d : PullbackCartierChart f D hD)
    (hU : d.target.chartOpen.1 <= c.target.chartOpen.1) (hV : d.sourceOpen.1 <= c.sourceOpen.1)
    (x : ((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.obj (op c.sourceOpen.1)) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE hV).op
      (pullbackChartEquiv f D hD m c x) =
    pullbackChartEquiv f D hD m d
      (((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE hV).op x) := by
  have hpr := (cartierIdealEquation_restrict D c.target.chartOpen d.target.chartOpen hU
    c.target.equation c.target.principal c.target.regular).1
  choose v hv using regularEquationUnit _ d.target.equation d.target.regular
    (hpr.symm.trans d.target.principal)
  exact frameSectionEquiv_restrict _ _ c.sourceOpen.1 d.sourceOpen.1 hV
    (pulledChartFrame f D hD m c) (comapChartFrame f D hD m c)
    (pulledChartFrame f D hD m d) (comapChartFrame f D hD m d)
    ((f.appLE d.target.chartOpen d.sourceOpen d.liesOver).hom (v.inv ^ m))
    (pulledChartFrame_change f D hD m c d hU hV v hv)
    (comapChartFrame_change f D hD m c d hU hV v hv) x

private theorem pullbackChartEquiv_natural {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c d : PullbackCartierChart f D hD) (h : d.sourceOpen.1 <= c.sourceOpen.1)
    (x : ((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.obj (op c.sourceOpen.1)) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE h).op
      (pullbackChartEquiv f D hD m c x) =
    pullbackChartEquiv f D hD m d
      (((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE h).op x) := by
  let P := (Scheme.Modules.pullback f).obj (cartierTwist D m)
  let N := cartierTwist (Subtype.mk (D.val.comap f) hD) m
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro p hp
  have hpU : Membership.mem (min c.target.chartOpen.1 d.target.chartOpen.1) (f p) :=
    And.intro (c.liesOver (h hp)) (d.liesOver hp)
  choose W hmem hpW hWU using TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (cartierChartBasis_isBasis D) hpU
  choose q hq using hmem
  subst W
  choose k hk hpK hKd using pullbackCartierChart_at f D hD q d.sourceOpen.1 p hp hpW
  have hKc : k.target.chartOpen.1 <= c.target.chartOpen.1 := by
    rw [hk]
    exact fun _ hz => (hWU hz).1
  have hKdt : k.target.chartOpen.1 <= d.target.chartOpen.1 := by
    rw [hk]
    exact fun _ hz => (hWU hz).2
  refine Exists.intro k.sourceOpen.1 (Exists.intro hKd (And.intro hpK ?_))
  have h1 := pullbackChartEquiv_nested f D hD m c k hKc (hKd.trans h) x
  have h2 := pullbackChartEquiv_nested f D hD m d k hKdt hKd (P.val.map (homOfLE h).op x)
  calc
    N.val.map (homOfLE hKd).op
        (N.val.map (homOfLE h).op (pullbackChartEquiv f D hD m c x)) =
      N.val.map (homOfLE (hKd.trans h)).op (pullbackChartEquiv f D hD m c x) := by
        rw [<- PresheafOfModules.map_comp_apply]
        rfl
    _ = pullbackChartEquiv f D hD m k (P.val.map (homOfLE (hKd.trans h)).op x) := h1
    _ = pullbackChartEquiv f D hD m k
        (P.val.map (homOfLE hKd).op (P.val.map (homOfLE h).op x)) := by
      rw [<- PresheafOfModules.map_comp_apply]
      rfl
    _ = N.val.map (homOfLE hKd).op
        (pullbackChartEquiv f D hD m d (P.val.map (homOfLE h).op x)) := h2.symm

/-- Admissible pullback identifies the reciprocal powers of the actual Cartier ideals. -/
def cartierTwist_pullback {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryTheory.Iso ((Scheme.Modules.pullback f).obj (cartierTwist D m))
      (cartierTwist (Subtype.mk (D.val.comap f) hD) m) :=
  basisModuleIso _ _ (pullbackCartierBasis f D hD) (pullbackCartierBasis_isBasis f D hD)
    (pullbackChartEquiv f D hD m) (pullbackChartEquiv_natural f D hD m)

private theorem cartierTwist_pullback_chart {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (c : PullbackCartierChart f D hD) :
    (cartierTwist_pullback f D hD m).hom.val.app (op c.sourceOpen.1)
      (localGenerator _ c.sourceOpen.1 (pulledChartFrame f D hD m c) c.sourceOpen.1 le_rfl) =
      localGenerator _ c.sourceOpen.1 (comapChartFrame f D hD m c) c.sourceOpen.1 le_rfl := by
  change (basisModuleHom _ _ (pullbackCartierBasis f D hD) (pullbackCartierBasis_isBasis f D hD)
    (fun i => (pullbackChartEquiv f D hD m i).toLinearMap)
    (pullbackChartEquiv_natural f D hD m)).val.app (op c.sourceOpen.1) _ = _
  exact (basisModuleHom_app _ _ (pullbackCartierBasis f D hD)
    (pullbackCartierBasis_isBasis f D hD)
    (fun i => (pullbackChartEquiv f D hD m i).toLinearMap)
    (pullbackChartEquiv_natural f D hD m) c _).trans
      (frameSectionEquiv_generator _ _ c.sourceOpen.1
        (pulledChartFrame f D hD m c) (comapChartFrame f D hD m c))

/-- Admissible pullback sends affine numerators to the inverse-unit power times their ring image. -/
theorem cartierTwist_pullback_affine {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat) (a : Y.presheaf.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist_pullback f D hD m).hom.val.app (op V.1)
          (((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE h).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cartierTwist D m)).val.app
              (op U.1) ((cartierTwist_affine D U t ht hreg m).inv.val.app
                (op (Over.mk (CategoryStruct.id U.1))) a))))) =
      v.inv ^ m * (f.appLE U V h).hom a := by
  let E : EffectiveCartierData X := Subtype.mk (D.val.comap f) hD
  let tm : X.presheaf.obj (op V.1) := (f.appLE U V h).hom t
  have hp : E.val.ideal V = Ideal.span {tm} := by
    rw [ideal_comap_affine D.val f U V h, ht, Ideal.map_span]
    simp only [Set.image_singleton]
    rfl
  have hr := pulledEquation_regular tm s hregs (hp.symm.trans hs)
  let c : PullbackCartierChart f D hD :=
    { target := { chartOpen := U, equation := t, principal := ht, regular := hreg }
      sourceOpen := V, liesOver := h, principal := hp, regular := hr }
  let P := (Scheme.Modules.pullback f).obj (cartierTwist D m)
  let N := cartierTwist E m
  let e := cartierTwist_affine D U t ht hreg m
  let eS := cartierTwist_affine E V s hs hregs m
  let g := localGenerator _ V.1 (pulledChartFrame f D hD m c) V.1 le_rfl
  let n := localGenerator _ V.1 (comapChartFrame f D hD m c) V.1 le_rfl
  have ha : e.inv.val.app (op (Over.mk (CategoryStruct.id U.1))) a =
      HSMul.hSMul a (localGenerator _ U.1 e.symm U.1 le_rfl) := by
    have hh := (e.inv.val.app (op (Over.mk (CategoryStruct.id U.1)))).hom.map_smul
      a (1 : Y.presheaf.obj (op U.1))
    change e.inv.val.app (op (Over.mk (CategoryStruct.id U.1)))
        (show Y.presheaf.obj (op U.1) from a * 1) =
      HSMul.hSMul a (localGenerator _ U.1 e.symm U.1 le_rfl) at hh
    rw [mul_one] at hh
    exact hh
  have hpa : pullSection f (cartierTwist D m) U.1 V.1 h
      (e.inv.val.app (op (Over.mk (CategoryStruct.id U.1))) a) =
      HSMul.hSMul ((f.appLE U V h).hom a) g := by
    rw [ha, pullSection_smul]
    exact congrArg (fun z => HSMul.hSMul ((f.appLE U V h).hom a) z)
      (pulledChartFrame_generator f D hD m c).symm
  have hg : (cartierTwist_pullback f D hD m).hom.val.app (op V.1) g = n :=
    cartierTwist_pullback_chart f D hD m c
  have hnum : eS.hom.val.app (op (Over.mk (CategoryStruct.id V.1))) n = v.inv ^ m := by
    have hi : homOfLE (le_rfl : V.1 <= V.1) = CategoryStruct.id V.1 := Subsingleton.elim _ _
    have hv' : X.presheaf.map (homOfLE (le_rfl : V.1 <= V.1)).op tm = v.val * s := by
      rw [hi, op_id]
      rw [X.presheaf.map_id]
      exact hv
    have hc := cartierTwist_affine_transition E V V le_rfl tm s v hp hs hr hregs hv' m 1
    have hid (z : (cartierTwist E m).val.obj (op V.1)) :
        (cartierTwist E m).val.map (homOfLE (le_rfl : V.1 <= V.1)).op z = z := by
      rw [hi, op_id, PresheafOfModules.map_id]
      rfl
    rw [hid] at hc
    change eS.hom.val.app (op (Over.mk (CategoryStruct.id V.1))) n =
      v.inv ^ m * X.presheaf.map (homOfLE (le_rfl : V.1 <= V.1)).op 1 at hc
    simpa only [map_one, mul_one] using hc
  change eS.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
    ((cartierTwist_pullback f D hD m).hom.val.app (op V.1)
      (pullSection f (cartierTwist D m) U.1 V.1 h
        (e.inv.val.app (op (Over.mk (CategoryStruct.id U.1))) a))) = _
  rw [hpa, map_smul, hg, map_smul, hnum]
  change (f.appLE U V h).hom a * v.inv ^ m = v.inv ^ m * (f.appLE U V h).hom a
  exact mul_comm _ _



private theorem cartierTwist_hom_ext (D : EffectiveCartierData X) (m : Nat)
    {N : X.Modules} (g h : Quiver.Hom (cartierTwist D m) N)
    (H : forall c : CartierChart D,
      g.val.app (op c.chartOpen.1) (localGenerator _ c.chartOpen.1
        (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
        c.chartOpen.1 le_rfl) =
      h.val.app (op c.chartOpen.1) (localGenerator _ c.chartOpen.1
        (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
        c.chartOpen.1 le_rfl)) : g = h := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext (cartierTwist D m).presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) (cartierChartBasis_isBasis D)
  intro c
  apply AddCommGrpCat.hom_ext
  ext x
  change g.val.app (op c.chartOpen.1) x = h.val.app (op c.chartOpen.1) x
  have hx := localCoordinates_cancel (cartierTwist D m) c.chartOpen.1
    (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
    c.chartOpen.1 le_rfl x
  rw [<- hx]
  erw [map_smul, map_smul]
  rw [H c]

private def twistPushforward {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    Quiver.Hom (cartierTwist D m)
      ((Scheme.Modules.pushforward f).obj (cartierTwist (Subtype.mk (D.val.comap f) hD) m)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (cartierTwist_pullback f D hD m).hom

private theorem twistPushforward_affine {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat) (a : Y.presheaf.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE h).op
          ((twistPushforward f D hD m).val.app (op U.1)
            ((cartierTwist_affine D U t ht hreg m).inv.val.app
              (op (Over.mk (CategoryStruct.id U.1))) a)))) =
      v.inv ^ m * (f.appLE U V h).hom a := by
  unfold twistPushforward
  rw [Adjunction.homEquiv_unit]
  change (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
    (op (Over.mk (CategoryStruct.id V.1)))
    ((cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE h).op
      ((cartierTwist_pullback f D hD m).hom.val.app
        (op ((TopologicalSpace.Opens.map f.base).obj U.1))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cartierTwist D m)).val.app
          (op U.1) ((cartierTwist_affine D U t ht hreg m).inv.val.app
            (op (Over.mk (CategoryStruct.id U.1))) a)))) = _
  rw [<- PresheafOfModules.naturality_apply]
  exact cartierTwist_pullback_affine f D hD U V h t s v ht hs hreg hregs hv m a

private theorem cartierTwistSucc_generator (D : EffectiveCartierData X)
    (c : CartierChart D) (m : Nat) :
    (cartierTwistSucc D m).val.app (op c.chartOpen.1)
      (localGenerator _ c.chartOpen.1
        (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
        c.chartOpen.1 le_rfl) =
      (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular (m + 1)).inv.val.app
        (op (Over.mk (CategoryStruct.id c.chartOpen.1))) c.equation := by
  let e := cartierTwist_affine D c.chartOpen c.equation c.principal c.regular (m + 1)
  apply (CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over c.chartOpen.1)
      (op (Over.mk (CategoryStruct.id c.chartOpen.1)))).mapIso e)).injective
  have hn := cartierTwistSucc_affine D c.chartOpen c.equation c.principal c.regular m
    (localGenerator _ c.chartOpen.1
      (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
      c.chartOpen.1 le_rfl)
  change localCoordinates _ c.chartOpen.1 e.symm c.chartOpen.1 le_rfl _ =
    c.equation * localCoordinates _ c.chartOpen.1
      (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
      c.chartOpen.1 le_rfl _ at hn
  rw [localCoordinates_generator, mul_one] at hn
  exact hn.trans (congrArg (fun k => k.val.app
    (op (Over.mk (CategoryStruct.id c.chartOpen.1))) c.equation) e.inv_hom_id).symm

private theorem twistPushforward_succ {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryStruct.comp (cartierTwistSucc D m) (twistPushforward f D hD (m + 1)) =
      CategoryStruct.comp (twistPushforward f D hD m)
        ((Scheme.Modules.pushforward f).map
          (cartierTwistSucc (Subtype.mk (D.val.comap f) hD) m)) := by
  let E : EffectiveCartierData X := Subtype.mk (D.val.comap f) hD
  apply cartierTwist_hom_ext D m
  intro c
  let z := localGenerator _ c.chartOpen.1
    (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).symm
    c.chartOpen.1 le_rfl
  change (twistPushforward f D hD (m + 1)).val.app (op c.chartOpen.1)
      ((cartierTwistSucc D m).val.app (op c.chartOpen.1) z) =
    (cartierTwistSucc E m).val.app
      (op ((TopologicalSpace.Opens.map f.base).obj c.chartOpen.1))
      ((twistPushforward f D hD m).val.app (op c.chartOpen.1) z)
  apply TopCat.Presheaf.IsSheaf.section_ext (cartierTwist E (m + 1)).isSheaf
  intro p hp
  choose k hk hpK hK using pullbackCartierChart_at f D hD c
    ((TopologicalSpace.Opens.map f.base).obj c.chartOpen.1) p hp hp
  cases k with
  | mk target V hV hpr hreg =>
    dsimp only at hk hpK hK
    subst target
    refine Exists.intro V.1 (Exists.intro hV (And.intro hpK ?_))
    let tm : X.presheaf.obj (op V.1) := (f.appLE c.chartOpen V hV).hom c.equation
    let e := cartierTwist_affine E V tm hpr hreg (m + 1)
    apply (CategoryTheory.Iso.toLinearEquiv
      ((SheafOfModules.evaluation (X.ringCatSheaf.over V.1)
        (op (Over.mk (CategoryStruct.id V.1)))).mapIso e)).injective
    have hbase : (cartierTwist_affine E V tm hpr hreg m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist E m).val.map (homOfLE hV).op
          ((twistPushforward f D hD m).val.app (op c.chartOpen.1) z)) =
        (1 : X.presheaf.obj (op V.1)) := by
      have hb := twistPushforward_affine f D hD c.chartOpen V hV c.equation tm 1
        c.principal hpr c.regular hreg (by simp [tm]) m 1
      simpa [z, localGenerator] using hb
    have hnext := twistPushforward_affine f D hD c.chartOpen V hV c.equation tm 1
      c.principal hpr c.regular hreg (by simp [tm]) (m + 1) c.equation
    have hnat := PresheafOfModules.naturality_apply (cartierTwistSucc E m).val
      (homOfLE hV).op ((twistPushforward f D hD m).val.app (op c.chartOpen.1) z)
    have hnum := cartierTwistSucc_affine E V tm hpr hreg m
      ((cartierTwist E m).val.map (homOfLE hV).op
        ((twistPushforward f D hD m).val.app (op c.chartOpen.1) z))
    rw [hbase, mul_one] at hnum
    change e.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist E (m + 1)).val.map (homOfLE hV).op
          ((twistPushforward f D hD (m + 1)).val.app (op c.chartOpen.1)
            ((cartierTwistSucc D m).val.app (op c.chartOpen.1) z))) =
      e.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist E (m + 1)).val.map (homOfLE hV).op
          ((cartierTwistSucc E m).val.app
            (op ((TopologicalSpace.Opens.map f.base).obj c.chartOpen.1))
            ((twistPushforward f D hD m).val.app (op c.chartOpen.1) z)))
    rw [cartierTwistSucc_generator D c m, <- hnat]
    have hl : e.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
        ((cartierTwist E (m + 1)).val.map (homOfLE hV).op
          ((twistPushforward f D hD (m + 1)).val.app (op c.chartOpen.1)
            ((cartierTwist_affine D c.chartOpen c.equation c.principal c.regular
              (m + 1)).inv.val.app
              (op (Over.mk (CategoryStruct.id c.chartOpen.1))) c.equation))) = tm := by
      simpa [tm] using hnext
    exact hl.trans hnum.symm
/-- Successor maps commute with pullback whenever the comapped ideal is Cartier. -/
theorem cartierTwistSucc_pullback {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSucc D m))
      (cartierTwist_pullback f D hD (m + 1)).hom =
    CategoryStruct.comp (cartierTwist_pullback f D hD m).hom
      (cartierTwistSucc (Subtype.mk (D.val.comap f) hD) m) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  exact twistPushforward_succ f D hD m

/-- Flat pullback preserves the successor maps of reciprocal Cartier powers. -/
theorem cartierTwistSucc_flatPullback {Y : Scheme.{u}} (f : Quiver.Hom X Y) [Flat f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSucc D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property (m + 1)).hom =
    CategoryStruct.comp
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom
      (cartierTwistSucc (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSucc_pullback f D (effectiveCartierData_flatPullback D f).property m

/-- Open pullback preserves the successor maps of reciprocal Cartier powers. -/
theorem cartierTwistSucc_openPullback {Y : Scheme.{u}} (f : Quiver.Hom X Y) [IsOpenImmersion f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSucc D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property (m + 1)).hom =
    CategoryStruct.comp
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom
      (cartierTwistSucc (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSucc_flatPullback f D m

private theorem cartierTwistSection_generator (D : EffectiveCartierData X)
    (c : CartierChart D) (m : Nat) :
    (cartierTwistSection D m).val.app (op c.chartOpen.1) (1 : X.presheaf.obj (op c.chartOpen.1)) =
      (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).inv.val.app
        (op (Over.mk (CategoryStruct.id c.chartOpen.1))) (c.equation ^ m) := by
  let e := cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m
  apply (CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over c.chartOpen.1)
      (op (Over.mk (CategoryStruct.id c.chartOpen.1)))).mapIso e)).injective
  have hn := cartierTwistSection_affine D c.chartOpen c.equation c.principal c.regular m 1
  rw [mul_one] at hn
  exact hn.trans (congrArg (fun k => k.val.app
    (op (Over.mk (CategoryStruct.id c.chartOpen.1))) (c.equation ^ m)) e.inv_hom_id).symm

private theorem pushforward_restrict {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (M : Y.Modules) (N : X.Modules) (g : Quiver.Hom M ((Scheme.Modules.pushforward f).obj N))
    (U U' : Y.Opens) (hU : U' <= U) (V : X.Opens)
    (hV : V <= (TopologicalSpace.Opens.map f.base).obj U') (s : M.val.obj (op U)) :
    N.val.map (homOfLE (hV.trans
      ((TopologicalSpace.Opens.map f.base).map (homOfLE hU)).le)).op (g.val.app (op U) s) =
      N.val.map (homOfLE hV).op (g.val.app (op U') (M.val.map (homOfLE hU).op s)) := by
  have hn := PresheafOfModules.naturality_apply g.val (homOfLE hU).op s
  change g.val.app (op U') (M.val.map (homOfLE hU).op s) =
    N.val.map ((TopologicalSpace.Opens.map f.base).map (homOfLE hU)).op
      (g.val.app (op U) s) at hn
  rw [hn, <- PresheafOfModules.map_comp_apply]
  rfl

private theorem twistPushforward_section {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryStruct.comp (cartierTwistSection D m) (twistPushforward f D hD m) =
      CategoryStruct.comp (unitToPushforwardUnit f)
        ((Scheme.Modules.pushforward f).map
          (cartierTwistSection (Subtype.mk (D.val.comap f) hD) m)) := by
  let E : EffectiveCartierData X := Subtype.mk (D.val.comap f) hD
  let N := cartierTwist E m
  apply (unitGlobalEquiv ((Scheme.Modules.pushforward f).obj N)).injective
  change (twistPushforward f D hD m).val.app (op Top.top)
      ((cartierTwistSection D m).val.app (op Top.top) (1 : Y.presheaf.obj (op Top.top))) =
    (cartierTwistSection E m).val.app
      (op ((TopologicalSpace.Opens.map f.base).obj Top.top)) (f.app Top.top 1)
  have hf : f.app Top.top (1 : Y.presheaf.obj (op Top.top)) =
      (1 : X.presheaf.obj (op ((TopologicalSpace.Opens.map f.base).obj Top.top))) := map_one _
  rw [hf]
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro p hp
  choose U hpU t ht hreg using D.property (f p)
  let c : CartierChart D := { chartOpen := U, equation := t, principal := ht, regular := hreg }
  choose k hk hpK hK using pullbackCartierChart_at f D hD c Top.top p (by trivial) hpU
  cases k with
  | mk target V hV hpr hr =>
    dsimp only at hk hpK hK
    subst target
    refine Exists.intro V.1 (Exists.intro hK (And.intro hpK ?_))
    let tm : X.presheaf.obj (op V.1) := (f.appLE U V hV).hom t
    let e := cartierTwist_affine E V tm hpr hr m
    apply (CategoryTheory.Iso.toLinearEquiv
      ((SheafOfModules.evaluation (X.ringCatSheaf.over V.1)
        (op (Over.mk (CategoryStruct.id V.1)))).mapIso e)).injective
    have hsrc := PresheafOfModules.naturality_apply (cartierTwistSection D m).val
      (homOfLE (le_top : U.1 <= Top.top)).op (1 : Y.presheaf.obj (op Top.top))
    change (cartierTwistSection D m).val.app (op U.1)
        (Y.presheaf.map (homOfLE (le_top : U.1 <= Top.top)).op 1) =
      (cartierTwist D m).val.map (homOfLE (le_top : U.1 <= Top.top)).op
        ((cartierTwistSection D m).val.app (op Top.top) (1 : Y.presheaf.obj (op Top.top))) at hsrc
    rw [map_one] at hsrc
    have hl := pushforward_restrict f (cartierTwist D m) N (twistPushforward f D hD m)
      Top.top U.1 le_top V.1 hV
      ((cartierTwistSection D m).val.app (op Top.top) (1 : Y.presheaf.obj (op Top.top)))
    rw [<- hsrc, cartierTwistSection_generator D c m] at hl
    have htgt := PresheafOfModules.naturality_apply (cartierTwistSection E m).val
      (homOfLE hK).op (1 : X.presheaf.obj (op Top.top))
    change (cartierTwistSection E m).val.app (op V.1)
        (X.presheaf.map (homOfLE hK).op 1) =
      N.val.map (homOfLE hK).op
        ((cartierTwistSection E m).val.app (op Top.top) (1 : X.presheaf.obj (op Top.top))) at htgt
    rw [map_one] at htgt
    have ha := twistPushforward_affine f D hD U V hV t tm 1 ht hpr hreg hr
      (by simp [tm]) m (t ^ m)
    have hb := cartierTwistSection_affine E V tm hpr hr m 1
    rw [mul_one] at hb
    change e.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
        (N.val.map (homOfLE hK).op
          ((twistPushforward f D hD m).val.app (op Top.top)
            ((cartierTwistSection D m).val.app (op Top.top) (1 : Y.presheaf.obj (op Top.top))))) =
      e.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
        (N.val.map (homOfLE hK).op
          ((cartierTwistSection E m).val.app (op Top.top) (1 : X.presheaf.obj (op Top.top))))
    erw [hl, <- htgt]
    have ha' : e.hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
        (N.val.map (homOfLE hV).op ((twistPushforward f D hD m).val.app (op U.1)
          ((cartierTwist_affine D U t ht hreg m).inv.val.app
            (op (Over.mk (CategoryStruct.id U.1))) (t ^ m)))) = tm ^ m := by
      simpa [tm, map_pow] using ha
    exact ha'.trans hb.symm

/-- The pullback of the structure sheaf is identified by its ring map on sections. -/
def cartierTwist_unitPullbackIso {Y : Scheme.{u}} (f : Quiver.Hom X Y) :
    CategoryTheory.Iso ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
      (SheafOfModules.unit X.ringCatSheaf) := unitPullbackIso f

/-- The canonical section commutes with every admissible pullback. -/
theorem cartierTwistSection_pullback {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSection D m))
      (cartierTwist_pullback f D hD m).hom =
    CategoryStruct.comp (cartierTwist_unitPullbackIso f).hom
      (cartierTwistSection (Subtype.mk (D.val.comap f) hD) m) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  change CategoryStruct.comp (cartierTwistSection D m) (twistPushforward f D hD m) =
    CategoryStruct.comp ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (unitPullbackHom f)) ((Scheme.Modules.pushforward f).map
        (cartierTwistSection (Subtype.mk (D.val.comap f) hD) m))
  have ha := unitPullbackHom_adjoint f
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (unitPullbackHom f) =
    unitToPushforwardUnit f at ha
  rw [ha]
  exact twistPushforward_section f D hD m

/-- Flat pullback preserves the canonical section of each reciprocal Cartier power. -/
theorem cartierTwistSection_flatPullback {Y : Scheme.{u}} (f : Quiver.Hom X Y) [Flat f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSection D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom =
    CategoryStruct.comp (cartierTwist_unitPullbackIso f).hom
      (cartierTwistSection (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSection_pullback f D (effectiveCartierData_flatPullback D f).property m

/-- Open pullback preserves the canonical section of each reciprocal Cartier power. -/
theorem cartierTwistSection_openPullback {Y : Scheme.{u}} (f : Quiver.Hom X Y) [IsOpenImmersion f]
    (D : EffectiveCartierData Y) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwistSection D m))
      (cartierTwist_pullback f D (effectiveCartierData_flatPullback D f).property m).hom =
    CategoryStruct.comp (cartierTwist_unitPullbackIso f).hom
      (cartierTwistSection (effectiveCartierData_flatPullback D f) m) :=
  cartierTwistSection_flatPullback f D m


/-- Pullback of a twist section uses the adjunction unit and the constructed comparison. -/
def cartierTwist_pullbackSection {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m : Nat) (U : Y.Opens) (V : X.Opens)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.obj (op V) :=
  (cartierTwist_pullback f D hD m).hom.val.app (op V) (pullSection f (cartierTwist D m) U V h a)

/-- Restricting a pulled-back section agrees with pulling back its restriction. -/
theorem cartierTwist_pullbackSection_restrict {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat)
    (U U' : Y.Opens) (V V' : X.Opens) (hU : U' <= U) (hV : V' <= V)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (h' : V' <= (TopologicalSpace.Opens.map f.base).obj U')
    (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m).val.map (homOfLE hV).op
      (cartierTwist_pullbackSection f D hD m U V h a) =
    cartierTwist_pullbackSection f D hD m U' V' h'
      ((cartierTwist D m).val.map (homOfLE hU).op a) := by
  have hn := PresheafOfModules.naturality_apply (cartierTwist_pullback f D hD m).hom.val
    (homOfLE hV).op (pullSection f (cartierTwist D m) U V h a)
  exact hn.symm.trans (congrArg ((cartierTwist_pullback f D hD m).hom.val.app (op V'))
    (pullSection_restrict f (cartierTwist D m) U U' V V' hU hV h h' a))

/-- The affine numerator rule applies to every section of the source twist. -/
theorem cartierTwist_pullbackSection_affine {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat)
    (a : (cartierTwist D m).val.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h a)) =
    v.inv ^ m * (f.appLE U V h).hom
      ((cartierTwist_affine D U t ht hreg m).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) a) := by
  let e := cartierTwist_affine D U t ht hreg m
  let b : Y.presheaf.obj (op U.1) := e.hom.val.app (op (Over.mk (CategoryStruct.id U.1))) a
  have hb : e.inv.val.app (op (Over.mk (CategoryStruct.id U.1))) b = a :=
    congrArg (fun k => k.val.app (op (Over.mk (CategoryStruct.id U.1))) a) e.hom_inv_id
  have hn := cartierTwist_pullback_affine f D hD U V h t s v ht hs hreg hregs hv m b
  erw [hb] at hn
  exact hn

/-- Pullback commutes with multiplication of affine reciprocal sections. -/
theorem cartierTwist_pullback_tensor_affine {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m n : Nat)
    (a : (cartierTwist D m).val.obj (op U.1)) (b : (cartierTwist D n).val.obj (op U.1)) :
    cartierTwist_pullbackSection f D hD (m + n) U.1 V.1 h
      ((cartierTwist_tensor D m n).hom.val.app (op U.1)
        (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U.1) a b)) =
    (cartierTwist_tensor (Subtype.mk (D.val.comap f) hD) m n).hom.val.app (op V.1)
      (twistTensorSection (cartierTwist (Subtype.mk (D.val.comap f) hD) m)
        (cartierTwist (Subtype.mk (D.val.comap f) hD) n) (op V.1)
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h a)
        (cartierTwist_pullbackSection f D hD n U.1 V.1 h b)) := by
  let E : EffectiveCartierData X := Subtype.mk (D.val.comap f) hD
  let e := cartierTwist_affine E V s hs hregs (m + n)
  apply (CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over V.1)
      (op (Over.mk (CategoryStruct.id V.1)))).mapIso e)).injective
  let am : Y.presheaf.obj (op U.1) :=
    (cartierTwist_affine D U t ht hreg m).hom.val.app (op (Over.mk (CategoryStruct.id U.1))) a
  let bn : Y.presheaf.obj (op U.1) :=
    (cartierTwist_affine D U t ht hreg n).hom.val.app (op (Over.mk (CategoryStruct.id U.1))) b
  have hl := cartierTwist_pullbackSection_affine f D hD U V h t s v ht hs hreg hregs hv (m + n)
    ((cartierTwist_tensor D m n).hom.val.app (op U.1)
      (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U.1) a b))
  have hmul : (cartierTwist_affine D U t ht hreg (m + n)).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1)))
      ((cartierTwist_tensor D m n).hom.val.app (op U.1)
        (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U.1) a b)) = am * bn :=
    cartierTwist_tensor_affine D U t ht hreg m n a b
  have hl' := hl.trans (congrArg (fun z : Y.presheaf.obj (op U.1) =>
    v.inv ^ (m + n) * (f.appLE U V h).hom z) hmul)
  have hr := cartierTwist_tensor_affine E V s hs hregs m n
    (cartierTwist_pullbackSection f D hD m U.1 V.1 h a)
    (cartierTwist_pullbackSection f D hD n U.1 V.1 h b)
  have hm := cartierTwist_pullbackSection_affine f D hD U V h t s v ht hs hreg hregs hv m a
  have hn := cartierTwist_pullbackSection_affine f D hD U V h t s v ht hs hreg hregs hv n b
  let nb : X.presheaf.obj (op V.1) :=
    (cartierTwist_affine E V s hs hregs n).hom.val.app (op (Over.mk (CategoryStruct.id V.1)))
      (cartierTwist_pullbackSection f D hD n U.1 V.1 h b)
  have hh := congrArg (fun r : X.presheaf.obj (op V.1) => r * nb) hm
  have hh' := congrArg (fun z : X.presheaf.obj (op V.1) =>
    (v.inv ^ m * (f.appLE U V h).hom am) * z) hn
  have hr' := hr.trans (hh.trans hh')
  refine hl'.trans (Eq.trans ?_ hr'.symm)
  rw [pow_add, map_mul]
  ac_rfl

private theorem cartierTwist_product_restrict (D : EffectiveCartierData X) (m n : Nat)
    (U V : X.Opens) (h : V <= U)
    (a : (cartierTwist D m).val.obj (op U)) (b : (cartierTwist D n).val.obj (op U)) :
    (cartierTwist D (m + n)).val.map (homOfLE h).op
      ((cartierTwist_tensor D m n).hom.val.app (op U)
        (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U) a b)) =
    (cartierTwist_tensor D m n).hom.val.app (op V)
      (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op V)
        ((cartierTwist D m).val.map (homOfLE h).op a)
        ((cartierTwist D n).val.map (homOfLE h).op b)) := by
  have hn := PresheafOfModules.naturality_apply (cartierTwist_tensor D m n).hom.val
    (homOfLE h).op (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U) a b)
  exact hn.symm.trans (congrArg ((cartierTwist_tensor D m n).hom.val.app (op V))
    (twistTensorSection_restrict (cartierTwist D m) (cartierTwist D n) h a b))

/-- Pullback preserves multiplication of reciprocal sections on arbitrary opens. -/
theorem cartierTwist_pullback_tensor {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (m n : Nat) (U : Y.Opens) (V : X.Opens)
    (h : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (a : (cartierTwist D m).val.obj (op U)) (b : (cartierTwist D n).val.obj (op U)) :
    cartierTwist_pullbackSection f D hD (m + n) U V h
      ((cartierTwist_tensor D m n).hom.val.app (op U)
        (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U) a b)) =
    (cartierTwist_tensor (Subtype.mk (D.val.comap f) hD) m n).hom.val.app (op V)
      (twistTensorSection (cartierTwist (Subtype.mk (D.val.comap f) hD) m)
        (cartierTwist (Subtype.mk (D.val.comap f) hD) n) (op V)
        (cartierTwist_pullbackSection f D hD m U V h a)
        (cartierTwist_pullbackSection f D hD n U V h b)) := by
  let E : EffectiveCartierData X := Subtype.mk (D.val.comap f) hD
  let N := cartierTwist E (m + n)
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro p hp
  choose W hmem hpW hWU using TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (cartierChartBasis_isBasis D) (h hp)
  choose c hc using hmem
  subst W
  choose k hk hpK hKV using pullbackCartierChart_at f D hD c V p hp hpW
  cases k with
  | mk target T hT hpr hreg =>
    dsimp only at hk hpK hKV
    subst target
    refine Exists.intro T.1 (Exists.intro hKV (And.intro hpK ?_))
    let tm : X.presheaf.obj (op T.1) := (f.appLE c.chartOpen T hT).hom c.equation
    change N.val.map (homOfLE hKV).op
        (cartierTwist_pullbackSection f D hD (m + n) U V h
          ((cartierTwist_tensor D m n).hom.val.app (op U)
            (twistTensorSection (cartierTwist D m) (cartierTwist D n) (op U) a b))) =
      N.val.map (homOfLE hKV).op
        ((cartierTwist_tensor E m n).hom.val.app (op V)
          (twistTensorSection (cartierTwist E m) (cartierTwist E n) (op V)
            (cartierTwist_pullbackSection f D hD m U V h a)
            (cartierTwist_pullbackSection f D hD n U V h b)))
    erw [cartierTwist_pullbackSection_restrict f D hD (m + n) U c.chartOpen.1 V T.1
      hWU hKV h hT]
    rw [cartierTwist_product_restrict D m n U c.chartOpen.1 hWU a b,
      cartierTwist_product_restrict E m n V T.1 hKV]
    erw [cartierTwist_pullbackSection_restrict f D hD m U c.chartOpen.1 V T.1 hWU hKV h hT,
      cartierTwist_pullbackSection_restrict f D hD n U c.chartOpen.1 V T.1 hWU hKV h hT]
    exact cartierTwist_pullback_tensor_affine f D hD c.chartOpen T hT c.equation tm 1
      c.principal hpr c.regular hreg (by simp [tm]) m n
      ((cartierTwist D m).val.map (homOfLE hWU).op a)
      ((cartierTwist D n).val.map (homOfLE hWU).op b)

/-- Pullback respects evaluation of a local functional on the actual ideal-power frame. -/
theorem cartierTwist_pullback_evaluation {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1)) (s : X.presheaf.obj (op V.1))
    (v : Units (X.presheaf.obj (op V.1)))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {s})
    (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => s * a))
    (hv : (f.appLE U V h).hom t = v.val * s) (m : Nat)
    (a : cartierTwistLocalFunctional D m U.1) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V s hs hregs m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h (cartierTwistOfFunctional D m U.1 a))) =
    v.inv ^ m * (f.appLE U V h).hom
      (a.val (Subtype.mk U.1 le_rfl)
        ((idealPowerOnAffine D U t ht hreg m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) (1 : Y.presheaf.obj (op U.1)))) := by
  have hn := cartierTwist_pullbackSection_affine f D hD U V h t s v ht hs hreg hregs hv m
    (cartierTwistOfFunctional D m U.1 a)
  have he := cartierTwist_affine_evaluation D U t ht hreg m (Over.mk (CategoryStruct.id U.1)) a
  exact hn.trans
    (congrArg (fun z : Y.presheaf.obj (op U.1) => v.inv ^ m * (f.appLE U V h).hom z) he)

/-- Transport along an equality of Cartier data identifies their reciprocal powers. -/
def cartierTwist_congr {D E : EffectiveCartierData X} (he : D = E) (m : Nat) :
    CategoryTheory.Iso (cartierTwist D m) (cartierTwist E m) :=
  by
    subst E
    exact CategoryTheory.Iso.refl _

attribute [irreducible] cartierTwist_congr

private theorem frame_hom_injective (M : X.Modules) (U : X.Opens)
    (e : CategoryTheory.Iso (M.over U) (SheafOfModules.unit (X.ringCatSheaf.over U))) :
    Function.Injective (fun a : M.val.obj (op U) =>
      e.hom.val.app (op (Over.mk (CategoryStruct.id U))) a) :=
  (CategoryTheory.Iso.toLinearEquiv
    ((SheafOfModules.evaluation (X.ringCatSheaf.over U)
      (op (Over.mk (CategoryStruct.id U)))).mapIso e)).injective

private theorem cartierTwist_affine_congr {D E : EffectiveCartierData X} (he : D = E)
    (U : X.affineOpens) (t : X.presheaf.obj (op U.1))
    (hD : D.val.ideal U = Ideal.span {t}) (hE : E.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (op U.1)) :
    (cartierTwist_affine E U t hE hr m).hom.val.app (op (Over.mk (CategoryStruct.id U.1)))
      ((cartierTwist_congr he m).hom.val.app (op U.1) a) =
    (cartierTwist_affine D U t hD hr m).hom.val.app (op (Over.mk (CategoryStruct.id U.1))) a := by
  subst E
  unfold cartierTwist_congr
  rfl

private theorem id_appLE_apply (U : X.Opens) (r : X.presheaf.obj (op U)) :
    ((CategoryStruct.id X).appLE U U le_rfl).hom r = r := by
  change X.presheaf.map (homOfLE (le_rfl : U <= U)).op r = r
  have hi : homOfLE (le_rfl : U <= U) = CategoryStruct.id U := Subsingleton.elim _ _
  rw [hi, op_id, X.presheaf.map_id]
  rfl

/-- The comap of Cartier data along the identity is again Cartier. -/
theorem cartierTwist_idRegular (D : EffectiveCartierData X) :
    IsEffectiveCartierIdeal X (D.val.comap (CategoryStruct.id X)) := by
  rw [D.val.comap_id]
  exact D.property

/-- The comap of Cartier data along the identity is the original data. -/
theorem cartierTwist_idData (D : EffectiveCartierData X) :
    (Subtype.mk (D.val.comap (CategoryStruct.id X)) (cartierTwist_idRegular D) :
      EffectiveCartierData X) = D :=
  Subtype.ext D.val.comap_id

private theorem cartierTwist_pullbackSection_id_affine_aux (D : EffectiveCartierData X)
    (h0 : IsEffectiveCartierIdeal X (D.val.comap (CategoryStruct.id X)))
    (heq : (Subtype.mk (D.val.comap (CategoryStruct.id X)) h0 : EffectiveCartierData X) = D)
    (m : Nat)
    (c : CartierChart D) (a : (cartierTwist D m).val.obj (op c.chartOpen.1)) :
    (cartierTwist_congr heq m).hom.val.app
      (op c.chartOpen.1) (cartierTwist_pullbackSection (CategoryStruct.id X) D
        h0 m
        c.chartOpen.1 c.chartOpen.1 le_rfl a) = a := by
  let f := CategoryStruct.id X
  let E : EffectiveCartierData X := Subtype.mk (D.val.comap f) h0
  let e := cartierTwist_congr heq m
  have ht : E.val.ideal c.chartOpen = Ideal.span {c.equation} := by
    have hval := congrArg (fun C : EffectiveCartierData X => C.val.ideal c.chartOpen) heq
    exact hval.trans c.principal
  have hmap : (f.appLE c.chartOpen c.chartOpen le_rfl).hom c.equation = 1 * c.equation := by
    exact (id_appLE_apply c.chartOpen.1 c.equation).trans (one_mul c.equation).symm
  let es := cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m
  apply frame_hom_injective (cartierTwist D m) c.chartOpen.1 es
  have hc := cartierTwist_affine_congr heq c.chartOpen c.equation ht c.principal c.regular m
    (cartierTwist_pullbackSection f D E.property m c.chartOpen.1 c.chartOpen.1 le_rfl a)
  have hn := cartierTwist_pullbackSection_affine f D E.property c.chartOpen c.chartOpen le_rfl
    c.equation c.equation 1 c.principal ht c.regular c.regular hmap m a
  have hnum : (1 : Units (X.presheaf.obj (op c.chartOpen.1))).inv ^ m *
      (f.appLE c.chartOpen c.chartOpen le_rfl).hom
        ((cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).hom.val.app
          (op (Over.mk (CategoryStruct.id c.chartOpen.1))) a) =
      (cartierTwist_affine D c.chartOpen c.equation c.principal c.regular m).hom.val.app
        (op (Over.mk (CategoryStruct.id c.chartOpen.1))) a := by
    change (1 : X.presheaf.obj (op c.chartOpen.1)) ^ m * _ = _
    rw [one_pow, one_mul, id_appLE_apply]
  exact hc.trans (hn.trans hnum)

private theorem cartierTwist_pullbackSection_id_affine (D : EffectiveCartierData X) (m : Nat)
    (c : CartierChart D) (a : (cartierTwist D m).val.obj (op c.chartOpen.1)) :
    (cartierTwist_congr (cartierTwist_idData D) m).hom.val.app
      (op c.chartOpen.1) (cartierTwist_pullbackSection (CategoryStruct.id X) D
        (cartierTwist_idRegular D) m
        c.chartOpen.1 c.chartOpen.1 le_rfl a) = a :=
  cartierTwist_pullbackSection_id_affine_aux D
    (cartierTwist_idRegular D)
    (cartierTwist_idData D) m c a

private theorem pullbackId_unit (M : X.Modules) (U : X.Opens) (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).val.app (op U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (CategoryStruct.id X)).unit.app M).val.app
        (op U) a) = a := by
  have hh := unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (CategoryStruct.id X))
    (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hh
  exact (congrArg (fun k => k.val.app (op U) a) hh).symm


private theorem pullbackId_eq_of_basis (M N : X.Modules)
    (a : CategoryTheory.Iso ((Scheme.Modules.pullback (CategoryStruct.id X)).obj M) N)
    (e : CategoryTheory.Iso N M) {I : Type u} (B : I -> X.Opens)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (H : forall i (x : M.val.obj (op (B i))),
      e.hom.val.app (op (B i))
        (a.hom.val.app (op (B i))
          (((Scheme.Modules.pullbackPushforwardAdjunction (CategoryStruct.id X)).unit.app M).val.app
            (op (B i)) x)) = x) :
    CategoryTheory.Iso.trans a e = (Scheme.Modules.pullbackId X).app M := by
  apply CategoryTheory.Iso.ext
  apply
    ((Scheme.Modules.pullbackPushforwardAdjunction (CategoryStruct.id X)).homEquiv _ _).injective
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext M.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj
      ((Scheme.Modules.pushforward (CategoryStruct.id X)).obj M)) hB
  intro i
  apply AddCommGrpCat.hom_ext
  ext x
  exact (H i x).trans (pullbackId_unit M (B i) x).symm

private theorem pullbackSection_full_generic {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (M : Y.Modules) (N : X.Modules)
    (a : Quiver.Hom ((Scheme.Modules.pullback f).obj M) N)
    (U : Y.Opens) (x : M.val.obj (op U)) :
    a.val.app _ (((Scheme.Modules.pullback f).obj M).val.map (homOfLE le_rfl).op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x)) =
    a.val.app _
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x) := by
  have hi : homOfLE (le_rfl : (TopologicalSpace.Opens.map f.base).obj U <=
      (TopologicalSpace.Opens.map f.base).obj U) =
      CategoryStruct.id ((TopologicalSpace.Opens.map f.base).obj U) := Subsingleton.elim _ _
  rw [hi, op_id, PresheafOfModules.map_id]
  rfl

private theorem cartierTwist_pullbackSection_id_full_aux (D : EffectiveCartierData X)
    (h0 : IsEffectiveCartierIdeal X (D.val.comap (CategoryStruct.id X)))
    (heq : (Subtype.mk (D.val.comap (CategoryStruct.id X)) h0 : EffectiveCartierData X) = D)
    (m : Nat) (c : CartierChart D) (a : (cartierTwist D m).val.obj (op c.chartOpen.1)) :
    (cartierTwist_congr heq m).hom.val.app (op c.chartOpen.1)
      ((cartierTwist_pullback (CategoryStruct.id X) D h0 m).hom.val.app _
        (((Scheme.Modules.pullbackPushforwardAdjunction (CategoryStruct.id X)).unit.app
          (cartierTwist D m)).val.app (op c.chartOpen.1) a)) = a := by
  have h := cartierTwist_pullbackSection_id_affine_aux D h0 heq m c a
  have hr := pullbackSection_full_generic (CategoryStruct.id X) (cartierTwist D m)
    (cartierTwist (Subtype.mk (D.val.comap (CategoryStruct.id X)) h0) m)
    (cartierTwist_pullback (CategoryStruct.id X) D h0 m).hom c.chartOpen.1 a
  exact (congrArg ((cartierTwist_congr heq m).hom.val.app (op c.chartOpen.1)) hr).symm.trans h

private theorem cartierTwist_pullback_id_aux (D : EffectiveCartierData X)
    (h0 : IsEffectiveCartierIdeal X (D.val.comap (CategoryStruct.id X)))
    (heq : (Subtype.mk (D.val.comap (CategoryStruct.id X)) h0 : EffectiveCartierData X) = D)
    (m : Nat) :
    CategoryTheory.Iso.trans (cartierTwist_pullback (CategoryStruct.id X) D h0 m)
      (cartierTwist_congr heq m) =
    (Scheme.Modules.pullbackId X).app (cartierTwist D m) :=
  pullbackId_eq_of_basis (cartierTwist D m) _
    (cartierTwist_pullback (CategoryStruct.id X) D h0 m)
    (cartierTwist_congr heq m)
    (cartierChartBasis D) (cartierChartBasis_isBasis D)
    (cartierTwist_pullbackSection_id_full_aux D h0 heq m)

/-- Along the identity, the comparison followed by transport along the comap identity is the
component of `Scheme.Modules.pullbackId`. -/
theorem cartierTwist_pullback_id (D : EffectiveCartierData X) (m : Nat) :
    CategoryTheory.Iso.trans
      (cartierTwist_pullback (CategoryStruct.id X) D (cartierTwist_idRegular D) m)
      (cartierTwist_congr (cartierTwist_idData D) m) =
    (Scheme.Modules.pullbackId X).app (cartierTwist D m) :=
  cartierTwist_pullback_id_aux D (cartierTwist_idRegular D) (cartierTwist_idData D) m

private def twistTensorPushforwardBilinear {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    {M M' : Y.Modules} {N N' : X.Modules}
    (a : Quiver.Hom M ((Scheme.Modules.pushforward f).obj N))
    (b : Quiver.Hom M' ((Scheme.Modules.pushforward f).obj N')) (U : Opposite Y.Opens) :
    LinearMap (RingHom.id (Y.presheaf.obj U)) (M.val.obj U)
      (LinearMap (RingHom.id (Y.presheaf.obj U)) (M'.val.obj U)
        (((Scheme.Modules.pushforward f).obj (twistTensor N N')).val.obj U)) := by
  let T := (twistTensorBilinearEquiv N N' (twistTensor N N')
    (CategoryStruct.id (twistTensor N N'))).val
    (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
  refine
    { toFun := fun m =>
        { toFun := fun n => T (a.val.app U m) (b.val.app U n)
          map_add' := fun n n' => by rw [map_add, map_add]
          map_smul' := fun r n => by
            rw [(b.val.app U).hom.map_smul]
            change T (a.val.app U m)
                (HSMul.hSMul (f.app U.unop r)
                  (show N'.val.obj (op ((TopologicalSpace.Opens.map f.base).obj U.unop)) from
                    b.val.app U n)) =
              HSMul.hSMul (f.app U.unop r) (T (a.val.app U m) (b.val.app U n))
            exact (T (a.val.app U m)).map_smul _ _ }
      map_add' := ?_
      map_smul' := ?_ }
  next =>
    intro m m'
    apply LinearMap.ext
    intro n
    change T (a.val.app U (m + m')) (b.val.app U n) =
      T (a.val.app U m) (b.val.app U n) + T (a.val.app U m') (b.val.app U n)
    rw [map_add, map_add]
    rfl
  next =>
    intro r m
    apply LinearMap.ext
    intro n
    change T (a.val.app U (HSMul.hSMul r m)) (b.val.app U n) =
      HSMul.hSMul (f.app U.unop r) (T (a.val.app U m) (b.val.app U n))
    rw [(a.val.app U).hom.map_smul]
    exact congrArg (fun q => q (b.val.app U n)) (T.map_smul (f.app U.unop r) (a.val.app U m))

private def twistTensorPushforward {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    {M M' : Y.Modules} {N N' : X.Modules}
    (a : Quiver.Hom M ((Scheme.Modules.pushforward f).obj N))
    (b : Quiver.Hom M' ((Scheme.Modules.pushforward f).obj N')) :
    Quiver.Hom (twistTensor M M') ((Scheme.Modules.pushforward f).obj (twistTensor N N')) :=
  (twistTensorBilinearEquiv M M' _).symm
    (Subtype.mk (twistTensorPushforwardBilinear f a b) (by
      intro U V i m n
      change (twistTensor N N').val.map ((TopologicalSpace.Opens.map f.base).map i.unop).op
          (twistTensorSection N N' (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
            (a.val.app U m) (b.val.app U n)) =
        twistTensorSection N N' (op ((TopologicalSpace.Opens.map f.base).obj V.unop))
          (a.val.app V (M.val.map i m)) (b.val.app V (M'.val.map i n))
      have ht : (twistTensor N N').val.map
          ((TopologicalSpace.Opens.map f.base).map i.unop).op
          (twistTensorSection N N' (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
            (a.val.app U m) (b.val.app U n)) =
        twistTensorSection N N' (op ((TopologicalSpace.Opens.map f.base).obj V.unop))
          (N.val.map ((TopologicalSpace.Opens.map f.base).map i.unop).op (a.val.app U m))
          (N'.val.map ((TopologicalSpace.Opens.map f.base).map i.unop).op (b.val.app U n)) :=
        (PresheafOfModules.naturality_apply
          ((PresheafOfModules.sheafificationAdjunction
            (CategoryStruct.id X.ringCatSheaf.obj)).unit.app
              (PresheafOfModulesOfCommRing.Monoidal.tensorObj N.val N'.val))
          ((TopologicalSpace.Opens.map f.base).map i.unop).op
          (TensorProduct.tmul _ (a.val.app U m) (b.val.app U n))).symm
      refine ht.trans ?_
      congr 1
      exact (PresheafOfModules.naturality_apply a.val i m).symm
      exact (PresheafOfModules.naturality_apply b.val i n).symm))

private theorem twistTensorPushforward_section {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    {M M' : Y.Modules} {N N' : X.Modules}
    (a : Quiver.Hom M ((Scheme.Modules.pushforward f).obj N))
    (b : Quiver.Hom M' ((Scheme.Modules.pushforward f).obj N')) (U : Opposite Y.Opens)
    (m : M.val.obj U) (n : M'.val.obj U) :
    (twistTensorPushforward f a b).val.app U (twistTensorSection M M' U m n) =
      twistTensorSection N N' (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
        (a.val.app U m) (b.val.app U n) := by
  rw [<- twistTensorBilinearEquiv_apply]
  unfold twistTensorPushforward
  rw [Equiv.apply_symm_apply]
  rfl

private theorem twistTensor_hom_ext (M N : X.Modules) {P : X.Modules}
    (a b : Quiver.Hom (twistTensor M N) P)
    (H : forall U m n, a.val.app U (twistTensorSection M N U m n) =
      b.val.app U (twistTensorSection M N U m n)) : a = b := by
  apply (twistTensorBilinearEquiv M N P).injective
  apply Subtype.ext
  funext U
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro n
  rw [twistTensorBilinearEquiv_apply, twistTensorBilinearEquiv_apply]
  exact H U m n

private def twistTensorPullbackHom {Y : Scheme.{u}} (f : Quiver.Hom X Y) (M N : Y.Modules) :
    Quiver.Hom ((Scheme.Modules.pullback f).obj (twistTensor M N))
      (twistTensor ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (twistTensorPushforward f ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N))

private theorem twistTensorPullbackHom_adjoint {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (M N : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (twistTensorPullbackHom f M N) =
      twistTensorPushforward f ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) :=
  Equiv.apply_symm_apply _ _

private theorem twistTensorMap_section {M M' N N' : X.Modules}
    (a : Quiver.Hom M M') (b : Quiver.Hom N N') (U : Opposite X.Opens)
    (m : M.val.obj U) (n : N.val.obj U) :
    (twistTensorMap a b).val.app U (twistTensorSection M N U m n) =
      twistTensorSection M' N' U (a.val.app U m) (b.val.app U n) := by
  exact (congrArg (fun k => k.app U (TensorProduct.tmul _ m n))
    ((PresheafOfModules.sheafificationAdjunction
      (CategoryStruct.id X.ringCatSheaf.obj)).unit.naturality
        (PresheafOfModulesOfCommRing.Monoidal.tensorHom a.val b.val))).symm


private theorem tensor_square_of_sections {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (M N P : Y.Modules) (A B C : X.Modules)
    (a : Quiver.Hom ((Scheme.Modules.pullback f).obj M) A)
    (b : Quiver.Hom ((Scheme.Modules.pullback f).obj N) B)
    (c : Quiver.Hom ((Scheme.Modules.pullback f).obj P) C)
    (mu : Quiver.Hom (twistTensor M N) P)
    (nu : Quiver.Hom (twistTensor A B) C)
    (H : forall (U : Opposite Y.Opens) (x : M.val.obj U) (y : N.val.obj U),
      c.val.app (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app P).val.app U
          (mu.val.app U (twistTensorSection M N U x y))) =
      nu.val.app (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
        (twistTensorSection A B (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
          (a.val.app _ (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U x))
          (b.val.app _
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).val.app U y)))) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map mu) c =
      CategoryStruct.comp (twistTensorPullbackHom f M N)
        (CategoryStruct.comp (twistTensorMap a b) nu) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    twistTensorPullbackHom_adjoint]
  apply twistTensor_hom_ext M N
  intro U x y
  change c.val.app _
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app P).val.app U
        (mu.val.app U (twistTensorSection M N U x y))) =
    nu.val.app _ ((twistTensorMap a b).val.app _
      ((twistTensorPushforward f
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)).val.app U
        (twistTensorSection M N U x y)))
  have hp := twistTensorPushforward_section f
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) U x y
  have hm := twistTensorMap_section a b
    (op ((TopologicalSpace.Opens.map f.base).obj U.unop))
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U x)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).val.app U y)
  exact (H U x y).trans (congrArg (nu.val.app _)
    ((congrArg ((twistTensorMap a b).val.app _) hp).trans hm)).symm
/-- The map from the pullback of a tensor product of reciprocal powers to the tensor product of
their pullbacks, adjoint to the tensor product of the two adjunction units. -/
def cartierTwist_tensorPullbackHom {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (m n : Nat) :
    Quiver.Hom ((Scheme.Modules.pullback f).obj (twistTensor (cartierTwist D m) (cartierTwist D n)))
      (twistTensor ((Scheme.Modules.pullback f).obj (cartierTwist D m))
        ((Scheme.Modules.pullback f).obj (cartierTwist D n))) :=
  twistTensorPullbackHom f (cartierTwist D m) (cartierTwist D n)

private theorem cartierTwist_pullbackSection_full {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m : Nat)
    (U : Y.Opens) (a : (cartierTwist D m).val.obj (op U)) :
    cartierTwist_pullbackSection f D hD m U ((TopologicalSpace.Opens.map f.base).obj U) le_rfl a =
      (cartierTwist_pullback f D hD m).hom.val.app
        (op ((TopologicalSpace.Opens.map f.base).obj U))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cartierTwist D m)).val.app
          (op U) a) := by
  unfold cartierTwist_pullbackSection
  have hi : homOfLE (le_rfl : (TopologicalSpace.Opens.map f.base).obj U <=
      (TopologicalSpace.Opens.map f.base).obj U) =
      CategoryStruct.id ((TopologicalSpace.Opens.map f.base).obj U) := Subsingleton.elim _ _
  change (cartierTwist_pullback f D hD m).hom.val.app _
    (((Scheme.Modules.pullback f).obj (cartierTwist D m)).val.map (homOfLE le_rfl).op _) = _
  rw [hi, op_id, PresheafOfModules.map_id]
  rfl

/-- Pulling back multiplication and then comparing equals the tensor pullback map, followed by
the tensor product of the two comparisons and multiplication on the comapped data. -/
theorem cartierTwist_pullback_tensor_hom {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f)) (m n : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullback f).map (cartierTwist_tensor D m n).hom)
      (cartierTwist_pullback f D hD (m + n)).hom =
    CategoryStruct.comp (cartierTwist_tensorPullbackHom f D m n)
      (CategoryStruct.comp
        (twistTensorMap (cartierTwist_pullback f D hD m).hom (cartierTwist_pullback f D hD n).hom)
        (cartierTwist_tensor (Subtype.mk (D.val.comap f) hD) m n).hom) := by
  apply tensor_square_of_sections f
    (cartierTwist D m) (cartierTwist D n) (cartierTwist D (m+n))
    (cartierTwist (Subtype.mk (D.val.comap f) hD) m)
    (cartierTwist (Subtype.mk (D.val.comap f) hD) n)
    (cartierTwist (Subtype.mk (D.val.comap f) hD) (m+n))
  intro U a b
  have h := cartierTwist_pullback_tensor f D hD m n U.unop
    ((TopologicalSpace.Opens.map f.base).obj U.unop) le_rfl a b
  rw [cartierTwist_pullbackSection_full, cartierTwist_pullbackSection_full,
    cartierTwist_pullbackSection_full] at h
  exact h

/-- The comap of Cartier data along a composite is Cartier when the successive comap is. -/
theorem cartierTwist_comapComp_regular {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g)) :
    IsEffectiveCartierIdeal Z (D.val.comap (CategoryStruct.comp g f)) := by
  rw [D.val.comap_comp g f]
  exact hG

/-- Successive comaps of Cartier data agree with the comap along the composite. -/
theorem cartierTwist_comapComp_data {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g)) :
    (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG :
      EffectiveCartierData Z) =
      (Subtype.mk (D.val.comap (CategoryStruct.comp g f))
        (cartierTwist_comapComp_regular f g D hG) : EffectiveCartierData Z) :=
  Subtype.ext (D.val.comap_comp g f).symm

private theorem comp_appLE_apply {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (U : Y.Opens) (V : X.Opens) (W : Z.Opens)
    (hF : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (hG : W <= (TopologicalSpace.Opens.map g.base).obj V) (a : Y.presheaf.obj (op U)) :
    (g.appLE V W hG).hom ((f.appLE U V hF).hom a) =
      ((CategoryStruct.comp g f).appLE U W
        (hG.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hF)).le)).hom a :=
  congrArg (fun k => k.hom a) (Scheme.Hom.appLE_comp_appLE g f U V W hF hG)

private theorem cartierTwist_pullbackSection_mappedFrame {Y : Scheme.{u}} (f : Quiver.Hom X Y)
    (D : EffectiveCartierData Y) (hD : IsEffectiveCartierIdeal X (D.val.comap f))
    (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (t : Y.presheaf.obj (op U.1))
    (ht : D.val.ideal U = Ideal.span {t})
    (hs : (D.val.comap f).ideal V = Ideal.span {(f.appLE U V h).hom t})
    (hr : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (hregs : Function.Injective (fun a : X.presheaf.obj (op V.1) => (f.appLE U V h).hom t * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (op U.1)) :
    (show X.presheaf.obj (op V.1) from
      (cartierTwist_affine (Subtype.mk (D.val.comap f) hD) V ((f.appLE U V h).hom t) hs hregs
        m).hom.val.app
        (op (Over.mk (CategoryStruct.id V.1)))
        (cartierTwist_pullbackSection f D hD m U.1 V.1 h a)) =
      (f.appLE U V h).hom ((cartierTwist_affine D U t ht hr m).hom.val.app
        (op (Over.mk (CategoryStruct.id U.1))) a) := by
  have hh := cartierTwist_pullbackSection_affine f D hD U V h t ((f.appLE U V h).hom t)
    1 ht hs hr hregs (by simp) m a
  simpa using hh


private theorem normalized_two_pullbacks {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g))
    (U : Y.affineOpens) (V : X.affineOpens) (W : Z.affineOpens)
    (hUV : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (hVW : W.1 <= (TopologicalSpace.Opens.map g.base).obj V.1)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (htF : (D.val.comap f).ideal V = Ideal.span {(f.appLE U V hUV).hom t})
    (hrF : Function.Injective (fun a : X.presheaf.obj (op V.1) => (f.appLE U V hUV).hom t * a))
    (htG : ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g).ideal W =
      Ideal.span {(g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)})
    (hrG : Function.Injective (fun a : Z.presheaf.obj (op W.1) =>
      (g.appLE V W hVW).hom ((f.appLE U V hUV).hom t) * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (op U.1)) :
    (cartierTwist_affine
      (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG) W
      ((g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)) htG hrG m).hom.val.app
        (op (Over.mk (CategoryStruct.id W.1)))
      (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V.1 W.1 hVW
        (cartierTwist_pullbackSection f D hF m U.1 V.1 hUV a)) =
      (g.appLE V W hVW).hom ((f.appLE U V hUV).hom
        ((cartierTwist_affine D U t ht hr m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) a)) := by
  exact (cartierTwist_pullbackSection_mappedFrame g (Subtype.mk (D.val.comap f) hF) hG
    V W hVW ((f.appLE U V hUV).hom t) htF htG hrF hrG m
    (cartierTwist_pullbackSection f D hF m U.1 V.1 hUV a)).trans
      (congrArg (g.appLE V W hVW).hom
        (cartierTwist_pullbackSection_mappedFrame f D hF U V hUV t ht htF hr hrF m a))

private theorem normalized_composite_pullback {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hC : IsEffectiveCartierIdeal Z (D.val.comap (CategoryStruct.comp g f)))
    (U : Y.affineOpens) (V : X.affineOpens) (W : Z.affineOpens)
    (hUV : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (hVW : W.1 <= (TopologicalSpace.Opens.map g.base).obj V.1)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (htC : (D.val.comap (CategoryStruct.comp g f)).ideal W =
      Ideal.span {(g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)})
    (hrC : Function.Injective (fun a : Z.presheaf.obj (op W.1) =>
      (g.appLE V W hVW).hom ((f.appLE U V hUV).hom t) * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (op U.1)) :
    (cartierTwist_affine (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC) W
      ((g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)) htC hrC m).hom.val.app
      (op (Over.mk (CategoryStruct.id W.1)))
      (cartierTwist_pullbackSection (CategoryStruct.comp g f) D hC m U.1 W.1
        (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le) a) =
      (g.appLE V W hVW).hom ((f.appLE U V hUV).hom
        ((cartierTwist_affine D U t ht hr m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) a)) := by
  have hm : ((CategoryStruct.comp g f).appLE U W
      (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le)).hom t =
      (1 : Units (Z.presheaf.obj (op W.1))).val *
        (g.appLE V W hVW).hom ((f.appLE U V hUV).hom t) :=
    (comp_appLE_apply f g U V W hUV hVW t).symm.trans (one_mul _).symm
  have hn := cartierTwist_pullbackSection_affine (CategoryStruct.comp g f) D hC U W
    (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le)
    t ((g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)) 1 ht htC hr hrC hm m a
  have hh : (1 : Units (Z.presheaf.obj (op W.1))).inv ^ m *
      ((CategoryStruct.comp g f).appLE U W
        (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le)).hom
        ((cartierTwist_affine D U t ht hr m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) a) =
      (g.appLE V W hVW).hom ((f.appLE U V hUV).hom
        ((cartierTwist_affine D U t ht hr m).hom.val.app
          (op (Over.mk (CategoryStruct.id U.1))) a)) := by
    change (1 : Z.presheaf.obj (op W.1)) ^ m * _ = _
    rw [one_pow, one_mul]
    exact (comp_appLE_apply f g U V W hUV hVW _).symm
  exact hn.trans hh

private theorem cartierTwist_section_eq_of_coordinates {D E : EffectiveCartierData X}
    (he : D = E) (m : Nat) (U : X.affineOpens) (t : X.presheaf.obj (op U.1))
    (hD : D.val.ideal U = Ideal.span {t}) (hE : E.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : X.presheaf.obj (op U.1) => t * a))
    (a : (cartierTwist D m).val.obj (op U.1))
    (b : (cartierTwist E m).val.obj (op U.1))
    (h : (cartierTwist_affine D U t hD hr m).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1))) a =
      (cartierTwist_affine E U t hE hr m).hom.val.app
      (op (Over.mk (CategoryStruct.id U.1))) b) :
    (cartierTwist_congr he m).hom.val.app (op U.1) a = b := by
  subst E
  unfold cartierTwist_congr
  exact frame_hom_injective (cartierTwist D m) U.1 (cartierTwist_affine D U t hD hr m) h

private theorem cartier_ideal_congr {D E : EffectiveCartierData X}
    (he : D = E) (U : X.affineOpens) (t : X.presheaf.obj (op U.1))
    (hD : D.val.ideal U = Ideal.span {t}) : E.val.ideal U = Ideal.span {t} :=
  (congrArg (fun C : EffectiveCartierData X => C.val.ideal U) he).symm.trans hD

-- The kernel reduces `cartierTwist_congr` along a non-reflexive equality by comparing the two
-- comap data, which unfolds them. The composition proofs therefore state transported sections in
-- one syntactic form, with ascribed Cartier data and explicitly given opens.
private theorem cartierTwist_comp_affine {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g))
    (hC : IsEffectiveCartierIdeal Z (D.val.comap (CategoryStruct.comp g f)))
    (heq : (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG :
      EffectiveCartierData Z) =
      (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC : EffectiveCartierData Z))
    (U : Y.affineOpens) (V : X.affineOpens) (W : Z.affineOpens)
    (hUV : V.1 <= (TopologicalSpace.Opens.map f.base).obj U.1)
    (hVW : W.1 <= (TopologicalSpace.Opens.map g.base).obj V.1)
    (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a))
    (htF : (D.val.comap f).ideal V = Ideal.span {(f.appLE U V hUV).hom t})
    (hrF : Function.Injective (fun a : X.presheaf.obj (op V.1) => (f.appLE U V hUV).hom t * a))
    (htG : ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g).ideal W =
      Ideal.span {(g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)})
    (hrG : Function.Injective (fun a : Z.presheaf.obj (op W.1) =>
      (g.appLE V W hVW).hom ((f.appLE U V hUV).hom t) * a))
    (m : Nat) (a : (cartierTwist D m).val.obj (op U.1)) :
    (cartierTwist_congr heq m).hom.val.app (op W.1)
      (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V.1 W.1 hVW
        (cartierTwist_pullbackSection f D hF m U.1 V.1 hUV a)) =
    cartierTwist_pullbackSection (CategoryStruct.comp g f) D hC m U.1 W.1
      (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le) a := by
  let r := (g.appLE V W hVW).hom ((f.appLE U V hUV).hom t)
  have htC : (D.val.comap (CategoryStruct.comp g f)).ideal W = Ideal.span {r} :=
    cartier_ideal_congr heq W r htG
  exact cartierTwist_section_eq_of_coordinates heq m W r htG htC hrG _ _
    ((normalized_two_pullbacks f g D hF hG U V W hUV hVW
      t ht hr htF hrF htG hrG m a).trans
      (normalized_composite_pullback f g D hC U V W hUV hVW
        t ht hr htC hrG m a).symm)

private theorem cartierTwist_congr_restrict {D E : EffectiveCartierData X} (he : D = E) (m : Nat)
    (U V : X.Opens) (h : V <= U) (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist E m).val.map (homOfLE h).op ((cartierTwist_congr he m).hom.val.app (op U) a) =
      (cartierTwist_congr he m).hom.val.app (op V) ((cartierTwist D m).val.map (homOfLE h).op a) :=
  (PresheafOfModules.naturality_apply (cartierTwist_congr he m).hom.val (homOfLE h).op a).symm

private theorem cartierTwist_comp_restrict {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g))
    (hC : IsEffectiveCartierIdeal Z (D.val.comap (CategoryStruct.comp g f)))
    (heq : (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG :
      EffectiveCartierData Z) =
      (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC : EffectiveCartierData Z))
    (m : Nat) (U U' : Y.Opens) (V V' : X.Opens) (W W' : Z.Opens)
    (hU : U' <= U) (hV : V' <= V) (hW : W' <= W)
    (hUV : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (hVW : W <= (TopologicalSpace.Opens.map g.base).obj V)
    (hUV' : V' <= (TopologicalSpace.Opens.map f.base).obj U')
    (hVW' : W' <= (TopologicalSpace.Opens.map g.base).obj V')
    (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC) m).val.map
      (homOfLE hW).op ((cartierTwist_congr heq m).hom.val.app (op W)
      (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V W hVW
        (cartierTwist_pullbackSection f D hF m U V hUV a))) =
    (cartierTwist_congr heq m).hom.val.app (op W')
      (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V' W' hVW'
        (cartierTwist_pullbackSection f D hF m U' V' hUV'
          ((cartierTwist D m).val.map (homOfLE hU).op a))) :=
  (cartierTwist_congr_restrict heq m W W' hW
    (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V W hVW
      (cartierTwist_pullbackSection f D hF m U V hUV a))).trans
    (congrArg ((cartierTwist_congr heq m).hom.val.app (op W'))
      ((cartierTwist_pullbackSection_restrict g (Subtype.mk (D.val.comap f) hF) hG m V V' W W'
        hV hW hVW hVW' (cartierTwist_pullbackSection f D hF m U V hUV a)).trans
        (congrArg (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V' W' hVW')
          (cartierTwist_pullbackSection_restrict f D hF m U U' V V' hU hV hUV hUV' a))))

private theorem module_section_ext (N : X.Modules) (W : X.Opens) (s t : N.val.obj (op W))
    (H : forall p, Membership.mem W p -> Exists fun V : X.Opens => Exists fun hV : V <= W =>
      And (Membership.mem V p) (N.val.map (homOfLE hV).op s = N.val.map (homOfLE hV).op t)) :
    s = t :=
  TopCat.Presheaf.IsSheaf.section_ext N.isSheaf H

private theorem cartierTwist_comp_global {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g))
    (hC : IsEffectiveCartierIdeal Z (D.val.comap (CategoryStruct.comp g f)))
    (heq : (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG :
      EffectiveCartierData Z) =
      (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC : EffectiveCartierData Z))
    (m : Nat) (U : Y.Opens) (V : X.Opens) (W : Z.Opens)
    (hUV : V <= (TopologicalSpace.Opens.map f.base).obj U)
    (hVW : W <= (TopologicalSpace.Opens.map g.base).obj V)
    (a : (cartierTwist D m).val.obj (op U)) :
    (cartierTwist_congr heq m).hom.val.app (op W)
      (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m V W hVW
        (cartierTwist_pullbackSection f D hF m U V hUV a)) =
    cartierTwist_pullbackSection (CategoryStruct.comp g f) D hC m U W
      (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le) a := by
  apply module_section_ext
    (cartierTwist (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC) m) W
  intro p hp
  choose T hmem hpT hTU using TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (cartierChartBasis_isBasis D) (hUV (hVW hp))
  choose c hc using hmem
  subst T
  have hCU : c.chartOpen.1 <= U := hTU
  choose k hk hpK hKV using pullbackCartierChart_at f D hF c V (g p) (hVW hp) hpT
  cases k with
  | mk target A hA hprA hregA =>
    dsimp only at hk hpK hKV
    subst target
    let cA : CartierChart (Subtype.mk (D.val.comap f) hF : EffectiveCartierData X) :=
      { chartOpen := A, equation := (f.appLE c.chartOpen A hA).hom c.equation,
        principal := hprA, regular := hregA }
    choose l hl hpL hLW using pullbackCartierChart_at g (Subtype.mk (D.val.comap f) hF) hG
      cA W p hp hpK
    cases l with
    | mk target B hB hprB hregB =>
      dsimp only at hl hpL hLW
      subst target
      refine Exists.intro B.1 (Exists.intro hLW (And.intro hpL ?_))
      exact (cartierTwist_comp_restrict f g D hF hG hC heq m
        U c.chartOpen.1 V A.1 W B.1 hCU hKV hLW hUV hVW hA hB a).trans
        ((cartierTwist_comp_affine f g D hF hG hC heq c.chartOpen A B hA hB c.equation
          c.principal c.regular hprA hregA hprB hregB m
          ((cartierTwist D m).val.map (homOfLE hCU).op a)).trans
        (cartierTwist_pullbackSection_restrict (CategoryStruct.comp g f) D hC m
          U c.chartOpen.1 W B.1 hCU hLW
          (hVW.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hUV)).le)
          (hB.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hA)).le) a).symm)

private theorem pullback_map_unit {Z : Scheme.{u}} (g : Quiver.Hom Z X)
    (M N : X.Modules) (a : Quiver.Hom M N) (U : X.Opens) (x : M.val.obj (op U)) :
    ((Scheme.Modules.pullback g).map a).val.app _
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) x) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U)
      (a.val.app (op U) x) :=
  (congrArg (fun k => k.val.app (op U) x)
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality a)).symm

private theorem pullback_comp_square_of_units {Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X)
    (M : Y.Modules) (N : X.Modules) (P Q : Z.Modules)
    (a : Quiver.Hom ((Scheme.Modules.pullback f).obj M) N)
    (b : Quiver.Hom ((Scheme.Modules.pullback g).obj N) P)
    (c : Quiver.Hom ((Scheme.Modules.pullback (CategoryStruct.comp g f)).obj M) Q)
    (e : Quiver.Hom P Q)
    (H : forall (U : Y.Opens) (x : M.val.obj (op U)),
      e.val.app _ (b.val.app _
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app
          (op ((TopologicalSpace.Opens.map f.base).obj U))
          (a.val.app _
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x)))) =
      c.val.app _
        (((Scheme.Modules.pullbackPushforwardAdjunction
        (CategoryStruct.comp g f)).unit.app M).val.app
        (op U) x)) :
    CategoryStruct.comp ((Scheme.Modules.pullbackComp g f).hom.app M) c =
      CategoryStruct.comp ((Scheme.Modules.pullback g).map a) (CategoryStruct.comp b e) := by
  apply (((Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)).homEquiv _ _).injective
  apply (Scheme.Modules.toPresheaf Y).map_injective
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  ext x
  have hc := pullbackComp_hom_unit g f M U.unop x
  have ha := pullback_map_unit g ((Scheme.Modules.pullback f).obj M) N a
    ((TopologicalSpace.Opens.map f.base).obj U.unop)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U x)
  exact (congrArg (c.val.app _) hc).trans
    ((H U.unop x).symm.trans
      (congrArg (fun y => e.val.app _ (b.val.app _ y)) ha).symm)

private theorem pullback_comp_square_of_actions {Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X)
    (M : Y.Modules) (N : X.Modules) (P Q : Z.Modules)
    (a : Quiver.Hom ((Scheme.Modules.pullback f).obj M) N)
    (b : Quiver.Hom ((Scheme.Modules.pullback g).obj N) P)
    (c : Quiver.Hom ((Scheme.Modules.pullback (CategoryStruct.comp g f)).obj M) Q)
    (e : Quiver.Hom P Q)
    (sF : forall (U : Y.Opens) (V : X.Opens), V <= (TopologicalSpace.Opens.map f.base).obj U ->
      M.val.obj (op U) -> N.val.obj (op V))
    (sG : forall (V : X.Opens) (W : Z.Opens), W <= (TopologicalSpace.Opens.map g.base).obj V ->
      N.val.obj (op V) -> P.val.obj (op W))
    (sC : forall (U : Y.Opens) (W : Z.Opens),
      W <= (TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U ->
      M.val.obj (op U) -> Q.val.obj (op W))
    (hsF : forall (U : Y.Opens) (x : M.val.obj (op U)),
      sF U ((TopologicalSpace.Opens.map f.base).obj U) le_rfl x =
        a.val.app (op ((TopologicalSpace.Opens.map f.base).obj U))
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x))
    (hsG : forall (V : X.Opens) (y : N.val.obj (op V)),
      sG V ((TopologicalSpace.Opens.map g.base).obj V) le_rfl y =
        b.val.app (op ((TopologicalSpace.Opens.map g.base).obj V))
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op V) y))
    (hsC : forall (U : Y.Opens) (x : M.val.obj (op U)),
      sC U ((TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U) le_rfl x =
        c.val.app (op ((TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U))
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (CategoryStruct.comp g f)).unit.app M).val.app
            (op U) x))
    (H : forall (U : Y.Opens) (x : M.val.obj (op U)),
      e.val.app (op ((TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U))
        (sG ((TopologicalSpace.Opens.map f.base).obj U)
          ((TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U) le_rfl
          (sF U ((TopologicalSpace.Opens.map f.base).obj U) le_rfl x)) =
      sC U ((TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U) le_rfl x) :
    CategoryStruct.comp ((Scheme.Modules.pullbackComp g f).hom.app M) c =
      CategoryStruct.comp ((Scheme.Modules.pullback g).map a) (CategoryStruct.comp b e) := by
  apply pullback_comp_square_of_units f g M N P Q a b c e
  intro U x
  have h := H U x
  rw [hsF U x, hsC U x] at h
  have h2 := hsG ((TopologicalSpace.Opens.map f.base).obj U)
    (a.val.app (op ((TopologicalSpace.Opens.map f.base).obj U))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) x))
  exact (congrArg (e.val.app (op ((TopologicalSpace.Opens.map g.base).obj
    ((TopologicalSpace.Opens.map f.base).obj U)))) h2).symm.trans h

private theorem cartierTwist_pullback_comp_aux {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g))
    (hC : IsEffectiveCartierIdeal Z (D.val.comap (CategoryStruct.comp g f)))
    (heq : (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG :
      EffectiveCartierData Z) =
      (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC : EffectiveCartierData Z))
    (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullbackComp g f).hom.app (cartierTwist D m))
      (cartierTwist_pullback (CategoryStruct.comp g f) D hC m).hom =
    CategoryStruct.comp ((Scheme.Modules.pullback g).map (cartierTwist_pullback f D hF m).hom)
      (CategoryStruct.comp (cartierTwist_pullback g (Subtype.mk (D.val.comap f) hF) hG m).hom
        (cartierTwist_congr heq m).hom) :=
  pullback_comp_square_of_actions f g (cartierTwist D m)
    (cartierTwist (Subtype.mk (D.val.comap f) hF) m)
    (cartierTwist
      (Subtype.mk ((Subtype.mk (D.val.comap f) hF : EffectiveCartierData X).val.comap g) hG) m)
    (cartierTwist (Subtype.mk (D.val.comap (CategoryStruct.comp g f)) hC) m)
    (cartierTwist_pullback f D hF m).hom
    (cartierTwist_pullback g (Subtype.mk (D.val.comap f) hF) hG m).hom
    (cartierTwist_pullback (CategoryStruct.comp g f) D hC m).hom
    (cartierTwist_congr heq m).hom
    (cartierTwist_pullbackSection f D hF m)
    (cartierTwist_pullbackSection g (Subtype.mk (D.val.comap f) hF) hG m)
    (cartierTwist_pullbackSection (CategoryStruct.comp g f) D hC m)
    (cartierTwist_pullbackSection_full f D hF m)
    (cartierTwist_pullbackSection_full g (Subtype.mk (D.val.comap f) hF) hG m)
    (cartierTwist_pullbackSection_full (CategoryStruct.comp g f) D hC m)
    (fun U x => cartierTwist_comp_global f g D hF hG hC heq m U
      ((TopologicalSpace.Opens.map f.base).obj U)
      ((TopologicalSpace.Opens.map (CategoryStruct.comp g f).base).obj U) le_rfl le_rfl x)

/-- After `Scheme.Modules.pullbackComp`, the comparison along the composite of `g` and `f` is the
pullback of the comparison along `f`, then the comparison along `g`, then transport along the
comap composition. -/
theorem cartierTwist_pullback_comp {Y Z : Scheme.{u}}
    (f : Quiver.Hom X Y) (g : Quiver.Hom Z X) (D : EffectiveCartierData Y)
    (hF : IsEffectiveCartierIdeal X (D.val.comap f))
    (hG : IsEffectiveCartierIdeal Z ((D.val.comap f).comap g)) (m : Nat) :
    CategoryStruct.comp ((Scheme.Modules.pullbackComp g f).hom.app (cartierTwist D m))
      (cartierTwist_pullback (CategoryStruct.comp g f) D
        (cartierTwist_comapComp_regular f g D hG) m).hom =
    CategoryStruct.comp ((Scheme.Modules.pullback g).map (cartierTwist_pullback f D hF m).hom)
      (CategoryStruct.comp (cartierTwist_pullback g (Subtype.mk (D.val.comap f) hF) hG m).hom
        (cartierTwist_congr (cartierTwist_comapComp_data f g D hF hG) m).hom) :=
  cartierTwist_pullback_comp_aux f g D hF hG (cartierTwist_comapComp_regular f g D hG)
    (cartierTwist_comapComp_data f g D hF hG) m

private theorem dualMap_id (M : X.Modules) :
    dualMap (CategoryStruct.id M) = CategoryStruct.id (dualPresheaf M) := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro x
  rfl

private theorem dualMap_comp {M N P : X.Modules} (f : Quiver.Hom M N) (g : Quiver.Hom N P) :
    dualMap (CategoryStruct.comp f g) = CategoryStruct.comp (dualMap g) (dualMap f) := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext V
  apply LinearMap.ext
  intro x
  rfl

private theorem sheafification_counit_apply (P : X.PresheafOfModules) (M : X.Modules)
    (g : Quiver.Hom P M.val) (U : Opposite X.Opens) (z : P.obj U) :
    (CategoryStruct.comp
        ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map g)
        ((PresheafOfModules.sheafificationAdjunction
          (CategoryStruct.id X.ringCatSheaf.obj)).counit.app M)).val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (CategoryStruct.id X.ringCatSheaf.obj)).unit.app P).app U z) = g.app U z := by
  let A := PresheafOfModules.sheafificationAdjunction (CategoryStruct.id X.ringCatSheaf.obj)
  have h : CategoryStruct.comp
      ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map g)
      (A.counit.app M) = (A.homEquiv P M).symm g := by
    rw [Adjunction.homEquiv_counit]
  have hn := congrArg (A.homEquiv P M) h
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at hn
  exact congrArg (fun k => k.app U z) hn

private theorem tensorUnitIso_hom_section (M : X.Modules) (U : Opposite X.Opens)
    (r : X.presheaf.obj U) (x : M.val.obj U) :
    (tensorUnitIso M).hom.val.app U
        (twistTensorSection (SheafOfModules.unit X.ringCatSheaf) M U r x) =
      HSMul.hSMul r x := by
  unfold tensorUnitIso twistTensorSection
  exact (sheafification_counit_apply _ M _ U _).trans (TensorProduct.lid_tmul x r)

private theorem emptyIdealIso_section (X : Scheme.{u}) (U : Opposite X.Opens)
    (a : (cartierIdeal (zeroCartierData X)).val.obj U) :
    (emptyIdealIso X).hom.val.app U a = idealSection (zeroCartierData X) U a := by
  have h : (emptyIdealIso X).hom =
      (Limits.kernelSubobject (idealQuotientMap (zeroCartierData X).val)).arrow := by
    simp [emptyIdealIso]
  rw [h]
  rfl

private theorem emptyIdealPowerIso_step (X : Scheme.{u}) (m : Nat) :
    CategoryStruct.comp (idealPowerStep (zeroCartierData X) m) (emptyIdealPowerIso X m).hom =
      (emptyIdealPowerIso X (m + 1)).hom := by
  refine twistTensor_hom_ext (cartierIdeal (zeroCartierData X))
    (cartierIdealPower (zeroCartierData X) m) _ _ (fun U a b => ?_)
  change (emptyIdealPowerIso X m).hom.val.app U
      ((idealPowerStep (zeroCartierData X) m).val.app U
        (twistTensorSection (cartierIdeal (zeroCartierData X))
          (cartierIdealPower (zeroCartierData X) m) U a b)) =
    (tensorUnitIso (SheafOfModules.unit X.ringCatSheaf)).hom.val.app U
      ((twistTensorMap (emptyIdealIso X).hom (emptyIdealPowerIso X m).hom).val.app U
        (twistTensorSection (cartierIdeal (zeroCartierData X))
          (cartierIdealPower (zeroCartierData X) m) U a b))
  rw [idealPowerStep_section, twistTensorMap_section, tensorUnitIso_hom_section,
    emptyIdealIso_section]
  exact ((emptyIdealPowerIso X m).hom.val.app U).hom.map_smul _ _

/-- For the empty divisor, the canonical section is inverse to the evaluation
identification `cartierTwist_empty`. -/
theorem cartierTwistSection_empty (X : Scheme.{u}) (m : Nat) :
    CategoryStruct.comp (cartierTwistSection (zeroCartierData X) m) (cartierTwist_empty X m).hom =
      CategoryStruct.id (SheafOfModules.unit X.ringCatSheaf) := by
  rw [CategoryTheory.Iso.comp_hom_eq_id]
  induction m with
  | zero =>
    change (cartierTwist_zero (zeroCartierData X)).inv =
      CategoryStruct.comp (cartierTwist_zero (zeroCartierData X)).inv
        ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
          (dualMap (CategoryStruct.id (cartierIdealPower (zeroCartierData X) 0))))
    rw [dualMap_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  | succ m ih =>
    rw [cartierTwistSection_succ, ih]
    change CategoryStruct.comp
        (CategoryStruct.comp (cartierTwist_zero (zeroCartierData X)).inv
          ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
            (dualMap (emptyIdealPowerIso X m).hom)))
        ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
          (dualMap (idealPowerStep (zeroCartierData X) m))) =
      CategoryStruct.comp (cartierTwist_zero (zeroCartierData X)).inv
        ((PresheafOfModules.sheafification (CategoryStruct.id X.ringCatSheaf.obj)).map
          (dualMap (emptyIdealPowerIso X (m + 1)).hom))
    rw [<- emptyIdealPowerIso_step, dualMap_comp, CategoryTheory.Functor.map_comp, Category.assoc]

section TensorFrame

variable {Y : Scheme.{0}} (D : EffectiveCartierData Y) (M : Y.Modules)
  (U : Y.affineOpens) (t : Y.presheaf.obj (op U.1)) (ht : D.val.ideal U = Ideal.span {t})
  (hreg : Function.Injective (fun a : Y.presheaf.obj (op U.1) => t * a)) (m : Nat)

/-- The reciprocal frame trivializes the twist of a module sheaf on an affine open. -/
def cartierTensorFrame :
    (sheafTensor (cartierTwist D m) M).over U.1 ≅ M.over U.1 :=
  tensorRestrictionIso (cartierTwist D m) M U.1 ≪≫
    overTensorIso (cartierTwist_affine D U t ht hreg m) (Iso.refl _) ≪≫
    overTensorUnitIso U.1 (M.over U.1)

private theorem cartierTensorFrame_inv_section (B : Over U.1) (x : M.val.obj (op B.left)) :
    (cartierTensorFrame D M U t ht hreg m).inv.val.app (op B) x =
      twistTensorSection (cartierTwist D m) M (op B.left)
        ((cartierTwist_affine D U t ht hreg m).inv.val.app (op B)
          (1 : Y.presheaf.obj (op B.left))) x := by
  change (tensorRestrictionIso (cartierTwist D m) M U.1).inv.val.app (op B)
    ((overTensorIso (cartierTwist_affine D U t ht hreg m) (Iso.refl _)).inv.val.app (op B)
      ((overTensorUnitIso U.1 (M.over U.1)).inv.val.app (op B) x)) = _
  rw [overTensorUnitIso_inv_section]
  change (tensorRestrictionIso (cartierTwist D m) M U.1).inv.val.app (op B)
    ((overTensorIso (cartierTwist_affine D U t ht hreg m).symm (Iso.refl _)).hom.val.app (op B)
      (overTensorSection U.1 (SheafOfModules.unit (Y.ringCatSheaf.over U.1))
        (M.over U.1) (op B) (1 : Y.presheaf.obj (op B.left)) x)) = _
  rw [overTensorIso_hom_section, tensorRestrictionIso_inv_section]
  rfl

/-- In reciprocal frames, restriction of the twisted module scales the restricted numerator
by the inverse power of the equation's transition unit. -/
theorem cartierTensorFrame_inv_restrict (V : Y.affineOpens) (h : V.1 ≤ U.1)
    (t' : Y.presheaf.obj (op V.1)) (ht' : D.val.ideal V = Ideal.span {t'})
    (hreg' : Function.Injective (fun a : Y.presheaf.obj (op V.1) => t' * a))
    (v : (Y.presheaf.obj (op V.1))ˣ)
    (hv : Y.presheaf.map (homOfLE h).op t = v.val * t') (x : M.val.obj (op U.1)) :
    (sheafTensor (cartierTwist D m) M).val.map (homOfLE h).op
        ((cartierTensorFrame D M U t ht hreg m).inv.val.app (op (Over.mk (𝟙 U.1))) x) =
      (cartierTensorFrame D M V t' ht' hreg' m).inv.val.app (op (Over.mk (𝟙 V.1)))
        (v.inv ^ m • M.val.map (homOfLE h).op x) := by
  rw [cartierTensorFrame_inv_section, cartierTensorFrame_inv_section]
  change (twistTensor (cartierTwist D m) M).val.map (homOfLE h).op
    (twistTensorSection (cartierTwist D m) M (op U.1) _ _) = _
  rw [twistTensorSection_restrict]
  let e := ((SheafOfModules.evaluation (Y.ringCatSheaf.over V.1)
    (op (Over.mk (𝟙 V.1)))).mapIso (cartierTwist_affine D V t' ht' hreg' m)).toLinearEquiv
  let a := (cartierTwist_affine D U t ht hreg m).inv.val.app (op (Over.mk (𝟙 U.1)))
    (1 : Y.presheaf.obj (op U.1))
  have he : (cartierTwist D m).val.map (homOfLE h).op a =
      v.inv ^ m • e.symm (1 : Y.presheaf.obj (op V.1)) := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply]
    change (show Y.presheaf.obj (op V.1) from
      (cartierTwist_affine D V t' ht' hreg' m).hom.val.app (op (Over.mk (𝟙 V.1)))
        ((cartierTwist D m).val.map (homOfLE h).op a)) =
      v.inv ^ m * (1 : Y.presheaf.obj (op V.1))
    simpa only [map_one] using
      cartierTwist_affine_transition D U V h t t' v ht ht' hreg hreg' hv m 1
  change twistTensorSection (cartierTwist D m) M (op V.1)
      ((cartierTwist D m).val.map (homOfLE h).op a) _ =
    twistTensorSection (cartierTwist D m) M (op V.1)
      (e.symm (1 : Y.presheaf.obj (op V.1))) _
  rw [he]
  let g := e.symm (1 : Y.presheaf.obj (op V.1))
  let y := M.val.map (homOfLE h).op x
  have hl := twistTensorSection_smul_smul (cartierTwist D m) M (op V.1) (v.inv ^ m) 1 g y
  have hr := twistTensorSection_smul_smul (cartierTwist D m) M (op V.1) 1 (v.inv ^ m) g y
  simp only [one_smul, mul_one, one_mul] at hl hr
  exact hl.trans hr.symm

end TensorFrame

end Projective.GeometricCohomology
