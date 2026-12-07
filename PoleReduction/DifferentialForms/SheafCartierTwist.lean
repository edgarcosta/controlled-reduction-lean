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

end Projective.GeometricCohomology
