import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import PoleReduction.DifferentialForms.SheafInterfaces

/-! Restriction and cohomology transports for module sheaves on affine opens. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits

namespace Projective.GeometricCohomology

variable {X Y : Scheme.{u}}

/-- Forgetting scalars commutes with restriction along an open immersion. -/
def moduleSheafRestrictIso (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    (moduleSheafToAbelian X).obj (M.restrict f) ≅
      (f.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
        ((moduleSheafToAbelian Y).obj M) :=
  Iso.refl _

/-- Forgetting scalars commutes with restriction to an open subspace. -/
def moduleSheafOpenRestrictIso (U : X.Opens) (M : X.Modules) :
    (moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι) ≅
      U.sheafRestrict.obj ((moduleSheafToAbelian X).obj M) :=
  Iso.refl _

/-- The cohomology equivalence induced by an isomorphism of sheaves. -/
def sheafHCongr {T : TopCat.{u}}
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (e : F ≅ G) (r : Nat) : Sheaf.H.{w} F r ≃+ Sheaf.H.{w} G r where
  toFun := Sheaf.H.map e.hom r
  invFun := Sheaf.H.map e.inv r
  left_inv x := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by
    rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add _

/-- Transport cohomology along the quasicoherent tilde-Gamma counit. -/
def affineTildeCohomologyEquiv {A : CommRingCat.{u}} (M : (Spec A).Modules)
    [M.IsQuasicoherent]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec A)) AddCommGrpCat.{u})]
    (r : Nat) :
    Sheaf.H.{w} ((moduleSheafToAbelian (Spec A)).obj
      (tilde ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)))) r ≃+
    Sheaf.H.{w} ((moduleSheafToAbelian (Spec A)).obj M) r :=
  sheafHCongr ((moduleSheafToAbelian (Spec A)).mapIso (asIso M.fromTildeΓ)) r


section SpaceTransport

variable {T S : TopCat.{u}} (e : T ≅ S)
local instance : (Opens.map e.hom).IsCocontinuous
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T) :=
  ((Opens.mapMapIso e).toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
    (coverPreserving_opens_map e.inv)
local instance : (Opens.map e.inv).IsCocontinuous
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology S) :=
  ((Opens.mapMapIso e).symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
    (coverPreserving_opens_map e.hom)
local instance : (Opens.map e.hom).IsDenseSubsite
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T) :=
  by
    let : (Opens.mapMapIso e).functor.IsCocontinuous
        (Opens.grothendieckTopology S) (Opens.grothendieckTopology T) :=
      inferInstanceAs ((Opens.map e.hom).IsCocontinuous _ _)
    let : (Opens.mapMapIso e).inverse.IsCocontinuous
        (Opens.grothendieckTopology T) (Opens.grothendieckTopology S) :=
      inferInstanceAs ((Opens.map e.inv).IsCocontinuous _ _)
    exact Equivalence.isDenseSubsite_functor_of_isCocontinuous _ _ (Opens.mapMapIso e)
private def affineSpaceSheafEquiv :
    Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u} ≌
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
  Functor.IsDenseSubsite.sheafEquiv _ _ (Opens.map e.hom) _
private def affineSpaceConstantIso :
    constantSheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u} ⋙
      (affineSpaceSheafEquiv e).functor ≅
    constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
  equivCommuteConstant _ _ _ (Opens.map e.hom) isTerminalTop
    (by simpa using (isTerminalTop : IsTerminal (⊤ : Opens T)))

variable [HasExt.{w} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u})]

local instance : (affineSpaceSheafEquiv e).functor.Additive :=
  Functor.additive_of_preserves_binary_products _
local instance : (affineSpaceSheafEquiv e).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Transport sheaf cohomology along an isomorphism of topological spaces. -/
def sheafHCohomologyIso (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (r : Nat) : Sheaf.H.{w} F r ≃+
      Sheaf.H.{w} ((TopCat.Sheaf.pushforward AddCommGrpCat e.hom).obj F) r :=
  AddEquiv.trans
    (Iso.addCommGroupIsoToAddEquiv (((Abelian.extFunctor r).mapIso
      ((affineSpaceConstantIso e).app (AddCommGrpCat.of (ULift.{u} ℤ))).op).app F))
    (affineSpaceSheafEquiv e).toAdjunction.extEquiv

end SpaceTransport

private theorem iso_image_eq_preimage (e : X ≅ Y) (V : Y.Opens) : e.inv ''ᵁ V = e.hom ⁻¹ᵁ V := by
  apply Opens.ext
  change e.inv '' (V : Set Y) = e.hom ⁻¹' (V : Set Y)
  exact congrFun (Set.image_eq_preimage_of_inverse
    (f := fun y => e.inv y) (g := fun x => e.hom x)
    (fun x => by simp [← Scheme.Hom.comp_apply])
    (fun x => by simp [← Scheme.Hom.comp_apply])) (V : Set Y)

/-- Restriction along an inverse scheme isomorphism agrees with pushforward. -/
def moduleSheafIsoRestrictPushforward (e : X ≅ Y) (M : X.Modules) :
    (moduleSheafToAbelian Y).obj (M.restrict e.inv) ≅
      (TopCat.Sheaf.pushforward AddCommGrpCat e.hom.base).obj
        ((moduleSheafToAbelian X).obj M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V => M.presheaf.mapIso (eqToIso (iso_image_eq_preimage e V.unop)).symm.op)
    (fun f => by
      change M.presheaf.map _ ≫ M.presheaf.map _ =
        M.presheaf.map _ ≫ M.presheaf.map _
      simp only [← Functor.map_comp]
      congr 1))

/-- Identify the restricted module sheaf on the spectrum of an affine open. -/
def affineOpenSpectrumSheafIso {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules) :
    (moduleSheafToAbelian (Spec Γ(X, U))).obj (M.restrict hU.fromSpec) ≅
      (TopCat.Sheaf.pushforward AddCommGrpCat hU.isoSpec.hom.base).obj
        ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) :=
  (moduleSheafToAbelian (Spec Γ(X, U))).mapIso
    ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M) ≪≫
    moduleSheafIsoRestrictPushforward hU.isoSpec (M.restrict U.ι)

/-- Transport cohomology from an affine open to its spectrum. -/
def affineOpenSpectrumCohomologyEquiv (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})]
    (r : Nat) :
    Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r ≃+
      Sheaf.H.{w} ((moduleSheafToAbelian (Spec Γ(X, U))).obj
        (M.restrict hU.fromSpec)) r :=
  (sheafHCohomologyIso (Scheme.forgetToTop.mapIso hU.isoSpec)
    ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r).trans
      (sheafHCongr (affineOpenSpectrumSheafIso U hU M).symm r)

/-- Transport quasicoherent cohomology on an affine open to a tilde sheaf. -/
def affineOpenTildeCohomologyEquiv (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules) (hM : M.IsQuasicoherent)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})]
    (r : Nat) :
    Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r ≃+
      Sheaf.H.{w} ((moduleSheafToAbelian (Spec Γ(X, U))).obj
        (tilde ((modulesSpecToSheaf.obj (M.restrict hU.fromSpec)).presheaf.obj (op ⊤)))) r := by
  let : M.IsQuasicoherent := hM
  exact (affineOpenSpectrumCohomologyEquiv U hU M r).trans
    (affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r).symm

/-- Identify cohomology after forgetting scalars and restricting to an open subspace. -/
def moduleSheafOpenRestrictCohomologyEquiv (U : X.Opens) (M : X.Modules)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})]
    (r : Nat) :
    Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r ≃+
      Sheaf.H.{w, u} (J := Opens.grothendieckTopology U)
        (U.sheafRestrict.obj ((moduleSheafToAbelian X).obj M)) r :=
  AddEquiv.refl _

end Projective.GeometricCohomology
