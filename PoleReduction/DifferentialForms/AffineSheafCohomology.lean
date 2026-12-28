import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import PoleReduction.DifferentialForms.SheafInterfaces
import PoleReduction.DifferentialForms.AffineCech.Localization
import PoleReduction.DifferentialForms.AffineCech.BasisCriterion
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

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

open PrimeSpectrum

namespace Projective.GeometricCohomology.AffineCech

variable {A : CommRingCat.{u}} {n : Nat}

abbrev principalAbPresheaf (V : ModuleCat.{u} A) :=
  ((moduleSheafToAbelian (Spec A)).obj (tilde V)).obj

def principalCechForgetDegreeIso (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).obj ((principalCech V f).X q) ≅
      ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).X q :=
  PreservesProduct.iso (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
    (fun t : Fin (q + 1) → Fin n =>
      (principalPresheaf V).obj (op (principalTupleOpen f t)))

lemma principalCechForgetDegreeIso_projection (V : ModuleCat.{u} A) (f : Fin n → A)
    (q : Nat) (t : Fin (q + 1) → Fin n) :
    (principalCechForgetDegreeIso V f q).hom ≫ Pi.π _ t =
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
        (principalCechTupleProjection V f q t) :=
  piComparison_comp_π _ _ _

def principalAbCechCoface (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat)
    (k : Fin (q + 2)) :
    ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).X q ⟶
      ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).X (q + 1) :=
  Pi.lift fun t => Pi.π _ (t ∘ k.succAbove) ≫
    (principalAbPresheaf V).map (Pi.lift fun j =>
      Pi.π (fun j => basicOpen (f (t j))) (k.succAbove j)).op

lemma principalCechForgetDegreeIso_coface (V : ModuleCat.{u} A) (f : Fin n → A)
    (q : Nat) (k : Fin (q + 2)) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map (principalCechCoface V f q k) ≫
      (principalCechForgetDegreeIso V f (q + 1)).hom =
    (principalCechForgetDegreeIso V f q).hom ≫ principalAbCechCoface V f q k := by
  apply Pi.hom_ext
  intro t
  rw [Category.assoc, principalCechForgetDegreeIso_projection, ← Functor.map_comp]
  simp only [principalCechCoface, principalCechTupleProjection, Pi.lift_comp_π,
    Functor.map_comp, principalAbCechCoface, Category.assoc]
  rw [← Category.assoc, principalCechForgetDegreeIso_projection]
  rfl

lemma principalAbCech_d (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat) :
    ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).d q (q + 1) =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • principalAbCechCoface V f q k := by
  unfold cechComplexFunctor FormalCoproduct.cochainComplexFunctor
  dsimp only [Functor.comp_obj, AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  rw [CochainComplex.of_d]
  rfl

lemma principalCechForgetDegreeIso_d (V : ModuleCat.{u} A) (f : Fin n → A) (q : Nat) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map ((principalCech V f).d q (q + 1)) ≫
      (principalCechForgetDegreeIso V f (q + 1)).hom =
    (principalCechForgetDegreeIso V f q).hom ≫
      ((cechComplexFunctor (fun i => basicOpen (f i))).obj
        (principalAbPresheaf V)).d q (q + 1) := by
  rw [principalCech_d, principalAbCech_d]
  simp only [Functor.map_sum, Functor.map_zsmul, Preadditive.sum_comp,
    Preadditive.zsmul_comp, Preadditive.comp_sum, Preadditive.comp_zsmul,
    principalCechForgetDegreeIso_coface]

def principalCechForgetIso (V : ModuleCat.{u} A) (f : Fin n → A) :
    (((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (principalCech V f)) ≅
    ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)) :=
  HomologicalComplex.Hom.isoOfComponents (principalCechForgetDegreeIso V f) (fun i j hij => by
    obtain rfl : i + 1 = j := hij
    exact (principalCechForgetDegreeIso_d V f i).symm)

def principalAbCechAugmentation (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (principalAbPresheaf V).obj (op (basicOpen g)) ⟶
      ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).X 0 :=
  Pi.lift fun t => (principalAbPresheaf V).map
    (homOfLE ((leOfHom (Pi.π (fun j => basicOpen (f (t j))) 0)).trans (hle (t 0)))).op

lemma principalCechForgetIso_augmentation (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
      (principalCechAugmentation V g f hle) ≫ (principalCechForgetIso V f).hom.f 0 =
    principalAbCechAugmentation V g f hle := by
  apply Pi.hom_ext
  intro t
  change _ ≫ (principalCechForgetDegreeIso V f 0).hom ≫ Pi.π _ t = _
  rw [principalCechForgetDegreeIso_projection, ← Functor.map_comp]
  simp only [principalCechAugmentation, principalCechTupleProjection, Pi.lift_comp_π,
    principalAbCechAugmentation]
  rfl

lemma principalAbCechAugmentation_d (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    principalAbCechAugmentation V g f hle ≫
      ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).d 0 1 = 0 := by
  rw [← principalCechForgetIso_augmentation, Category.assoc]
  change _ ≫ (principalCechForgetDegreeIso V f 0).hom ≫ _ = _
  rw [← principalCechForgetDegreeIso_d, ← Category.assoc, ← Functor.map_comp,
    principalCechAugmentation_d, Functor.map_zero, zero_comp]

def principalAbAugmentedCech (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) : CochainComplex AddCommGrpCat.{u} Nat :=
  ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V)).augment
    (principalAbCechAugmentation V g f hle) (principalAbCechAugmentation_d V g f hle)

def principalAugmentedCechForgetIso (V : ModuleCat.{u} A) (g : A) (f : Fin n → A)
    (hle : ∀ i, basicOpen (f i) ≤ basicOpen g) :
    (((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (principalAugmentedCech V g f hle)) ≅
    principalAbAugmentedCech V g f hle :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => match q with
      | 0 => Iso.refl _
      | q + 1 => principalCechForgetDegreeIso V f q)
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      cases i with
      | zero =>
        change principalAbCechAugmentation V g f hle ≫ 𝟙 _ =
          (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map
            (principalCechAugmentation V g f hle) ≫ (principalCechForgetIso V f).hom.f 0
        simpa using (principalCechForgetIso_augmentation V g f hle).symm
      | succ q => exact (principalCechForgetDegreeIso_d V f q).symm)

lemma principalAbAugmentedCech_exact_on_basicOpen (V : ModuleCat.{u} A) (g : A)
    (f : Fin n → A) (hle : ∀ i, basicOpen (f i) ≤ basicOpen g)
    (hcover : ⨆ i, basicOpen (f i) = basicOpen g) (q : Nat) :
    (principalAbAugmentedCech V g f hle).ExactAt q := by
  have hm : (((forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up Nat)).obj (principalAugmentedCech V g f hle)).ExactAt q := by
    change (((principalAugmentedCech V g f hle).sc q).map
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).Exact
    exact (principalAugmentedCech_exact_on_basicOpen V g f hle hcover q).map _
  exact hm.of_iso (principalAugmentedCechForgetIso V g f hle)

lemma tilde_basisCechExact (V : ModuleCat.{u} A) :
    BasisCechExact (Set.range (fun a : A => basicOpen a))
      ((moduleSheafToAbelian (Spec A)).obj (tilde V)) := by
  intro W hW n U hUB hle hcover q
  obtain ⟨g, rfl⟩ := hW
  choose f hf using hUB
  have hU : U = fun i => basicOpen (f i) := funext fun i => (hf i).symm
  subst U
  have h := principalAbAugmentedCech_exact_on_basicOpen V g f hle hcover (q + 2)
  rw [HomologicalComplex.exactAt_iff' (principalAbAugmentedCech V g f hle)
    (i := q + 1) (j := q + 2) (k := q + 3) (by simp) (by simp)] at h
  rw [HomologicalComplex.exactAt_iff'
    ((cechComplexFunctor (fun i => basicOpen (f i))).obj (principalAbPresheaf V))
    (i := q) (j := q + 1) (k := q + 2) (by simp) (by simp)]
  exact h
end Projective.GeometricCohomology.AffineCech


namespace Projective.GeometricCohomology
open AffineCech

theorem affine_tilde_acyclic (A : CommRingCat.{u}) (V : Type u)
    [AddCommGroup V] [Module A V]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of (Spec A))) AddCommGrpCat.{u})]
    (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w}
      ((moduleSheafToAbelian (Spec A)).obj (tilde (ModuleCat.of A V))) r) := by
  apply basisCech_acyclic (T := TopCat.of (Spec A))
    (Set.range (fun a : A => basicOpen a)) isBasis_basic_opens
    (by exact ⟨1, basicOpen_one⟩)
    (by rintro W ⟨a, rfl⟩; exact isCompact_basicOpen a)
    (by rintro W ⟨a, rfl⟩ W' ⟨b, rfl⟩; exact ⟨a * b, basicOpen_mul a b⟩)
    _ (tilde_basisCechExact (ModuleCat.of A V)) r hr

theorem affine_open_quasicoherent_acyclic
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U)
    (M : X.Modules) (hM : M.IsQuasicoherent)
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of (Spec Γ(X, U)))) AddCommGrpCat.{u})]
    (r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{w}
      ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) := by
  let V := (modulesSpecToSheaf.obj (M.restrict hU.fromSpec)).presheaf.obj (op ⊤)
  let := affine_tilde_acyclic Γ(X, U) V r hr
  exact (affineOpenTildeCohomologyEquiv U hU M hM r).injective.subsingleton
end Projective.GeometricCohomology
