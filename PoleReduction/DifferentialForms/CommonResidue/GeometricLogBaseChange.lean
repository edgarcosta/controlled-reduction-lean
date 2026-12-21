import PoleReduction.DifferentialForms.CommonResidue.GeometricNativeSectionCarriers
import PoleReduction.DifferentialForms.CommonResidue.GeometricExteriorPushforwardWedge
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogPushforwardSquares
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogOpenPullbackIso
import PoleReduction.DifferentialForms.CommonResidue.GeometricPushforwardUnitNaturality
import PoleReduction.DifferentialForms.CommonResidue.GeometricPushforwardUnitSections
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogPushforwardComposition
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogBoundaryCoherence
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogScalarBaseChangeIso
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineSectionsColimits
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineTildePullback
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineTensorSections
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogMorphisms
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffinePullbackCoherence
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineSectionCoherence
import PoleReduction.DifferentialForms.CommonResidue.GeometricAffineIdealPullback
import PoleReduction.DifferentialForms.CommonResidue.GeometricGenericFiber
import PoleReduction.DifferentialForms.SheafLogForms
import PoleReduction.DifferentialForms.SheafCartierTwist

/-!
Actual generic-fibre pullbacks for the SNC logarithmic and residue sheaves.
The comparisons use the native affine pullback unit and the shared logarithmic forms.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open AlgebraicGeometry CategoryTheory Opposite

private local instance geometricBaseChangeSectionModule {X : Scheme} (F : X.Modules)
    (W : X.Opensᵒᵖ) : Module (X.presheaf.obj W) (F.val.obj W) :=
  (F.val.obj W).isModule

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

local instance genericTensorSourceAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

local instance genericTensorTargetRAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections (genericPair G K).X (genericOpen G K U)) :=
  ((baseOn (beta (genericPair G K)) (genericOpen G K U)).comp
    (algebraMap R K)).toAlgebra

local instance genericTensorTargetKAlgebra (U : G.X.affineOpens) :
    Algebra K (AffineSections (genericPair G K).X (genericOpen G K U)) :=
  (baseOn (beta (genericPair G K)) (genericOpen G K U)).toAlgebra

/-- The accepted affine tensor presentation commutes with the R-algebra maps. -/
def genericOpenTensorAlgEquiv (U : G.X.affineOpens) :
    AlgEquiv R (AffineSections (genericPair G K).X (genericOpen G K U))
      (TensorProduct R K (AffineSections G.X U)) where
  __ := genericOpenTensorEquiv G K U
  commutes' r := by
    change genericOpenTensorEquiv G K U (algebraMap R _ r) = _
    rw [<- (genericOpenFunctionMap G K U).commutes r,
      genericOpenTensorEquiv_function]
    exact (Algebra.TensorProduct.algebraMap_apply' r).symm

/-- The same presentation also commutes with the generic coefficient field. -/
def genericOpenTensorKAlgEquiv (U : G.X.affineOpens) :
    AlgEquiv K (AffineSections (genericPair G K).X (genericOpen G K U))
      (TensorProduct R K (AffineSections G.X U)) where
  __ := genericOpenTensorEquiv G K U
  commutes' k := genericOpenTensorEquiv_scalar G K U k

/-- Pullback of an integral function is the pure tensor with coefficient one. -/
theorem genericOpenTensorAlgEquiv_function (U : G.X.affineOpens)
    (a : AffineSections G.X U) :
    genericOpenTensorAlgEquiv G K U (genericOpenFunctionMap G K U a) =
      TensorProduct.tmul R (1 : K) a :=
  genericOpenTensorEquiv_function G K U a

/-- Generic scalar functions are the pure tensors with integral factor one. -/
theorem genericOpenTensorAlgEquiv_scalar (U : G.X.affineOpens) (k : K) :
    genericOpenTensorAlgEquiv G K U
      (baseOn (beta (genericPair G K)) (genericOpen G K U) k) =
        TensorProduct.tmul R k (1 : AffineSections G.X U) :=
  genericOpenTensorEquiv_scalar G K U k

/-- Restriction of the actual function pullback is natural in affine opens. -/
theorem genericOpenFunctionMap_restrict {U V : G.X.affineOpens}
    (h : V.val <= U.val) (a : AffineSections G.X U) :
    genericOpenFunctionMap G K V
      ((G.X.presheaf.map (homOfLE h).op).hom a) =
        (((genericPair G K).X.presheaf.map
          (homOfLE (genericOpen_mono G K h)).op).hom)
            (genericOpenFunctionMap G K U a) := by
  exact congrArg
    (fun f : Quiver.Hom (AffineSections G.X U)
      (AffineSections (genericPair G K).X (genericOpen G K V)) => f a)
    ((genericProjection G K).naturality (homOfLE h).op)

/-- The labelled boundary comparison used by coefficient-changing pullback. -/
theorem pairLogBoundary_generic_component (j : G.J) :
    ((pairLogBoundary (genericPair G K)).component j).val =
      ((pairLogBoundary G).component j).val.comap (genericProjection G K) :=
  genericPair_boundary G K j

/-- Adjoining the transverse component respects the same labelled pullback. -/
theorem pairAugmentedBoundary_generic_component
    (j : (pairAugmentedBoundary G).J) :
    ((pairAugmentedBoundary (genericPair G K)).component j).val =
      ((pairAugmentedBoundary G).component j).val.comap (genericProjection G K) := by
  cases j with
  | none => exact genericPair_transverse G K
  | some j => exact genericPair_boundary G K j

/-- Generic sections carry the restriction of their actual K-module action. -/
instance (priority := 100) genericSectionModule (F : (genericPair G K).X.Modules)
    (W : (genericPair G K).X.Opens) :
    Module R (Sec (genericPair G K) F W) :=
  Module.compHom _ (algebraMap R K)

/-- The restricted R-action and the actual K-action form a scalar tower. -/
instance (priority := 100) genericSectionScalarTower (F : (genericPair G K).X.Modules)
    (W : (genericPair G K).X.Opens) :
    IsScalarTower R K (Sec (genericPair G K) F W) :=
  IsScalarTower.of_compHom R K _

/-- Evaluate a genuine sheaf pullback morphism as an R-linear section map. -/
def genericSectionHom (F : G.X.Modules) (H : (genericPair G K).X.Modules)
    (phi : Quiver.Hom F ((Scheme.Modules.pushforward (genericProjection G K)).obj H))
    (U : G.X.affineOpens) :
    LinearMap (RingHom.id R) (Sec G F U.val)
      (Sec (genericPair G K) H (genericOpen G K U).val) where
  toFun a := phi.val.app (op U.val) a
  map_add' a b := (phi.val.app (op U.val)).hom.map_add a b
  map_smul' r a := by
    have h := (phi.val.app (op U.val)).hom.map_smul (baseOn (beta G) U r) a
    change phi.val.app (op U.val)
        (SMul.smul (baseOn (beta G) U r) (show F.val.obj (op U.val) from a)) =
      SMul.smul (genericOpenFunctionMap G K U (baseOn (beta G) U r))
        (show H.val.obj (op (genericOpen G K U).val) from
          phi.val.app (op U.val) a) at h
    have hr : genericOpenFunctionMap G K U (baseOn (beta G) U r) =
        baseOn (beta (genericPair G K)) (genericOpen G K U) (algebraMap R K r) :=
      (genericOpenFunctionMap G K U).commutes r
    rw [hr] at h
    exact h

/-- Section evaluation is the literal component of the sheaf morphism. -/
theorem genericSectionHom_apply (F : G.X.Modules) (H : (genericPair G K).X.Modules)
    (phi : Quiver.Hom F ((Scheme.Modules.pushforward (genericProjection G K)).obj H))
    (U : G.X.affineOpens) (a : Sec G F U.val) :
    genericSectionHom G K F H phi U a = phi.val.app (op U.val) a := rfl

end Projective.CommonResidue.GeometricSNC

-- Keep the actual baseOn algebra structures available across the later namespace blocks.
-- These are local attributes on declarations introduced in this file.
attribute [local instance]
  Projective.CommonResidue.GeometricSNC.genericTensorSourceAlgebra
  Projective.CommonResidue.GeometricSNC.genericTensorTargetRAlgebra
  Projective.CommonResidue.GeometricSNC.genericTensorTargetKAlgebra


/-!
Generic restrictions and coefficient-changing logarithmic section maps.

UPSTREAM INTERFACE:
M, L, N, E, PoleSheaf, MS, LS, NS, ES, PS and their generic aliases have
exactly the fixed definitions in spec-r3.md. The upstream logToE, poleToE,
logToE_injective, poleToE_injective are used with their stated signatures.
The integral restrict* maps below refer to the actual presheaf restriction
definitions in GeometricLogMorphisms.lean.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

section GenericRestrictions

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Section evaluation of a genuine sheaf morphism commutes with restriction. -/
theorem genericSectionHom_restrict (F : G.X.Modules)
    (H : (genericPair G K).X.Modules)
    (phi : Quiver.Hom F ((Scheme.Modules.pushforward (genericProjection G K)).obj H))
    {U V : G.X.affineOpens} (h : V.val <= U.val) (a : Sec G F U.val) :
    genericSectionHom G K F H phi V (sectionRestrict G F h a) =
      sectionRestrict (genericPair G K) H (genericOpen_mono G K h)
        (genericSectionHom G K F H phi U a) := by
  change phi.val.app (op V.val) (F.val.map (homOfLE h).op a) =
    H.val.map (homOfLE (genericOpen_mono G K h)).op (phi.val.app (op U.val) a)
  exact PresheafOfModules.naturality_apply phi.val (homOfLE h).op a

/-- Actual restriction on the generic-fibre logarithmic sheaf. -/
def restrictMSK {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (MSK G K U q) (MSK G K V q) :=
  restrictMS (genericPair G K) (U := genericOpen G K U)
    (V := genericOpen G K V) (genericOpen_mono G K h) q

/-- Actual restriction on the generic-fibre augmented logarithmic sheaf. -/
def restrictLSK {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (LSK G K U q) (LSK G K V q) :=
  restrictLS (genericPair G K) (U := genericOpen G K U)
    (V := genericOpen G K V) (genericOpen_mono G K h) q

/-- Actual restriction on the generic-fibre meromorphic sheaf. -/
def restrictESK {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (ESK G K U q) (ESK G K V q) :=
  restrictES (genericPair G K) (U := genericOpen G K U)
    (V := genericOpen G K V) (genericOpen_mono G K h) q

/-- Actual restriction on the generic-fibre closed divisor sheaf. -/
def restrictNSK {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id K) (NSK G K U q) (NSK G K V q) :=
  restrictNS (genericPair G K) (U := genericOpen G K U)
    (V := genericOpen G K V) (genericOpen_mono G K h) q

/-- Actual restriction on the generic-fibre pole sheaf. -/
def restrictPSK {U V : G.X.affineOpens} (h : V.val <= U.val) (q s : Nat) :
    LinearMap (RingHom.id K) (PSK G K U q s) (PSK G K V q s) :=
  restrictPS (genericPair G K) (U := genericOpen G K U)
    (V := genericOpen G K V) (genericOpen_mono G K h) q s

private def genericMSheafHom (q : Nat) :
    Quiver.Hom (M G q)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj (M (genericPair G K) q)) :=
  Projective.GeometricCohomology.omegaLogScalarPushforwardTo
    G.toBase (pairLogBoundary G) (genericProjection G K) (genericPair G K).toBase
    (generic_base_square G K) (pairLogBoundary (genericPair G K)) id
    (pairLogBoundary_generic_component G K) q

private def genericLSheafHom (q : Nat) :
    Quiver.Hom (L G q)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj (L (genericPair G K) q)) :=
  Projective.GeometricCohomology.omegaLogScalarPushforwardTo
    G.toBase (pairAugmentedBoundary G) (genericProjection G K) (genericPair G K).toBase
    (generic_base_square G K) (pairAugmentedBoundary (genericPair G K)) id
    (pairAugmentedBoundary_generic_component G K) q

end GenericRestrictions

section GenericSections

variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Evaluate the integral differential on the actual generic pair. -/
def dMK (q : Nat) : LinearMap (RingHom.id K)
    (MSK G K U q) (MSK G K U (q + 1)) :=
  dM (genericPair G K) (genericOpen G K U).val q

/-- Evaluate the integral differential on the actual generic pair. -/
def dLK (q : Nat) : LinearMap (RingHom.id K)
    (LSK G K U q) (LSK G K U (q + 1)) :=
  dL (genericPair G K) (genericOpen G K U).val q

/-- Evaluate the integral differential on the actual generic pair. -/
def dEK (q : Nat) : LinearMap (RingHom.id K)
    (ESK G K U q) (ESK G K U (q + 1)) :=
  dE (genericPair G K) (genericOpen G K U).val q

/-- Evaluate the integral differential on the actual generic pair. -/
def dNK (q : Nat) : LinearMap (RingHom.id K)
    (NSK G K U q) (NSK G K U (q + 1)) :=
  dN (genericPair G K) (genericOpen G K U).val q

/-- Evaluate the integral normal-first residue on the actual generic pair. -/
def resK (q : Nat) : LinearMap (RingHom.id K)
    (LSK G K U (q + 1)) (NSK G K U q) :=
  res (genericPair G K) (genericOpen G K U).val q

/-- Evaluate the constructed logarithmic inclusion on the actual generic open. -/
def logToEK (q : Nat) : LinearMap (RingHom.id K) (LSK G K U q) (ESK G K U q) :=
  logToE (genericPair G K) (genericOpen G K U).val q

/-- Evaluate the constructed pole inclusion on the actual generic open. -/
def poleToEK (q s : Nat) : LinearMap (RingHom.id K) (PSK G K U q s) (ESK G K U q) :=
  poleToE (genericPair G K) (genericOpen G K U).val q s

/-- The generic logarithmic inclusion is injective, including on empty opens. -/
theorem logToEK_injective (q : Nat) : Function.Injective (logToEK G U K q) :=
  logToE_injective (genericPair G K) (genericOpen G K U) q

/-- Each generic pole inclusion is injective, including on empty opens. -/
theorem poleToEK_injective (q s : Nat) : Function.Injective (poleToEK G U K q s) :=
  poleToE_injective (genericPair G K) (genericOpen G K U) q s

/-- Pullback of functions and logarithmic symbols along the generic projection. -/
def genericM (q : Nat) : LinearMap (RingHom.id R) (MS G U.val q) (MSK G K U q) :=
  genericSectionHom G K (M G q) (M (genericPair G K) q) (genericMSheafHom G K q) U

/-- The same pullback for the boundary with the transverse divisor adjoined. -/
def genericL (q : Nat) : LinearMap (RingHom.id R) (LS G U.val q) (LSK G K U q) :=
  genericSectionHom G K (L G q) (L (genericPair G K) q) (genericLSheafHom G K q) U

/-- K-linear extension of the actual logarithmic pullback. -/
def baseChangeM (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (MS G U.val q)) (MSK G K U q) :=
  (genericM G U K q).liftBaseChange K

/-- K-linear extension of the actual augmented logarithmic pullback. -/
def baseChangeL (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (LS G U.val q)) (LSK G K U q) :=
  (genericL G U K q).liftBaseChange K

theorem baseChangeM_tmul (q : Nat) (lam : K) (a : MS G U.val q) :
    baseChangeM G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericM G U K q a) := by
  simp only [baseChangeM, LinearMap.liftBaseChange_tmul, SMul.smul_eq_hSMul]

theorem baseChangeL_tmul (q : Nat) (lam : K) (a : LS G U.val q) :
    baseChangeL G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericL G U K q a) := by
  simp only [baseChangeL, LinearMap.liftBaseChange_tmul, SMul.smul_eq_hSMul]

theorem genericM_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : MS G U.val q) :
    genericM G V K q (restrictMS G h q a) =
      restrictMSK G K h q (genericM G U K q a) := by
  change (genericMSheafHom G K q).val.app (op V.val)
      ((M G q).val.map (homOfLE h).op a) =
    (M (genericPair G K) q).val.map (homOfLE (genericOpen_mono G K h)).op
      ((genericMSheafHom G K q).val.app (op U.val) a)
  exact PresheafOfModules.naturality_apply (genericMSheafHom G K q).val (homOfLE h).op a

theorem genericL_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : LS G U.val q) :
    genericL G V K q (restrictLS G h q a) =
      restrictLSK G K h q (genericL G U K q a) := by
  change (genericLSheafHom G K q).val.app (op V.val)
      ((L G q).val.map (homOfLE h).op a) =
    (L (genericPair G K) q).val.map (homOfLE (genericOpen_mono G K h)).op
      ((genericLSheafHom G K q).val.app (op U.val) a)
  exact PresheafOfModules.naturality_apply (genericLSheafHom G K q).val (homOfLE h).op a

/-- The logarithmic restriction square extends K-linearly to tensor sections. -/
theorem baseChangeM_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (x : TensorProduct R K (MS G U.val q)) :
    baseChangeM G V K q ((restrictMS G h q).baseChange K x) =
      restrictMSK G K h q (baseChangeM G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeM_tmul, baseChangeM_tmul,
      map_smul, genericM_restrict]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The augmented logarithmic restriction square extends K-linearly. -/
theorem baseChangeL_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (x : TensorProduct R K (LS G U.val q)) :
    baseChangeL G V K q ((restrictLS G h q).baseChange K x) =
      restrictLSK G K h q (baseChangeL G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeL_tmul, baseChangeL_tmul,
      map_smul, genericL_restrict]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end GenericSections

end Projective.CommonResidue.GeometricSNC

/-!
Accepted generic-divisor geometry and the corresponding section pullback.
The section maps use the prescribed upstream closed-pushforward definition of N.
The native Cartier inverse-image comparison identifies the generic transverse
divisor with its Cartesian pullback, the empty-boundary transverse stratum.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The actual transverse divisor on the generic fibre is its Cartesian base change. -/
def genericDivisorBaseChangeIso :
    Iso (genericPair G K).transverse.subscheme
      (Limits.pullback
        (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (scalarExtension R K)) := by
  exact Iso.trans (G.transverse.comapIso (genericProjection G K))
    (Iso.trans (Limits.pullbackSymmetry _ _)
      (Limits.pullbackRightPullbackFstIso G.toBase (scalarExtension R K)
        (closedInclusion G.transverse)))

/-- The generic divisor projection, through the Cartesian pullback isomorphism. -/
def genericDivisorProjection :
    Quiver.Hom (genericPair G K).transverse.subscheme G.transverse.subscheme :=
  CategoryStruct.comp (genericDivisorBaseChangeIso G K).hom
    (Limits.pullback.fst
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
      (scalarExtension R K))

/-- The divisor projection agrees with the ambient projection after inclusion. -/
theorem genericDivisorProjection_inclusion :
    CategoryStruct.comp (genericDivisorProjection G K) (closedInclusion G.transverse) =
      CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
        (genericProjection G K) := by
  simp [genericDivisorProjection, genericDivisorBaseChangeIso, closedInclusion,
    Scheme.IdealSheafData.subschemeFunctor, genericPair, genericProjection,
    genericScheme, Category.assoc]

/-- The other divisor projection is its structure morphism to Spec K. -/
theorem genericDivisorBaseChangeIso_snd :
    CategoryStruct.comp (genericDivisorBaseChangeIso G K).hom
      (Limits.pullback.snd
        (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (scalarExtension R K)) =
      CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
        (genericToBase G K) := by
  simp [genericDivisorBaseChangeIso, closedInclusion,
    Scheme.IdealSheafData.subschemeFunctor, genericPair, genericProjection,
    genericToBase, genericScheme, Category.assoc]

/-- The coefficient-changing square for the divisor itself. -/
theorem genericDivisorProjection_base :
    CategoryStruct.comp (genericDivisorProjection G K)
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase) =
      CategoryStruct.comp
        (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
          (genericPair G K).toBase)
        (scalarExtension R K) := by
  calc
    CategoryStruct.comp (genericDivisorProjection G K)
        (CategoryStruct.comp (closedInclusion G.transverse) G.toBase) =
        CategoryStruct.comp
          (CategoryStruct.comp (genericDivisorProjection G K) (closedInclusion G.transverse))
          G.toBase := (Category.assoc _ _ _).symm
    _ = CategoryStruct.comp
          (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
            (genericProjection G K)) G.toBase := by
      rw [genericDivisorProjection_inclusion]
    _ = CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
          (CategoryStruct.comp (genericProjection G K) G.toBase) := Category.assoc _ _ _
    _ = CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
          (CategoryStruct.comp (genericToBase G K) (scalarExtension R K)) := by
      rw [generic_base_square]
    _ = _ := (Category.assoc _ _ _).symm

/-- The boundary on the generic divisor is the pullback of the integral boundary. -/
theorem pairDivisorBoundary_generic_component (j : G.J) :
    ((pairDivisorBoundary (genericPair G K)).component j).val =
      ((pairDivisorBoundary G).component j).val.comap (genericDivisorProjection G K) := by
  change ((genericPair G K).boundary j).comap
      (closedInclusion (genericPair G K).transverse) =
    ((G.boundary j).comap (closedInclusion G.transverse)).comap
      (genericDivisorProjection G K)
  rw [genericPair_boundary, <- Scheme.IdealSheafData.comap_comp,
    <- Scheme.IdealSheafData.comap_comp, genericDivisorProjection_inclusion]

end Projective.CommonResidue.GeometricSNC

/-! The remainder uses only the prescribed upstream definitions of divisorLogSheaf and N. -/

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private def genericDivisorLogSheafHom (q : Nat) :
    Quiver.Hom (divisorLogSheaf G q)
      ((Scheme.Modules.pushforward (genericDivisorProjection G K)).obj
        (divisorLogSheaf (genericPair G K) q)) :=
  Projective.GeometricCohomology.omegaLogScalarPushforwardTo
    (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) (genericDivisorProjection G K)
    (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
      (genericPair G K).toBase)
    (genericDivisorProjection_base G K) (pairDivisorBoundary (genericPair G K)) id
    (pairDivisorBoundary_generic_component G K) q

private def genericNSheafHom (q : Nat) :
    Quiver.Hom (N G q)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj (N (genericPair G K) q)) :=
  CategoryStruct.comp
    ((Scheme.Modules.pushforward (closedInclusion G.transverse)).map
      (genericDivisorLogSheafHom G K q))
    (CategoryStruct.comp
      ((Scheme.Modules.pushforwardComp (genericDivisorProjection G K)
        (closedInclusion G.transverse)).hom.app (divisorLogSheaf (genericPair G K) q))
      (CategoryStruct.comp
        (eqToHom (congrArg
          (fun f => (Scheme.Modules.pushforward f).obj (divisorLogSheaf (genericPair G K) q))
          (genericDivisorProjection_inclusion G K)))
        ((Scheme.Modules.pushforwardComp (closedInclusion (genericPair G K).transverse)
          (genericProjection G K)).inv.app (divisorLogSheaf (genericPair G K) q))))

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Pullback on actual closed-divisor sections, including the boundary ideals. -/
def genericN (q : Nat) : LinearMap (RingHom.id R) (NS G U.val q) (NSK G K U q) :=
  genericSectionHom G K (N G q) (N (genericPair G K) q) (genericNSheafHom G K q) U

/-- K-linear extension of the actual divisor pullback. -/
def baseChangeN (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (NS G U.val q)) (NSK G K U q) :=
  (genericN G U K q).liftBaseChange K

theorem baseChangeN_tmul (q : Nat) (lam : K) (a : NS G U.val q) :
    baseChangeN G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericN G U K q a) := by
  simp only [baseChangeN, LinearMap.liftBaseChange_tmul, SMul.smul_eq_hSMul]

theorem genericN_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : NS G U.val q) :
    genericN G V K q (restrictNS G h q a) =
      restrictNSK G K h q (genericN G U K q a) := by
  change (genericNSheafHom G K q).val.app (op V.val)
      ((N G q).val.map (homOfLE h).op a) =
    (N (genericPair G K) q).val.map (homOfLE (genericOpen_mono G K h)).op
      ((genericNSheafHom G K q).val.app (op U.val) a)
  exact PresheafOfModules.naturality_apply (genericNSheafHom G K q).val (homOfLE h).op a

/-- The divisor restriction square extends K-linearly to tensor sections. -/
theorem baseChangeN_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (x : TensorProduct R K (NS G U.val q)) :
    baseChangeN G V K q ((restrictNS G h q).baseChange K x) =
      restrictNSK G K h q (baseChangeN G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeN_tmul, baseChangeN_tmul,
      map_smul, genericN_restrict]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end Projective.CommonResidue.GeometricSNC

/-!
Bounded-pole pullback uses the prescribed PoleSheaf definition and the existing Cartier
pullback and successor maps. It introduces no alternative pole transition.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The adjoint of the accepted reciprocal Cartier-twist pullback. -/
def genericCartierTwistSheafHom (s : Nat) :
    Quiver.Hom (cartierTwist (pairTwistData G) s)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj
        (cartierTwist (pairTwistData (genericPair G K)) s)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv _ _
    (cartierTwist_pullback (genericProjection G K) (pairTwistData G)
      (effectiveCartierData_flatPullback (pairTwistData G) (genericProjection G K)).property s).hom

/-- The actual successor map commutes with the actual generic Cartier pullback. -/
theorem genericCartierTwistSheafHom_succ (s : Nat) :
    CategoryStruct.comp (cartierTwistSucc (pairTwistData G) s)
      (genericCartierTwistSheafHom G K (s + 1)) =
    CategoryStruct.comp (genericCartierTwistSheafHom G K s)
      ((Scheme.Modules.pushforward (genericProjection G K)).map
        (cartierTwistSucc (pairTwistData (genericPair G K)) s)) := by
  exact (Scheme.Modules.pullbackPushforwardAdjunction
    (genericProjection G K)).homEquiv_naturality_left_square
    (cartierTwistSucc (pairTwistData G) s)
    (cartierTwist_pullback (genericProjection G K) (pairTwistData G)
      (effectiveCartierData_flatPullback (pairTwistData G) (genericProjection G K)).property
      (s + 1)).hom
    (cartierTwist_pullback (genericProjection G K) (pairTwistData G)
      (effectiveCartierData_flatPullback (pairTwistData G) (genericProjection G K)).property
      s).hom
    (cartierTwistSucc (pairTwistData (genericPair G K)) s)
    (cartierTwistSucc_flatPullback (genericProjection G K) (pairTwistData G) s)

/-- The Cartier-twisted sheaf map to the actual generic fibre. -/
def genericPoleSheafHom (q s : Nat) :
    Quiver.Hom (PoleSheaf G q s)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj
        (PoleSheaf (genericPair G K) q s)) :=
  sheafTensorPushforward (genericProjection G K) (genericMSheafHom G K q)
    (genericCartierTwistSheafHom G K s)

/-- Pole pullback commutes with tensoring the shared Cartier successor. -/
private theorem genericPoleSheafHom_succ (q s : Nat) :
    CategoryStruct.comp
      (sheafTensorMap (CategoryStruct.id (M G q)) (cartierTwistSucc (pairTwistData G) s))
      (genericPoleSheafHom G K q (s + 1)) =
    CategoryStruct.comp (genericPoleSheafHom G K q s)
      ((Scheme.Modules.pushforward (genericProjection G K)).map
        (sheafTensorMap (CategoryStruct.id (M (genericPair G K) q))
          (cartierTwistSucc (pairTwistData (genericPair G K)) s))) := by
  dsimp only [genericPoleSheafHom]
  rw [<- sheafTensorPushforward_natural_source, <- sheafTensorPushforward_natural_target]
  simp only [Category.id_comp,
    (Scheme.Modules.pushforward (genericProjection G K)).map_id (M (genericPair G K) q),
    Category.comp_id,
    genericCartierTwistSheafHom_succ]

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Pull back a logarithmic form tensored with its reciprocal Cartier symbol. -/
def genericPole (q s : Nat) :
    LinearMap (RingHom.id R) (PS G U.val q s) (PSK G K U q s) :=
  genericSectionHom G K (PoleSheaf G q s) (PoleSheaf (genericPair G K) q s)
    (genericPoleSheafHom G K q s) U

/-- K-linear extension of the actual bounded-pole pullback. -/
def baseChangePole (q s : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (PS G U.val q s)) (PSK G K U q s) :=
  (genericPole G U K q s).liftBaseChange K

theorem baseChangePole_tmul (q s : Nat) (lam : K) (a : PS G U.val q s) :
    baseChangePole G U K q s (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericPole G U K q s a) := by
  simp only [baseChangePole, LinearMap.liftBaseChange_tmul, SMul.smul_eq_hSMul]

theorem genericPole_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q s : Nat) (a : PS G U.val q s) :
    genericPole G V K q s (restrictPS G h q s a) =
      restrictPSK G K h q s (genericPole G U K q s a) := by
  change (genericPoleSheafHom G K q s).val.app (op V.val)
      ((PoleSheaf G q s).val.map (homOfLE h).op a) =
    (PoleSheaf (genericPair G K) q s).val.map (homOfLE (genericOpen_mono G K h)).op
      ((genericPoleSheafHom G K q s).val.app (op U.val) a)
  exact PresheafOfModules.naturality_apply (genericPoleSheafHom G K q s).val (homOfLE h).op a

/-- The bounded-pole restriction square extends K-linearly. -/
theorem baseChangePole_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q s : Nat) (x : TensorProduct R K (PS G U.val q s)) :
    baseChangePole G V K q s ((restrictPS G h q s).baseChange K x) =
      restrictPSK G K h q s (baseChangePole G U K q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only
      [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangePole_tmul, baseChangePole_tmul,
      map_smul, genericPole_restrict]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The generic pole cocone uses the accepted Cartier successor at every stage. -/
private def genericECocone (q : Nat) : Limits.Cocone (poleDiagram G q) :=
  Limits.Cocone.mk
    ((Scheme.Modules.pushforward (genericProjection G K)).obj (E (genericPair G K) q))
    (NatTrans.ofSequence
      (fun s => CategoryStruct.comp (genericPoleSheafHom G K q s)
        ((Scheme.Modules.pushforward (genericProjection G K)).map
          (poleToESheaf (genericPair G K) q s)))
      (by
        intro s
        let P := Scheme.Modules.pushforward (genericProjection G K)
        let u := genericPoleSheafHom G K q s
        let v := genericPoleSheafHom G K q (s + 1)
        let r := poleTransition G q s
        let rK := poleTransition (genericPair G K) q s
        let j := poleToESheaf (genericPair G K) q s
        let j' := poleToESheaf (genericPair G K) q (s + 1)
        have hr : r ≫ v = u ≫ P.map rK := genericPoleSheafHom_succ G K q s
        have hj : rK ≫ j' = j := by
          apply Scheme.Modules.hom_ext
          intro W
          ext x
          exact poleToE_succ (genericPair G K) W q s x
        have he : r ≫ (v ≫ P.map j') = (u ≫ P.map j) ≫ 𝟙 _ := by
          calc
            r ≫ (v ≫ P.map j') = (r ≫ v) ≫ P.map j' := (Category.assoc _ _ _).symm
            _ = (u ≫ P.map rK) ≫ P.map j' :=
              congrArg (fun f => f ≫ P.map j') hr
            _ = u ≫ P.map (rK ≫ j') :=
              (Category.assoc _ _ _).trans
                (congrArg (fun f => u ≫ f) (P.map_comp rK j').symm)
            _ = u ≫ P.map j := congrArg (fun f => u ≫ P.map f) hj
            _ = (u ≫ P.map j) ≫ 𝟙 _ := (Category.comp_id _).symm
        simpa only [poleDiagram, Functor.ofSequence_map_homOfLE_succ,
          Functor.const_obj_map] using he))

/-- The meromorphic pullback is the map out of the specified pole colimit. -/
private def genericESheafHom (q : Nat) :
    Quiver.Hom (E G q)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj (E (genericPair G K) q)) :=
  Limits.colimit.desc (poleDiagram G q) (genericECocone G K q)

private theorem genericESheafHom_pole (q s : Nat) :
    CategoryStruct.comp (poleToESheaf G q s) (genericESheafHom G K q) =
      CategoryStruct.comp (genericPoleSheafHom G K q s)
        ((Scheme.Modules.pushforward (genericProjection G K)).map
          (poleToESheaf (genericPair G K) q s)) := by
  apply Limits.colimit.ι_desc

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The actual colimit pullback evaluated on an integral affine open. -/
def genericE (q : Nat) :
    LinearMap (RingHom.id R) (ES G U.val q) (ESK G K U q) :=
  genericSectionHom G K (E G q) (E (genericPair G K) q) (genericESheafHom G K q) U

/-- Extension of scalars of the actual meromorphic pullback. -/
def baseChangeE (q : Nat) :
    LinearMap (RingHom.id K) (TensorProduct R K (ES G U.val q)) (ESK G K U q) :=
  (genericE G U K q).liftBaseChange K

theorem baseChangeE_tmul (q : Nat) (lam : K) (a : ES G U.val q) :
    baseChangeE G U K q (TensorProduct.tmul R lam a) =
      SMul.smul lam (genericE G U K q a) := by
  simp only [baseChangeE, LinearMap.liftBaseChange_tmul, SMul.smul_eq_hSMul]

theorem generic_poleToE (q s : Nat) (a : PS G U.val q s) :
    genericE G U K q (poleToE G U.val q s a) =
      poleToEK G U K q s (genericPole G U K q s a) := by
  exact congrArg
    (fun f : Quiver.Hom (PoleSheaf G q s)
        ((Scheme.Modules.pushforward (genericProjection G K)).obj (E (genericPair G K) q)) =>
      f.val.app (op U.val) a) (genericESheafHom_pole G K q s)

theorem genericE_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : ES G U.val q) :
    genericE G V K q (restrictES G h q a) =
      restrictESK G K h q (genericE G U K q a) :=
  genericSectionHom_restrict G K (E G q) (E (genericPair G K) q)
    (genericESheafHom G K q) h a

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

theorem dMK_d (q : Nat) (a : MSK G K U q) :
    dMK G U K (q + 1) (dMK G U K q a) = 0 :=
  dM_sq (genericPair G K) (genericOpen G K U).val q a

theorem dLK_d (q : Nat) (a : LSK G K U q) :
    dLK G U K (q + 1) (dLK G U K q a) = 0 :=
  dL_sq (genericPair G K) (genericOpen G K U).val q a

theorem dEK_d (q : Nat) (a : ESK G K U q) :
    dEK G U K (q + 1) (dEK G U K q a) = 0 :=
  dE_sq (genericPair G K) (genericOpen G K U).val q a

theorem dNK_d (q : Nat) (a : NSK G K U q) :
    dNK G U K (q + 1) (dNK G U K q a) = 0 :=
  dN_sq (genericPair G K) (genericOpen G K U).val q a

theorem dMK_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : MSK G K U q) :
    restrictMSK G K h (q + 1) (dMK G U K q a) =
      dMK G V K q (restrictMSK G K h q a) :=
  dM_restrict_open (genericPair G K) (genericOpen_mono G K h) q a

theorem dLK_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : LSK G K U q) :
    restrictLSK G K h (q + 1) (dLK G U K q a) =
      dLK G V K q (restrictLSK G K h q a) :=
  dL_restrict_open (genericPair G K) (genericOpen_mono G K h) q a

theorem dEK_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : ESK G K U q) :
    restrictESK G K h (q + 1) (dEK G U K q a) =
      dEK G V K q (restrictESK G K h q a) :=
  dE_restrict_open (genericPair G K) (genericOpen_mono G K h) q a

theorem dNK_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : NSK G K U q) :
    restrictNSK G K h (q + 1) (dNK G U K q a) =
      dNK G V K q (restrictNSK G K h q a) :=
  dN_restrict_open (genericPair G K) (genericOpen_mono G K h) q a

theorem residueK_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (a : LSK G K U (q + 1)) :
    resK G V K q (restrictLSK G K h (q + 1) a) =
      restrictNSK G K h q (resK G U K q a) :=
  residue_restrict (genericPair G K) (genericOpen G K U) (genericOpen G K V)
    (genericOpen_mono G K h) q a

theorem residueK_d (q : Nat) (a : LSK G K U (q + 1)) :
    resK G U K (q + 1) (dLK G U K (q + 1) a) =
      -dNK G U K q (resK G U K q a) :=
  residue_d (genericPair G K) (genericOpen G K U) q a

theorem residueK_d_zero (a : LSK G K U 0) :
    resK G U K 0 (dLK G U K 0 a) = 0 :=
  residue_d_zero (genericPair G K) (genericOpen G K U) a

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

theorem poleToEK_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (q s : Nat) (a : PSK G K U q s) :
    restrictESK G K h q (poleToEK G U K q s a) =
      poleToEK G V K q s (restrictPSK G K h q s a) :=
  poleToE_restrict (genericPair G K) (genericOpen G K U) (genericOpen G K V)
    (genericOpen_mono G K h) q s a

theorem dEK_mem_log (U : G.X.affineOpens) (q : Nat) (a : ESK G K U q)
    (ha : Membership.mem (LinearMap.range (logToEK G U K q)) a) :
    Membership.mem (LinearMap.range (logToEK G U K (q + 1))) (dEK G U K q a) :=
  dE_mem_log (genericPair G K) (genericOpen G K U).val q a ha

theorem restrictESK_mem_log {U V : G.X.affineOpens} (h : V.val <= U.val)
    (q : Nat) (a : ESK G K U q)
    (ha : Membership.mem (LinearMap.range (logToEK G U K q)) a) :
    Membership.mem (LinearMap.range (logToEK G V K q)) (restrictESK G K h q a) := by
  obtain ⟨x, rfl⟩ := ha
  refine Exists.intro (restrictLSK G K h q x) ?_
  exact (logToE_natural (genericPair G K) (genericOpen_mono G K h) q x).symm

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

theorem logToEK_d
    {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K]
    (U : G.X.affineOpens) (q : Nat) (x : LSK G K U q) :
    dEK G U K q (logToEK G U K q x) =
      logToEK G U K (q + 1) (dLK G U K q x) :=
  dE_logToE (genericPair G K) (genericOpen G K U).val q x

theorem logToEK_restrict
    {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n)
    (K : Type) [Field K] [Algebra R K]
    [IsDomain R] [IsFractionRing R K]
    (U V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (x : LSK G K U q) :
    restrictESK G K h q (logToEK G U K q x) =
      logToEK G V K q (restrictLSK G K h q x) :=
  logToE_natural (genericPair G K) (genericOpen_mono G K h) q x

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

/- The following ASCII macros refer to the pinned names containing Gamma. -/
macro "bcSpecGamma" "(" r:ident ":=" A:term ")" : term => do
  unless r.getId == `R do Lean.Macro.throwErrorAt r "expected the ring parameter R"
  `(AlgebraicGeometry.moduleSpecΓFunctor (R := $A))
macro "bcSpecIso" : term =>
  pure (Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso"))
macro "bcFromTilde" : term =>
  pure (Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.Modules "fromTilde\u0393"))
macro "bcSpecInvNaturality" : term =>
  pure (Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso_inv_naturality"))

open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens)

private def affineBaseSectionsFunctor : Functor G.X.Modules (ModuleCat R) :=
  Functor.comp (baseLinear G.toBase)
    (Functor.comp (TopCat.Sheaf.forget _ _) ((evaluation _ _).obj (op U.val)))

private def affineSpecBaseSectionsFunctor : Functor G.X.Modules (ModuleCat R) :=
  Functor.comp (Scheme.Modules.restrictFunctor U.property.fromSpec)
    (Functor.comp (bcSpecGamma (R := CommRingCat.of (AffineSections G.X U)))
      (ModuleCat.restrictScalars (baseOn (beta G) U)))

private def affineRestrictionTopREquiv (F : G.X.Modules) :
    LinearEquiv (RingHom.id R) ((affineSpecBaseSectionsFunctor G U).obj F)
      (Sec G F U.val) where
  __ := (affineRestrictionTopEquiv U F).toEquiv
  map_add' := (affineRestrictionTopEquiv U F).map_add
  map_smul' r x := by
    change affineRestrictionTopEquiv U F (SMul.smul (baseOn (beta G) U r) x) =
      SMul.smul (baseOn (beta G) U r) (affineRestrictionTopEquiv U F x)
    exact (affineRestrictionTopEquiv U F).map_smul (baseOn (beta G) U r) x

private def affineSectionFunctorIso :
    Iso (affineSpecBaseSectionsFunctor G U) (affineBaseSectionsFunctor G U) :=
  NatIso.ofComponents (fun F => (affineRestrictionTopREquiv G U F).toModuleIso)
    (by
      intro F H f
      ext x
      change affineRestrictionTopEquiv U H
          (((Scheme.Modules.restrictFunctor U.property.fromSpec).map f).val.app (op Top.top) x) =
        f.val.app (op U.val) (affineRestrictionTopEquiv U F x)
      simp only [affineRestrictionTopEquiv_apply]
      exact (PresheafOfModules.naturality_apply f.val
        (eqToHom (affineFromSpec_image_eq U).symm).op _).symm)

/-- The counit identifies the restricted pole diagram with a tilde diagram. -/
private def affinePoleTildeDiagramIso (q : Nat) :
    Iso
      (Functor.comp
        (Functor.comp
          (Functor.comp (poleDiagram G q) (Scheme.Modules.restrictFunctor U.property.fromSpec))
          (bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))))
        (tilde.functor (CommRingCat.of (AffineSections G.X U))))
      (Functor.comp (poleDiagram G q) (Scheme.Modules.restrictFunctor U.property.fromSpec)) := by
  let D := Functor.comp (poleDiagram G q) (Scheme.Modules.restrictFunctor U.property.fromSpec)
  let e : Quiver.Hom _ _ := Functor.whiskerLeft D (tilde.adjunction).counit
  letI (s : Nat) : IsIso (e.app s) := by
    change IsIso (bcFromTilde ((PoleSheaf G q s).restrict U.property.fromSpec))
    infer_instance
  letI : IsIso e := NatIso.isIso_of_isIso_app e
  exact asIso e

private def affinePoleGamma_isColimit (q : Nat) :
    Limits.IsColimit
      ((bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))).mapCocone
        ((Scheme.Modules.restrictFunctor U.property.fromSpec).mapCocone
          (Limits.colimit.cocone (poleDiagram G q)))) := by
  let D := Functor.comp (poleDiagram G q) (Scheme.Modules.restrictFunctor U.property.fromSpec)
  let C := (Scheme.Modules.restrictFunctor U.property.fromSpec).mapCocone
    (Limits.colimit.cocone (poleDiagram G q))
  letI (s : Nat) : (D.obj s).IsQuasicoherent := by
    change ((PoleSheaf G q s).restrict U.property.fromSpec).IsQuasicoherent
    infer_instance
  letI : C.pt.IsQuasicoherent := by
    change ((E G q).restrict U.property.fromSpec).IsQuasicoherent
    infer_instance
  letI : Limits.PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor U.property.fromSpec) :=
    (Scheme.Modules.restrictAdjunction U.property.fromSpec).leftAdjoint_preservesColimits
  exact affineQuasicoherentSections_isColimit (CommRingCat.of (AffineSections G.X U)) D C
    (Limits.isColimitOfPreserves (Scheme.Modules.restrictFunctor U.property.fromSpec)
      (Limits.colimit.isColimit (poleDiagram G q)))

private def affinePoleSections_isColimit (q : Nat) :
    Limits.IsColimit
      ((affineBaseSectionsFunctor G U).mapCocone (Limits.colimit.cocone (poleDiagram G q))) := by
  let F := ModuleCat.restrictScalars (baseOn (beta G) U)
  letI : Limits.PreservesColimitsOfSize.{0, 0} F :=
    (ModuleCat.restrictCoextendScalarsAdj (baseOn (beta G) U)).leftAdjoint_preservesColimits
  have h : Limits.IsColimit
      ((affineSpecBaseSectionsFunctor G U).mapCocone
        (Limits.colimit.cocone (poleDiagram G q))) :=
    Limits.isColimitOfPreserves F (affinePoleGamma_isColimit G U q)
  exact Limits.IsColimit.mapCoconeEquiv (affineSectionFunctorIso G U) h

/-- Sections on an affine open preserve precisely the specified pole colimit. -/
theorem affineE_sections_colimit (q : Nat) :
    let step : forall s : Nat,
        Quiver.Hom (PS G U.val q s) (PS G U.val q (s + 1)) :=
      fun s => (((baseLinear G.toBase).map
        (sheafTensorMap (CategoryStruct.id (M G q))
          (cartierTwistSucc (pairTwistData G) s))).hom.app (op U.val))
    let c : forall s : Nat, Quiver.Hom (PS G U.val q s) (ES G U.val q) :=
      fun s => ModuleCat.ofHom (X := PS G U.val q s) (Y := ES G U.val q)
        (poleToE G U.val q s)
    And
      (forall s : Nat, CategoryStruct.comp (step s) (c (s + 1)) = c s)
      (forall (W : ModuleCat.{0} R)
          (f : forall s : Nat, Quiver.Hom (PS G U.val q s) W),
        (forall s : Nat, CategoryStruct.comp (step s) (f (s + 1)) = f s) ->
        ExistsUnique (fun g : Quiver.Hom (ES G U.val q) W =>
          forall s : Nat, CategoryStruct.comp (c s) g = f s)) := by
  dsimp only
  constructor
  next =>
    intro s
    ext x
    exact poleToE_succ G U.val q s x
  next =>
    intro W f hf
    let C : Limits.Cocone (Functor.comp (poleDiagram G q) (affineBaseSectionsFunctor G U)) :=
      Limits.Cocone.mk W (NatTrans.ofSequence f (by
        intro s
        simp only [Functor.comp_map, poleDiagram, Functor.ofSequence_map_homOfLE_succ,
          Functor.const_obj_map, poleTransition, affineBaseSectionsFunctor, Functor.comp_obj]
        change (((baseLinear G.toBase).map
          (sheafTensorMap (CategoryStruct.id (M G q))
            (cartierTwistSucc (pairTwistData G) s))).hom.app (op U.val)) ≫ f (s + 1) =
          f s ≫ 𝟙 W
        exact (hf s).trans (Category.comp_id (f s)).symm))
    let h := affinePoleSections_isColimit G U q
    refine ExistsUnique.intro (h.desc C) ?_ ?_
    next =>
      intro s
      exact h.fac C s
    next =>
      intro g hg
      exact h.uniq C g hg

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

theorem meromorphic_above_dimension : Subsingleton (ESK G K U (n + 1)) :=
  meromorphic_sections_above_dimension (genericPair G K) (genericOpen G K U)

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

open Projective.GeometricCohomology

private def bcTildePushforwardTopIso (A B : CommRingCat.{0}) (phi : Quiver.Hom A B) :
    Iso (Functor.comp (Scheme.Modules.pushforward (Spec.map phi)) (bcSpecGamma (R := A)))
      (Functor.comp (bcSpecGamma (R := B)) (ModuleCat.restrictScalars phi.hom)) :=
  affineTildePushforwardTopIso A B phi

private def bcTildePullbackIso (A B : CommRingCat.{0}) (phi : Quiver.Hom A B)
    (F : ModuleCat.{0} A) :
    Iso ((Scheme.Modules.pullback (Spec.map phi)).obj (tilde F))
      (tilde ((ModuleCat.extendScalars phi.hom).obj F)) :=
  affineTildePullbackIso A B phi F

private theorem bcTildePullbackIso_unit (A B : CommRingCat.{0}) (phi : Quiver.Hom A B)
    (F : ModuleCat.{0} A) (x : F) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map phi)).homEquiv _ _
      (bcTildePullbackIso A B phi F).hom).val.app (op Top.top) ((tilde.isoTop F).hom x) =
      (tilde.isoTop ((ModuleCat.extendScalars phi.hom).obj F)).hom
        ((ModuleCat.extendRestrictScalarsAdj phi.hom).unit.app F x) :=
  affineTildePullbackIso_unit A B phi F x

private def bcTildeAlgebraPullbackIso (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (F : ModuleCat.{0} A) :
    Iso ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (tilde (R := CommRingCat.of A) F))
      (tilde (R := CommRingCat.of B) (ModuleCat.of B (TensorProduct A B F))) :=
  affineTildeAlgebraPullbackIso A B F

private theorem bcTildeAlgebraPullbackIso_unit (A B : Type)
    [CommRing A] [CommRing B] [Algebra A B] (F : ModuleCat.{0} A) (x : F) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))).homEquiv _ _
      (bcTildeAlgebraPullbackIso A B F).hom).val.app (op Top.top)
        ((tilde.isoTop (R := CommRingCat.of A) F).hom x) =
      (tilde.isoTop (R := CommRingCat.of B) (ModuleCat.of B (TensorProduct A B F))).hom
        (TensorProduct.tmul A (1 : B) x) :=
  affineTildeAlgebraPullbackIso_unit A B F x

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private local instance genericRingAsSourceAlgebra :
    Algebra (AffineSections G.X U)
      (AffineSections (genericPair G K).X (genericOpen G K U)) :=
  (genericOpenFunctionMap G K U).toRingHom.toAlgebra

private local instance genericRingSourceTower :
    IsScalarTower R (AffineSections G.X U)
      (AffineSections (genericPair G K).X (genericOpen G K U)) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact ((genericOpenFunctionMap G K U).commutes r).symm)

private def genericRingReorderEquiv :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (AffineSections (genericPair G K).X (genericOpen G K U))
      (TensorProduct R (AffineSections G.X U) K) where
  __ := ((genericOpenTensorAlgEquiv G K U).trans
    (Algebra.TensorProduct.comm R K (AffineSections G.X U))).toEquiv
  map_add' := ((genericOpenTensorAlgEquiv G K U).trans
    (Algebra.TensorProduct.comm R K (AffineSections G.X U))).map_add
  map_smul' a x := by
    change (Algebra.TensorProduct.comm R K (AffineSections G.X U))
        (genericOpenTensorAlgEquiv G K U (genericOpenFunctionMap G K U a * x)) = _
    rw [map_mul, genericOpenTensorAlgEquiv_function, map_mul]
    simp only [Algebra.TensorProduct.comm_tmul, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply, one_mul]
    rfl

private theorem genericRingReorderEquiv_scalar (k : K) :
    genericRingReorderEquiv G U K
      (baseOn (beta (genericPair G K)) (genericOpen G K U) k) =
        TensorProduct.tmul R (1 : AffineSections G.X U) k := by
  change (Algebra.TensorProduct.comm R K (AffineSections G.X U))
    (genericOpenTensorAlgEquiv G K U _) = _
  rw [genericOpenTensorAlgEquiv_scalar, Algebra.TensorProduct.comm_tmul]

/-- Reassociate the actual affine pushout, retaining the R-module structures. -/
private def genericTensorReassociate (F : ModuleCat.{0} (AffineSections G.X U)) :
    LinearEquiv (RingHom.id R)
      (TensorProduct R K ((ModuleCat.restrictScalars (baseOn (beta G) U)).obj F))
      (TensorProduct (AffineSections G.X U)
        (AffineSections (genericPair G K).X (genericOpen G K U)) F) := by
  let F0 := (ModuleCat.restrictScalars (baseOn (beta G) U)).obj F
  letI : IsScalarTower R (AffineSections G.X U) F0 :=
    IsScalarTower.of_compHom R (AffineSections G.X U) F
  exact (TensorProduct.comm R K F0).trans
    (((TensorProduct.AlgebraTensorModule.cancelBaseChange R (AffineSections G.X U)
      (AffineSections G.X U) F0 K).symm.restrictScalars R).trans
      (((genericRingReorderEquiv G U K).symm.lTensor F0).restrictScalars R |>.trans
        ((TensorProduct.comm (AffineSections G.X U) F0
          (AffineSections (genericPair G K).X (genericOpen G K U))).restrictScalars R)))

private theorem genericTensorReassociate_tmul (F : ModuleCat.{0} (AffineSections G.X U))
    (k : K) (x : F) :
    genericTensorReassociate G U K F (TensorProduct.tmul R k x) =
      TensorProduct.tmul (AffineSections G.X U)
        (baseOn (beta (genericPair G K)) (genericOpen G K U) k) x := by
  simp only [genericTensorReassociate, LinearEquiv.trans_apply,
    TensorProduct.comm_tmul, LinearEquiv.restrictScalars_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.lTensor_tmul]
  change TensorProduct.tmul (AffineSections G.X U)
      ((genericRingReorderEquiv G U K).symm (TensorProduct.tmul R 1 k)) x = _
  congr 1
  apply (genericRingReorderEquiv G U K).injective
  rw [LinearEquiv.apply_symm_apply, genericRingReorderEquiv_scalar]

private theorem genericFromSpec_square :
    CategoryStruct.comp
      (Spec.map (CommRingCat.ofHom (genericOpenFunctionMap G K U).toRingHom))
      U.property.fromSpec =
    CategoryStruct.comp (genericOpen G K U).property.fromSpec (genericProjection G K) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec (genericProjection G K) U.property
    (genericOpen G K U).property le_rfl
  change Spec.map ((genericProjection G K).appLE U.val
    ((genericProjection G K) ⁻¹ᵁ U.val) le_rfl) ≫ _ = _ at h
  rw [Scheme.Hom.appLE_eq_app] at h
  exact h

private def genericPullbackAffineIso (F : G.X.Modules) :
    Iso (((Scheme.Modules.pullback (genericProjection G K)).obj F).restrict
      (genericOpen G K U).property.fromSpec)
      ((Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (genericOpenFunctionMap G K U).toRingHom))).obj
          (F.restrict U.property.fromSpec)) :=
  affinePullbackRestrictionIso (genericProjection G K)
    U.property.fromSpec (genericOpen G K U).property.fromSpec
    (Spec.map (CommRingCat.ofHom (genericOpenFunctionMap G K U).toRingHom))
    (genericFromSpec_square G U K) F

private def genericPullbackAffineModelIso (F : G.X.Modules) [F.IsQuasicoherent] :
    Iso (((Scheme.Modules.pullback (genericProjection G K)).obj F).restrict
      (genericOpen G K U).property.fromSpec)
      (tilde (R := CommRingCat.of
        (AffineSections (genericPair G K).X (genericOpen G K U)))
        (ModuleCat.of (AffineSections (genericPair G K).X (genericOpen G K U))
          (TensorProduct (AffineSections G.X U)
            (AffineSections (genericPair G K).X (genericOpen G K U))
            ((bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))).obj
              (F.restrict U.property.fromSpec))))) :=
  @affineTensorPullbackModelIso G.X (genericPair G K).X (genericProjection G K)
    U (genericOpen G K U) (genericRingAsSourceAlgebra G U K)
    (genericFromSpec_square G U K) F inferInstance

end Projective.CommonResidue.GeometricSNC

-- The later affine section models use this same source-ring algebra and scalar tower.
attribute [local instance]
  Projective.CommonResidue.GeometricSNC.genericRingAsSourceAlgebra
  Projective.CommonResidue.GeometricSNC.genericRingSourceTower


namespace Projective.CommonResidue.GeometricSNC

open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private def genericRawSection (F : G.X.Modules) :
    LinearMap (RingHom.id R) (Sec G F U.val)
      (Sec (genericPair G K) ((Scheme.Modules.pullback (genericProjection G K)).obj F)
        (genericOpen G K U).val) :=
  genericSectionHom G K F ((Scheme.Modules.pullback (genericProjection G K)).obj F)
    ((Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).unit.app F) U

private def genericPullbackModelTopIso (F : G.X.Modules) [F.IsQuasicoherent] :
    Iso
      (ModuleCat.of (AffineSections (genericPair G K).X (genericOpen G K U))
        (TensorProduct (AffineSections G.X U)
          (AffineSections (genericPair G K).X (genericOpen G K U))
          ((bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))).obj
            (F.restrict U.property.fromSpec))))
      ((bcSpecGamma (R := CommRingCat.of
        (AffineSections (genericPair G K).X (genericOpen G K U)))).obj
        (((Scheme.Modules.pullback (genericProjection G K)).obj F).restrict
          (genericOpen G K U).property.fromSpec)) :=
  @affineTensorPullbackTopIso G.X (genericPair G K).X (genericProjection G K)
    U (genericOpen G K U) (genericRingAsSourceAlgebra G U K)
    (genericFromSpec_square G U K) F inferInstance

private def genericPullbackSectionEquiv (F : G.X.Modules) [F.IsQuasicoherent] :
    Equiv (TensorProduct R K (Sec G F U.val))
      (Sec (genericPair G K) ((Scheme.Modules.pullback (genericProjection G K)).obj F)
        (genericOpen G K U).val) :=
  Equiv.trans
    (((affineRestrictionTopREquiv G U F).symm.baseChange R K _ _).toEquiv)
    (Equiv.trans
      ((genericTensorReassociate G U K
        ((bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))).obj
          (F.restrict U.property.fromSpec))).toEquiv)
      (Equiv.trans (genericPullbackModelTopIso G U K F).toLinearEquiv.toEquiv
        (affineRestrictionTopEquiv (genericOpen G K U)
          ((Scheme.Modules.pullback (genericProjection G K)).obj F)).toEquiv))

private theorem genericPullbackSectionEquiv_add (F : G.X.Modules) [F.IsQuasicoherent]
    (x y : TensorProduct R K (Sec G F U.val)) :
    genericPullbackSectionEquiv G U K F (x + y) =
      genericPullbackSectionEquiv G U K F x + genericPullbackSectionEquiv G U K F y := by
  simp only [genericPullbackSectionEquiv, Equiv.trans_apply,
    LinearEquiv.coe_toEquiv, LinearEquiv.map_add]
  exact (affineRestrictionTopEquiv (genericOpen G K U)
    ((Scheme.Modules.pullback (genericProjection G K)).obj F)).map_add _ _

/-- Normalization of the affine pullback model at the adjunction unit. -/
private theorem genericPullbackModelTopIso_unit (F : G.X.Modules) [F.IsQuasicoherent]
    (a : Sec G F U.val) :
    affineRestrictionTopEquiv (genericOpen G K U)
      ((Scheme.Modules.pullback (genericProjection G K)).obj F)
      ((genericPullbackModelTopIso G U K F).hom
        (TensorProduct.tmul (AffineSections G.X U) 1
          ((affineRestrictionTopEquiv U F).symm a))) = genericRawSection G U K F a := by
  let g := genericProjection G K
  let V := genericOpen G K U
  let P := (Scheme.Modules.pullback g).obj F
  have h := @affineTensorPullbackTopIso_unit G.X (genericPair G K).X g U V
    (genericRingAsSourceAlgebra G U K) (genericFromSpec_square G U K)
    F inferInstance (show V.val ≤ g ⁻¹ᵁ U.val from le_rfl) a
  have hi : (homOfLE (show V.val ≤ g ⁻¹ᵁ U.val from le_rfl)).op =
      𝟙 (op V.val) := Subsingleton.elim _ _
  have hr : P.presheaf.map
      (homOfLE (show V.val ≤ g ⁻¹ᵁ U.val from le_rfl)).op
      (genericRawSection G U K F a) = genericRawSection G U K F a :=
    (congrArg (fun f : op V.val ⟶ op V.val =>
      P.presheaf.map f (genericRawSection G U K F a)) hi).trans
      (ConcreteCategory.congr_hom (P.presheaf.map_id (op V.val)) _)
  exact h.trans hr

private theorem genericPullbackSectionEquiv_tmul (F : G.X.Modules) [F.IsQuasicoherent]
    (k : K) (a : Sec G F U.val) :
    genericPullbackSectionEquiv G U K F (TensorProduct.tmul R k a) =
      SMul.smul k (genericRawSection G U K F a) := by
  unfold genericPullbackSectionEquiv
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.baseChange_tmul]
  change affineRestrictionTopEquiv (genericOpen G K U)
    ((Scheme.Modules.pullback (genericProjection G K)).obj F)
      ((genericPullbackModelTopIso G U K F).hom
        (genericTensorReassociate G U K
          ((bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))).obj
            (F.restrict U.property.fromSpec))
          (TensorProduct.tmul R k ((affineRestrictionTopEquiv U F).symm a)))) = _
  have ht := genericTensorReassociate_tmul G U K
    ((bcSpecGamma (R := CommRingCat.of (AffineSections G.X U))).obj
      (F.restrict U.property.fromSpec)) k ((affineRestrictionTopEquiv U F).symm a)
  refine (congrArg (fun z => affineRestrictionTopEquiv (genericOpen G K U)
    ((Scheme.Modules.pullback (genericProjection G K)).obj F)
      ((genericPullbackModelTopIso G U K F).hom z)) ht).trans ?_
  rw [show TensorProduct.tmul (AffineSections G.X U)
      (baseOn (beta (genericPair G K)) (genericOpen G K U) k)
      ((affineRestrictionTopEquiv U F).symm a) =
      SMul.smul (baseOn (beta (genericPair G K)) (genericOpen G K U) k)
        (TensorProduct.tmul (AffineSections G.X U) 1
          ((affineRestrictionTopEquiv U F).symm a)) by
    simp only [SMul.smul_eq_hSMul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  simp only [SMul.smul_eq_hSMul, map_smul]
  exact (congrArg
    (fun z : ((Scheme.Modules.pullback (genericProjection G K)).obj F).val.obj
        (op (genericOpen G K U).val) =>
      (baseOn (beta (genericPair G K)) (genericOpen G K U) k) • z)
    (genericPullbackModelTopIso_unit G U K F a)).trans
      (baseLinear_smul (genericPair G K).toBase
        ((Scheme.Modules.pullback (genericProjection G K)).obj F)
        (genericOpen G K U).val k (genericRawSection G U K F a)).symm

private theorem genericRawSection_baseChange_bijective (F : G.X.Modules) [F.IsQuasicoherent] :
    Function.Bijective ((genericRawSection G U K F).liftBaseChange K) := by
  have h : ((genericRawSection G U K F).liftBaseChange K :
      TensorProduct R K (Sec G F U.val) -> _) =
      (genericPullbackSectionEquiv G U K F : TensorProduct R K (Sec G F U.val) -> _) := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
        simp only [LinearMap.liftBaseChange_tmul, genericPullbackSectionEquiv_tmul,
          SMul.smul_eq_hSMul]
    | add x y hx hy =>
        rw [map_add, genericPullbackSectionEquiv_add, hx, hy]
  rw [h]
  exact (genericPullbackSectionEquiv G U K F).bijective

private def genericMPullbackIso (q : Nat) :
    Iso ((Scheme.Modules.pullback (genericProjection G K)).obj (M G q))
      (M (genericPair G K) q) := by
  exact omegaLog_fractionFieldBaseChange G.toBase (pairLogBoundary G) K q

private def genericLPullbackIso (q : Nat) :
    Iso ((Scheme.Modules.pullback (genericProjection G K)).obj (L G q))
      (L (genericPair G K) q) := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let f := ((Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv
    (L G q) (L (genericPair G K) q)).symm (genericLSheafHom G K q)
  letI : IsIso f := omegaLogScalarBaseChange_targetBoundary_isIso
    G.toBase (pairAugmentedBoundary G) K (pairAugmentedBoundary (genericPair G K))
    (genericAugmentedBoundary_eq G K) id (HEq.refl _)
    (pairAugmentedBoundary_generic_component G K) q
  exact asIso f

private theorem genericMPullbackIso_adjoint (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv _ _
      (genericMPullbackIso G K q).hom = genericMSheafHom G K q := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact omegaLogBaseChangeHom_adjoint_scalar G.toBase (pairLogBoundary G) K q

private theorem genericLPullbackIso_adjoint (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv _ _
      (genericLPullbackIso G K q).hom = genericLSheafHom G K q := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv
    (L G q) (L (genericPair G K) q)).apply_symm_apply (genericLSheafHom G K q)

/-- Every affine section comparison is the extension of the actual adjunction map. -/
theorem baseChangeM_bijective (q : Nat) : Function.Bijective (baseChangeM G U K q) := by
  let e := genericMPullbackIso G K q
  let eSec := (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
    (op (genericOpen G K U).val)).hom
  have he : Function.Bijective eSec := ConcreteCategory.bijective_of_isIso
    (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
      (op (genericOpen G K U).val))
  have h : baseChangeM G U K q =
      eSec.comp ((genericRawSection G U K (M G q)).liftBaseChange K) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    rw [baseChangeM_tmul, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    exact congrArg (fun f => f.val.app (op U.val) a) (genericMPullbackIso_adjoint G K q).symm
  rw [h]
  exact he.comp (genericRawSection_baseChange_bijective G U K (M G q))

theorem baseChangeL_bijective (q : Nat) : Function.Bijective (baseChangeL G U K q) := by
  let e := genericLPullbackIso G K q
  let eSec := (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
    (op (genericOpen G K U).val)).hom
  have he : Function.Bijective eSec := ConcreteCategory.bijective_of_isIso
    (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
      (op (genericOpen G K U).val))
  have h : baseChangeL G U K q =
      eSec.comp ((genericRawSection G U K (L G q)).liftBaseChange K) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    rw [baseChangeL_tmul, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    exact congrArg (fun f => f.val.app (op U.val) a) (genericLPullbackIso_adjoint G K q).symm
  rw [h]
  exact he.comp (genericRawSection_baseChange_bijective G U K (L G q))

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

macro "bcPresColimitHom" : term =>
  pure (Lean.mkIdent (Lean.Name.str `CategoryTheory "\u03b9_preservesColimitIso_hom"))
macro "bcNatColimitHom" : term =>
  pure (Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.HasColimit "\u03b9_isoOfNatIso_hom"))

open Projective.GeometricCohomology

private def bcTensorIso {X : Scheme} {F F' H H' : X.Modules}
    (e : Iso F F') (f : Iso H H') : Iso (sheafTensor F H) (sheafTensor F' H') where
  hom := sheafTensorMap e.hom f.hom
  inv := sheafTensorMap e.inv f.inv
  hom_inv_id := by rw [<- sheafTensorMap_comp, e.hom_inv_id, f.hom_inv_id, sheafTensorMap_id]
  inv_hom_id := by rw [<- sheafTensorMap_comp, e.inv_hom_id, f.inv_hom_id, sheafTensorMap_id]

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private def genericPolePullbackIso (q s : Nat) :
    Iso ((Scheme.Modules.pullback (genericProjection G K)).obj (PoleSheaf G q s))
      (PoleSheaf (genericPair G K) q s) :=
  Iso.trans (sheafTensorPullbackIso (genericProjection G K)
    (M G q) (cartierTwist (pairTwistData G) s))
    (bcTensorIso (genericMPullbackIso G K q)
      (cartierTwist_pullback (genericProjection G K) (pairTwistData G)
        (effectiveCartierData_flatPullback (pairTwistData G) (genericProjection G K)).property s))

private theorem genericPolePullbackIso_adjoint (q s : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv _ _
      (genericPolePullbackIso G K q s).hom = genericPoleSheafHom G K q s := by
  unfold genericPolePullbackIso
  rw [Iso.trans_hom]
  change (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv _ _
    (CategoryStruct.comp (sheafTensorPullbackHom (genericProjection G K) _ _)
      (sheafTensorMap (genericMPullbackIso G K q).hom _)) = _
  rw [homEquiv_sheafTensorPullbackHom_comp, genericMPullbackIso_adjoint]
  rfl

private def genericPolePullbackDiagramIso (q : Nat) :
    Iso (Functor.comp (poleDiagram G q) (Scheme.Modules.pullback (genericProjection G K)))
      (poleDiagram (genericPair G K) q) := by
  let a : Functor.comp (poleDiagram G q) (Scheme.Modules.pullback (genericProjection G K)) ⟶
      poleDiagram (genericPair G K) q :=
    NatTrans.ofSequence (fun s => (genericPolePullbackIso G K q s).hom) (by
    intro s
    simp only [Functor.comp_map, poleDiagram, Functor.ofSequence_map_homOfLE_succ]
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv
      (PoleSheaf G q s) (PoleSheaf (genericPair G K) q (s + 1))).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    exact (congrArg (fun f => poleTransition G q s ≫ f)
      (genericPolePullbackIso_adjoint G K q (s + 1))).trans
        ((genericPoleSheafHom_succ G K q s).trans
          (congrArg (fun f => f ≫
            (Scheme.Modules.pushforward (genericProjection G K)).map
              (poleTransition (genericPair G K) q s))
            (genericPolePullbackIso_adjoint G K q s).symm)))
  letI (s : Nat) : IsIso (a.app s) := inferInstanceAs (IsIso (genericPolePullbackIso G K q s).hom)
  letI : IsIso a := NatIso.isIso_of_isIso_app a
  exact asIso a

private def genericEPullbackIso (q : Nat) :
    Iso ((Scheme.Modules.pullback (genericProjection G K)).obj (E G q))
      (E (genericPair G K) q) :=
  Iso.trans
    (preservesColimitIso (Scheme.Modules.pullback (genericProjection G K)) (poleDiagram G q))
    (Limits.HasColimit.isoOfNatIso (genericPolePullbackDiagramIso G K q))

private theorem genericEPullbackIso_pole (q s : Nat) :
    CategoryStruct.comp
      ((Scheme.Modules.pullback (genericProjection G K)).map (poleToESheaf G q s))
      (genericEPullbackIso G K q).hom =
      CategoryStruct.comp (genericPolePullbackIso G K q s).hom
        (poleToESheaf (genericPair G K) q s) := by
  simp only [genericEPullbackIso, Iso.trans_hom, <- Category.assoc,
    poleToESheaf, id_eq, bcPresColimitHom, bcNatColimitHom,
    genericPolePullbackDiagramIso, NatTrans.ofSequence_app, asIso_hom]

private theorem genericEPullbackIso_adjoint (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv _ _
      (genericEPullbackIso G K q).hom = genericESheafHom G K q := by
  apply Limits.colimit.hom_ext
  intro s
  change CategoryStruct.comp (poleToESheaf G q s) _ =
    CategoryStruct.comp (poleToESheaf G q s) _
  rw [genericESheafHom_pole, <- Adjunction.homEquiv_naturality_left,
    genericEPullbackIso_pole, Adjunction.homEquiv_naturality_right,
    genericPolePullbackIso_adjoint]

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

theorem baseChangePole_bijective (q s : Nat) : Function.Bijective (baseChangePole G U K q s) := by
  let e := genericPolePullbackIso G K q s
  let eSec := (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
    (op (genericOpen G K U).val)).hom
  have he : Function.Bijective eSec := ConcreteCategory.bijective_of_isIso
    (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
      (op (genericOpen G K U).val))
  have h : baseChangePole G U K q s =
      eSec.comp ((genericRawSection G U K (PoleSheaf G q s)).liftBaseChange K) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    rw [baseChangePole_tmul, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    exact congrArg (fun f => f.val.app (op U.val) a)
      (genericPolePullbackIso_adjoint G K q s).symm
  rw [h]
  exact he.comp (genericRawSection_baseChange_bijective G U K (PoleSheaf G q s))

theorem baseChangeE_bijective (q : Nat) : Function.Bijective (baseChangeE G U K q) := by
  let e := genericEPullbackIso G K q
  let eSec := (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
    (op (genericOpen G K U).val)).hom
  have he : Function.Bijective eSec := ConcreteCategory.bijective_of_isIso
    (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
      (op (genericOpen G K U).val))
  have h : baseChangeE G U K q =
      eSec.comp ((genericRawSection G U K (E G q)).liftBaseChange K) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    rw [baseChangeE_tmul, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    exact congrArg (fun f => f.val.app (op U.val) a) (genericEPullbackIso_adjoint G K q).symm
  rw [h]
  exact he.comp (genericRawSection_baseChange_bijective G U K (E G q))


-- Generic word restrictions also use adapted opens that need not be preimages of integral opens.
private local instance bcWordTargetAlgebra (V : (genericPair G K).X.affineOpens) :
    Algebra K (AffineSections (genericPair G K).X V) :=
  (baseOn (beta (genericPair G K)) V).toAlgebra

section GenericDifferentialWords

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private def bcBoundary (b : Bool) : LabelledCartierBoundary G.X :=
  if b then pairAugmentedBoundary G else pairLogBoundary G

private def bcForms (b : Bool) (q : Nat) : G.X.Modules :=
  omegaLog G.toBase (bcBoundary G b) q

private def bcDifferential (b : Bool) (W : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (Sec G (bcForms G b q) W)
      (Sec G (bcForms G b (q + 1)) W) := by
  cases b with
  | false => exact dM G W q
  | true => exact dL G W q

private def bcLocalI {U : G.X.affineOpens} (C : AdaptedChartOn G U) : Bool -> Type
  | false => Fin C.r
  | true => Option (Fin C.r)

private def bcLocalY {U : G.X.affineOpens} (C : AdaptedChartOn G U)
    (b : Bool) : bcLocalI G C b -> AffineSections G.X U := by
  cases b with
  | false => exact C.y
  | true => exact LogResidueOne.boundary (AffineSections G.X U) C.y C.t

private def bcLabel {U : G.X.affineOpens} (C : AdaptedChartOn G U)
    (b : Bool) : bcLocalI G C b -> (bcBoundary G b).J := by
  cases b with
  | false => exact fun i => C.labels i
  | true => exact Option.map C.labels

private theorem bcLabel_injective {U : G.X.affineOpens} (C : AdaptedChartOn G U)
    (b : Bool) : Function.Injective (bcLabel G C b) := by
  cases b with
  | false => exact C.labels.injective
  | true =>
    change Function.Injective (Option.map C.labels)
    exact Option.map_injective C.labels.injective

private theorem bcLocalY_ideal {U : G.X.affineOpens} (C : AdaptedChartOn G U)
    (b : Bool) (i : bcLocalI G C b) :
    ((bcBoundary G b).component (bcLabel G C b i)).val.ideal U =
      Ideal.span {bcLocalY G C b i} := by
  cases b with
  | false => exact C.boundaryIdeal i
  | true =>
    cases i with
    | none => exact C.transverseIdeal
    | some i => exact C.boundaryIdeal i

private theorem bcLocalY_omitted {U : G.X.affineOpens} (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J)
    (hj : Not (Membership.mem (Set.range (bcLabel G C b)) j)) :
    ((bcBoundary G b).component j).val.ideal U = Top.top := by
  cases b with
  | false => exact C.omittedIdeal j hj
  | true =>
    cases j with
    | none => exact False.elim (hj (Exists.intro none rfl))
    | some j =>
      apply C.omittedIdeal j
      intro h
      obtain ⟨i, hi⟩ := h
      exact hj (Exists.intro (some i) (congrArg some hi))

private theorem bcBoundaryEquation_regular {U : G.X.affineOpens}
    (C : AdaptedChartOn G U) (i : Fin C.r) :
    Function.Injective (fun a : AffineSections G.X U => C.y i * a) := by
  let phi := evalTwoHom (baseOn (beta G) U) C.y
  letI := phi.toAlgebra
  haveI : Algebra.Smooth (MvPolynomial (Fin C.r) R) (AffineSections G.X U) :=
    C.ambientSmooth
  have hx : IsSMulRegular (MvPolynomial (Fin C.r) R)
      (MvPolynomial.X i : MvPolynomial (Fin C.r) R) :=
    (MvPolynomial.isRegular_X (R := R) (n := i)).left.isSMulRegular
  have h := IsSMulRegular.of_flat (S := AffineSections G.X U) hx
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    phi, RingHom.comp_apply, evalTwoHom, MvPolynomial.map_X, MvPolynomial.eval_X,
    RingHom.id_apply] using h

private theorem bcLocalY_regular {U : G.X.affineOpens} (C : AdaptedChartOn G U)
    (b : Bool) (i : bcLocalI G C b) :
    Function.Injective (fun a : AffineSections G.X U => bcLocalY G C b i * a) := by
  cases b with
  | false => exact bcBoundaryEquation_regular G C i
  | true =>
    cases i with
    | none => exact C.transverseRegular
    | some i => exact bcBoundaryEquation_regular G C i

private def bcCotangentSection (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) :
    LinearMap (RingHom.id (AffineSections G.X U))
      (LogCotangent R (AffineSections G.X U) (bcLocalY G C b))
      ((logCotangentSheaf G.toBase (bcBoundary G b)).val.obj (op U.val)) := by
  cases b with
  | false => exact logCotangentSection G U C
  | true => exact augmentedLogCotangentSection G U C

private def bcChartMap (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat) :
    LinearMap (RingHom.id R)
      (LogForms R (AffineSections G.X U) (bcLocalY G C b) q)
      (Sec G (bcForms G b q) U.val) := by
  cases b with
  | false => exact chartMMap G U C q
  | true =>
    exact (chartLMap G U C q).comp
      ((augmentedLogFormsEquiv G U C q).toLinearMap.restrictScalars R)

private theorem bcChartMap_bijective (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat) : Function.Bijective (bcChartMap G U C b q) := by
  cases b with
  | false => exact chartMMap_bijective G U C q
  | true =>
    exact (chartLMap_bijective G U C q).comp
      (augmentedLogFormsEquiv G U C q).bijective

private theorem bcChartMap_smul (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat) (a : AffineSections G.X U)
    (w : LogForms R (AffineSections G.X U) (bcLocalY G C b) q) :
    bcChartMap G U C b q (SMul.smul a w) =
      functionSMul G (bcForms G b q) U a (bcChartMap G U C b q w) := by
  cases b with
  | false => exact chartMMap_smul G U C q a w
  | true =>
    change chartLMap G U C q (augmentedLogFormsEquiv G U C q (SMul.smul a w)) = _
    have hs := (augmentedLogFormsEquiv G U C q).map_smul a w
    exact (congrArg (chartLMap G U C q) hs).trans
      (chartLMap_smul G U C q a (augmentedLogFormsEquiv G U C q w))

private theorem bcChartMap_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat)
    (w : LogForms R (AffineSections G.X U) (bcLocalY G C b) q) :
    bcDifferential G b U.val q (bcChartMap G U C b q w) =
      bcChartMap G U C b (q + 1)
        (Intrinsic.dP R (AffineSections G.X U) (bcLocalY G C b) q w) := by
  cases b with
  | false => exact chartM_d G U C q w
  | true =>
    change dL G U.val q (chartLMap G U C q (augmentedLogFormsEquiv G U C q w)) = _
    have h0 := chartL_d G U C q (augmentedLogFormsEquiv G U C q w)
    have h1 := congrArg (chartLMap G U C (q + 1)) (augmentedLogFormsEquiv_d G U C q w)
    exact h0.trans h1

private theorem bcChartMap_wedge (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat)
    (v : Fin q -> LogCotangent R (AffineSections G.X U) (bcLocalY G C b)) :
    bcChartMap G U C b q (wedgeFin q v) =
      sheafExteriorSection (logCotangentSheaf G.toBase (bcBoundary G b)) q
        (op U.val) (fun i => bcCotangentSection G U C b (v i)) := by
  cases b with
  | false => exact chartMMap_wedge G U C q v
  | true => exact chartLMap_augmented_wedge G U C q v

private theorem bcCotangentSection_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (a : AffineSections G.X U) :
    bcCotangentSection G U C b (LogCotangent.d R (AffineSections G.X U)
      (bcLocalY G C b) a) = logCotangentD G.toBase (bcBoundary G b) (op U.val) a := by
  cases b with
  | false => exact logCotangentSection_d G U C a
  | true => exact augmentedLogCotangentSection_d G U C a

private def bcCoordinateFrame (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (i : bcLocalI G C b) : LogFrame (bcBoundary G b) U.val where
  label := Finite.equivFin (bcBoundary G b).J (bcLabel G C b i)
  domain := U
  equation := bcLocalY G C b i
  ideal := by simpa only [Equiv.symm_apply_apply] using bcLocalY_ideal G C b i
  regular := bcLocalY_regular G C b i
  contains := le_rfl

private theorem bcCoordinateFrame_value (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (b : Bool) (i : bcLocalI G C b) :
    (bcCoordinateFrame G U C b i).value = bcLocalY G C b i := by
  simp only [bcCoordinateFrame, LogFrame.value, homOfLE_refl, op_id]
  exact ConcreteCategory.congr_hom (G.X.presheaf.map_id (op U.val)) (bcLocalY G C b i)

private theorem bcCotangentSection_dlog (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (i : bcLocalI G C b) :
    bcCotangentSection G U C b (LogCotangent.dlog R (AffineSections G.X U)
      (bcLocalY G C b) i) =
      logCotangentDlog G.toBase (bcBoundary G b) (op U.val)
        (bcCoordinateFrame G U C b i) := by
  cases b with
  | false =>
    exact logCotangentSection_dlog G U C i
  | true =>
    cases i with
    | none =>
      exact augmentedLogCotangentSection_dlog_none G U C
    | some i =>
      let m := logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl)
      have h0 := augmentedLogCotangentSection_dlog_some G U C i
      have h1 := congrArg (m.val.app (op U.val)) (logCotangentSection_dlog G U C i)
      have h2 := logCotangentMapLabels_dlog G.toBase (pairLogBoundary G)
        (pairAugmentedBoundary G) Option.some (fun _ => rfl) (op U.val)
          (adaptedLogFrame G U C i)
      have h3 := logCotangentDlog_congr G.toBase (pairAugmentedBoundary G)
        ((adaptedLogFrame G U C i).mapLabels (pairLogBoundary G) (pairAugmentedBoundary G)
          Option.some (fun _ => rfl)) (bcCoordinateFrame G U C true (some i))
          (by
            change (Finite.equivFin (Option G.J))
              (some ((Finite.equivFin G.J).symm ((Finite.equivFin G.J) (C.labels i)))) =
                (Finite.equivFin (Option G.J)) (some (C.labels i))
            exact congrArg (fun j => (Finite.equivFin (Option G.J)) (some j))
              ((Finite.equivFin G.J).symm_apply_apply (C.labels i))) rfl
      exact h0.trans (h1.trans (h2.trans h3))

private def bcFullEquation (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) : AffineSections G.X U := by
  classical
  exact if h : Membership.mem (Set.range (bcLabel G C b)) j then
    bcLocalY G C b h.choose else 1

private theorem bcFullEquation_ideal (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) :
    ((bcBoundary G b).component j).val.ideal U = Ideal.span {bcFullEquation G U C b j} := by
  classical
  by_cases h : Membership.mem (Set.range (bcLabel G C b)) j
  next =>
    rw [bcFullEquation, dite_eq_left h]
    exact (congrArg (fun j => ((bcBoundary G b).component j).val.ideal U)
      h.choose_spec).symm.trans (bcLocalY_ideal G C b h.choose)
  next => rw [bcFullEquation, dite_eq_right h, bcLocalY_omitted G C b j h,
    Ideal.span_singleton_one]

private theorem bcFullEquation_regular (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) :
    Function.Injective (fun a : AffineSections G.X U => bcFullEquation G U C b j * a) := by
  classical
  by_cases h : Membership.mem (Set.range (bcLabel G C b)) j
  next => simpa only [bcFullEquation, dite_eq_left h] using bcLocalY_regular G C b h.choose
  next => intro a a' haa; simpa only [bcFullEquation, dite_eq_right h, one_mul] using haa

private def bcFullFrame (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) : LogFrame (bcBoundary G b) U.val where
  label := Finite.equivFin (bcBoundary G b).J j
  domain := U
  equation := bcFullEquation G U C b j
  ideal := by simpa only [Equiv.symm_apply_apply] using bcFullEquation_ideal G U C b j
  regular := bcFullEquation_regular G U C b j
  contains := le_rfl

private theorem bcFullFrame_value (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) :
    (bcFullFrame G U C b j).value = bcFullEquation G U C b j := by
  simp only [bcFullFrame, LogFrame.value, homOfLE_refl, op_id]
  exact ConcreteCategory.congr_hom (G.X.presheaf.map_id (op U.val)) (bcFullEquation G U C b j)

private def bcFullSymbol (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) :
    LogCotangent R (AffineSections G.X U) (bcLocalY G C b) := by
  classical
  exact if h : Membership.mem (Set.range (bcLabel G C b)) j then
    LogCotangent.dlog R (AffineSections G.X U) (bcLocalY G C b) h.choose else 0

private theorem bcFullSymbol_section (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (j : (bcBoundary G b).J) :
    bcCotangentSection G U C b (bcFullSymbol G U C b j) =
      logCotangentDlog G.toBase (bcBoundary G b) (op U.val) (bcFullFrame G U C b j) := by
  classical
  by_cases h : Membership.mem (Set.range (bcLabel G C b)) j
  next =>
    rw [bcFullSymbol, dite_eq_left h, bcCotangentSection_dlog]
    apply logCotangentDlog_congr
    next => exact congrArg (Finite.equivFin (bcBoundary G b).J) h.choose_spec
    next => simp only [bcCoordinateFrame_value, bcFullFrame_value, bcFullEquation, dite_eq_left h]
  next =>
    rw [bcFullSymbol, dite_eq_right h, map_zero]
    have he : (bcFullFrame G U C b j).value = 1 := by
      rw [bcFullFrame_value, bcFullEquation, dite_eq_right h]
    have hd := (logCotangentDerivation G.toBase (bcBoundary G b)).boundary
      (op U.val) (bcFullFrame G U C b j)
    change (bcFullFrame G U C b j).value •
      logCotangentDlog G.toBase (bcBoundary G b) (op U.val) (bcFullFrame G U C b j) =
      logCotangentD G.toBase (bcBoundary G b) (op U.val)
        (bcFullFrame G U C b j).value at hd
    rw [he, one_smul] at hd
    exact (hd.trans ((logCotangentDerivation G.toBase (bcBoundary G b)).ordinary.d_one
      (op U.val))).symm

private theorem bcRegularGeneratorsAssociated {A : Type} [CommRing A] (a b : A)
    (hb : Function.Injective (fun x : A => b * x))
    (h : Ideal.span {a} = Ideal.span {b}) : exists u : Units A, a = u.val * b := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
    (Eq.mp (congrArg (fun I : Ideal A => Membership.mem I a) h)
      (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp
    (Eq.mp (congrArg (fun I : Ideal A => Membership.mem I b) h.symm)
      (Ideal.subset_span (Set.mem_singleton b)))
  have hcd : c * d = 1 := hb (by
    change b * (c * d) = b * 1
    rw [<- mul_assoc, <- hc, <- hd, mul_one])
  exact Exists.intro
    { val := c, inv := d, val_inv := hcd, inv_val := (mul_comm d c).trans hcd }
    (hc.trans (mul_comm b c))

private theorem bcFrameRatio_exists (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (f : LogFrame (bcBoundary G b) U.val) :
    exists u : Units (AffineSections G.X U), f.value = u.val *
      bcFullEquation G U C b ((Finite.equivFin (bcBoundary G b).J).symm f.label) := by
  apply bcRegularGeneratorsAssociated _ _ (bcFullEquation_regular G U C b _)
  rw [<- bcFullEquation_ideal]
  symm
  rw [<- ((bcBoundary G b).component
      ((Finite.equivFin (bcBoundary G b).J).symm f.label)).val.map_ideal
      (U := U) (V := f.domain) f.contains,
    f.ideal, Ideal.map_span, Set.image_singleton]
  rfl

private def bcFrameRatio (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (f : LogFrame (bcBoundary G b) U.val) : Units (AffineSections G.X U) :=
  (bcFrameRatio_exists G U C b f).choose

private def bcFrameSlot (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (f : LogFrame (bcBoundary G b) U.val) :
    LogCotangent R (AffineSections G.X U) (bcLocalY G C b) :=
  bcFullSymbol G U C b ((Finite.equivFin (bcBoundary G b).J).symm f.label) +
    SMul.smul (Inv.inv (bcFrameRatio G U C b f)).val
      (LogCotangent.d R (AffineSections G.X U) (bcLocalY G C b)
        (bcFrameRatio G U C b f).val)

private theorem bcFrameSlot_section (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (f : LogFrame (bcBoundary G b) U.val) :
    bcCotangentSection G U C b (bcFrameSlot G U C b f) =
      logCotangentDlog G.toBase (bcBoundary G b) (op U.val) f := by
  let j := (Finite.equivFin (bcBoundary G b).J).symm f.label
  let u := bcFrameRatio G U C b f
  let e := bcCotangentSection G U C b
  have hsum := e.map_add (bcFullSymbol G U C b j)
    (SMul.smul (Inv.inv u).val (LogCotangent.d R (AffineSections G.X U) (bcLocalY G C b) u.val))
  have hsmul := e.map_smul (Inv.inv u).val
    (LogCotangent.d R (AffineSections G.X U) (bcLocalY G C b) u.val)
  have hscalar := hsmul.trans
    (congrArg (fun z : (logCotangentSheaf G.toBase (bcBoundary G b)).val.obj (op U.val) =>
      (Inv.inv u).val • z) (bcCotangentSection_d G U C b u.val))
  have hmap := hsum.trans (congrArg₂ (fun x y => x + y)
    (bcFullSymbol_section G U C b j) hscalar)
  have he : f.value = u.val * (bcFullFrame G U C b j).value :=
    (bcFrameRatio_exists G U C b f).choose_spec.trans
      (congrArg (fun z => u.val * z) (bcFullFrame_value G U C b j).symm)
  have hu := (logCotangentDerivation G.toBase (bcBoundary G b)).unitChange
    (op U.val) f (bcFullFrame G U C b j)
      (Equiv.apply_symm_apply _ f.label).symm u he
  exact hmap.trans hu.symm

private theorem bcFrameSlot_closed (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (f : LogFrame (bcBoundary G b) U.val) :
    IntrinsicClosed R (AffineSections G.X U) (bcLocalY G C b) (bcFrameSlot G U C b f) := by
  apply intrinsicClosed_add
  next =>
    classical
    unfold bcFullSymbol
    split
    next => exact intrinsicClosed_generator R (AffineSections G.X U) (bcLocalY G C b) (.inr _)
    next => intro q a; simp only [map_zero, LinearMap.zero_apply, neg_zero]
  next => exact intrinsicClosed_unit R (AffineSections G.X U) (bcLocalY G C b) _

private def bcSlot (b : Bool) (W : G.X.Opens) :
    Sum (G.X.presheaf.obj (op W)) (LogFrame (bcBoundary G b) W) ->
      (logCotangentSheaf G.toBase (bcBoundary G b)).val.obj (op W)
  | .inl a => logCotangentD G.toBase (bcBoundary G b) (op W) a
  | .inr f => logCotangentDlog G.toBase (bcBoundary G b) (op W) f

private def bcWord (b : Bool) (W : G.X.Opens) (q : Nat)
    (a : G.X.presheaf.obj (op W))
    (v : Fin q -> Sum (G.X.presheaf.obj (op W)) (LogFrame (bcBoundary G b) W)) :
    Sec G (bcForms G b q) W := by
  letI := ((bcForms G b q).val.obj (op W)).isModule
  exact show (bcForms G b q).val.obj (op W) from
    SMul.smul a (sheafExteriorSection
      (logCotangentSheaf G.toBase (bcBoundary G b)) q (op W) (fun i => bcSlot G b W (v i)))

private def bcLocalSlot (U : G.X.affineOpens) (C : AdaptedChartOn G U) (b : Bool) :
    Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val) ->
      LogCotangent R (AffineSections G.X U) (bcLocalY G C b)
  | .inl a => LogCotangent.d R (AffineSections G.X U) (bcLocalY G C b) a
  | .inr f => bcFrameSlot G U C b f

private theorem bcLocalSlot_section (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (v : Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val)) :
    bcCotangentSection G U C b (bcLocalSlot G U C b v) = bcSlot G b U.val v := by
  cases v with
  | inl a => exact bcCotangentSection_d G U C b a
  | inr f => exact bcFrameSlot_section G U C b f

private theorem bcLocalSlot_closed (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (v : Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val)) :
    IntrinsicClosed R (AffineSections G.X U) (bcLocalY G C b) (bcLocalSlot G U C b v) := by
  cases v with
  | inl a => exact intrinsicClosed_generator R (AffineSections G.X U) (bcLocalY G C b) (.inl a)
  | inr f => exact bcFrameSlot_closed G U C b f

private theorem bcWord_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val)) :
    bcChartMap G U C b q (SMul.smul a (wedgeFin q (fun i => bcLocalSlot G U C b (v i)))) =
      bcWord G b U.val q a v := by
  rw [bcChartMap_smul, bcChartMap_wedge]
  simp only [bcWord, bcLocalSlot_section, functionSMul]

private theorem bcDifferential_word (b : Bool) (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val)) :
    bcDifferential G b U.val q (bcWord G b U.val q a v) =
      bcWord G b U.val (q + 1) 1 (Fin.cons (Sum.inl a) v) := by
  let v0 : Fin q → LogCotangent R (AffineSections G.X U) (bcLocalY G C b) :=
    fun i => bcLocalSlot G U C b (v i)
  let va : Fin (q + 1) → Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val) :=
    Fin.cons (Sum.inl a) v
  let w0 := SMul.smul a (wedgeFin q v0)
  have h0 := congrArg (bcDifferential G b U.val q) (bcWord_chart G U C b q a v).symm
  have h1 := bcChartMap_d G U C b q w0
  have h2 := congrArg (bcChartMap G U C b (q + 1))
    (dP_weighted_wedgeFin_closed R (AffineSections G.X U) (bcLocalY G C b) q a v0
      (fun i => bcLocalSlot_closed G U C b (v i)))
  have hs : Fin.cons (LogCotangent.d R (AffineSections G.X U) (bcLocalY G C b) a) v0 =
      (fun (i : Fin (q + 1)) => bcLocalSlot G U C b (va i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hw := (wedgeFin_cons R (AffineSections G.X U) (bcLocalY G C b) q
    (LogCotangent.d R (AffineSections G.X U) (bcLocalY G C b) a) v0).trans
      (congrArg (wedgeFin (q + 1)) hs)
  have h3 := congrArg (bcChartMap G U C b (q + 1))
    (hw.trans (one_smul (AffineSections G.X U) _).symm)
  exact h0.trans (h1.trans (h2.trans (h3.trans
    (bcWord_chart G U C b (q + 1) 1 (Fin.cons (Sum.inl a) v)))))

private theorem bcChartMap_generator (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (b : Bool) (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (bcLocalI G C b)) :
    bcChartMap G U C b q
      (weightedLogWedge R (AffineSections G.X U) (bcLocalY G C b) q a v) =
      bcWord G b U.val q a
        (fun i => Sum.map id (bcCoordinateFrame G U C b) (v i)) := by
  let v0 := fun i => logDifferentialGenerator R (AffineSections G.X U) (bcLocalY G C b) (v i)
  have h0 := bcChartMap_smul G U C b q a (wedgeFin q v0)
  have h1 := bcChartMap_wedge G U C b q v0
  have hs : (fun i => bcCotangentSection G U C b (v0 i)) =
      (fun i => bcSlot G b U.val (Sum.map id (bcCoordinateFrame G U C b) (v i))) := by
    funext i
    dsimp only [v0]
    cases v i with
    | inl c => exact bcCotangentSection_d G U C b c
    | inr j => exact bcCotangentSection_dlog G U C b j
  have h2 := congrArg (sheafExteriorSection
    (logCotangentSheaf G.toBase (bcBoundary G b)) q (op U.val)) hs
  exact h0.trans (congrArg (functionSMul G (bcForms G b q) U a) (h1.trans h2))

private theorem bcDifferential_restrict {W Z : G.X.Opens} (h : Z <= W)
    (b : Bool) (q : Nat) (a : Sec G (bcForms G b q) W) :
    sectionRestrict G (bcForms G b (q + 1)) h (bcDifferential G b W q a) =
      bcDifferential G b Z q (sectionRestrict G (bcForms G b q) h a) := by
  cases b with
  | false => exact dM_restrict_open G h q a
  | true => exact dL_restrict_open G h q a

end GenericDifferentialWords

section GenericWordPullback

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private def bcGenericLabels (b : Bool) : (bcBoundary G b).J ->
    (bcBoundary (genericPair G K) b).J := by
  cases b <;> exact id

private theorem bcGenericBoundary_component (b : Bool) (j : (bcBoundary G b).J) :
    ((bcBoundary (genericPair G K) b).component (bcGenericLabels G K b j)).val =
      ((bcBoundary G b).component j).val.comap (genericProjection G K) := by
  cases b with
  | false => exact pairLogBoundary_generic_component G K j
  | true => exact pairAugmentedBoundary_generic_component G K j

private def bcGenericSheafHom (b : Bool) (q : Nat) :
    Quiver.Hom (bcForms G b q)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj
        (bcForms (genericPair G K) b q)) :=
  omegaLogScalarPushforwardTo G.toBase (bcBoundary G b) (genericProjection G K)
    (genericPair G K).toBase (generic_base_square G K)
    (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
    (bcGenericBoundary_component G K b) q

private def bcGeneric (b : Bool) (U : G.X.affineOpens) (q : Nat) :
    LinearMap (RingHom.id R) (Sec G (bcForms G b q) U.val)
      (Sec (genericPair G K) (bcForms (genericPair G K) b q) (genericOpen G K U).val) :=
  genericSectionHom G K _ _ (bcGenericSheafHom G K b q) U

private def bcPullSlot (b : Bool) (U : G.X.affineOpens)
    (V : (genericPair G K).X.affineOpens) (h : V.val <= (genericOpen G K U).val) :
    Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val) ->
      Sum (AffineSections (genericPair G K).X V)
        (LogFrame (bcBoundary (genericPair G K) b) V.val)
  | .inl a => .inl ((genericProjection G K).appLE U.val V.val h a)
  | .inr f => .inr (f.pullbackTo G.toBase (bcBoundary G b) (genericProjection G K)
      (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
      (bcGenericBoundary_component G K b) V h)

private theorem bcGeneric_word (b : Bool) (U : G.X.affineOpens)
    (V : (genericPair G K).X.affineOpens) (h : V.val <= (genericOpen G K U).val)
    (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (LogFrame (bcBoundary G b) U.val)) :
    sectionRestrict (genericPair G K) (bcForms (genericPair G K) b q) h
      (bcGeneric G K b U q (bcWord G b U.val q a v)) =
      bcWord (genericPair G K) b V.val q
        ((genericProjection G K).appLE U.val V.val h a)
        (fun i => bcPullSlot G K b U V h (v i)) := by
  let Q := logCotangentSheaf G.toBase (bcBoundary G b)
  let QK := logCotangentSheaf (genericPair G K).toBase (bcBoundary (genericPair G K) b)
  let phi := bcGenericSheafHom G K b q
  let cot := logCotangentScalarPushforwardTo G.toBase (bcBoundary G b)
    (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
    (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
    (bcGenericBoundary_component G K b)
  let w := sheafExteriorSection Q q (op U.val) (fun i => bcSlot G b U.val (v i))
  let rr := (bcForms (genericPair G K) b q).val.map (homOfLE h).op
  have hs : phi.val.app (op U.val) (a • w) =
      (genericProjection G K).app U.val a •
        (show (bcForms (genericPair G K) b q).val.obj (op (genericOpen G K U).val) from
          phi.val.app (op U.val) w) :=
    (phi.val.app (op U.val)).hom.map_smul a w
  have hr := (bcForms (genericPair G K) b q).val.map_smul (homOfLE h).op
    ((genericProjection G K).app U.val a) (phi.val.app (op U.val) w)
  have hp := sheafExteriorPushforward_section (genericProjection G K) cot q (op U.val)
    (fun i => bcSlot G b U.val (v i))
  have hrestrict := sheafExteriorSection_restrict QK q (homOfLE h).op
    (fun i => cot.val.app (op U.val) (bcSlot G b U.val (v i)))
  have hslots : (fun i => QK.val.map (homOfLE h).op
        (cot.val.app (op U.val) (bcSlot G b U.val (v i)))) =
      (fun i => bcSlot (genericPair G K) b V.val (bcPullSlot G K b U V h (v i))) := by
    funext i
    cases v i with
    | inl c =>
      have hd := logCotangentScalarPushforwardTo_d G.toBase (bcBoundary G b)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
        (bcGenericBoundary_component G K b) (op U.val) c
      exact (congrArg (QK.val.map (homOfLE h).op) hd).trans
        ((logCotangentDerivation (genericPair G K).toBase
          (bcBoundary (genericPair G K) b)).ordinary.d_map (homOfLE h).op _).symm
    | inr f =>
      exact logCotangentScalarPushforwardTo_dlog_affine G.toBase (bcBoundary G b)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
        (bcGenericBoundary_component G K b) (op U.val) f V h
  have hw := (congrArg rr hp).trans
    (hrestrict.trans (congrArg (sheafExteriorSection QK q (op V.val)) hslots))
  exact (congrArg rr hs).trans (hr.trans
    (congrArg (fun z : (bcForms (genericPair G K) b q).val.obj (op V.val) =>
      (genericProjection G K).appLE U.val V.val h a • z) hw))

private theorem bcGeneric_restrict (b : Bool) {U V : G.X.affineOpens}
    (h : V.val <= U.val) (q : Nat) (a : Sec G (bcForms G b q) U.val) :
    bcGeneric G K b V q (sectionRestrict G (bcForms G b q) h a) =
      sectionRestrict (genericPair G K) (bcForms (genericPair G K) b q)
        (genericOpen_mono G K h) (bcGeneric G K b U q a) :=
  genericSectionHom_restrict G K _ _ (bcGenericSheafHom G K b q) h a

private theorem genericAdaptedSections_ext (H : (genericPair G K).X.Modules)
    (U : G.X.affineOpens)
    (a b : Sec (genericPair G K) H (genericOpen G K U).val)
    (h : forall c : AdaptedAffineChart G, forall hc : c.U.val <= U.val,
      sectionRestrict (genericPair G K) H (genericOpen_mono G K hc) a =
        sectionRestrict (genericPair G K) H (genericOpen_mono G K hc) b) : a = b := by
  classical
  have hloc : forall y : (genericOpen G K U).val,
      exists c : AdaptedAffineChart G,
        And (Membership.mem c.U.val ((genericProjection G K).base y.val))
          (c.U.val <= U.val) := by
    intro y
    obtain ⟨V, hyV, hVU, hC⟩ :=
      exists_adaptedAffine_le G U.val ((genericProjection G K).base y.val) y.property
    exact Exists.intro { U := V, chart := Classical.choice hC } (And.intro hyV hVU)
  choose c hc hsub using hloc
  refine ((baseLinear (genericPair G K).toBase).obj H).eq_of_locally_eq'
    (U := fun y : (genericOpen G K U).val => (genericOpen G K (c y).U).val)
    (genericOpen G K U).val (fun y => homOfLE (genericOpen_mono G K (hsub y))) ?_ a b ?_
  next =>
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr
      (Exists.intro (Subtype.mk y hy) (hc (Subtype.mk y hy)))
  next => intro y; exact h (c y) (hsub y)

-- This local word induction can be slow: all unit-frame contributions are expanded before descent.
private theorem bcGeneric_d_of_chart (b : Bool) (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : Sec G (bcForms G b q) U.val) :
    bcGeneric G K b U (q + 1) (bcDifferential G b U.val q a) =
      bcDifferential (genericPair G K) b (genericOpen G K U).val q
        (bcGeneric G K b U q a) := by
  obtain ⟨w, rfl⟩ := (bcChartMap_bijective G U C b q).2 a
  induction w using logForms_induction R (AffineSections G.X U) (bcLocalY G C b) q with
  | hz => simp only [map_zero]
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v =>
    rw [bcChartMap_generator, bcDifferential_word G b U C]
    apply adaptedSections_ext (genericPair G K) (bcForms (genericPair G K) b (q + 1))
      (genericOpen G K U).val
    intro c hc
    rw [bcGeneric_word, bcDifferential_restrict, bcGeneric_word,
      bcDifferential_word (genericPair G K) b c.U c.chart, map_one]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem bcGeneric_d (b : Bool) (U : G.X.affineOpens)
    (q : Nat) (a : Sec G (bcForms G b q) U.val) :
    bcGeneric G K b U (q + 1) (bcDifferential G b U.val q a) =
      bcDifferential (genericPair G K) b (genericOpen G K U).val q
        (bcGeneric G K b U q a) := by
  apply genericAdaptedSections_ext G K (bcForms (genericPair G K) b (q + 1)) U
  intro c hc
  rw [<- bcGeneric_restrict, bcDifferential_restrict,
    bcDifferential_restrict, <- bcGeneric_restrict]
  exact bcGeneric_d_of_chart G K b c.U c.chart q
    (sectionRestrict G (bcForms G b q) hc a)

end GenericWordPullback

section GenericDifferentialSquares

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Actual pullback commutes with the integral logarithmic differential. -/
theorem genericM_d (q : Nat) (a : MS G U.val q) :
    genericM G U K (q + 1) (dM G U.val q a) =
      dMK G U K q (genericM G U K q a) :=
  bcGeneric_d G K false U q a

/-- Actual pullback commutes with the differential for the augmented boundary. -/
theorem genericL_d (q : Nat) (a : LS G U.val q) :
    genericL G U K (q + 1) (dL G U.val q a) =
      dLK G U K q (genericL G U K q a) :=
  bcGeneric_d G K true U q a

end GenericDifferentialSquares


section GenericNormalForms

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private theorem bcGeneric_regularCotangent :
    CategoryStruct.comp
      (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl))
      (logCotangentScalarPushforwardTo G.toBase (pairAugmentedBoundary G)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (pairAugmentedBoundary (genericPair G K)) id
        (pairAugmentedBoundary_generic_component G K)) =
    CategoryStruct.comp
      (logCotangentScalarPushforwardTo G.toBase (pairLogBoundary G)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (pairLogBoundary (genericPair G K)) id
        (pairLogBoundary_generic_component G K))
      ((Scheme.Modules.pushforward (genericProjection G K)).map
        (logCotangentMapLabels (genericPair G K).toBase (pairLogBoundary (genericPair G K))
          (pairAugmentedBoundary (genericPair G K)) Option.some (fun _ => rfl))) := by
  let m := logCotangentScalarPushforwardTo G.toBase (pairAugmentedBoundary G)
    (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
    (pairAugmentedBoundary (genericPair G K)) id
    (pairAugmentedBoundary_generic_component G K)
  let r := logCotangentMapLabels (genericPair G K).toBase
    (pairLogBoundary (genericPair G K)) (pairAugmentedBoundary (genericPair G K))
    Option.some (fun _ => rfl)
  apply logCotangent_hom_ext G.toBase (pairLogBoundary G)
  next =>
    intro W a
    have h1 := congrArg (fun z => m.val.app W z)
      (logCotangentMapLabels_d G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl) W a)
    have h2 := logCotangentScalarPushforwardTo_d G.toBase (pairAugmentedBoundary G)
      (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
      (pairAugmentedBoundary (genericPair G K)) id
      (pairAugmentedBoundary_generic_component G K) W a
    have h3 := congrArg (fun z => r.val.app
      (op ((TopologicalSpace.Opens.map (genericProjection G K).base).obj W.unop)) z)
      (logCotangentScalarPushforwardTo_d G.toBase (pairLogBoundary G)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (pairLogBoundary (genericPair G K)) id
        (pairLogBoundary_generic_component G K) W a)
    have h4 := logCotangentMapLabels_d (genericPair G K).toBase
      (pairLogBoundary (genericPair G K)) (pairAugmentedBoundary (genericPair G K))
      Option.some (fun _ => rfl)
      (op ((TopologicalSpace.Opens.map (genericProjection G K).base).obj W.unop))
      ((genericProjection G K).app W.unop a)
    exact h1.trans (h2.trans (h4.symm.trans h3.symm))
  next =>
    intro W f
    apply adaptedSections_ext (genericPair G K)
      (logCotangentSheaf (genericPair G K).toBase (pairAugmentedBoundary (genericPair G K)))
      ((TopologicalSpace.Opens.map (genericProjection G K).base).obj W.unop)
    intro c hc
    have h1 := congrArg (fun z =>
      (logCotangentSheaf (genericPair G K).toBase
        (pairAugmentedBoundary (genericPair G K))).val.map (homOfLE hc).op
          (m.val.app W z))
      (logCotangentMapLabels_dlog G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl) W f)
    have h2 := logCotangentScalarPushforwardTo_dlog_affine G.toBase
      (pairAugmentedBoundary G) (genericProjection G K) (genericPair G K).toBase
      (generic_base_square G K) (pairAugmentedBoundary (genericPair G K)) id
      (pairAugmentedBoundary_generic_component G K) W
      (f.mapLabels (pairLogBoundary G) (pairAugmentedBoundary G)
        Option.some (fun _ => rfl)) c.U hc
    have h3 := congrArg (fun z => r.val.app (op c.U.val) z)
      (logCotangentScalarPushforwardTo_dlog_affine G.toBase (pairLogBoundary G)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (pairLogBoundary (genericPair G K)) id
        (pairLogBoundary_generic_component G K) W f c.U hc)
    have h4 := logCotangentMapLabels_dlog (genericPair G K).toBase
      (pairLogBoundary (genericPair G K)) (pairAugmentedBoundary (genericPair G K))
      Option.some (fun _ => rfl) (op c.U.val)
      (f.pullbackTo G.toBase (pairLogBoundary G) (genericProjection G K)
        (pairLogBoundary (genericPair G K)) id
        (pairLogBoundary_generic_component G K) c.U hc)
    have hn := PresheafOfModules.naturality_apply r.val (homOfLE hc).op
      ((logCotangentScalarPushforwardTo G.toBase (pairLogBoundary G)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (pairLogBoundary (genericPair G K)) id
        (pairLogBoundary_generic_component G K)).val.app W
          (logCotangentDlog G.toBase (pairLogBoundary G) W f))
    refine (h1.trans h2).trans ?_
    refine Eq.trans ?_ (h4.symm.trans (h3.symm.trans hn))
    apply logCotangentDlog_congr
    next => simp only [LogFrame.pullbackTo_label, LogFrame.mapLabels,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply, Function.id_def]
    next => rfl

private theorem bcGeneric_regularSheaf (q : Nat) :
    CategoryStruct.comp (regToLSheaf G q) (genericLSheafHom G K q) =
      CategoryStruct.comp (genericMSheafHom G K q)
        ((Scheme.Modules.pushforward (genericProjection G K)).map
          (regToLSheaf (genericPair G K) q)) := by
  exact (sheafExteriorPushforward_natural_source (genericProjection G K)
    (logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
      Option.some (fun _ => rfl))
    (logCotangentScalarPushforwardTo G.toBase (pairAugmentedBoundary G)
      (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
      (pairAugmentedBoundary (genericPair G K)) id
      (pairAugmentedBoundary_generic_component G K)) q).symm.trans
    ((congrArg (fun a => sheafExteriorPushforward (genericProjection G K) a q)
      (bcGeneric_regularCotangent G K)).trans
      (sheafExteriorPushforward_natural_target (genericProjection G K)
        (logCotangentScalarPushforwardTo G.toBase (pairLogBoundary G)
          (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
          (pairLogBoundary (genericPair G K)) id
          (pairLogBoundary_generic_component G K))
        (logCotangentMapLabels (genericPair G K).toBase (pairLogBoundary (genericPair G K))
          (pairAugmentedBoundary (genericPair G K)) Option.some (fun _ => rfl)) q))

/-- Generic pullback commutes with adjoining the transverse logarithmic divisor. -/
theorem genericL_regularToLog (U : G.X.affineOpens) (q : Nat) (a : MS G U.val q) :
    genericL G U K q (regularToLog G U.val q a) =
      regularToLog (genericPair G K) (genericOpen G K U).val q (genericM G U K q a) :=
  congrArg (fun f => f.val.app (op U.val) a) (bcGeneric_regularSheaf G K q)

private theorem bcGeneric_wedge (b : Bool) (U : G.X.affineOpens) (p q : Nat)
    (a : Sec G (bcForms G b p) U.val) (z : Sec G (bcForms G b q) U.val) :
    bcGeneric G K b U (p + q)
      ((omegaLogWedge G.toBase (bcBoundary G b) p q).val.app (op U.val)
        (sheafTensorSection (bcForms G b p) (bcForms G b q) (op U.val) a z)) =
      (omegaLogWedge (genericPair G K).toBase (bcBoundary (genericPair G K) b) p q).val.app
        (op (genericOpen G K U).val)
        (sheafTensorSection (bcForms (genericPair G K) b p) (bcForms (genericPair G K) b q)
          (op (genericOpen G K U).val) (bcGeneric G K b U p a) (bcGeneric G K b U q z)) := by
  exact nativeExteriorPushforward_wedge_section (genericProjection G K)
    (logCotangentScalarPushforwardTo G.toBase (bcBoundary G b) (genericProjection G K)
      (genericPair G K).toBase (generic_base_square G K)
      (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
      (bcGenericBoundary_component G K b)) p q (op U.val) a z

private theorem bcOne_d (b : Bool) (W : G.X.Opens)
    (a : G.X.presheaf.obj (op W)) :
    (omegaLogDerivation G.toBase (bcBoundary G b)).ordinary.d a =
      sheafExteriorSection (logCotangentSheaf G.toBase (bcBoundary G b)) 1 (op W)
        (fun _ => logCotangentD G.toBase (bcBoundary G b) (op W) a) := by
  let Q := logCotangentSheaf G.toBase (bcBoundary G b)
  let e := omegaLogOneIso G.toBase (bcBoundary G b)
  let w := sheafExteriorSection Q 1 (op W)
    (fun _ => logCotangentD G.toBase (bcBoundary G b) (op W) a)
  have hcancel : e.inv.val.app (op W) (e.hom.val.app (op W) w) = w :=
    congrArg (fun f : Quiver.Hom (omegaLog G.toBase (bcBoundary G b) 1)
      (omegaLog G.toBase (bcBoundary G b) 1) => f.val.app (op W) w) e.hom_inv_id
  have hsection := congrArg (e.inv.val.app (op W))
    (sheafExteriorOneIso_section Q (op W)
      (fun _ => logCotangentD G.toBase (bcBoundary G b) (op W) a))
  exact hsection.symm.trans hcancel

private theorem bcOne_dlog (b : Bool) (W : G.X.Opens)
    (f : LogFrame (bcBoundary G b) W) :
    (omegaLogDerivation G.toBase (bcBoundary G b)).logValue (op W) f =
      bcWord G b W 1 1 (fun _ => Sum.inr f) := by
  let Q := logCotangentSheaf G.toBase (bcBoundary G b)
  let e := omegaLogOneIso G.toBase (bcBoundary G b)
  let w := sheafExteriorSection Q 1 (op W)
    (fun _ => logCotangentDlog G.toBase (bcBoundary G b) (op W) f)
  have hcancel : e.inv.val.app (op W) (e.hom.val.app (op W) w) = w :=
    congrArg (fun m : Quiver.Hom (omegaLog G.toBase (bcBoundary G b) 1)
      (omegaLog G.toBase (bcBoundary G b) 1) => m.val.app (op W) w) e.hom_inv_id
  have hsection := congrArg (e.inv.val.app (op W))
    (sheafExteriorOneIso_section Q (op W)
      (fun _ => logCotangentDlog G.toBase (bcBoundary G b) (op W) f))
  have hword : bcWord G b W 1 1 (fun _ => Sum.inr f) = w := by
    change (1 : G.X.presheaf.obj (op W)) • w = w
    exact one_smul _ w
  exact hsection.symm.trans (hcancel.trans hword.symm)

private theorem bcGeneric_frame (b : Bool) (U : G.X.affineOpens)
    (V : (genericPair G K).X.affineOpens) (h : V.val <= (genericOpen G K U).val)
    (f : LogFrame (bcBoundary G b) U.val) :
    sectionRestrict (genericPair G K) (bcForms (genericPair G K) b 1) h
      (bcGeneric G K b U 1 ((omegaLogDerivation G.toBase (bcBoundary G b)).logValue (op U.val) f)) =
      (omegaLogDerivation (genericPair G K).toBase (bcBoundary (genericPair G K) b)).logValue
        (op V.val) (f.pullbackTo G.toBase (bcBoundary G b) (genericProjection G K)
          (bcBoundary (genericPair G K) b) (bcGenericLabels G K b)
          (bcGenericBoundary_component G K b) V h) := by
  rw [bcOne_dlog, bcGeneric_word, map_one, bcOne_dlog]
  rfl

private theorem bcGeneric_degree (b : Bool) (U : G.X.affineOpens)
    {p q : Nat} (h : p = q) (a : Sec G (bcForms G b p) U.val) :
    bcGeneric G K b U q (Eq.mp (congrArg (fun j => (Sec G (bcForms G b j) U.val : Type)) h) a) =
      Eq.mp (congrArg (fun j =>
        (Sec (genericPair G K) (bcForms (genericPair G K) b j) (genericOpen G K U).val : Type)) h)
        (bcGeneric G K b U p a) := by
  subst q
  rfl

private theorem bcSection_degree (F : Nat -> G.X.Modules)
    {U V : G.X.Opens} (h : V <= U) {p q : Nat} (e : p = q)
    (a : Sec G (F p) U) :
    sectionRestrict G (F q) h
      (Eq.mp (congrArg (fun j => (Sec G (F j) U : Type)) e) a) =
      Eq.mp (congrArg (fun j => (Sec G (F j) V : Type)) e)
        (sectionRestrict G (F p) h a) := by
  subst q
  rfl

private theorem bcWedgeL_restrict {U V : G.X.Opens} (h : V <= U)
    (p q : Nat) (a : LS G U p) (z : LS G U q) :
    sectionRestrict G (L G (p + q)) h (wedgeLS G U p q a z) =
      wedgeLS G V p q (sectionRestrict G (L G p) h a)
        (sectionRestrict G (L G q) h z) := by
  simp only [wedgeLS, L, omegaLog, omegaLogWedge, sheafExteriorWedge_tmul]
  exact sheafExteriorWedge_restrict (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
      p q (homOfLE h).op a z

private theorem bcLeftWedge_restrict {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : LS G U 1) (z : LS G U q) :
    sectionRestrict G (L G (q + 1)) h (leftWedgeL G U q a z) =
      leftWedgeL G V q (sectionRestrict G (L G 1) h a)
        (sectionRestrict G (L G q) h z) := by
  let cast := eqToHom (congrArg (L G) (Nat.add_comm 1 q))
  let wedge := omegaLogWedge G.toBase (pairAugmentedBoundary G) 1 q
  let t := sheafTensorSection (L G 1) (L G q) (op U) a z
  have hc := PresheafOfModules.naturality_apply cast.val (homOfLE h).op (wedge.val.app (op U) t)
  have hw := PresheafOfModules.naturality_apply wedge.val (homOfLE h).op t
  have ht := sheafTensorSection_restrict (L G 1) (L G q) (homOfLE h).op a z
  exact hc.symm.trans (congrArg (fun x => cast.val.app (op V) x)
    (hw.symm.trans (congrArg (fun x => wedge.val.app (op V) x) ht)))

private theorem bcGeneric_leftWedge_all (U : G.X.affineOpens)
    (q : Nat) (a : LS G U.val 1) (z : LS G U.val q) :
    genericL G U K (q + 1) (leftWedgeL G U.val q a z) =
      leftWedgeL (genericPair G K) (genericOpen G K U).val q
        (genericL G U K 1 a) (genericL G U K q z) := by
  let w := wedgeLS G U.val 1 q a z
  let v := wedgeLS (genericPair G K) (genericOpen G K U).val 1 q
    (genericL G U K 1 a) (genericL G U K q z)
  have hc := nativeSheafDegreeCast_apply (L G) (Nat.add_comm 1 q) (op U.val) w
  have hk := nativeSheafDegreeCast_apply (L (genericPair G K)) (Nat.add_comm 1 q)
    (op (genericOpen G K U).val) v
  have hd := bcGeneric_degree G K true U (Nat.add_comm 1 q) w
  have hw := congrArg (fun x : LS (genericPair G K) (genericOpen G K U).val (1 + q) =>
    Eq.mp (congrArg (fun j =>
      (LS (genericPair G K) (genericOpen G K U).val j : Type)) (Nat.add_comm 1 q)) x)
      (bcGeneric_wedge G K true U 1 q a z)
  exact (congrArg (genericL G U K (q + 1)) hc).trans (hd.trans (hw.trans hk.symm))

private theorem bcGeneric_leftWedge (U : G.X.affineOpens)
    (V : (genericPair G K).X.affineOpens) (h : V.val <= (genericOpen G K U).val)
    (q : Nat) (f : LogFrame (pairAugmentedBoundary G) U.val) (a : MS G U.val q) :
    sectionRestrict (genericPair G K) (L (genericPair G K) (q + 1)) h
      (genericL G U K (q + 1)
        (leftWedgeL G U.val q
          ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val) f)
          (regularToLog G U.val q a))) =
      leftWedgeL (genericPair G K) V.val q
        ((omegaLogDerivation (genericPair G K).toBase
          (pairAugmentedBoundary (genericPair G K))).logValue (op V.val)
          (f.pullbackTo G.toBase (pairAugmentedBoundary G) (genericProjection G K)
            (pairAugmentedBoundary (genericPair G K)) id
            (pairAugmentedBoundary_generic_component G K) V h))
        (regularToLog (genericPair G K) V.val q
          (sectionRestrict (genericPair G K) (M (genericPair G K) q) h (genericM G U K q a))) := by
  let w := (omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val) f
  have h0 := congrArg (sectionRestrict (genericPair G K) (L (genericPair G K) (q + 1)) h)
    (bcGeneric_leftWedge_all G K U q w (regularToLog G U.val q a))
  have h1 := bcLeftWedge_restrict (genericPair G K) h q
    (genericL G U K 1 w) (genericL G U K q (regularToLog G U.val q a))
  have hf := bcGeneric_frame G K true U V h f
  have hr := congrArg (sectionRestrict (genericPair G K) (L (genericPair G K) q) h)
    (genericL_regularToLog G K U q a)
  have hn := PresheafOfModules.naturality_apply (regToLSheaf (genericPair G K) q).val
    (homOfLE h).op (genericM G U K q a)
  exact h0.trans (h1.trans (congrArg₂ (leftWedgeL (genericPair G K) V.val q)
    hf (hr.trans hn.symm)))

end GenericNormalForms

section ResidueArbitraryNormalFrame

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (C : AdaptedChartOn G U)

private theorem bcTransverseRatio_exists
    (f : LogFrame (pairAugmentedBoundary G) U.val)
    (hf : f.label = (adaptedTransverseFrame G U C).label) :
    exists u : Units (AffineSections G.X U), f.value = u.val * C.t := by
  apply bcRegularGeneratorsAssociated _ _ C.transverseRegular
  rw [<- C.transverseIdeal]
  have hl : (Finite.equivFin (pairAugmentedBoundary G).J).symm f.label = none := by
    rw [hf]
    exact Equiv.symm_apply_apply _ none
  have hi := ((pairAugmentedBoundary G).component
    ((Finite.equivFin (pairAugmentedBoundary G).J).symm f.label)).val.map_ideal
    (U := U) (V := f.domain) f.contains
  rw [f.ideal, Ideal.map_span, Set.image_singleton, hl] at hi
  exact hi

private def bcTransverseUnit
    (f : LogFrame (pairAugmentedBoundary G) U.val)
    (hf : f.label = (adaptedTransverseFrame G U C).label) : Units (AffineSections G.X U) :=
  (bcTransverseRatio_exists G U C f hf).choose

private theorem bcTransverseUnit_equation
    (f : LogFrame (pairAugmentedBoundary G) U.val)
    (hf : f.label = (adaptedTransverseFrame G U C).label) :
    f.value = (bcTransverseUnit G U C f hf).val * C.t :=
  (bcTransverseRatio_exists G U C f hf).choose_spec

private theorem bcOrdinary_regular (a : AffineSections G.X U) :
    regularToLog G U.val 1
      ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d a) =
      (omegaLogDerivation G.toBase (pairAugmentedBoundary G)).ordinary.d a := by
  have hone (B : LabelledCartierBoundary G.X) :
      (omegaLogDerivation G.toBase B).ordinary.d a =
        sheafExteriorSection (logCotangentSheaf G.toBase B) 1 (op U.val)
          (fun _ => logCotangentD G.toBase B (op U.val) a) := by
    let Q := logCotangentSheaf G.toBase B
    let e := omegaLogOneIso G.toBase B
    let w := sheafExteriorSection Q 1 (op U.val)
      (fun _ => logCotangentD G.toBase B (op U.val) a)
    have hc : e.inv.val.app (op U.val) (e.hom.val.app (op U.val) w) = w :=
      congrArg (fun m : Quiver.Hom (omegaLog G.toBase B 1) (omegaLog G.toBase B 1) =>
        m.val.app (op U.val) w) e.hom_inv_id
    have hs := congrArg (e.inv.val.app (op U.val))
      (sheafExteriorOneIso_section Q (op U.val)
        (fun _ => logCotangentD G.toBase B (op U.val) a))
    exact hs.symm.trans hc
  let m := logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
    Option.some (fun _ => rfl)
  have h0 := congrArg (regularToLog G U.val 1) (hone (pairLogBoundary G))
  have hm := sheafExteriorMap_section m 1 (op U.val)
    (fun _ => logCotangentD G.toBase (pairLogBoundary G) (op U.val) a)
  have hs : (fun (_ : Fin 1) => m.val.app (op U.val)
      (logCotangentD G.toBase (pairLogBoundary G) (op U.val) a)) =
      (fun (_ : Fin 1) => logCotangentD G.toBase (pairAugmentedBoundary G) (op U.val) a) := by
    funext i
    exact logCotangentMapLabels_d G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
      Option.some (fun _ => rfl) (op U.val) a
  exact h0.trans (hm.trans ((congrArg
    (sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G)) 1 (op U.val))
      hs).trans (hone (pairAugmentedBoundary G)).symm))

attribute [local instance] nativeSectionHAdd

private theorem bcTransverse_logValue
    (f : LogFrame (pairAugmentedBoundary G) U.val)
    (hf : f.label = (adaptedTransverseFrame G U C).label) :
    (omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val) f =
      transverseLogSection G U C +
        regularToLog G U.val 1
          (functionSMul G (M G 1) U (Inv.inv (bcTransverseUnit G U C f hf)).val
            ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d
              (bcTransverseUnit G U C f hf).val)) := by
  let u := bcTransverseUnit G U C f hf
  have hv : (adaptedTransverseFrame G U C).value = C.t := by
    change G.X.presheaf.map (CategoryStruct.id (op U.val)) C.t = C.t
    exact ConcreteCategory.congr_hom (G.X.presheaf.map_id (op U.val)) C.t
  have he : f.value = u.val * (adaptedTransverseFrame G U C).value :=
    (bcTransverseUnit_equation G U C f hf).trans (congrArg (fun t => u.val * t) hv.symm)
  have hu := omegaLog_unitFrame G.toBase (pairAugmentedBoundary G) (op U.val) f
    (adaptedTransverseFrame G U C) hf u he
  let d0 : (M G 1).val.obj (op U.val) :=
    (omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d u.val
  have hs := ((regToLSheaf G 1).val.app (op U.val)).hom.map_smul (Inv.inv u).val d0
  have hd := congrArg (fun x : (L G 1).val.obj (op U.val) => SMul.smul (Inv.inv u).val x)
    (bcOrdinary_regular G U u.val)
  exact hu.trans (congrArg (fun x : (L G 1).val.obj (op U.val) =>
    transverseLogSection G U C + x) (hs.trans hd).symm)

private theorem bcResidue_regular (q : Nat) (a : MS G U.val (q + 1)) :
    res G U.val q (regularToLog G U.val (q + 1) a) = 0 := by
  apply adaptedSections_ext G (N G q) U.val
  intro c hc
  have hr := residue_restrict_open G hc q (regularToLog G U.val (q + 1) a)
  have hn := PresheafOfModules.naturality_apply (regToLSheaf G (q + 1)).val
    (homOfLE hc).op a
  obtain ⟨w, hw⟩ := (chartMMap_bijective G c.U c.chart (q + 1)).surjective
    (sectionRestrict G (M G (q + 1)) hc a)
  have hz := residue_regular G c.U c.chart q w
  exact hr.symm.trans ((congrArg (res G c.U.val q) hn.symm).trans
    ((congrArg (fun x => res G c.U.val q (regularToLog G c.U.val (q + 1) x)) hw.symm).trans
      (hz.trans (sectionRestrict G (N G q) hc).map_zero.symm)))

private theorem bcRegular_leftWedge (q : Nat) (a : MS G U.val 1) (z : MS G U.val q) :
    leftWedgeL G U.val q (regularToLog G U.val 1 a) (regularToLog G U.val q z) =
      regularToLog G U.val (q + 1)
        (Eq.mp (congrArg (fun j => (MS G U.val j : Type)) (Nat.add_comm 1 q))
          (wedgeMS G U.val 1 q a z)) := by
  let m := logCotangentMapLabels G.toBase (pairLogBoundary G) (pairAugmentedBoundary G)
    Option.some (fun _ => rfl)
  let t := sheafTensorSection (M G 1) (M G q) (op U.val) a z
  have h := congrArg (fun f => f.val.app (op U.val) t)
    (sheafExteriorWedge_naturality m 1 q)
  change (omegaLogWedge G.toBase (pairAugmentedBoundary G) 1 q).val.app (op U.val)
      ((sheafTensorMap (sheafExteriorMap m 1) (sheafExteriorMap m q)).val.app (op U.val) t) =
    (sheafExteriorMap m (1 + q)).val.app (op U.val)
      ((omegaLogWedge G.toBase (pairLogBoundary G) 1 q).val.app (op U.val) t) at h
  have ht := congrArg ((omegaLogWedge G.toBase (pairAugmentedBoundary G) 1 q).val.app (op U.val))
    (sheafTensorMap_section (sheafExteriorMap m 1) (sheafExteriorMap m q) (op U.val) a z)
  have hw : wedgeLS G U.val 1 q (regularToLog G U.val 1 a) (regularToLog G U.val q z) =
      regularToLog G U.val (1 + q) (wedgeMS G U.val 1 q a z) := ht.symm.trans h
  have hd {p q : Nat} (e : p = q) (x : MS G U.val p) :
      Eq.mp (congrArg (fun j => (LS G U.val j : Type)) e) (regularToLog G U.val p x) =
        regularToLog G U.val q (Eq.mp (congrArg (fun j => (MS G U.val j : Type)) e) x) := by
    subst q
    rfl
  have hc := nativeSheafDegreeCast_apply (L G) (Nat.add_comm 1 q) (op U.val)
    (wedgeLS G U.val 1 q (regularToLog G U.val 1 a) (regularToLog G U.val q z))
  have hh := congrArg (fun x : LS G U.val (1 + q) =>
    Eq.mp (congrArg (fun j => (LS G U.val j : Type)) (Nat.add_comm 1 q)) x) hw
  exact hc.trans (hh.trans (hd (Nat.add_comm 1 q) (wedgeMS G U.val 1 q a z)))

private theorem bcResidue_normal (q : Nat)
    (f : LogFrame (pairAugmentedBoundary G) U.val)
    (hf : f.label = (adaptedTransverseFrame G U C).label) (a : MS G U.val q) :
    res G U.val q
      (leftWedgeL G U.val q
        ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val) f)
        (regularToLog G U.val q a)) = (regularToDivisorSheaf G q).app U.val a := by
  let u := bcTransverseUnit G U C f hf
  let b : MS G U.val 1 := functionSMul G (M G 1) U (Inv.inv u).val
    ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d u.val)
  have hadd (x y : (L G 1).val.obj (op U.val)) :
      leftWedgeL G U.val q (x + y) (regularToLog G U.val q a) =
        leftWedgeL G U.val q x (regularToLog G U.val q a) +
          leftWedgeL G U.val q y (regularToLog G U.val q a) := by
    let cast := (eqToHom (congrArg (L G) (Nat.add_comm 1 q))).val.app (op U.val)
    let B := sheafExteriorWedgeBilinear (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
      1 q (op U.val)
    simp only [leftWedgeL, L, omegaLog, omegaLogWedge, sheafExteriorWedge_tmul]
    exact (congrArg (fun t => cast t)
      (congrArg (fun t => t (regularToLog G U.val q a)) (B.map_add x y))).trans
        (cast.hom.map_add (B x (regularToLog G U.val q a)) (B y (regularToLog G U.val q a)))
  have h0 := congrArg (fun x : (L G 1).val.obj (op U.val) =>
    res G U.val q (leftWedgeL G U.val q x (regularToLog G U.val q a)))
      (bcTransverse_logValue G U C f hf)
  have h1 := congrArg (res G U.val q)
    (hadd (transverseLogSection G U C) (regularToLog G U.val 1 b))
  have h2 := (res G U.val q).map_add
    (leftWedgeL G U.val q (transverseLogSection G U C) (regularToLog G U.val q a))
    (leftWedgeL G U.val q (regularToLog G U.val 1 b) (regularToLog G U.val q a))
  have hz := (congrArg (res G U.val q) (bcRegular_leftWedge G U q b a)).trans
    (bcResidue_regular G U q (Eq.mp
      (congrArg (fun j => (MS G U.val j : Type)) (Nat.add_comm 1 q)) (wedgeMS G U.val 1 q b a)))
  have hn : res G U.val q
      (leftWedgeL G U.val q (transverseLogSection G U C) (regularToLog G U.val q a)) =
        (regularToDivisorSheaf G q).app U.val a := by
    obtain ⟨w, rfl⟩ := (chartMMap_bijective G U C q).surjective a
    exact residue_normal_first G U C q w
  exact h0.trans (h1.trans (h2.trans
    ((congrArg₂ (fun x y : NS G U.val q => x + y) hn hz).trans (add_zero _))))

end ResidueArbitraryNormalFrame

section GenericDivisorRestriction

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private theorem bcClosed_dlog_affine (W : Opposite G.X.Opens)
    (f : LogFrame (pairLogBoundary G) W.unop)
    (V : G.transverse.subscheme.affineOpens)
    (h : V.val <= (TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj W.unop) :
    (logCotangentSheaf
      (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
      (pairDivisorBoundary G)).val.map (homOfLE h).op
      ((logCotangentPushforward G.toBase (closedInclusion G.transverse)
        (pairLogBoundary G) (divisor_boundaryCartier G)).val.app W
        (logCotangentDlog G.toBase (pairLogBoundary G) W f)) =
      logCotangentDlog (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (pairDivisorBoundary G) (op V.val)
        (f.pullbackTo G.toBase (pairLogBoundary G) (closedInclusion G.transverse)
          (pairDivisorBoundary G) id (fun _ => rfl) V h) := by
  refine (logCotangentPushforward_dlog_affine G.toBase (closedInclusion G.transverse)
    (pairLogBoundary G) (divisor_boundaryCartier G) W f V h).trans ?_
  apply logCotangentDlog_congr
  next =>
    change f.label = (Finite.equivFin (pairLogBoundary G).J)
      ((Finite.equivFin (pairLogBoundary G).J).symm f.label)
    exact (Equiv.apply_symm_apply _ _).symm
  next => rfl

private theorem bcGeneric_regularDivisorCotangent :
    CategoryStruct.comp
      (logCotangentPushforward G.toBase (closedInclusion G.transverse)
        (pairLogBoundary G) (divisor_boundaryCartier G))
      (CategoryStruct.comp
        ((Scheme.Modules.pushforward (closedInclusion G.transverse)).map
          (logCotangentScalarPushforwardTo
            (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
            (pairDivisorBoundary G) (genericDivisorProjection G K)
            (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
              (genericPair G K).toBase)
            (genericDivisorProjection_base G K) (pairDivisorBoundary (genericPair G K))
            id (pairDivisorBoundary_generic_component G K)))
        (CategoryStruct.comp
          ((Scheme.Modules.pushforwardComp (genericDivisorProjection G K)
            (closedInclusion G.transverse)).hom.app
              (logCotangentSheaf
                (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
                  (genericPair G K).toBase) (pairDivisorBoundary (genericPair G K))))
          (eqToHom (congrArg
            (fun f => (Scheme.Modules.pushforward f).obj
              (logCotangentSheaf
                (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
                  (genericPair G K).toBase) (pairDivisorBoundary (genericPair G K))))
            (genericDivisorProjection_inclusion G K))))) =
    CategoryStruct.comp
      (logCotangentScalarPushforwardTo G.toBase (pairLogBoundary G)
        (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
        (pairLogBoundary (genericPair G K)) id (pairLogBoundary_generic_component G K))
      (CategoryStruct.comp
        ((Scheme.Modules.pushforward (genericProjection G K)).map
          (logCotangentPushforward (genericPair G K).toBase
            (closedInclusion (genericPair G K).transverse) (pairLogBoundary (genericPair G K))
            (divisor_boundaryCartier (genericPair G K))))
        ((Scheme.Modules.pushforwardComp (closedInclusion (genericPair G K).transverse)
          (genericProjection G K)).hom.app
          (logCotangentSheaf
            (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
              (genericPair G K).toBase) (pairDivisorBoundary (genericPair G K))))) := by
  let pD := CategoryStruct.comp (closedInclusion G.transverse) G.toBase
  let pDK := CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
    (genericPair G K).toBase
  have hbase1 : CategoryStruct.comp
      (CategoryStruct.comp (genericDivisorProjection G K) (closedInclusion G.transverse))
      G.toBase = CategoryStruct.comp pDK (scalarExtension R K) := by
    simpa only [pD, pDK, Category.assoc] using genericDivisorProjection_base G K
  have hbase2 : CategoryStruct.comp
      (CategoryStruct.comp (closedInclusion (genericPair G K).transverse) (genericProjection G K))
      G.toBase = CategoryStruct.comp pDK (scalarExtension R K) := by
    rw [Category.assoc, generic_base_square]
    rfl
  have hcomp1 (j : G.J) :
      ((pairDivisorBoundary (genericPair G K)).component j).val =
        ((pairLogBoundary G).component j).val.comap
          (CategoryStruct.comp (genericDivisorProjection G K) (closedInclusion G.transverse)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact pairDivisorBoundary_generic_component G K j
  have hcomp2 (j : G.J) :
      ((pairDivisorBoundary (genericPair G K)).component j).val =
        ((pairLogBoundary G).component j).val.comap
          (CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
            (genericProjection G K)) := by
    rw [<- genericDivisorProjection_inclusion]
    exact hcomp1 j
  have hleft := logCotangentScalarPushforwardTo_eq_comp
    G.toBase (pairLogBoundary G) (closedInclusion G.transverse) pD
    (pairDivisorBoundary G) id (fun _ => rfl)
    (genericDivisorProjection G K) pDK (pairDivisorBoundary (genericPair G K)) id
    (pairDivisorBoundary_generic_component G K) hbase1 hcomp1
    (logCotangentPushforward G.toBase (closedInclusion G.transverse)
      (pairLogBoundary G) (divisor_boundaryCartier G))
    (logCotangentScalarPushforwardTo pD (pairDivisorBoundary G) (genericDivisorProjection G K)
      pDK (genericDivisorProjection_base G K) (pairDivisorBoundary (genericPair G K))
      id (pairDivisorBoundary_generic_component G K))
    (logCotangentPushforward_d G.toBase (closedInclusion G.transverse)
      (pairLogBoundary G) (divisor_boundaryCartier G))
    (bcClosed_dlog_affine G)
    (logCotangentScalarPushforwardTo_d pD (pairDivisorBoundary G) (genericDivisorProjection G K)
      pDK (genericDivisorProjection_base G K) (pairDivisorBoundary (genericPair G K))
      id (pairDivisorBoundary_generic_component G K))
    (logCotangentScalarPushforwardTo_dlog_affine pD (pairDivisorBoundary G)
      (genericDivisorProjection G K) pDK (genericDivisorProjection_base G K)
      (pairDivisorBoundary (genericPair G K)) id (pairDivisorBoundary_generic_component G K))
  have hright := logCotangentScalarPushforwardTo_eq_comp
    G.toBase (pairLogBoundary G) (genericProjection G K) (genericPair G K).toBase
    (pairLogBoundary (genericPair G K)) id (pairLogBoundary_generic_component G K)
    (closedInclusion (genericPair G K).transverse) pDK
    (pairDivisorBoundary (genericPair G K)) id (fun _ => rfl) hbase2 hcomp2
    (logCotangentScalarPushforwardTo G.toBase (pairLogBoundary G) (genericProjection G K)
      (genericPair G K).toBase (generic_base_square G K) (pairLogBoundary (genericPair G K))
      id (pairLogBoundary_generic_component G K))
    (logCotangentPushforward (genericPair G K).toBase
      (closedInclusion (genericPair G K).transverse) (pairLogBoundary (genericPair G K))
      (divisor_boundaryCartier (genericPair G K)))
    (logCotangentScalarPushforwardTo_d G.toBase (pairLogBoundary G) (genericProjection G K)
      (genericPair G K).toBase (generic_base_square G K) (pairLogBoundary (genericPair G K))
      id (pairLogBoundary_generic_component G K))
    (logCotangentScalarPushforwardTo_dlog_affine G.toBase (pairLogBoundary G)
      (genericProjection G K) (genericPair G K).toBase (generic_base_square G K)
      (pairLogBoundary (genericPair G K)) id (pairLogBoundary_generic_component G K))
    (logCotangentPushforward_d (genericPair G K).toBase
      (closedInclusion (genericPair G K).transverse) (pairLogBoundary (genericPair G K))
      (divisor_boundaryCartier (genericPair G K)))
    (bcClosed_dlog_affine (genericPair G K))
  let e := eqToHom (congrArg
    (fun f => (Scheme.Modules.pushforward f).obj
      (logCotangentSheaf pDK (pairDivisorBoundary (genericPair G K))))
    (genericDivisorProjection_inclusion G K))
  have hl := congrArg (fun m => m ≫ e) hleft
  have hm := nativeLogCotangentScalarPushforward_eqToHom G.toBase
    (pairLogBoundary G) pDK (pairDivisorBoundary (genericPair G K)) (id ∘ id)
    (genericDivisorProjection_inclusion G K) hbase1 hbase2 hcomp1 hcomp2
  simpa only [pD, pDK, e, Category.assoc] using hl.trans (hm.trans hright.symm)

private theorem bcGeneric_regularDivisorSheaf (q : Nat) :
    CategoryStruct.comp (regularToDivisorSheaf G q) (genericNSheafHom G K q) =
      CategoryStruct.comp (genericMSheafHom G K q)
        ((Scheme.Modules.pushforward (genericProjection G K)).map
          (regularToDivisorSheaf (genericPair G K) q)) := by
  let i := closedInclusion G.transverse
  let g := genericDivisorProjection G K
  let j := closedInclusion (genericPair G K).transverse
  let f := genericProjection G K
  let a := logCotangentPushforward G.toBase i (pairLogBoundary G) (divisor_boundaryCartier G)
  let b := logCotangentScalarPushforwardTo (i ≫ G.toBase) (pairDivisorBoundary G)
    g (j ≫ (genericPair G K).toBase) (genericDivisorProjection_base G K)
    (pairDivisorBoundary (genericPair G K)) id (pairDivisorBoundary_generic_component G K)
  let c := logCotangentScalarPushforwardTo G.toBase (pairLogBoundary G) f
    (genericPair G K).toBase (generic_base_square G K)
    (pairLogBoundary (genericPair G K)) id (pairLogBoundary_generic_component G K)
  let d := logCotangentPushforward (genericPair G K).toBase j
    (pairLogBoundary (genericPair G K)) (divisor_boundaryCartier (genericPair G K))
  have hr : regularToDivisorSheaf G q = sheafExteriorPushforward i a q :=
    omegaLog_restrictBoundary_adjoint G.toBase i (pairLogBoundary G)
      (divisor_boundaryCartier G) q
  have hrK : regularToDivisorSheaf (genericPair G K) q = sheafExteriorPushforward j d q :=
    omegaLog_restrictBoundary_adjoint (genericPair G K).toBase j
      (pairLogBoundary (genericPair G K)) (divisor_boundaryCartier (genericPair G K)) q
  let Q := logCotangentSheaf (j ≫ (genericPair G K).toBase)
    (pairDivisorBoundary (genericPair G K))
  let t := (Scheme.Modules.pushforward i).map (sheafExteriorPushforward g b q) ≫
    (Scheme.Modules.pushforwardComp g i).hom.app (sheafExterior Q q) ≫
      eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj
        (sheafExterior Q q)) (genericDivisorProjection_inclusion G K)) ≫
        (Scheme.Modules.pushforwardComp j f).inv.app (sheafExterior Q q)
  have h1 := congrArg (fun m => m ≫ t) hr
  have h2 := nativeExteriorPushforward_square i g j f
    (genericDivisorProjection_inclusion G K) a b c d
    (bcGeneric_regularDivisorCotangent G K) q
  have h3 := congrArg
    (fun m => sheafExteriorPushforward f c q ≫ (Scheme.Modules.pushforward f).map m) hrK
  change regularToDivisorSheaf G q ≫ t =
    sheafExteriorPushforward f c q ≫
      (Scheme.Modules.pushforward f).map (regularToDivisorSheaf (genericPair G K) q)
  exact h1.trans (h2.trans h3.symm)

private theorem bcGeneric_regularDivisor (U : G.X.affineOpens) (q : Nat)
    (a : MS G U.val q) :
    genericN G U K q ((regularToDivisorSheaf G q).app U.val a) =
      (regularToDivisorSheaf (genericPair G K) q).app (genericOpen G K U).val
        (genericM G U K q a) :=
  congrArg (fun f => f.val.app (op U.val) a) (bcGeneric_regularDivisorSheaf G K q)

end GenericDivisorRestriction

section GenericResidueSquares

attribute [local instance] sectionNativeHAdd

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private theorem bcResidue_regular_open (W : G.X.Opens) (q : Nat) (a : MS G W (q + 1)) :
    res G W q (regularToLog G W (q + 1) a) = 0 := by
  apply adaptedSections_ext G (N G q) W
  intro c hc
  have hr := residue_restrict_open G hc q (regularToLog G W (q + 1) a)
  have hn := PresheafOfModules.naturality_apply (regToLSheaf G (q + 1)).val (homOfLE hc).op a
  have hz := bcResidue_regular G c.U q (sectionRestrict G (M G (q + 1)) hc a)
  exact hr.symm.trans ((congrArg (res G c.U.val q) hn.symm).trans
    (hz.trans (sectionRestrict G (N G q) hc).map_zero.symm))

private theorem bcLog_decomposition (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LS G U.val (q + 1)) :
    exists r : MS G U.val (q + 1), exists w : MS G U.val q,
      a = regularToLog G U.val (q + 1) r +
        leftWedgeL G U.val q (transverseLogSection G U C) (regularToLog G U.val q w) := by
  obtain ⟨x, hxa⟩ := (chartLMap_bijective G U C (q + 1)).surjective a
  obtain ⟨r, w, hrw⟩ := localL_decomposition (localChart G U C) q x
  let r' : LocalL (localChart G U C) (q + 1) :=
    Subtype.mk (reg R (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (q + 1) r) (Submodule.mem_sup_left (Exists.intro r rfl))
  let w' : LocalL (localChart G U C) (q + 1) :=
    Subtype.mk (logWedge R (localChart G U C).P (Localization.Away (localChart G U C).t)
      (localChart G U C).y (localChart G U C).t q w)
      (Submodule.mem_sup_right (Exists.intro w rfl))
  have hx : x = r' + w' := Subtype.ext hrw.symm
  refine Exists.intro (chartMMap G U C (q + 1) r) (Exists.intro (chartMMap G U C q w) ?_)
  have h0 := congrArg (chartLMap G U C (q + 1)) hx
  have h1 := (chartLMap G U C (q + 1)).map_add r' w'
  have h2 := chartLMap_reg G U C (q + 1) r r'.property
  have h3 := chartLMap_logWedge G U C q w w'.property
  exact hxa.symm.trans (h0.trans (h1.trans
    (congrArg₂ (fun x y : LS G U.val (q + 1) => x + y) h2 h3)))

variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private theorem bcGeneric_residue_of_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LS G U.val (q + 1)) :
    genericN G U K q (res G U.val q a) = resK G U K q (genericL G U K (q + 1) a) := by
  obtain ⟨r, w, rfl⟩ := bcLog_decomposition G U C q a
  let u := regularToLog G U.val (q + 1) r
  let v := leftWedgeL G U.val q (transverseLogSection G U C) (regularToLog G U.val q w)
  have hl0 := congrArg (genericN G U K q) ((res G U.val q).map_add u v)
  have hl1 := (genericN G U K q).map_add (res G U.val q u) (res G U.val q v)
  have hl2 := (congrArg (genericN G U K q) (bcResidue_regular_open G U.val q r)).trans
    (genericN G U K q).map_zero
  have hl := hl0.trans (hl1.trans ((congrArg (fun x : NSK G K U q =>
    x + genericN G U K q (res G U.val q v)) hl2).trans (zero_add _)))
  have hr0 := congrArg (resK G U K q) ((genericL G U K (q + 1)).map_add u v)
  have hr1 := (resK G U K q).map_add (genericL G U K (q + 1) u) (genericL G U K (q + 1) v)
  have hr2 := (congrArg (resK G U K q) (genericL_regularToLog G K U (q + 1) r)).trans
    (bcResidue_regular_open (genericPair G K) (genericOpen G K U).val q
      (genericM G U K (q + 1) r))
  have hr := hr0.trans (hr1.trans ((congrArg (fun x : NSK G K U q =>
    x + resK G U K q (genericL G U K (q + 1) v)) hr2).trans (zero_add _)))
  have hres : res G U.val q v = (regularToDivisorSheaf G q).app U.val w := by
    obtain ⟨w0, rfl⟩ := (chartMMap_bijective G U C q).surjective w
    exact residue_normal_first G U C q w0
  have hbase := (congrArg (genericN G U K q) hres).trans (bcGeneric_regularDivisor G K U q w)
  have hnormal : (regularToDivisorSheaf (genericPair G K) q).app (genericOpen G K U).val
      (genericM G U K q w) = resK G U K q (genericL G U K (q + 1) v) := by
    apply adaptedSections_ext (genericPair G K) (N (genericPair G K) q) (genericOpen G K U).val
    intro c hc
    let f := (adaptedTransverseFrame G U C).pullbackTo G.toBase
      (pairAugmentedBoundary G) (genericProjection G K)
      (pairAugmentedBoundary (genericPair G K)) id
      (pairAugmentedBoundary_generic_component G K) c.U hc
    have hf : f.label = (adaptedTransverseFrame (genericPair G K) c.U c.chart).label := by
      simp only [f, LogFrame.pullbackTo_label, adaptedTransverseFrame,
        Equiv.symm_apply_apply, Function.id_def]
    have hn := PresheafOfModules.naturality_apply (regularToDivisorSheaf (genericPair G K) q).val
      (homOfLE hc).op (genericM G U K q w)
    have hframe := bcResidue_normal (genericPair G K) c.U c.chart q f hf
      (sectionRestrict (genericPair G K) (M (genericPair G K) q) hc (genericM G U K q w))
    have hw := congrArg (res (genericPair G K) c.U.val q)
      (bcGeneric_leftWedge G K U c.U hc q (adaptedTransverseFrame G U C) w)
    have hd := residue_restrict_open (genericPair G K) hc q (genericL G U K (q + 1) v)
    exact hn.symm.trans (hframe.symm.trans (hw.symm.trans hd))
  exact hl.trans (hbase.trans (hnormal.trans hr.symm))

end GenericResidueSquares

section GenericResiduePublic

open Projective.GeometricCohomology Projective.CommonResidue

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Scalar pullback respects the normal-first integral residue. -/
theorem generic_residue (q : Nat) (a : LS G U.val (q + 1)) :
    genericN G U K q (res G U.val q a) = resK G U K q (genericL G U K (q + 1) a) := by
  apply genericAdaptedSections_ext G K (N (genericPair G K) q) U
  intro c hc
  have h0 := (genericN_restrict G U K c.U hc q (res G U.val q a)).symm
  have h1 := congrArg (genericN G c.U K q) (residue_restrict G U c.U hc q a).symm
  have h2 := bcGeneric_residue_of_chart G K c.U c.chart q (restrictLS G hc (q + 1) a)
  have h3 := congrArg (resK G c.U K q) (genericL_restrict G U K c.U hc (q + 1) a)
  have h4 := residueK_restrict G U K c.U hc q (genericL G U K (q + 1) a)
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

private theorem bcGenericN_d_of_chart (C : AdaptedChartOn G U)
    (q : Nat) (a : NS G U.val q) :
    genericN G U K (q + 1) (dN G U.val q a) = dNK G U K q (genericN G U K q a) := by
  obtain ⟨z, rfl⟩ := residue_surjective_of_chart G U C q a
  apply neg_injective
  have h0 := (genericN G U K (q + 1)).map_neg (dN G U.val q (res G U.val q z))
  have h1 := congrArg (genericN G U K (q + 1)) (residue_d_open G U.val q z).symm
  have h2 := generic_residue G U K (q + 1) (dL G U.val (q + 1) z)
  have h3 := congrArg (resK G U K (q + 1)) (genericL_d G U K (q + 1) z)
  have h4 := residueK_d G U K q (genericL G U K (q + 1) z)
  have h5 := congrArg (fun x : NSK G K U q => -dNK G U K q x) (generic_residue G U K q z).symm
  exact h0.symm.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))

/-- Scalar pullback commutes with the differential on the actual closed divisor. -/
theorem genericN_d (q : Nat) (a : NS G U.val q) :
    genericN G U K (q + 1) (dN G U.val q a) = dNK G U K q (genericN G U K q a) := by
  apply genericAdaptedSections_ext G K (N (genericPair G K) (q + 1)) U
  intro c hc
  have h0 := (genericN_restrict G U K c.U hc (q + 1) (dN G U.val q a)).symm
  have h1 := congrArg (genericN G c.U K (q + 1)) (dN_restrict_open G hc q a)
  have h2 := bcGenericN_d_of_chart G c.U K c.chart q (restrictNS G hc q a)
  have h3 := congrArg (dNK G c.U K q) (genericN_restrict G U K c.U hc q a)
  have h4 := (dNK_restrict G U K c.U hc q (genericN G U K q a)).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

end GenericResiduePublic

end Projective.CommonResidue.GeometricSNC
/- The divisor affine comparison uses the actual Cartesian divisor square.
   The pinned APIs below are in AlgebraicGeometry/Morphisms/Flat and Modules/Tilde. -/

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

private abbrev divisorIntegralOpen := adaptedDivisorAffineOpen G U
private abbrev divisorGenericOpen :=
  adaptedDivisorAffineOpen (genericPair G K) (genericOpen G K U)
private abbrev divisorIntegralBase :=
  CategoryStruct.comp (closedInclusion G.transverse) G.toBase
private abbrev divisorGenericBase :=
  CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
    (genericPair G K).toBase

private theorem divisorGenericOpen_preimage :
    (divisorGenericOpen G U K).val =
      TopologicalSpace.Opens.comap (genericDivisorProjection G K).base.hom
        (divisorIntegralOpen G U).val := by
  ext x
  change Membership.mem U.val
      ((CategoryStruct.comp (closedInclusion (genericPair G K).transverse)
        (genericProjection G K)).base x) <->
    Membership.mem U.val
      ((CategoryStruct.comp (genericDivisorProjection G K)
        (closedInclusion G.transverse)).base x)
  rw [genericDivisorProjection_inclusion]

private theorem divisorGeneric_isPullback :
    IsPullback (genericDivisorProjection G K) (divisorGenericBase G K)
      (divisorIntegralBase G) (scalarExtension R K) :=
  IsPullback.of_iso_pullback (CommSq.mk (genericDivisorProjection_base G K))
    (genericDivisorBaseChangeIso G K) rfl (genericDivisorBaseChangeIso_snd G K)

private local instance divisorGenericRAlgebra :
    Algebra R (AffineDivisorSections (genericPair G K) (genericOpen G K U)) :=
  ((algebraMap K (AffineDivisorSections (genericPair G K) (genericOpen G K U))).comp
    (algebraMap R K)).toAlgebra

private def divisorGenericFunctionMap : AlgHom R (AffineDivisorSections G U)
    (AffineDivisorSections (genericPair G K) (genericOpen G K U)) where
  toRingHom := ((genericDivisorProjection G K).appLE (divisorIntegralOpen G U).val
    (divisorGenericOpen G U K).val (divisorGenericOpen_preimage G U K).le).hom
  commutes' r := by
    have h := baseScalars_pushforward (divisorIntegralBase G)
      (CategoryStruct.comp (genericDivisorProjection G K) (divisorIntegralBase G))
      (genericDivisorProjection G K) rfl (divisorIntegralOpen G U).val r
    have hs := baseScalarMap_restrictScalars
      (CategoryStruct.comp (genericDivisorProjection G K) (divisorIntegralBase G))
      (divisorGenericBase G K) (genericDivisorProjection_base G K)
    change ((genericDivisorProjection G K).app (divisorIntegralOpen G U).val)
        (algebraMap R (AffineDivisorSections G U) r) =
      (genericPair G K).transverse.subscheme.presheaf.map (homOfLE le_top).op
        (baseScalarMap
          (CategoryStruct.comp (genericDivisorProjection G K) (divisorIntegralBase G)) r) at h
    rw [hs] at h
    let i : (divisorGenericOpen G U K).val ⟶
        (genericDivisorProjection G K) ⁻¹ᵁ (divisorIntegralOpen G U).val :=
      homOfLE (divisorGenericOpen_preimage G U K).le
    have hi : (homOfLE (show
        (genericDivisorProjection G K) ⁻¹ᵁ (divisorIntegralOpen G U).val ≤ Top.top
        from le_top)).op ≫ i.op =
        (homOfLE (show (divisorGenericOpen G U K).val ≤ Top.top from le_top)).op :=
      Subsingleton.elim _ _
    have hm := congrArg (genericPair G K).transverse.subscheme.presheaf.map hi
    simp only [Functor.map_comp] at hm
    change (genericPair G K).transverse.subscheme.presheaf.map
        i.op
        (((genericDivisorProjection G K).app (divisorIntegralOpen G U).val)
          (algebraMap R (AffineDivisorSections G U) r)) =
      (genericPair G K).transverse.subscheme.presheaf.map (homOfLE le_top).op
        (baseScalarMap (divisorGenericBase G K) (algebraMap R K r))
    exact (congrArg (fun z =>
      (genericPair G K).transverse.subscheme.presheaf.map i.op z) h).trans
      (ConcreteCategory.congr_hom hm
        (baseScalarMap (divisorGenericBase G K) (algebraMap R K r)))

private local instance divisorGenericAsSourceAlgebra :
    Algebra (AffineDivisorSections G U)
      (AffineDivisorSections (genericPair G K) (genericOpen G K U)) :=
  (divisorGenericFunctionMap G U K).toRingHom.toAlgebra

private local instance divisorGenericSourceTower :
    IsScalarTower R (AffineDivisorSections G U)
      (AffineDivisorSections (genericPair G K) (genericOpen G K U)) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact ((divisorGenericFunctionMap G U K).commutes r).symm)

private local instance divisorGenericFieldTower :
    IsScalarTower R K
      (AffineDivisorSections (genericPair G K) (genericOpen G K U)) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem divisorGenericRing_isPushout :
    Algebra.IsPushout R (AffineDivisorSections G U) K
      (AffineDivisorSections (genericPair G K) (genericOpen G K U)) := by
  let H := divisorGeneric_isPullback G K
  have hpre : (divisorGenericOpen G U K).val =
      Min.min (TopologicalSpace.Opens.comap (genericDivisorProjection G K).base.hom
        (divisorIntegralOpen G U).val)
      (TopologicalSpace.Opens.comap (divisorGenericBase G K).base.hom Top.top) := by
    simpa only [map_top, inf_top_eq] using
      divisorGenericOpen_preimage G U K
  have hiso := isIso_pushoutSection_of_isAffineOpen H
    (show (Top.top : (Spec (CommRingCat.of K)).Opens) <=
      TopologicalSpace.Opens.comap (scalarExtension R K).base.hom Top.top from le_top)
    (show (divisorIntegralOpen G U).val <=
      TopologicalSpace.Opens.comap (divisorIntegralBase G).base.hom Top.top from le_top)
    hpre (isAffineOpen_top _) (isAffineOpen_top _) (divisorIntegralOpen G U).property
  have hs := (isIso_pushoutSection_iff H _ _ hpre).mp hiso
  have h : IsPushout
      (CommRingCat.ofHom (algebraMap R (AffineDivisorSections G U)))
      (CommRingCat.ofHom (algebraMap R K))
      (CommRingCat.ofHom (algebraMap (AffineDivisorSections G U)
        (AffineDivisorSections (genericPair G K) (genericOpen G K U))))
      (CommRingCat.ofHom (algebraMap K
        (AffineDivisorSections (genericPair G K) (genericOpen G K U)))) := by
    refine IsPushout.of_iso hs (bcSpecIso (CommRingCat.of R)) (Iso.refl _)
      (bcSpecIso (CommRingCat.of K)) (Iso.refl _) ?_ ?_ ?_ ?_
    next =>
      rw [Iso.refl_hom, Category.comp_id]
      apply (cancel_epi (bcSpecIso (CommRingCat.of R)).inv).mp
      simp only [Iso.inv_hom_id_assoc]
      rfl
    next =>
      apply (cancel_epi (bcSpecIso (CommRingCat.of R)).inv).mp
      simp only [Iso.inv_hom_id_assoc]
      have ht : (scalarExtension R K).appLE Top.top Top.top le_top =
          (scalarExtension R K).appTop :=
        (scalarExtension R K).appLE_eq_app
      rw [ht]
      have hn : CategoryStruct.comp (CommRingCat.ofHom (algebraMap R K))
            (bcSpecIso (CommRingCat.of K)).inv =
          CategoryStruct.comp (bcSpecIso (CommRingCat.of R)).inv
            (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop := by
        exact Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K))
      have hn' := congrArg
        (fun f => CategoryStruct.comp f (bcSpecIso (CommRingCat.of K)).hom) hn
      simpa only [scalarExtension,
        Scheme.Hom.appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hn'.symm
    next => simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    next =>
      rw [Iso.refl_hom, Category.comp_id]
      apply (cancel_epi (bcSpecIso (CommRingCat.of K)).inv).mp
      simp only [Iso.inv_hom_id_assoc]
      rfl
  exact (CommRingCat.isPushout_iff_isPushout).mp h

private local instance divisorGenericRingPushout :
    Algebra.IsPushout R (AffineDivisorSections G U) K
      (AffineDivisorSections (genericPair G K) (genericOpen G K U)) :=
  divisorGenericRing_isPushout G U K

/-- The actual divisor tensor presentation is explicitly an R-algebra isomorphism. -/
private def divisorGenericTensorAlgEquiv :
    AlgEquiv R (AffineDivisorSections (genericPair G K) (genericOpen G K U))
      (TensorProduct R (AffineDivisorSections G U) K) :=
  (Algebra.IsPushout.equiv R (AffineDivisorSections G U) K
    (AffineDivisorSections (genericPair G K) (genericOpen G K U))).symm.restrictScalars R

/-- The same R-algebra comparison is linear over the integral divisor ring. -/
private def divisorGenericRingReorderEquiv :
    LinearEquiv (RingHom.id (AffineDivisorSections G U))
      (AffineDivisorSections (genericPair G K) (genericOpen G K U))
      (TensorProduct R (AffineDivisorSections G U) K) where
  __ := (divisorGenericTensorAlgEquiv G U K).toEquiv
  map_add' := (divisorGenericTensorAlgEquiv G U K).map_add
  map_smul' a x :=
    (Algebra.IsPushout.equiv R (AffineDivisorSections G U) K
      (AffineDivisorSections (genericPair G K) (genericOpen G K U))).symm.toLinearEquiv.map_smul a x

private theorem divisorGenericRingReorderEquiv_scalar (k : K) :
    divisorGenericRingReorderEquiv G U K
      (algebraMap K (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k) =
        TensorProduct.tmul R (1 : AffineDivisorSections G U) k :=
  Algebra.IsPushout.equiv_symm_algebraMap_right R (AffineDivisorSections G U) K
    (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k

private def divisorTensorReassociate (F : ModuleCat.{0} (AffineDivisorSections G U)) :
    LinearEquiv (RingHom.id R)
      (TensorProduct R K ((ModuleCat.restrictScalars
        (algebraMap R (AffineDivisorSections G U))).obj F))
      (TensorProduct (AffineDivisorSections G U)
        (AffineDivisorSections (genericPair G K) (genericOpen G K U)) F) := by
  let F0 := (ModuleCat.restrictScalars (algebraMap R (AffineDivisorSections G U))).obj F
  letI : IsScalarTower R (AffineDivisorSections G U) F0 :=
    IsScalarTower.of_compHom R (AffineDivisorSections G U) F
  exact (TensorProduct.comm R K F0).trans
    (((TensorProduct.AlgebraTensorModule.cancelBaseChange R (AffineDivisorSections G U)
      (AffineDivisorSections G U) F0 K).symm.restrictScalars R).trans
      ((((divisorGenericRingReorderEquiv G U K).symm.lTensor F0).restrictScalars R).trans
        ((TensorProduct.comm (AffineDivisorSections G U) F0
          (AffineDivisorSections (genericPair G K) (genericOpen G K U))).restrictScalars R)))

private theorem divisorTensorReassociate_tmul (F : ModuleCat.{0} (AffineDivisorSections G U))
    (k : K) (x : F) :
    divisorTensorReassociate G U K F (TensorProduct.tmul R k x) =
      TensorProduct.tmul (AffineDivisorSections G U)
        (algebraMap K (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k) x := by
  simp only [divisorTensorReassociate, LinearEquiv.trans_apply,
    TensorProduct.comm_tmul, LinearEquiv.restrictScalars_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.lTensor_tmul]
  change TensorProduct.tmul (AffineDivisorSections G U)
      ((divisorGenericRingReorderEquiv G U K).symm (TensorProduct.tmul R 1 k)) x = _
  congr 1
  apply (divisorGenericRingReorderEquiv G U K).injective
  change divisorGenericRingReorderEquiv G U K
      ((divisorGenericRingReorderEquiv G U K).symm (TensorProduct.tmul R 1 k)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (divisorGenericRingReorderEquiv_scalar G U K k).symm

private theorem divisorFromSpec_square :
    CategoryStruct.comp
      (Spec.map (CommRingCat.ofHom (divisorGenericFunctionMap G U K).toRingHom))
      (divisorIntegralOpen G U).property.fromSpec =
    CategoryStruct.comp (divisorGenericOpen G U K).property.fromSpec
      (genericDivisorProjection G K) := by
  exact IsAffineOpen.SpecMap_appLE_fromSpec (genericDivisorProjection G K)
    (divisorIntegralOpen G U).property (divisorGenericOpen G U K).property
      (divisorGenericOpen_preimage G U K).le

private def divisorPullbackAffineIso (F : G.transverse.subscheme.Modules) :
    Iso (((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F).restrict
      (divisorGenericOpen G U K).property.fromSpec)
      ((Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (divisorGenericFunctionMap G U K).toRingHom))).obj
          (F.restrict (divisorIntegralOpen G U).property.fromSpec)) :=
  affinePullbackRestrictionIso (genericDivisorProjection G K)
    (divisorIntegralOpen G U).property.fromSpec (divisorGenericOpen G U K).property.fromSpec
    (Spec.map (CommRingCat.ofHom (divisorGenericFunctionMap G U K).toRingHom))
    (divisorFromSpec_square G U K) F

private def divisorPullbackAffineModelIso (F : G.transverse.subscheme.Modules)
    [F.IsQuasicoherent] :
    Iso (((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F).restrict
      (divisorGenericOpen G U K).property.fromSpec)
      (tilde (R := CommRingCat.of
        (AffineDivisorSections (genericPair G K) (genericOpen G K U)))
        (ModuleCat.of (AffineDivisorSections (genericPair G K) (genericOpen G K U))
          (TensorProduct (AffineDivisorSections G U)
            (AffineDivisorSections (genericPair G K) (genericOpen G K U))
            ((bcSpecGamma (R := CommRingCat.of (AffineDivisorSections G U))).obj
              (F.restrict (divisorIntegralOpen G U).property.fromSpec))))) :=
  @affineTensorPullbackModelIso G.transverse.subscheme (genericPair G K).transverse.subscheme
    (genericDivisorProjection G K) (divisorIntegralOpen G U) (divisorGenericOpen G U K)
    (divisorGenericAsSourceAlgebra G U K) (divisorFromSpec_square G U K) F inferInstance

private def divisorRawNSheafHom (F : G.transverse.subscheme.Modules) :
    Quiver.Hom ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F)
      ((Scheme.Modules.pushforward (genericProjection G K)).obj
        ((Scheme.Modules.pushforward (closedInclusion (genericPair G K).transverse)).obj
          ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F))) :=
  pushforwardUnitSectionsMap (closedInclusion G.transverse) (genericDivisorProjection G K)
    (closedInclusion (genericPair G K).transverse) (genericProjection G K)
    (genericDivisorProjection_inclusion G K) F

private def divisorRawSection (F : G.transverse.subscheme.Modules) :
    LinearMap (RingHom.id R)
      (Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val)
      (Sec (genericPair G K)
        ((Scheme.Modules.pushforward (closedInclusion (genericPair G K).transverse)).obj
          ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F))
        (genericOpen G K U).val) :=
  genericSectionHom G K _ _ (divisorRawNSheafHom G K F) U

private def divisorAffineTopREquiv (F : G.transverse.subscheme.Modules) :
    LinearEquiv (RingHom.id R)
      ((ModuleCat.restrictScalars (algebraMap R (AffineDivisorSections G U))).obj
        ((bcSpecGamma (R := CommRingCat.of (AffineDivisorSections G U))).obj
          (F.restrict (divisorIntegralOpen G U).property.fromSpec)))
      (Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val) where
  __ := (affineRestrictionTopEquiv (divisorIntegralOpen G U) F).toEquiv
  map_add' := (affineRestrictionTopEquiv (divisorIntegralOpen G U) F).map_add
  map_smul' r x := by
    have hs := baseScalars_pushforward G.toBase (divisorIntegralBase G)
      (closedInclusion G.transverse) rfl U.val r
    change affineRestrictionTopEquiv (divisorIntegralOpen G U) F
        (SMul.smul (algebraMap R (AffineDivisorSections G U) r) x) =
      SMul.smul (restrictFunctionToD G U (baseOn (beta G) U r))
        (affineRestrictionTopEquiv (divisorIntegralOpen G U) F x)
    simp only [SMul.smul_eq_hSMul,
      (affineRestrictionTopEquiv (divisorIntegralOpen G U) F).map_smul]
    congr 1
    exact hs.symm

private def divisorPullbackModelTopIso (F : G.transverse.subscheme.Modules)
    [F.IsQuasicoherent] :
    Iso
      (ModuleCat.of (AffineDivisorSections (genericPair G K) (genericOpen G K U))
        (TensorProduct (AffineDivisorSections G U)
          (AffineDivisorSections (genericPair G K) (genericOpen G K U))
          ((bcSpecGamma (R := CommRingCat.of (AffineDivisorSections G U))).obj
            (F.restrict (divisorIntegralOpen G U).property.fromSpec))))
      ((bcSpecGamma (R := CommRingCat.of
        (AffineDivisorSections (genericPair G K) (genericOpen G K U)))).obj
        (((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F).restrict
          (divisorGenericOpen G U K).property.fromSpec)) :=
  @affineTensorPullbackTopIso G.transverse.subscheme (genericPair G K).transverse.subscheme
    (genericDivisorProjection G K) (divisorIntegralOpen G U) (divisorGenericOpen G U K)
    (divisorGenericAsSourceAlgebra G U K) (divisorFromSpec_square G U K) F inferInstance

private def divisorPullbackSectionEquiv (F : G.transverse.subscheme.Modules)
    [F.IsQuasicoherent] :
    Equiv (TensorProduct R K
      (Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val))
      (Sec (genericPair G K)
        ((Scheme.Modules.pushforward (closedInclusion (genericPair G K).transverse)).obj
          ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F))
        (genericOpen G K U).val) :=
  Equiv.trans
    (((divisorAffineTopREquiv G U F).symm.baseChange R K _ _).toEquiv)
    (Equiv.trans
      ((divisorTensorReassociate G U K
        ((bcSpecGamma (R := CommRingCat.of (AffineDivisorSections G U))).obj
          (F.restrict (divisorIntegralOpen G U).property.fromSpec))).toEquiv)
      (Equiv.trans (divisorPullbackModelTopIso G U K F).toLinearEquiv.toEquiv
        (affineRestrictionTopEquiv (divisorGenericOpen G U K)
          ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F)).toEquiv))

private theorem divisorPullbackSectionEquiv_add (F : G.transverse.subscheme.Modules)
    [F.IsQuasicoherent]
    (x y : TensorProduct R K
      (Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val)) :
    divisorPullbackSectionEquiv G U K F (x + y) =
      divisorPullbackSectionEquiv G U K F x + divisorPullbackSectionEquiv G U K F y := by
  simp only [divisorPullbackSectionEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    LinearEquiv.map_add]
  exact (affineRestrictionTopEquiv (divisorGenericOpen G U K)
    ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F)).map_add _ _

set_option maxHeartbeats 400000 in
private theorem divisorPullbackModelTopIso_unit (F : G.transverse.subscheme.Modules)
    [F.IsQuasicoherent]
    (a : Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val) :
    affineRestrictionTopEquiv (divisorGenericOpen G U K)
      ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F)
      ((divisorPullbackModelTopIso G U K F).hom
        (TensorProduct.tmul (AffineDivisorSections G U) 1
          ((affineRestrictionTopEquiv (divisorIntegralOpen G U) F).symm a))) =
      divisorRawSection G U K F a := by
  let g := genericDivisorProjection G K
  have hraw : divisorRawSection G U K F a =
      ((Scheme.Modules.pullback g).obj F).presheaf.map
        (homOfLE (divisorGenericOpen_preimage G U K).le).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app
          (divisorIntegralOpen G U).val a) := by
    have hu := pushforwardUnitSectionsMap_app (closedInclusion G.transverse) g
      (closedInclusion (genericPair G K).transverse) (genericProjection G K)
      (genericDivisorProjection_inclusion G K) F U.val a
    have hp :
        (eqToHom (congrArg
          (fun k : (genericPair G K).transverse.subscheme ⟶ G.X => k ⁻¹ᵁ U.val)
          (genericDivisorProjection_inclusion G K)).symm).op =
        (homOfLE (divisorGenericOpen_preimage G U K).le).op := Subsingleton.elim _ _
    exact hu.trans (congrArg (fun h => ((Scheme.Modules.pullback g).obj F).presheaf.map h
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app
        (divisorIntegralOpen G U).val a)) hp)
  have h := @affineTensorPullbackTopIso_unit
    G.transverse.subscheme (genericPair G K).transverse.subscheme g (divisorIntegralOpen G U)
    (divisorGenericOpen G U K) (divisorGenericAsSourceAlgebra G U K)
    (divisorFromSpec_square G U K) F inferInstance (divisorGenericOpen_preimage G U K).le a
  exact h.trans hraw.symm

private theorem divisorPullbackSectionEquiv_tmul (F : G.transverse.subscheme.Modules)
    [F.IsQuasicoherent] (k : K)
    (a : Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val) :
    divisorPullbackSectionEquiv G U K F (TensorProduct.tmul R k a) =
      SMul.smul k (divisorRawSection G U K F a) := by
  unfold divisorPullbackSectionEquiv
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.baseChange_tmul]
  change affineRestrictionTopEquiv (divisorGenericOpen G U K)
      ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F)
      ((divisorPullbackModelTopIso G U K F).hom
        (divisorTensorReassociate G U K
          ((bcSpecGamma (R := CommRingCat.of (AffineDivisorSections G U))).obj
            (F.restrict (divisorIntegralOpen G U).property.fromSpec))
          (TensorProduct.tmul R k
            ((affineRestrictionTopEquiv (divisorIntegralOpen G U) F).symm a)))) = _
  have ht := divisorTensorReassociate_tmul G U K
    ((bcSpecGamma (R := CommRingCat.of (AffineDivisorSections G U))).obj
      (F.restrict (divisorIntegralOpen G U).property.fromSpec)) k
    ((affineRestrictionTopEquiv (divisorIntegralOpen G U) F).symm a)
  refine (congrArg (fun z => affineRestrictionTopEquiv (divisorGenericOpen G U K)
    ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F)
      ((divisorPullbackModelTopIso G U K F).hom z)) ht).trans ?_
  rw [show TensorProduct.tmul (AffineDivisorSections G U)
      (algebraMap K (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k)
      ((affineRestrictionTopEquiv (divisorIntegralOpen G U) F).symm a) =
      SMul.smul (algebraMap K
        (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k)
        (TensorProduct.tmul (AffineDivisorSections G U) 1
          ((affineRestrictionTopEquiv (divisorIntegralOpen G U) F).symm a)) by
    simp only [SMul.smul_eq_hSMul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  simp only [SMul.smul_eq_hSMul, map_smul]
  refine (congrArg
    (fun z : ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj F).val.obj
        (op (divisorGenericOpen G U K).val) =>
      (algebraMap K (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k) • z)
    (divisorPullbackModelTopIso_unit G U K F a)).trans ?_
  have hs := baseScalars_pushforward (genericPair G K).toBase
    (divisorGenericBase G K) (closedInclusion (genericPair G K).transverse)
    rfl (genericOpen G K U).val k
  let H := (Scheme.Modules.pullback (genericDivisorProjection G K)).obj F
  let W := divisorGenericOpen G U K
  let z : H.val.obj (op W.val) := divisorRawSection G U K F a
  letI : Module (AffineDivisorSections (genericPair G K) (genericOpen G K U))
      (H.val.obj (op W.val)) := (H.val.obj (op W.val)).isModule
  change SMul.smul (algebraMap K
      (AffineDivisorSections (genericPair G K) (genericOpen G K U)) k) z =
    SMul.smul (restrictFunctionToD (genericPair G K) (genericOpen G K U)
      (baseOn (beta (genericPair G K)) (genericOpen G K U) k)) z
  exact congrArg
    (fun b : AffineDivisorSections (genericPair G K) (genericOpen G K U) => SMul.smul b z)
    hs.symm

private theorem divisorRawSection_baseChange_bijective
    (F : G.transverse.subscheme.Modules) [F.IsQuasicoherent] :
    Function.Bijective ((divisorRawSection G U K F).liftBaseChange K) := by
  have h : ((divisorRawSection G U K F).liftBaseChange K :
      TensorProduct R K
        (Sec G ((Scheme.Modules.pushforward (closedInclusion G.transverse)).obj F) U.val) -> _) =
      divisorPullbackSectionEquiv G U K F := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul k a =>
        simp only [LinearMap.liftBaseChange_tmul, divisorPullbackSectionEquiv_tmul,
          SMul.smul_eq_hSMul]
    | add x y hx hy => rw [map_add, divisorPullbackSectionEquiv_add, hx, hy]
  rw [h]
  exact (divisorPullbackSectionEquiv G U K F).bijective

private theorem divisorGenericBoundary_component (j : G.J) :
    ((pairDivisorBoundary (genericPair G K)).component j).val =
      ((flatPullbackBoundary (pairDivisorBoundary G)
        (Limits.pullback.fst (divisorIntegralBase G) (scalarExtension R K))).component j).val.comap
          (genericDivisorBaseChangeIso G K).hom := by
  rw [flatPullbackBoundary_component_val, <- Scheme.IdealSheafData.comap_comp]
  exact pairDivisorBoundary_generic_component G K j

private theorem divisorGenericBoundary_eq :
    flatPullbackBoundary
        (flatPullbackBoundary (pairDivisorBoundary G)
          (Limits.pullback.fst (divisorIntegralBase G) (scalarExtension R K)))
        (genericDivisorBaseChangeIso G K).hom = pairDivisorBoundary (genericPair G K) := by
  dsimp only [flatPullbackBoundary, pairDivisorBoundary, restrictBoundary, pairLogBoundary]
  congr 1
  funext j
  apply Subtype.ext
  exact (divisorGenericBoundary_component G K j).symm

private theorem divisorGenericLogObject_eq (q : Nat) :
    omegaLog
        (CategoryStruct.comp (genericDivisorBaseChangeIso G K).hom
          (Limits.pullback.snd (divisorIntegralBase G) (scalarExtension R K)))
        (flatPullbackBoundary
          (flatPullbackBoundary (pairDivisorBoundary G)
            (Limits.pullback.fst (divisorIntegralBase G) (scalarExtension R K)))
          (genericDivisorBaseChangeIso G K).hom) q =
      divisorLogSheaf (genericPair G K) q := by
  rw [genericDivisorBaseChangeIso_snd, divisorGenericBoundary_eq]
  rfl

private def divisorGenericLogPullbackIso (q : Nat) :
    Iso ((Scheme.Modules.pullback (genericDivisorProjection G K)).obj
        (divisorLogSheaf G q))
      (divisorLogSheaf (genericPair G K) q) := by
  letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let m := ((Scheme.Modules.pullbackPushforwardAdjunction
    (genericDivisorProjection G K)).homEquiv _ _).symm (genericDivisorLogSheafHom G K q)
  have hm := (congrArg
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Limits.pullback.fst (divisorIntegralBase G) (scalarExtension R K))).homEquiv _ _)
    (omegaLog_fractionFieldBaseChange_hom (divisorIntegralBase G)
      (pairDivisorBoundary G) K q)).trans
    (omegaLogBaseChangeHom_adjoint_scalar (divisorIntegralBase G) (pairDivisorBoundary G) K q)
  letI : IsIso m := by
    exact omegaLogOpenPullback_isIso
      (pX := divisorIntegralBase G) (B := pairDivisorBoundary G)
      (i := Limits.pullback.fst (divisorIntegralBase G) (scalarExtension R K))
      (pY := Limits.pullback.snd (divisorIntegralBase G) (scalarExtension R K))
      (hp := Limits.pullback.condition)
      (C := flatPullbackBoundary (pairDivisorBoundary G)
        (Limits.pullback.fst (divisorIntegralBase G) (scalarExtension R K)))
      (k := id) (hC := fun _ => rfl)
      (g := (genericDivisorBaseChangeIso G K).hom)
      (pZ := divisorGenericBase G K) (hq := genericDivisorBaseChangeIso_snd G K)
      (D := pairDivisorBoundary (genericPair G K)) (l := id)
      (hD := divisorGenericBoundary_component G K)
      (hpq := genericDivisorProjection_base G K)
      (hBD := pairDivisorBoundary_generic_component G K)
      (hDD := divisorGenericBoundary_eq G K) (hl := HEq.refl _)
      q (divisorGenericLogObject_eq G K q)
      (omegaLog_fractionFieldBaseChange (divisorIntegralBase G) (pairDivisorBoundary G) K q) hm
  exact asIso m

private theorem divisorGenericLogPullbackIso_adjoint (q : Nat) :
    (Scheme.Modules.pullbackPushforwardAdjunction (genericDivisorProjection G K)).homEquiv _ _
      (divisorGenericLogPullbackIso G K q).hom = genericDivisorLogSheafHom G K q := by
  change (Scheme.Modules.pullbackPushforwardAdjunction (genericDivisorProjection G K)).homEquiv _ _
    (((Scheme.Modules.pullbackPushforwardAdjunction (genericDivisorProjection G K)).homEquiv
      _ _).symm (genericDivisorLogSheafHom G K q)) = _
  exact Equiv.apply_symm_apply _ _

/-- The affine comparison on the actual closed divisor is the extension of its pullback. -/
theorem baseChangeN_bijective (q : Nat) : Function.Bijective (baseChangeN G U K q) := by
  let e := (Scheme.Modules.pushforward (closedInclusion (genericPair G K).transverse)).mapIso
    (divisorGenericLogPullbackIso G K q)
  let eSec := (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
    (op (genericOpen G K U).val)).hom
  have he : Function.Bijective eSec := ConcreteCategory.bijective_of_isIso
    (((baseLinear (genericPair G K).toBase).mapIso e).hom.hom.app
      (op (genericOpen G K U).val))
  have h : baseChangeN G U K q =
      eSec.comp ((divisorRawSection G U K (divisorLogSheaf G q)).liftBaseChange K) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    let i := closedInclusion G.transverse
    let g := genericDivisorProjection G K
    let j := closedInclusion (genericPair G K).transverse
    let f := genericProjection G K
    let F := divisorLogSheaf G q
    let H := divisorLogSheaf (genericPair G K) q
    have ha := divisorGenericLogPullbackIso_adjoint G K q
    have hu := pushforwardUnitSectionsMap_adjunction i g j f
      (genericDivisorProjection_inclusion G K) F H (divisorGenericLogPullbackIso G K q).hom
    have hv := congrArg (fun m => (Scheme.Modules.pushforward i).map m ≫
      (Scheme.Modules.pushforwardComp g i).hom.app H ≫
        eqToHom (congrArg (fun l => (Scheme.Modules.pushforward l).obj H)
          (genericDivisorProjection_inclusion G K)) ≫
          (Scheme.Modules.pushforwardComp j f).inv.app H) ha
    have hs := congrArg (fun m => m.val.app (op U.val) a) (hu.trans hv)
    have hsec : genericN G U K q a = eSec (divisorRawSection G U K F a) := hs.symm
    simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, baseChangeN_tmul,
      SMul.smul_eq_hSMul]
    exact (congrArg (fun z : NSK G K U q => k • z) hsec).trans
      (eSec.map_smul k (divisorRawSection G U K F a)).symm
  rw [h]
  exact he.comp (divisorRawSection_baseChange_bijective G U K (divisorLogSheaf G q))

end Projective.CommonResidue.GeometricSNC
/-!
The generic meromorphic comparisons follow the logarithmic word identities.
The helpers below use the actual Cartier pullback comparison.  In particular,
the local inverse powers are consequences of cartierTwist_pullback_affine.
-/

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology Projective.CommonResidue

noncomputable section

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

set_option backward.defeqAttrib.useBackward true

private local instance bcESourceAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) := (baseOn (beta G) U).toAlgebra

private local instance bcETargetAlgebra (V : (genericPair G K).X.affineOpens) :
    Algebra K (AffineSections (genericPair G K).X V) :=
  (baseOn (beta (genericPair G K)) V).toAlgebra

private local instance bcETargetAwayAlgebra
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V) :
    Algebra ((genericScheme G K).presheaf.obj (op V.val)) (Localization.Away C'.t) :=
  inferInstanceAs (Algebra (AffineSections (genericPair G K).X V) (Localization.Away C'.t))

private local instance bcESourceFunctionModule (F : G.X.Modules) (W : G.X.Opens) :
    Module (G.X.presheaf.obj (op W)) (Sec G F W) :=
  (F.val.obj (op W)).isModule

attribute [local instance] nativeSectionHAdd sectionNativeHAdd

private def bcGenericNumerator (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat) :
    AddMonoidHom (LocalM (localChart G U C) q)
      (LocalM (localChart (genericPair G K) V C') q) where
  toFun a := (chartMEquiv (genericPair G K) V C' q).symm
    (sectionRestrict (genericPair G K) (M (genericPair G K) q) h
      (genericM G U K q (chartMMap G U C q a)))
  map_zero' := by simp only [map_zero]
  map_add' a b := by simp only [map_add]

private theorem bcGenericNumerator_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat)
    (a : LocalM (localChart G U C) q) :
    chartMMap (genericPair G K) V C' q (bcGenericNumerator G K U C V C' h q a) =
      sectionRestrict (genericPair G K) (M (genericPair G K) q) h
        (genericM G U K q (chartMMap G U C q a)) :=
  (chartMEquiv (genericPair G K) V C' q).apply_symm_apply _

private theorem bcGenericNumerator_smul (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat)
    (a : AffineSections G.X U) (x : LocalM (localChart G U C) q) :
    bcGenericNumerator G K U C V C' h q (SMul.smul a x) =
      SMul.smul ((genericProjection G K).appLE U.val V.val h a)
        (bcGenericNumerator G K U C V C' h q x) := by
  apply (chartMMap_bijective (genericPair G K) V C' q).1
  rw [bcGenericNumerator_chart, chartMMap_smul, chartMMap_smul,
    bcGenericNumerator_chart]
  let phi := genericMSheafHom G K q
  let w : (M G q).val.obj (op U.val) := chartMMap G U C q x
  let rr := (M (genericPair G K) q).val.map (homOfLE h).op
  have hs : phi.val.app (op U.val) (a • w) =
      (genericProjection G K).app U.val a •
        (show (M (genericPair G K) q).val.obj (op (genericOpen G K U).val) from
          phi.val.app (op U.val) w) :=
    (phi.val.app (op U.val)).hom.map_smul a w
  have hr := (M (genericPair G K) q).val.map_smul (homOfLE h).op
    ((genericProjection G K).app U.val a) (phi.val.app (op U.val) w)
  exact (congrArg rr hs).trans hr

private theorem bcGenericNumerator_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat)
    (a : LocalM (localChart G U C) q) :
    bcGenericNumerator G K U C V C' h (q + 1) (localMD (localChart G U C) q a) =
      localMD (localChart (genericPair G K) V C') q
        (bcGenericNumerator G K U C V C' h q a) := by
  apply (chartMMap_bijective (genericPair G K) V C' (q + 1)).1
  rw [bcGenericNumerator_chart, <- chartM_d, genericM_d,
    <- chartM_d, bcGenericNumerator_chart]
  exact dM_restrict_open (genericPair G K) h q _

private theorem bcGenericNumerator_generator
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat)
    (a : AffineSections G.X U) (v : Fin q -> Sum (AffineSections G.X U) (Fin C.r)) :
    bcGenericNumerator G K U C V C' h q
      (weightedLogWedge R (AffineSections G.X U) C.y q a v) =
      SMul.smul ((genericProjection G K).appLE U.val V.val h a)
        (wedgeFin q (fun i => bcLocalSlot (genericPair G K) V C' false
          (bcPullSlot G K false U V h
            (Sum.map id (bcCoordinateFrame G U C false) (v i))))) := by
  apply (chartMMap_bijective (genericPair G K) V C' q).1
  let vs := fun i => Sum.map id (bcCoordinateFrame G U C false) (v i)
  let vt := fun i => bcPullSlot G K false U V h (vs i)
  have h0 := bcGenericNumerator_chart G K U C V C' h q
    (weightedLogWedge R (AffineSections G.X U) C.y q a v)
  have h1 := congrArg (fun z : Sec G (bcForms G false q) U.val =>
    sectionRestrict (genericPair G K) (bcForms (genericPair G K) false q) h
      (bcGeneric G K false U q z)) (bcChartMap_generator G U C false q a v)
  have h2 := bcGeneric_word G K false U V h q a vs
  have h3 := (bcWord_chart (genericPair G K) V C' false q
    ((genericProjection G K).appLE U.val V.val h a) vt).symm
  exact h0.trans (h1.trans (h2.trans h3))

private theorem bcGenericNumerator_dWedge
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat)
    (t : AffineSections G.X U) (x : LocalM (localChart G U C) q) :
    bcGenericNumerator G K U C V C' h (q + 1)
      (logWedgeLeft R (AffineSections G.X U) C.y q
        (LogCotangent.d R (AffineSections G.X U) C.y t) x) =
      logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
        (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
          ((genericProjection G K).appLE U.val V.val h t))
        (bcGenericNumerator G K U C V C' h q x) := by
  induction x using logForms_induction R (AffineSections G.X U) C.y q with
  | hz => simp only [map_zero]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hv a v =>
    let vt : Fin (q + 1) -> Sum (AffineSections G.X U) (Fin C.r) :=
      Fin.cons (Sum.inl t) v
    let w : Fin q -> LogCotangent K (AffineSections (genericPair G K).X V) C'.y :=
      fun i => bcLocalSlot (genericPair G K) V C' false
        (bcPullSlot G K false U V h (Sum.map id (bcCoordinateFrame G U C false) (v i)))
    let wt : Fin (q + 1) -> LogCotangent K (AffineSections (genericPair G K).X V) C'.y :=
      fun i => bcLocalSlot (genericPair G K) V C' false
        (bcPullSlot G K false U V h (Sum.map id (bcCoordinateFrame G U C false) (vt i)))
    let aK : AffineSections (genericPair G K).X V :=
      (genericProjection G K).appLE U.val V.val h a
    let dt := LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
      ((genericProjection G K).appLE U.val V.val h t)
    let W := logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q dt
    have hs : wt = Fin.cons dt w := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have h0 := congrArg (bcGenericNumerator G K U C V C' h (q + 1))
      (logWedgeLeft_weightedLogWedge R (AffineSections G.X U) C.y q (Sum.inl t) a v)
    have h1 := bcGenericNumerator_generator G K U C V C' h (q + 1) a vt
    have h2 := congrArg
      (fun z : LocalM (localChart (genericPair G K) V C') (q + 1) => aK • z)
      ((congrArg (wedgeFin (q + 1)) hs).trans
        (wedgeFin_cons K (AffineSections (genericPair G K).X V) C'.y q dt w).symm)
    have h3 := (W.map_smul aK (wedgeFin q w)).symm
    have h4 := congrArg W (bcGenericNumerator_generator G K U C V C' h q a v).symm
    exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

private theorem bcGenericNumerator_differentialNumerator
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q s : Nat)
    (x : LocalM (localChart G U C) q) :
    bcGenericNumerator G K U C V C' h (q + 1)
      -- Project dependency: IntrinsicPrincipalPartDifferential.lean (not in the attachment bundle).
      (Intrinsic.differentialNumerator R (AffineSections G.X U) C.y C.t q s x) =
      -- Project dependency: IntrinsicPrincipalPartDifferential.lean (not in the attachment bundle).
      Intrinsic.differentialNumerator K (AffineSections (genericPair G K).X V) C'.y
        ((genericProjection G K).appLE U.val V.val h C.t) q s
        (bcGenericNumerator G K U C V C' h q x) := by
  let F := bcGenericNumerator G K U C V C' h (q + 1)
  let dx := localMD (localChart G U C) q x
  let wx := logWedgeLeft R (AffineSections G.X U) C.y q
    (LogCotangent.d R (AffineSections G.X U) C.y C.t) x
  let tK : AffineSections (genericPair G K).X V :=
    (genericProjection G K).appLE U.val V.val h C.t
  have hs := F.map_sub (C.t • dx) (s • wx)
  have hleft := (bcGenericNumerator_smul G K U C V C' h (q + 1) C.t dx).trans
    (congrArg (fun z : LocalM (localChart (genericPair G K) V C') (q + 1) => tK • z)
      (bcGenericNumerator_d G K U C V C' h q x))
  have hright := (F.map_nsmul s wx).trans
    (congrArg (fun z : LocalM (localChart (genericPair G K) V C') (q + 1) => s • z)
      (bcGenericNumerator_dWedge G K U C V C' h q C.t x))
  exact hs.trans (congrArg₂
    (fun z w : LocalM (localChart (genericPair G K) V C') (q + 1) => z - w) hleft hright)

private theorem bcGenericTransverseUnit_exists (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) :
    exists v : Units (AffineSections (genericPair G K).X V),
      (genericProjection G K).appLE U.val V.val h C.t = v.val * C'.t := by
  apply bcRegularGeneratorsAssociated _ _ C'.transverseRegular
  have hp := affineIdealComap (pairTwistData G).val (genericProjection G K) U V h
  change (G.transverse.comap (genericProjection G K)).ideal V =
    (G.transverse.ideal U).map ((genericProjection G K).appLE U.val V.val h).hom at hp
  rw [C.transverseIdeal, Ideal.map_span, Set.image_singleton] at hp
  exact hp.symm.trans C'.transverseIdeal

private def bcGenericTransverseUnit (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) :
    Units (AffineSections (genericPair G K).X V) :=
  (bcGenericTransverseUnit_exists G K U C V C' h).choose

private theorem bcGenericTransverseUnit_equation (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) :
    (genericProjection G K).appLE U.val V.val h C.t =
      (bcGenericTransverseUnit G K U C V C' h).val * C'.t :=
  (bcGenericTransverseUnit_exists G K U C V C' h).choose_spec

private theorem bcGenericTwist_frame
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (s : Nat) :
    (cartierTwist (pairTwistData (genericPair G K)) s).val.map (homOfLE h).op
      ((genericCartierTwistSheafHom G K s).val.app (op U.val)
        (adaptedTwistFrame G U C s)) =
      SMul.smul ((Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s)
        (adaptedTwistFrame (genericPair G K) V C' s) := by
  let e := cartierTwist_affine (pairTwistData (genericPair G K)) V C'.t
    C'.transverseIdeal C'.transverseRegular s
  let eV := ((SheafOfModules.evaluation ((genericPair G K).X.ringCatSheaf.over V.val)
    (op (Over.mk (CategoryStruct.id V.val)))).mapIso e).toLinearEquiv
  let c := cartierTwist_pullback (genericProjection G K) (pairTwistData G)
    (effectiveCartierData_flatPullback (pairTwistData G) (genericProjection G K)).property s
  let eta := (Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).unit.app
    (cartierTwist (pairTwistData G) s)
  have he : eV (adaptedTwistFrame (genericPair G K) V C' s) =
      (1 : AffineSections (genericPair G K).X V) := by
    exact congrArg (fun f :
      Quiver.Hom (SheafOfModules.unit ((genericPair G K).X.ringCatSheaf.over V.val))
        (SheafOfModules.unit ((genericPair G K).X.ringCatSheaf.over V.val)) =>
      f.val.app (op (Over.mk (CategoryStruct.id V.val)))
        (1 : AffineSections (genericPair G K).X V)) e.inv_hom_id
  have hleft : (cartierTwist (pairTwistData (genericPair G K)) s).val.map (homOfLE h).op
      ((genericCartierTwistSheafHom G K s).val.app (op U.val)
        (adaptedTwistFrame G U C s)) =
      c.hom.val.app (op V.val)
        (((Scheme.Modules.pullback (genericProjection G K)).obj
          (cartierTwist (pairTwistData G) s)).val.map (homOfLE h).op
          (eta.val.app (op U.val) (adaptedTwistFrame G U C s))) := by
    have hn := PresheafOfModules.naturality_apply c.hom.val (homOfLE h).op
      (eta.val.app (op U.val) (adaptedTwistFrame G U C s))
    change (cartierTwist (pairTwistData (genericPair G K)) s).val.map (homOfLE h).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (genericProjection G K)).homEquiv
        _ _ c.hom).val.app (op U.val) (adaptedTwistFrame G U C s)) = _
    rw [Adjunction.homEquiv_apply]
    exact hn.symm
  apply eV.injective
  change eV ((cartierTwist (pairTwistData (genericPair G K)) s).val.map (homOfLE h).op
      ((genericCartierTwistSheafHom G K s).val.app (op U.val)
        (adaptedTwistFrame G U C s))) =
    eV (HSMul.hSMul ((Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s)
      (adaptedTwistFrame (genericPair G K) V C' s))
  rw [hleft, map_smul, he]
  change (show AffineSections (genericPair G K).X V from
    e.hom.val.app (op (Over.mk (CategoryStruct.id V.val)))
      (c.hom.val.app (op V.val)
        (((Scheme.Modules.pullback (genericProjection G K)).obj
          (cartierTwist (pairTwistData G) s)).val.map (homOfLE h).op
          (eta.val.app (op U.val) (adaptedTwistFrame G U C s))))) =
    (Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s * 1
  have hn := cartierTwist_pullback_affine (genericProjection G K) (pairTwistData G)
    (effectiveCartierData_flatPullback (pairTwistData G) (genericProjection G K)).property
    U V h C.t C'.t (bcGenericTransverseUnit G K U C V C' h)
    C.transverseIdeal C'.transverseIdeal C.transverseRegular C'.transverseRegular
    (bcGenericTransverseUnit_equation G K U C V C' h) s 1
  -- Compare the Cartesian twist frames through their associated Cartier data.
  simp only [c, eta, adaptedTwistFrame, e, pairTwistData, genericPair, AffineSections,
    map_one, mul_one, Units.inv_eq_val_inv] at hn ⊢
  convert hn using 1

private theorem bcGenericPole_frame
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q s : Nat)
    (a : LocalM (localChart G U C) q) :
    sectionRestrict (genericPair G K) (PoleSheaf (genericPair G K) q s) h
      (genericPole G U K q s (chartPoleMap G U C q s a)) =
      chartPoleMap (genericPair G K) V C' q s
        (SMul.smul ((Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s)
          (bcGenericNumerator G K U C V C' h q a)) := by
  let Mt := M (genericPair G K) q
  let Tt := cartierTwist (pairTwistData (genericPair G K)) s
  let x : (M G q).val.obj (op U.val) := chartMMap G U C q a
  let t := adaptedTwistFrame G U C s
  let x0 : Mt.val.obj (op (genericOpen G K U).val) :=
    (genericMSheafHom G K q).val.app (op U.val) x
  let t0 : Tt.val.obj (op (genericOpen G K U).val) :=
    (genericCartierTwistSheafHom G K s).val.app (op U.val) t
  let aK := bcGenericNumerator G K U C V C' h q a
  let u : AffineSections (genericPair G K).X V :=
    (Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s
  let xt : Mt.val.obj (op V.val) := chartMMap (genericPair G K) V C' q aK
  let tt := adaptedTwistFrame (genericPair G K) V C' s
  let B := (sheafTensorBilinearEquiv Mt Tt (sheafTensor Mt Tt) (CategoryStruct.id _)).1
    (op V.val)
  have hx : Mt.val.map (homOfLE h).op x0 = xt :=
    (bcGenericNumerator_chart G K U C V C' h q a).symm
  have ht : Tt.val.map (homOfLE h).op t0 = u • tt :=
    bcGenericTwist_frame G K U C V C' h s
  have hB : B xt (u • tt) = B (u • xt) tt :=
    ((B xt).map_smul u tt).trans
      (congrArg (fun f => f tt) (B.map_smul u xt)).symm
  have h1 := congrArg (fun z : PS G U.val q s =>
    sectionRestrict (genericPair G K) (PoleSheaf (genericPair G K) q s) h
      (genericPole G U K q s z)) (chartPoleMap_generator G U C q s a)
  have h2 := congrArg ((PoleSheaf (genericPair G K) q s).val.map (homOfLE h).op)
    (sheafTensorPushforward_section (genericProjection G K) (genericMSheafHom G K q)
      (genericCartierTwistSheafHom G K s) (op U.val) x t)
  have h3 := sheafTensorSection_restrict Mt Tt (homOfLE h).op x0 t0
  have h4 := congrArg₂ (fun z : Mt.val.obj (op V.val) =>
      fun w : Tt.val.obj (op V.val) => B z w) hx ht
  have h5 := (chartPoleMap_generator (genericPair G K) V C' q s (SMul.smul u aK)).trans
    (congrArg (fun z : MS (genericPair G K) V.val q => B z tt)
      (chartMMap_smul (genericPair G K) V C' q u aK))
  exact h1.trans (h2.trans (h3.trans (h4.trans (hB.trans h5.symm))))

private theorem bcTargetAway
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) :
    IsLocalization.Away ((genericProjection G K).appLE U.val V.val h C.t)
      (Localization.Away C'.t) := by
  rw [bcGenericTransverseUnit_equation]
  exact IsLocalization.Away.mul_of_isUnit'
    (R := AffineSections (genericPair G K).X V) _ _
    ((bcGenericTransverseUnit G K U C V C' h).isUnit.map
      (algebraMap (AffineSections (genericPair G K).X V) (Localization.Away C'.t)))

private def bcTargetDivide
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q s : Nat)
    (a : LocalM (localChart (genericPair G K) V C') q) :
    LocalE (localChart (genericPair G K) V C') q := by
  letI := bcTargetAway G K U C V C' h
  exact divide K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y
    ((genericProjection G K).appLE U.val V.val h C.t) q s a

set_option maxHeartbeats 600000 in
private theorem bcTargetDivide_change
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q s : Nat)
    (a : LocalM (localChart (genericPair G K) V C') q) :
    bcTargetDivide G K U C V C' h q s a =
      divide K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y C'.t q s
        (SMul.smul ((Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s) a) := by
  letI := bcTargetAway G K U C V C' h
  let v := bcGenericTransverseUnit G K U C V C' h
  have hv : v.val ^ s * (Inv.inv v).val ^ s = 1 := by
    rw [<- mul_pow, Units.mul_inv, one_pow]
  let p : AffineSections (genericPair G K).X V :=
    (genericProjection G K).appLE U.val V.val h C.t
  have hu : IsUnit (algebraMap (AffineSections (genericPair G K).X V)
      (Localization.Away C'.t) (p ^ s)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit p).pow s
  have hcancel : Function.Injective
      (fun z : LocalE (localChart (genericPair G K) V C') q => p ^ s • z) := by
    intro z1 z2 hz
    apply hu.isSMulRegular (LocalE (localChart (genericPair G K) V C') q)
    simpa only [IsScalarTower.algebraMap_smul] using hz
  apply hcancel
  let b : LocalM (localChart (genericPair G K) V C') q := (Inv.inv v).val ^ s • a
  let z := divide K (AffineSections (genericPair G K).X V) (Localization.Away C'.t)
    C'.y C'.t q s b
  let r := reg K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y q
  have hleft : p ^ s • bcTargetDivide G K U C V C' h q s a = r a :=
    divide_denom K (AffineSections (genericPair G K).X V) (Localization.Away C'.t)
      C'.y p q s a
  have ht : C'.t ^ s • z = r b :=
    divide_denom K (AffineSections (genericPair G K).X V) (Localization.Away C'.t)
      C'.y C'.t q s b
  have hp : p ^ s = v.val ^ s * C'.t ^ s :=
    (congrArg (fun x : AffineSections (genericPair G K).X V => x ^ s)
      (bcGenericTransverseUnit_equation G K U C V C' h)).trans (mul_pow _ _ _)
  have hr : r b = (Inv.inv v).val ^ s • r a := r.map_smul _ _
  have hright : p ^ s • z = r a := calc
    _ = (v.val ^ s * C'.t ^ s) • z := congrArg (fun x => x • z) hp
    _ = v.val ^ s • (C'.t ^ s • z) := mul_smul _ _ _
    _ = v.val ^ s • r b := congrArg (fun w => v.val ^ s • w) ht
    _ = v.val ^ s • ((Inv.inv v).val ^ s • r a) :=
      congrArg (fun w => v.val ^ s • w) hr
    _ = r a := (smul_smul _ _ _).trans
      ((congrArg (fun x : AffineSections (genericPair G K).X V => x • r a) hv).trans
        (one_smul _ _))
  exact hleft.trans hright.symm

private theorem bcTargetDivide_d
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q s : Nat)
    (a : LocalM (localChart (genericPair G K) V C') q) :
    localED (localChart (genericPair G K) V C') q
      (bcTargetDivide G K U C V C' h q s a) =
      bcTargetDivide G K U C V C' h (q + 1) (s + 1)
        -- Project dependency: IntrinsicPrincipalPartDifferential.lean (not in the attachment
        -- bundle).
        (Intrinsic.differentialNumerator K (AffineSections (genericPair G K).X V) C'.y
          ((genericProjection G K).appLE U.val V.val h C.t) q s a) := by
  letI := bcTargetAway G K U C V C' h
  -- Project dependency: IntrinsicPrincipalPartDifferential.lean (not in the attachment bundle).
  exact Intrinsic.dE_divide K (AffineSections (genericPair G K).X V)
    (Localization.Away C'.t) C'.y
    ((genericProjection G K).appLE U.val V.val h C.t) q s a

private theorem bcGenericE_divide
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q s : Nat)
    (a : LocalM (localChart G U C) q) :
    sectionRestrict (genericPair G K) (E (genericPair G K) q) h
      (genericE G U K q
        (chartEMap G U C q
          (divide R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q s a))) =
      chartEMap (genericPair G K) V C' q
        (bcTargetDivide G K U C V C' h q s
          (bcGenericNumerator G K U C V C' h q a)) := by
  let aK := bcGenericNumerator G K U C V C' h q a
  let bK := SMul.smul ((Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val ^ s) aK
  let r := sectionRestrict (genericPair G K) (E (genericPair G K) q) h
  have h1 := congrArg (fun z : ES G U.val q => r (genericE G U K q z))
    (chart_poleToE G U C q s a).symm
  have h2 := congrArg r (generic_poleToE G U K q s (chartPoleMap G U C q s a))
  have h3 := poleToE_restrict_open (genericPair G K) h q s
    (genericPole G U K q s (chartPoleMap G U C q s a))
  have h4 := congrArg (poleToE (genericPair G K) V.val q s)
    (bcGenericPole_frame G K U C V C' h q s a)
  have h5 := chart_poleToE (genericPair G K) V C' q s bK
  have h6 := congrArg (chartEMap (genericPair G K) V C' q)
    (bcTargetDivide_change G K U C V C' h q s aK).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

private theorem bcLocalFraction (C : SmoothLogChart R) (q : Nat) (x : LocalE C q) :
    exists s : Nat, exists a : LocalM C q,
      x = divide R C.P (Localization.Away C.t) C.y C.t q s a := by
  letI := reg_isLocalizedModule R C.P (Localization.Away C.t) C.y C.t q
  obtain ⟨pair, hpair⟩ := IsLocalizedModule.surj (Submonoid.powers C.t)
    (reg R C.P (Localization.Away C.t) C.y q) x
  obtain ⟨s, hs⟩ :=
    (Submonoid.mem_powers_iff pair.2.val C.t).mp pair.2.property
  refine Exists.intro s (Exists.intro pair.1 ?_)
  have hd : SMul.smul (C.t ^ s) x = reg R C.P (Localization.Away C.t) C.y q pair.1 := by
    rw [hs]
    exact hpair
  have hu : IsUnit (algebraMap C.P (Localization.Away C.t) (C.t ^ s)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit C.t).pow s
  apply hu.isSMulRegular (LocalE C q)
  change SMul.smul (C.t ^ s) x = SMul.smul (C.t ^ s)
    (divide R C.P (Localization.Away C.t) C.y C.t q s pair.1)
  simp only [SMul.smul_eq_hSMul] at hd ⊢
  rw [divide_denom]
  exact hd

private theorem bcGenericE_d_of_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : ES G U.val q) :
    genericE G U K (q + 1) (dE G U.val q a) =
      dEK G U K q (genericE G U K q a) := by
  let x := ((chartEMap_bijective G U C q).2 a).choose
  have hx : chartEMap G U C q x = a := ((chartEMap_bijective G U C q).2 a).choose_spec
  let hf := bcLocalFraction (localChart G U C) q x
  let s := hf.choose
  let w := hf.choose_spec.choose
  have hw : x = divide R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q s w :=
    hf.choose_spec.choose_spec
  let frac : LocalE (localChart G U C) q :=
    divide R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q s w
  have ha : chartEMap G U C q frac = a := (congrArg (chartEMap G U C q) hw).symm.trans hx
  let F : ES G U.val q -> ESK G K U (q + 1) :=
    fun z => genericE G U K (q + 1) (dE G U.val q z)
  let H : ES G U.val q -> ESK G K U (q + 1) :=
    fun z => dEK G U K q (genericE G U K q z)
  suffices hh : F (chartEMap G U C q frac) = H (chartEMap G U C q frac) by
    exact (congrArg F ha).symm.trans (hh.trans (congrArg H ha))
  apply adaptedSections_ext (genericPair G K) (E (genericPair G K) (q + 1))
    (genericOpen G K U).val
  intro c hc
  let num := Intrinsic.differentialNumerator R (AffineSections G.X U) C.y C.t q s w
  let wK := bcGenericNumerator G K U C c.U c.chart hc q w
  let rr := sectionRestrict (genericPair G K) (E (genericPair G K) (q + 1)) hc
  have hs := (chartE_d G U C q frac).trans
    (congrArg (chartEMap G U C (q + 1))
      (Intrinsic.dE_divide R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q s w))
  have h1 := congrArg (fun z : ES G U.val (q + 1) => rr (genericE G U K (q + 1) z)) hs
  have h2 := bcGenericE_divide G K U C c.U c.chart hc (q + 1) (s + 1) num
  have h3 := congrArg (fun z : LocalM (localChart (genericPair G K) c.U c.chart) (q + 1) =>
    chartEMap (genericPair G K) c.U c.chart (q + 1)
      (bcTargetDivide G K U C c.U c.chart hc (q + 1) (s + 1) z))
        (bcGenericNumerator_differentialNumerator G K U C c.U c.chart hc q s w)
  have k1 := dE_restrict_open (genericPair G K) hc q
    (genericE G U K q (chartEMap G U C q frac))
  have k2 := congrArg (dE (genericPair G K) c.U.val q)
    (bcGenericE_divide G K U C c.U c.chart hc q s w)
  have k3 := chartE_d (genericPair G K) c.U c.chart q
    (bcTargetDivide G K U C c.U c.chart hc q s wK)
  have k4 := congrArg (chartEMap (genericPair G K) c.U c.chart (q + 1))
    (bcTargetDivide_d G K U C c.U c.chart hc q s wK)
  exact (h1.trans (h2.trans h3)).trans (k1.trans (k2.trans (k3.trans k4))).symm

omit [IsDomain R] in
/-- Pullback to the actual generic fibre commutes with the meromorphic differential. -/
theorem genericE_d (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (q : Nat) (a : ES G U.val q) :
    genericE G U K (q + 1) (dE G U.val q a) =
      dEK G U K q (genericE G U K q a) := by
  apply genericAdaptedSections_ext G K (E (genericPair G K) (q + 1)) U
  intro c hc
  have h1 := (genericE_restrict G U K c.U hc (q + 1) (dE G U.val q a)).symm
  have h2 := congrArg (genericE G c.U K (q + 1)) (dE_restrict_open G hc q a)
  have h3 := bcGenericE_d_of_chart G K c.U c.chart q (restrictES G hc q a)
  have h4 := congrArg (dEK G c.U K q) (genericE_restrict G U K c.U hc q a)
  have h5 := (dE_restrict_open (genericPair G K) (genericOpen_mono G K hc) q
    (genericE G U K q a)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem bcReg_mem_L (C : SmoothLogChart R) (q : Nat) (a : LocalM C q) :
    Membership.mem (LocalL C q) (reg R C.P (Localization.Away C.t) C.y q a) := by
  cases q with
  | zero =>
    refine Exists.intro a ?_
    simp only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul]
  | succ q => exact Submodule.mem_sup_left (Exists.intro a rfl)

private theorem bcLogToE_regular (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    logToE G U.val q (regularToLog G U.val q (chartMMap G U C q a)) =
      chartEMap G U C q (reg R (AffineSections G.X U) (Localization.Away C.t) C.y q a) := by
  rw [show regularToLog G U.val q (chartMMap G U C q a) =
      chartLMap G U C q (Subtype.mk _ (bcReg_mem_L (localChart G U C) q a)) from
    (chartLMap_reg G U C q a (bcReg_mem_L (localChart G U C) q a)).symm]
  exact chart_logToE G U C q _

private theorem bcLogToE_chart_normal (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    logToE G U.val (q + 1)
      (leftWedgeL G U.val q (transverseLogSection G U C)
        (regularToLog G U.val q (chartMMap G U C q a))) =
      chartEMap G U C (q + 1)
        (logWedge R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q a) := by
  let z := logWedge R (localChart G U C).P (Localization.Away (localChart G U C).t)
    (localChart G U C).y (localChart G U C).t q a
  have hm : Membership.mem (LocalL (localChart G U C) (q + 1)) z :=
    Submodule.mem_sup_right (Exists.intro a rfl)
  have h1 := congrArg (logToE G U.val (q + 1))
    (chartLMap_logWedge G U C q a hm).symm
  exact h1.trans (chart_logToE G U C (q + 1) (Subtype.mk z hm))

private theorem bcDegree_smul (U : G.X.affineOpens) {p q : Nat} (e : p = q)
    (a : AffineSections G.X U) (x : MS G U.val p) :
    Eq.mp (congrArg (fun j => (MS G U.val j : Type)) e)
        (functionSMul G (M G p) U a x) =
      functionSMul G (M G q) U a
        (Eq.mp (congrArg (fun j => (MS G U.val j : Type)) e) x) := by
  subst q
  rfl

private theorem bcDLeftWedge_smul (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (u t : AffineSections G.X U) (a : LocalM (localChart G U C) q) :
    Eq.mp (congrArg (fun j => (MS G U.val j : Type)) (Nat.add_comm 1 q))
      (wedgeMS G U.val 1 q
        (functionSMul G (M G 1) U u
          ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t))
        (chartMMap G U C q a)) =
      chartMMap G U C (q + 1)
        (SMul.smul u (logWedgeLeft R (AffineSections G.X U) C.y q
          (LogCotangent.d R (AffineSections G.X U) C.y t) a)) := by
  have hs : wedgeMS G U.val 1 q
      (functionSMul G (M G 1) U u
        ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t))
      (chartMMap G U C q a) =
      functionSMul G (M G (1 + q)) U u
        (wedgeMS G U.val 1 q
          ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t)
          (chartMMap G U C q a)) := by
    let W := sheafExteriorWedgeBilinear
      (logCotangentSheaf G.toBase (pairLogBoundary G)) 1 q (op U.val)
    let x : MS G U.val 1 :=
      (omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t
    let y := chartMMap G U C q a
    have hleft : wedgeMS G U.val 1 q
        (functionSMul G (M G 1) U u x) y = W (u • x) y :=
      sheafExteriorWedge_tmul
        (logCotangentSheaf G.toBase (pairLogBoundary G)) 1 q (op U.val) _ _
    have hright : wedgeMS G U.val 1 q x y = W x y :=
      sheafExteriorWedge_tmul
        (logCotangentSheaf G.toBase (pairLogBoundary G)) 1 q (op U.val) x y
    exact hleft.trans ((congrArg (fun f => f y) (W.map_smul u x)).trans
      (congrArg (fun z => u • z) hright.symm))
  have h1 := congrArg
    (Eq.mp (congrArg (fun j => (MS G U.val j : Type)) (Nat.add_comm 1 q))) hs
  have h2 := bcDegree_smul G U (Nat.add_comm 1 q) u
    (wedgeMS G U.val 1 q
      ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t)
      (chartMMap G U C q a))
  have h3 := congrArg (functionSMul G (M G (q + 1)) U u)
    (chartMMap_dLeftWedge G U C q t a)
  have h4 := chartMMap_smul G U C (q + 1) u
    (logWedgeLeft R (AffineSections G.X U) C.y q
      (LogCotangent.d R (AffineSections G.X U) C.y t) a)
  exact h1.trans (h2.trans (h3.trans h4.symm))

private theorem bcLogToE_normal_frame (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (f : LogFrame (pairAugmentedBoundary G) U.val)
    (hf : f.label = (adaptedTransverseFrame G U C).label)
    (a : LocalM (localChart G U C) q) :
    logToE G U.val (q + 1)
      (leftWedgeL G U.val q
        ((omegaLogDerivation G.toBase (pairAugmentedBoundary G)).logValue (op U.val) f)
        (regularToLog G U.val q (chartMMap G U C q a))) =
      chartEMap G U C (q + 1)
        (logWedge R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q a +
          reg R (AffineSections G.X U) (Localization.Away C.t) C.y (q + 1)
            (SMul.smul (Inv.inv (bcTransverseUnit G U C f hf)).val
              (logWedgeLeft R (AffineSections G.X U) C.y q
                (LogCotangent.d R (AffineSections G.X U) C.y
                  (bcTransverseUnit G U C f hf).val) a))) := by
  let b : MS G U.val 1 :=
    functionSMul G (M G 1) U (Inv.inv (bcTransverseUnit G U C f hf)).val
      ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d
        (bcTransverseUnit G U C f hf).val)
  have ha : leftWedgeL G U.val q
      (transverseLogSection G U C + regularToLog G U.val 1 b)
      (regularToLog G U.val q (chartMMap G U C q a)) =
      leftWedgeL G U.val q (transverseLogSection G U C)
        (regularToLog G U.val q (chartMMap G U C q a)) +
      leftWedgeL G U.val q (regularToLog G U.val 1 b)
        (regularToLog G U.val q (chartMMap G U C q a)) := by
    let cast := (eqToHom (congrArg (L G) (Nat.add_comm 1 q))).val.app (op U.val)
    let B := sheafExteriorWedgeBilinear (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
      1 q (op U.val)
    let z := regularToLog G U.val q (chartMMap G U C q a)
    simp only [leftWedgeL, L, omegaLog, omegaLogWedge, sheafExteriorWedge_tmul]
    exact (congrArg (fun w => cast w)
      (congrArg (fun h => h z) (B.map_add (transverseLogSection G U C)
        (regularToLog G U.val 1 b)))).trans
          (cast.hom.map_add (B (transverseLogSection G U C) z)
            (B (regularToLog G U.val 1 b) z))
  let m := SMul.smul (Inv.inv (bcTransverseUnit G U C f hf)).val
    (logWedgeLeft R (AffineSections G.X U) C.y q
      (LogCotangent.d R (AffineSections G.X U) C.y (bcTransverseUnit G U C f hf).val) a)
  have h0 := congrArg (fun z : LS G U.val 1 =>
    logToE G U.val (q + 1) (leftWedgeL G U.val q z
      (regularToLog G U.val q (chartMMap G U C q a))))
        (bcTransverse_logValue G U C f hf)
  have h1 := congrArg (logToE G U.val (q + 1)) ha
  have h2 := (logToE G U.val (q + 1)).map_add
    (leftWedgeL G U.val q (transverseLogSection G U C)
      (regularToLog G U.val q (chartMMap G U C q a)))
    (leftWedgeL G U.val q (regularToLog G U.val 1 b)
      (regularToLog G U.val q (chartMMap G U C q a)))
  have hr1 := congrArg (logToE G U.val (q + 1))
    (bcRegular_leftWedge G U q b (chartMMap G U C q a))
  have hr2 := congrArg (fun z : MS G U.val (q + 1) =>
    logToE G U.val (q + 1) (regularToLog G U.val (q + 1) z))
      (bcDLeftWedge_smul G U C q (Inv.inv (bcTransverseUnit G U C f hf)).val
        (bcTransverseUnit G U C f hf).val a)
  have hr3 := bcLogToE_regular G U C (q + 1) m
  have h3 := congrArg₂ (fun z w : ES G U.val (q + 1) => z + w)
    (bcLogToE_chart_normal G U C q a) (hr1.trans (hr2.trans hr3))
  have h4 := (chartEMap G U C (q + 1)).map_add
    (logWedge R (AffineSections G.X U) (Localization.Away C.t) C.y C.t q a)
    (reg R (AffineSections G.X U) (Localization.Away C.t) C.y (q + 1) m)
  exact h0.trans (h1.trans (h2.trans (h3.trans h4.symm)))

private def bcPulledNormalFrame (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens)
    (h : V.val <= (genericOpen G K U).val) :
    LogFrame (pairAugmentedBoundary (genericPair G K)) V.val :=
  (adaptedTransverseFrame G U C).pullbackTo G.toBase (pairAugmentedBoundary G)
    (genericProjection G K) (pairAugmentedBoundary (genericPair G K)) id
    (pairAugmentedBoundary_generic_component G K) V h

private theorem bcPulledNormalFrame_label (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) :
    (bcPulledNormalFrame G K U C V h).label =
      (adaptedTransverseFrame (genericPair G K) V C').label := by
  simp only [bcPulledNormalFrame, LogFrame.pullbackTo_label, adaptedTransverseFrame,
    Equiv.symm_apply_apply, Function.id_def]

private theorem bcPulledNormalFrame_value (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens)
    (h : V.val <= (genericOpen G K U).val) :
    (bcPulledNormalFrame G K U C V h).value =
      (genericProjection G K).appLE U.val V.val h C.t := by
  rw [bcPulledNormalFrame, LogFrame.pullbackTo_value]
  simp only [adaptedTransverseFrame, LogFrame.value, homOfLE_refl,
    op_id]
  exact congrArg ((genericProjection G K).appLE U.val V.val h)
    (ConcreteCategory.congr_hom (G.X.presheaf.map_id (op U.val)) C.t)

private theorem bcPulledNormalFrame_unit (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) :
    bcTransverseUnit (genericPair G K) V C' (bcPulledNormalFrame G K U C V h)
        (bcPulledNormalFrame_label G K U C V C' h) =
      bcGenericTransverseUnit G K U C V C' h := by
  apply Units.ext
  apply C'.transverseRegular
  exact (mul_comm _ _).trans
    ((bcTransverseUnit_equation (genericPair G K) V C'
      (bcPulledNormalFrame G K U C V h)
      (bcPulledNormalFrame_label G K U C V C' h)).symm.trans
        ((bcPulledNormalFrame_value G K U C V h).trans
          ((bcGenericTransverseUnit_equation G K U C V C' h).trans (mul_comm _ _))))

set_option maxHeartbeats 600000 in
private theorem bcTargetDivide_normal
    (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : (genericPair G K).X.affineOpens) (C' : AdaptedChartOn (genericPair G K) V)
    (h : V.val <= (genericOpen G K U).val) (q : Nat)
    (a : LocalM (localChart (genericPair G K) V C') q) :
    bcTargetDivide G K U C V C' h (q + 1) 1
      (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
        (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
          ((genericProjection G K).appLE U.val V.val h C.t)) a) =
      logWedge K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y C'.t q a +
        reg K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y (q + 1)
          (SMul.smul (Inv.inv (bcGenericTransverseUnit G K U C V C' h)).val
            (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
              (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
                (bcGenericTransverseUnit G K U C V C' h).val) a)) := by
  letI := bcTargetAway G K U C V C' h
  let v := bcGenericTransverseUnit G K U C V C' h
  let p : AffineSections (genericPair G K).X V :=
    (genericProjection G K).appLE U.val V.val h C.t
  have hu : IsUnit (algebraMap (AffineSections (genericPair G K).X V)
      (Localization.Away C'.t) p) := IsLocalization.Away.algebraMap_isUnit p
  have hcancel : Function.Injective
      (fun z : LocalE (localChart (genericPair G K) V C') (q + 1) => p • z) := by
    intro z1 z2 hz
    apply hu.isSMulRegular (LocalE (localChart (genericPair G K) V C') (q + 1))
    simpa only [IsScalarTower.algebraMap_smul] using hz
  apply hcancel
  have hden : SMul.smul C'.t
      (logWedge K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y C'.t q a) =
      reg K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y (q + 1)
        (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
          (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y C'.t) a) := by
    simpa only [SMul.smul_eq_hSMul, logWedge, LinearMap.comp_apply, pow_one] using
      divide_denom K (AffineSections (genericPair G K).X V) (Localization.Away C'.t)
        C'.y C'.t (q + 1) 1
        (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
          (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y C'.t) a)
  have hc : v.val * (C'.t * (Inv.inv v).val) = C'.t := by
    calc
      _ = C'.t * (v.val * (Inv.inv v).val) := by ring
      _ = C'.t := by rw [Units.mul_inv, mul_one]
  have hp : SMul.smul (show AffineSections (genericPair G K).X V from
      (genericProjection G K).appLE U.val V.val h C.t)
      (bcTargetDivide G K U C V C' h (q + 1) 1
        (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
          (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
            ((genericProjection G K).appLE U.val V.val h C.t)) a)) =
      reg K (AffineSections (genericPair G K).X V) (Localization.Away C'.t) C'.y (q + 1)
        (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
          (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
            ((genericProjection G K).appLE U.val V.val h C.t)) a) := by
    simpa only [SMul.smul_eq_hSMul, bcTargetDivide, pow_one] using
      divide_denom K (AffineSections (genericPair G K).X V) (Localization.Away C'.t)
        C'.y ((genericProjection G K).appLE U.val V.val h C.t) (q + 1) 1
        (logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
          (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y
            ((genericProjection G K).appLE U.val V.val h C.t)) a)
  simp only [SMul.smul_eq_hSMul] at hden hp ⊢
  change p • (bcTargetDivide G K U C V C' h (q + 1) 1 _) = p • _
  refine hp.trans ?_
  let b := logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
    (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y v.val) a
  let c := logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
    (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y C'.t) a
  let r := reg K (AffineSections (genericPair G K).X V) (Localization.Away C'.t)
    C'.y (q + 1)
  let l := logWedge K (AffineSections (genericPair G K).X V)
    (Localization.Away C'.t) C'.y C'.t q a
  have hd : logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
      (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y p) a =
      v.val • c + C'.t • b := by
    refine (congrArg (fun x : AffineSections (genericPair G K).X V =>
      logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q
        (LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y x) a)
      (bcGenericTransverseUnit_equation G K U C V C' h)).trans ?_
    have hh := congrArg (fun x : LogCotangent K (AffineSections (genericPair G K).X V) C'.y =>
      logWedgeLeft K (AffineSections (genericPair G K).X V) C'.y q x a)
      ((LogCotangent.d K (AffineSections (genericPair G K).X V) C'.y).leibniz v.val C'.t)
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using hh
  have hpv : p * (Inv.inv v).val = C'.t := by
    exact (congrArg (fun x : AffineSections (genericPair G K).X V =>
      x * (Inv.inv v).val) (bcGenericTransverseUnit_equation G K U C V C' h)).trans
        ((mul_assoc _ _ _).trans hc)
  calc
    _ = v.val • r c + C'.t • r b := (congrArg r hd).trans
      ((r.map_add (v.val • c) (C'.t • b)).trans
        (congrArg₂ (fun x y : LocalE (localChart (genericPair G K) V C') (q + 1) => x + y)
          (r.map_smul v.val c) (r.map_smul C'.t b)))
    _ = p • (logWedge K (AffineSections (genericPair G K).X V)
        (Localization.Away C'.t) C'.y C'.t q a + r ((Inv.inv v).val • b)) := by
      have hl : p • l = v.val • r c :=
        (congrArg (fun x : AffineSections (genericPair G K).X V => x • l)
          (bcGenericTransverseUnit_equation G K U C V C' h)).trans
            ((mul_smul _ _ _).trans (congrArg (fun z => v.val • z) hden))
      have hr : p • r ((Inv.inv v).val • b) = C'.t • r b :=
        (congrArg (fun z => p • z) (r.map_smul (Inv.inv v).val b)).trans
          ((smul_smul _ _ _).trans
            (congrArg (fun x : AffineSections (genericPair G K).X V => x • r b) hpv))
      exact ((smul_add p l (r ((Inv.inv v).val • b))).trans
        (congrArg₂ (fun x y : LocalE (localChart (genericPair G K) V C') (q + 1) => x + y)
          hl hr)).symm

private theorem bcGeneric_log_regular (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    genericE G U K q
        (logToE G U.val q (regularToLog G U.val q (chartMMap G U C q a))) =
      logToEK G U K q
        (genericL G U K q (regularToLog G U.val q (chartMMap G U C q a))) := by
  apply adaptedSections_ext (genericPair G K) (E (genericPair G K) q)
    (genericOpen G K U).val
  intro c hc
  let aK := bcGenericNumerator G K U C c.U c.chart hc q a
  let rr := sectionRestrict (genericPair G K) (E (genericPair G K) q) hc
  have h0 := congrArg (fun z : ES G U.val q => rr (genericE G U K q z))
    (bcLogToE_regular G U C q a)
  have h1 : rr (genericE G U K q
      (chartEMap G U C q (reg R (AffineSections G.X U) (Localization.Away C.t) C.y q a))) =
      chartEMap (genericPair G K) c.U c.chart q
        (reg K (AffineSections (genericPair G K).X c.U) (Localization.Away c.chart.t)
          c.chart.y q aK) := by
    simpa only [bcTargetDivide, divide, LinearMap.coe_mk, AddHom.coe_mk,
      pow_zero, one_smul] using bcGenericE_divide G K U C c.U c.chart hc q 0 a
  have k0 := congrArg (fun z : LSK G K U q => rr (logToEK G U K q z))
    (genericL_regularToLog G K U q (chartMMap G U C q a))
  have k1 := logToE_restrict_open (genericPair G K) hc q
    (regularToLog (genericPair G K) (genericOpen G K U).val q
      (genericM G U K q (chartMMap G U C q a)))
  have k2 := congrArg (logToE (genericPair G K) c.U.val q)
    (regularToLog_restrict (genericPair G K) hc q
      (genericM G U K q (chartMMap G U C q a)))
  have k3 := congrArg (fun z : MS (genericPair G K) c.U.val q =>
    logToE (genericPair G K) c.U.val q (regularToLog (genericPair G K) c.U.val q z))
      (bcGenericNumerator_chart G K U C c.U c.chart hc q a).symm
  have k4 := bcLogToE_regular (genericPair G K) c.U c.chart q aK
  exact (h0.trans h1).trans (k0.trans (k1.trans (k2.trans (k3.trans k4)))).symm

private theorem bcGeneric_log_normal (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    genericE G U K (q + 1)
      (logToE G U.val (q + 1)
        (leftWedgeL G U.val q (transverseLogSection G U C)
          (regularToLog G U.val q (chartMMap G U C q a)))) =
      logToEK G U K (q + 1)
        (genericL G U K (q + 1)
          (leftWedgeL G U.val q (transverseLogSection G U C)
            (regularToLog G U.val q (chartMMap G U C q a)))) := by
  apply adaptedSections_ext (genericPair G K) (E (genericPair G K) (q + 1))
    (genericOpen G K U).val
  intro c hc
  let aK := bcGenericNumerator G K U C c.U c.chart hc q a
  let rr := sectionRestrict (genericPair G K) (E (genericPair G K) (q + 1)) hc
  let frame := bcPulledNormalFrame G K U C c.U hc
  let eta := leftWedgeL G U.val q (transverseLogSection G U C)
    (regularToLog G U.val q (chartMMap G U C q a))
  have h0 := congrArg (fun z : ES G U.val (q + 1) => rr (genericE G U K (q + 1) z))
    (bcLogToE_chart_normal G U C q a)
  have h1 := bcGenericE_divide G K U C c.U c.chart hc (q + 1) 1
    (logWedgeLeft R (AffineSections G.X U) C.y q
      (LogCotangent.d R (AffineSections G.X U) C.y C.t) a)
  have h2 := congrArg (fun z : LocalM (localChart (genericPair G K) c.U c.chart) (q + 1) =>
    chartEMap (genericPair G K) c.U c.chart (q + 1)
      (bcTargetDivide G K U C c.U c.chart hc (q + 1) 1 z))
        (bcGenericNumerator_dWedge G K U C c.U c.chart hc q C.t a)
  have h3 := congrArg (chartEMap (genericPair G K) c.U c.chart (q + 1))
    (bcTargetDivide_normal G K U C c.U c.chart hc q aK)
  have k0 := logToE_restrict_open (genericPair G K) hc (q + 1)
    (genericL G U K (q + 1) eta)
  have k1 := congrArg (logToE (genericPair G K) c.U.val (q + 1))
    (bcGeneric_leftWedge G K U c.U hc q (adaptedTransverseFrame G U C)
      (chartMMap G U C q a))
  have k2 := congrArg (fun z : MS (genericPair G K) c.U.val q =>
    logToE (genericPair G K) c.U.val (q + 1)
      (leftWedgeL (genericPair G K) c.U.val q
        ((omegaLogDerivation (genericPair G K).toBase
          (pairAugmentedBoundary (genericPair G K))).logValue (op c.U.val) frame)
        (regularToLog (genericPair G K) c.U.val q z)))
      (bcGenericNumerator_chart G K U C c.U c.chart hc q a).symm
  have k3 := bcLogToE_normal_frame (genericPair G K) c.U c.chart q frame
    (bcPulledNormalFrame_label G K U C c.U c.chart hc) aK
  have k4 := congrArg (fun v : Units (AffineSections (genericPair G K).X c.U) =>
    chartEMap (genericPair G K) c.U c.chart (q + 1)
      (logWedge K (AffineSections (genericPair G K).X c.U)
          (Localization.Away c.chart.t) c.chart.y c.chart.t q aK +
        reg K (AffineSections (genericPair G K).X c.U)
          (Localization.Away c.chart.t) c.chart.y (q + 1)
          (SMul.smul (Inv.inv v).val
            (logWedgeLeft K (AffineSections (genericPair G K).X c.U) c.chart.y q
              (LogCotangent.d K (AffineSections (genericPair G K).X c.U) c.chart.y v.val) aK))))
      (bcPulledNormalFrame_unit G K U C c.U c.chart hc)
  exact (h0.trans (h1.trans (h2.trans h3))).trans
    (k0.trans (k1.trans (k2.trans (k3.trans k4)))).symm

private theorem bcGeneric_logToE_of_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LS G U.val q) :
    genericE G U K q (logToE G U.val q a) =
      logToEK G U K q (genericL G U K q a) := by
  cases q with
  | zero =>
    let F := (genericE G U K 0).toAddMonoidHom.comp (logToE G U.val 0).toAddMonoidHom
    let H := (logToEK G U K 0).toAddMonoidHom.comp (genericL G U K 0).toAddMonoidHom
    obtain ⟨x, hx⟩ := (chartLMap_bijective G U C 0).2 a
    obtain ⟨w, hw⟩ := x.property
    let z : LocalL (localChart G U C) 0 :=
      Subtype.mk _ (bcReg_mem_L (localChart G U C) 0 w)
    have hz : x = z := by
      apply Subtype.ext
      simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw.symm
    have hc : a = regularToLog G U.val 0 (chartMMap G U C 0 w) :=
      hx.symm.trans ((congrArg (chartLMap G U C 0) hz).trans
        (chartLMap_reg G U C 0 w z.property))
    exact (congrArg F hc).trans
      ((bcGeneric_log_regular G K U C 0 w).trans (congrArg H hc).symm)
  | succ q =>
    let F := (genericE G U K (q + 1)).toAddMonoidHom.comp
      (logToE G U.val (q + 1)).toAddMonoidHom
    let H := (logToEK G U K (q + 1)).toAddMonoidHom.comp
      (genericL G U K (q + 1)).toAddMonoidHom
    obtain ⟨r, w, hrw⟩ := bcLog_decomposition G U C q a
    obtain ⟨b, hb⟩ := (chartMMap_bijective G U C (q + 1)).2 r
    obtain ⟨c, hc⟩ := (chartMMap_bijective G U C q).2 w
    let u : LS G U.val (q + 1) := regularToLog G U.val (q + 1) r
    let v : LS G U.val (q + 1) := leftWedgeL G U.val q (transverseLogSection G U C)
      (regularToLog G U.val q w)
    have hu0 := congrArg (regularToLog G U.val (q + 1)) hb
    have hv0 := congrArg (fun z : MS G U.val q =>
      (show LS G U.val (q + 1) from leftWedgeL G U.val q (transverseLogSection G U C)
        (regularToLog G U.val q z))) hc
    have hu : F u = H u := (congrArg F hu0).symm.trans
      ((bcGeneric_log_regular G K U C (q + 1) b).trans (congrArg H hu0))
    have hv : F v = H v := (congrArg F hv0).symm.trans
      ((bcGeneric_log_normal G K U C q c).trans (congrArg H hv0))
    have ha : a = u + v := hrw
    exact (congrArg F ha).trans ((F.map_add u v).trans
      ((congrArg₂ (fun x y : ESK G K U (q + 1) => x + y) hu hv).trans
        ((H.map_add u v).symm.trans (congrArg H ha.symm))))

omit [IsDomain R] in
/-- The logarithmic inclusion is compatible with actual generic pullback. -/
theorem generic_logToE (G : RelativeStrictSNCPair R n) (U : G.X.affineOpens)
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (q : Nat) (a : LS G U.val q) :
    genericE G U K q (logToE G U.val q a) =
      logToEK G U K q (genericL G U K q a) := by
  apply genericAdaptedSections_ext G K (E (genericPair G K) q) U
  intro c hc
  have h1 := (genericE_restrict G U K c.U hc q (logToE G U.val q a)).symm
  have h2 := congrArg (genericE G c.U K q) (logToE_restrict_open G hc q a)
  have h3 := bcGeneric_logToE_of_chart G K c.U c.chart q (restrictLS G hc q a)
  have h4 := congrArg (logToEK G c.U K q) (genericL_restrict G U K c.U hc q a)
  have h5 := (logToE_restrict_open (genericPair G K) (genericOpen_mono G K hc) q
    (genericL G U K q a)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
variable (U : G.X.affineOpens) (K : Type)
  [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

theorem baseChangeM_d (q : Nat) (x : TensorProduct R K (MS G U.val q)) :
    baseChangeM G U K (q + 1) ((dM G U.val q).baseChange K x) =
      dMK G U K q (baseChangeM G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeM_tmul, baseChangeM_tmul,
      map_smul, genericM_d]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChangeL_d (q : Nat) (x : TensorProduct R K (LS G U.val q)) :
    baseChangeL G U K (q + 1) ((dL G U.val q).baseChange K x) =
      dLK G U K q (baseChangeL G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeL_tmul, baseChangeL_tmul,
      map_smul, genericL_d]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChangeE_d (q : Nat) (x : TensorProduct R K (ES G U.val q)) :
    baseChangeE G U K (q + 1) ((dE G U.val q).baseChange K x) =
      dEK G U K q (baseChangeE G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeE_tmul, baseChangeE_tmul,
      map_smul, genericE_d]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChangeN_d (q : Nat) (x : TensorProduct R K (NS G U.val q)) :
    baseChangeN G U K (q + 1) ((dN G U.val q).baseChange K x) =
      dNK G U K q (baseChangeN G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeN_tmul, baseChangeN_tmul,
      map_smul, genericN_d]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChange_logToE (q : Nat) (x : TensorProduct R K (LS G U.val q)) :
    baseChangeE G U K q ((logToE G U.val q).baseChange K x) =
      logToEK G U K q (baseChangeL G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeE_tmul, baseChangeL_tmul,
      map_smul, generic_logToE]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChange_poleToE (q s : Nat) (x : TensorProduct R K (PS G U.val q s)) :
    baseChangeE G U K q ((poleToE G U.val q s).baseChange K x) =
      poleToEK G U K q s (baseChangePole G U K q s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeE_tmul, baseChangePole_tmul,
      map_smul, generic_poleToE]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChange_residue (q : Nat) (x : TensorProduct R K (LS G U.val (q + 1))) :
    baseChangeN G U K q ((res G U.val q).baseChange K x) =
      resK G U K q (baseChangeL G U K (q + 1) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeN_tmul, baseChangeL_tmul,
      map_smul, generic_residue]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChangeE_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (q : Nat) (x : TensorProduct R K (ES G U.val q)) :
    baseChangeE G V K q ((restrictES G h q).baseChange K x) =
      restrictESK G K h q (baseChangeE G U K q x) := by
  induction x using TensorProduct.inductionOn with
  | tmul lam a =>
    simp only [SMul.smul_eq_hSMul, LinearMap.baseChange_tmul, baseChangeE_tmul, baseChangeE_tmul,
      map_smul, genericE_restrict]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Flat integral divisor sections embed in their actual fraction-field sections. -/
theorem divisorGeneric_injective (q : Nat) : Function.Injective (genericN G U K q) := by
  let V := NS G U.val q
  letI : Module.Flat R V := divisorSections_flat G U q
  let j : LinearMap (RingHom.id R) R K := Algebra.linearMap R K
  have hj : Function.Injective j := IsFractionRing.injective R K
  have ht : Function.Injective (LinearMap.rTensor V j) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := V) j hj
  intro a b hab
  have hab' : TensorProduct.tmul R (1 : K) a = TensorProduct.tmul R (1 : K) b := by
    apply (baseChangeN_bijective G U K q).1
    simpa only [baseChangeN_tmul, SMul.smul_eq_hSMul, one_smul] using hab
  apply (TensorProduct.lid R V).symm.injective
  apply ht
  simpa only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    j, Algebra.linearMap_apply, map_one] using hab'

end Projective.CommonResidue.GeometricSNC
