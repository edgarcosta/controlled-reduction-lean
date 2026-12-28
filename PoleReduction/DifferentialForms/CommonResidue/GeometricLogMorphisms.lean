import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueSheafGeometry
import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueSheafLocality
import PoleReduction.DifferentialForms.CommonResidue.GeometricResidueLocalAlgebra
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSheaves
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogSections
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicChartResidue
import PoleReduction.DifferentialForms.CommonResidue.IntrinsicResidue
import PoleReduction.DifferentialForms.CommonResidue.DivisorFlat
import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas
import PoleReduction.DifferentialForms.SheafLogForms
import PoleReduction.DifferentialForms.SheafDeRham
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Differentials and residue on geometric logarithmic sheaves

Intrinsic affine maps are transported through the actual chart comparisons
and glued over the adapted affine basis. The resulting maps retain their
restriction, scalar, product and pole-order identities.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite ExteriorAlgebra TopologicalSpace
open Projective.GeometricCohomology

private local instance morphismsBaseMSectionModule
    {R : Type} [CommRing R] {n : Nat}
    (G : Projective.CommonResidue.GeometricSNC.RelativeStrictSNCPair R n)
    (U : G.X.Opens) (q : Nat) :
    Module R
      (((sheafToPresheaf (Opens.grothendieckTopology G.X)
        (ModuleCat ↑(G.X.ringCatSheaf.obj.obj (op ⊤)))).obj
          ((SheafOfModules.forgetToSheafModuleCat G.X.ringCatSheaf (op ⊤)
            (Limits.IsTerminal.op (Opens G.X) Limits.isTerminalTop)).obj
              (Projective.CommonResidue.GeometricSNC.M G q))).obj (op U)) :=
  (Projective.CommonResidue.GeometricSNC.MS G U q).isModule

private local instance morphismsBaseLSectionModule
    {R : Type} [CommRing R] {n : Nat}
    (G : Projective.CommonResidue.GeometricSNC.RelativeStrictSNCPair R n)
    (U : G.X.Opens) (q : Nat) :
    Module R
      (((sheafToPresheaf (Opens.grothendieckTopology G.X)
        (ModuleCat ↑(G.X.ringCatSheaf.obj.obj (op ⊤)))).obj
          ((SheafOfModules.forgetToSheafModuleCat G.X.ringCatSheaf (op ⊤)
            (Limits.IsTerminal.op (Opens G.X) Limits.isTerminalTop)).obj
              (Projective.CommonResidue.GeometricSNC.L G q))).obj (op U)) :=
  (Projective.CommonResidue.GeometricSNC.LS G U q).isModule

private local instance morphismsBaseESectionModule
    {R : Type} [CommRing R] {n : Nat}
    (G : Projective.CommonResidue.GeometricSNC.RelativeStrictSNCPair R n)
    (U : G.X.Opens) (q : Nat) :
    Module R
      (((sheafToPresheaf (Opens.grothendieckTopology G.X)
        (ModuleCat ↑(G.X.ringCatSheaf.obj.obj (op ⊤)))).obj
          ((SheafOfModules.forgetToSheafModuleCat G.X.ringCatSheaf (op ⊤)
            (Limits.IsTerminal.op (Opens G.X) Limits.isTerminalTop)).obj
              (Projective.CommonResidue.GeometricSNC.E G q))).obj (op U)) :=
  (Projective.CommonResidue.GeometricSNC.ES G U q).isModule

private local instance morphismsBaseNSectionModule
    {R : Type} [CommRing R] {n : Nat}
    (G : Projective.CommonResidue.GeometricSNC.RelativeStrictSNCPair R n)
    (U : G.X.Opens) (q : Nat) :
    Module R
      (((sheafToPresheaf (Opens.grothendieckTopology G.X)
        (ModuleCat ↑(G.X.ringCatSheaf.obj.obj (op ⊤)))).obj
          ((SheafOfModules.forgetToSheafModuleCat G.X.ringCatSheaf (op ⊤)
            (Limits.IsTerminal.op (Opens G.X) Limits.isTerminalTop)).obj
              (Projective.CommonResidue.GeometricSNC.N G q))).obj (op U)) :=
  (Projective.CommonResidue.GeometricSNC.NS G U q).isModule

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def actualFrameRestriction {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat) :
    LinearMap (RingHom.id R) (LocalE (localChart G U C) q)
      (LocalE (localChart G V C') q) :=
  (chartRestriction G h C C').pullE q

def actualMRestriction {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat) :
    LinearMap (RingHom.id R) (LocalM (localChart G U C) q)
      (LocalM (localChart G V C') q) :=
  (chartRestriction G h C C').pullM q

def actualLRestriction {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat) :
    LinearMap (RingHom.id R) (LocalL (localChart G U C) q)
      (LocalL (localChart G V C') q) :=
  (chartRestriction G h C C').pullLog q

def actualNRestriction {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat) :
    LinearMap (RingHom.id R) (LocalN (localChart G U C) q)
      (LocalN (localChart G V C') q) :=
  (chartRestriction G h C C').pullN q

def poleNumeratorRestriction {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q s : Nat) :
    LinearMap (RingHom.id R) (LocalM (localChart G U C) q)
      (LocalM (localChart G V C') q) :=
  SMul.smul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
    ((chartRestriction G h C C').pullM q)

theorem poleNumeratorRestriction_apply {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q s : Nat)
    (a : LocalM (localChart G U C) q) :
    poleNumeratorRestriction G h C C' q s a =
      SMul.smul ((Inv.inv (chartRestriction G h C C').transverseUnit).val ^ s)
        (actualMRestriction G h C C' q a) := rfl

theorem actualMRestriction_d {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (a : LocalM (localChart G U C) q) :
    actualMRestriction G h C C' (q + 1)
        (Intrinsic.dP R (localChart G U C).P (localChart G U C).y q a) =
      Intrinsic.dP R (localChart G V C').P (localChart G V C').y q
        (actualMRestriction G h C C' q a) :=
  pull_d (chartRestriction G h C C').boundary
    (localChart G V C').boundary_regular q a

theorem actualFrameRestriction_d {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (a : LocalE (localChart G U C) q) :
    actualFrameRestriction G h C C' (q + 1) (localED (localChart G U C) q a) =
      localED (localChart G V C') q (actualFrameRestriction G h C C' q a) :=
  pull_d (chartRestriction G h C C').boundaryLocalization
    (localChart G V C').localization_boundary_regular q a

theorem actualNRestriction_d {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (a : LocalN (localChart G U C) q) :
    actualNRestriction G h C C' (q + 1) (localND (localChart G U C) q a) =
      localND (localChart G V C') q (actualNRestriction G h C C' q a) :=
  pull_d (chartRestriction G h C C').boundaryQuotient
    (localChart G V C').quotient_boundary_regular q a

theorem actualLRestriction_d {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (a : LocalL (localChart G U C) q) :
    actualLRestriction G h C C' (q + 1) (localLogD (localChart G U C) q a) =
      localLogD (localChart G V C') q (actualLRestriction G h C C' q a) := by
  apply Subtype.ext
  exact actualFrameRestriction_d G h C C' q a.val

theorem actualRestriction_residue {U V : G.X.affineOpens} (h : V.val <= U.val)
    (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V) (q : Nat)
    (a : LocalL (localChart G U C) (q + 1)) :
    localRes (localChart G V C') q (actualLRestriction G h C C' (q + 1) a) =
      actualNRestriction G h C C' q (localRes (localChart G U C) q a) :=
  local_residue_natural (chartRestriction G h C C') q a

namespace LocalChartMap

variable {C C' : SmoothLogChart R} (f : LocalChartMap C C')

theorem pullE_divide (q s : Nat) (w : LocalM C q) :
    f.pullE q (divide R C.P (Localization.Away C.t) C.y C.t q s w) =
      divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
        (SMul.smul ((Inv.inv f.transverseUnit).val ^ s) (f.pullM q w)) := by
  let a : C'.P := (Inv.inv f.transverseUnit).val ^ s
  have hva : f.transverseUnit.val ^ s * a = 1 := by
    dsimp only [a]
    rw [<- mul_pow, Units.mul_inv, one_pow]
  have hu : IsUnit
      (algebraMap C'.P (Localization.Away C'.t) ((f.phi C.t) ^ s)) := by
    rw [map_pow]
    exact (localizationTransport_isUnit f.phi C.t C'.t
      f.transverseUnit f.transverseEquation).pow s
  have hcancel : Function.Injective
      (fun z : LocalE C' q => SMul.smul ((f.phi C.t) ^ s) z) := by
    intro z1 z2 hz
    apply hu.isSMulRegular (LocalE C' q)
    simpa only [SMul.smul_eq_hSMul, IsScalarTower.algebraMap_smul] using hz
  symm
  apply hcancel
  calc
    SMul.smul ((f.phi C.t) ^ s)
        (divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
          (SMul.smul a (f.pullM q w))) =
        SMul.smul (f.transverseUnit.val ^ s)
          (SMul.smul (C'.t ^ s)
            (divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
              (SMul.smul a (f.pullM q w)))) := by
      let z := divide R C'.P (Localization.Away C'.t) C'.y C'.t q s
        (SMul.smul a (f.pullM q w))
      have ht : (f.phi C.t) ^ s = f.transverseUnit.val ^ s * C'.t ^ s :=
        (congrArg (fun c : C'.P => c ^ s) f.transverseEquation).trans
          (mul_pow f.transverseUnit.val C'.t s)
      exact (congrArg (fun c : C'.P => SMul.smul c z) ht).trans
        (mul_smul (f.transverseUnit.val ^ s) (C'.t ^ s) z)
    _ = SMul.smul (f.transverseUnit.val ^ s)
        (reg R C'.P (Localization.Away C'.t) C'.y q
          (SMul.smul a (f.pullM q w))) := by
      exact congrArg (fun z : LocalE C' q => SMul.smul (f.transverseUnit.val ^ s) z)
        (divide_denom R C'.P (Localization.Away C'.t) C'.y C'.t q s
          (SMul.smul a (f.pullM q w)))
    _ = reg R C'.P (Localization.Away C'.t) C'.y q (f.pullM q w) := by
      let z := reg R C'.P (Localization.Away C'.t) C'.y q (f.pullM q w)
      have hm := (reg R C'.P (Localization.Away C'.t) C'.y q).map_smul a (f.pullM q w)
      exact (congrArg (fun v : LocalE C' q => SMul.smul (f.transverseUnit.val ^ s) v) hm).trans
        (((mul_smul (f.transverseUnit.val ^ s) a z).symm).trans
          ((congrArg (fun c : C'.P => SMul.smul c z) hva).trans (one_smul C'.P z)))
    _ = f.pullE q (reg R C.P (Localization.Away C.t) C.y q w) :=
      (f.pullE_reg q w).symm
    _ = f.pullE q
        (SMul.smul (C.t ^ s)
          (divide R C.P (Localization.Away C.t) C.y C.t q s w)) := by
      exact congrArg (f.pullE q)
        (divide_denom R C.P (Localization.Away C.t) C.y C.t q s w).symm
    _ = SMul.smul ((f.phi C.t) ^ s)
        (f.pullE q (divide R C.P (Localization.Away C.t) C.y C.t q s w)) := by
      exact (f.pullE_smul q (C.t ^ s)
        (divide R C.P (Localization.Away C.t) C.y C.t q s w)).trans
          (congrArg
            (fun c : C'.P => SMul.smul c
              (f.pullE q (divide R C.P (Localization.Away C.t) C.y C.t q s w)))
            (map_pow f.phi C.t s))

theorem pullE_mem_pole (q s : Nat) (x : LocalE C q)
    (hx : Membership.mem (pole R C.P (Localization.Away C.t) C.y C.t q s) x) :
    Membership.mem (pole R C'.P (Localization.Away C'.t) C'.y C'.t q s)
      (f.pullE q x) := by
  have hw := hx
  let w := hw.choose
  have hxw := hw.choose_spec
  refine Exists.intro (SMul.smul ((Inv.inv f.transverseUnit).val ^ s) (f.pullM q w)) ?_
  exact (f.pullE_divide q s w).symm.trans (congrArg (f.pullE q) hxw)

end LocalChartMap

theorem actualFrameRestriction_divide {U V : G.X.affineOpens}
    (h : V.val <= U.val) (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (q s : Nat) (a : LocalM (localChart G U C) q) :
    actualFrameRestriction G h C C' q
        (divide R (localChart G U C).P (Localization.Away (localChart G U C).t)
          (localChart G U C).y (localChart G U C).t q s a) =
      divide R (localChart G V C').P (Localization.Away (localChart G V C').t)
        (localChart G V C').y (localChart G V C').t q s
        (poleNumeratorRestriction G h C C' q s a) :=
  (chartRestriction G h C C').pullE_divide q s a

theorem actualFrameRestriction_mem_pole {U V : G.X.affineOpens}
    (h : V.val <= U.val) (C : AdaptedChartOn G U) (C' : AdaptedChartOn G V)
    (q s : Nat) (a : LocalE (localChart G U C) q)
    (ha : Membership.mem
      (pole R (localChart G U C).P (Localization.Away (localChart G U C).t)
        (localChart G U C).y (localChart G U C).t q s) a) :
    Membership.mem
      (pole R (localChart G V C').P (Localization.Away (localChart G V C').t)
        (localChart G V C').y (localChart G V C').t q s)
      (actualFrameRestriction G h C C' q a) :=
  (chartRestriction G h C C').pullE_mem_pole q s a ha

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def restrictMS {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id R) (MS G U.val q) (MS G V.val q) :=
  sectionRestrict G (M G q) h

theorem restrictMS_refl (U : G.X.affineOpens) (q : Nat) :
    restrictMS G (le_refl U.val) q = LinearMap.id :=
  sectionRestrict_refl G (M G q) U.val

theorem restrictMS_comp {U V W : G.X.affineOpens}
    (h : V.val <= U.val) (k : W.val <= V.val) (q : Nat) :
    (restrictMS G k q).comp (restrictMS G h q) =
      restrictMS G (k.trans h) q :=
  sectionRestrict_comp G (M G q) h k

def restrictLS {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id R) (LS G U.val q) (LS G V.val q) :=
  sectionRestrict G (L G q) h

theorem restrictLS_refl (U : G.X.affineOpens) (q : Nat) :
    restrictLS G (le_refl U.val) q = LinearMap.id :=
  sectionRestrict_refl G (L G q) U.val

theorem restrictLS_comp {U V W : G.X.affineOpens}
    (h : V.val <= U.val) (k : W.val <= V.val) (q : Nat) :
    (restrictLS G k q).comp (restrictLS G h q) =
      restrictLS G (k.trans h) q :=
  sectionRestrict_comp G (L G q) h k

def restrictNS {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id R) (NS G U.val q) (NS G V.val q) :=
  sectionRestrict G (N G q) h

theorem restrictNS_refl (U : G.X.affineOpens) (q : Nat) :
    restrictNS G (le_refl U.val) q = LinearMap.id :=
  sectionRestrict_refl G (N G q) U.val

theorem restrictNS_comp {U V W : G.X.affineOpens}
    (h : V.val <= U.val) (k : W.val <= V.val) (q : Nat) :
    (restrictNS G k q).comp (restrictNS G h q) =
      restrictNS G (k.trans h) q :=
  sectionRestrict_comp G (N G q) h k

def restrictES {U V : G.X.affineOpens} (h : V.val <= U.val) (q : Nat) :
    LinearMap (RingHom.id R) (ES G U.val q) (ES G V.val q) :=
  sectionRestrict G (E G q) h

theorem restrictES_refl (U : G.X.affineOpens) (q : Nat) :
    restrictES G (le_refl U.val) q = LinearMap.id :=
  sectionRestrict_refl G (E G q) U.val

theorem restrictES_comp {U V W : G.X.affineOpens}
    (h : V.val <= U.val) (k : W.val <= V.val) (q : Nat) :
    (restrictES G k q).comp (restrictES G h q) =
      restrictES G (k.trans h) q :=
  sectionRestrict_comp G (E G q) h k

def restrictPS {U V : G.X.affineOpens} (h : V.val <= U.val) (q s : Nat) :
    LinearMap (RingHom.id R) (PS G U.val q s) (PS G V.val q s) :=
  sectionRestrict G (PoleSheaf G q s) h

theorem restrictPS_refl (U : G.X.affineOpens) (q s : Nat) :
    restrictPS G (le_refl U.val) q s = LinearMap.id :=
  sectionRestrict_refl G (PoleSheaf G q s) U.val

theorem restrictPS_comp {U V W : G.X.affineOpens}
    (h : V.val <= U.val) (k : W.val <= V.val) (q s : Nat) :
    (restrictPS G k q s).comp (restrictPS G h q s) =
      restrictPS G (k.trans h) q s :=
  sectionRestrict_comp G (PoleSheaf G q s) h k

end Projective.CommonResidue.GeometricSNC

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat}
  (G : RelativeStrictSNCPair R n)

theorem divisorSections_flat_of_chart
    (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    Module.Flat R (NS G U.val q) := by
  letI : Module.Flat R (LocalN (localChart G U C) q) :=
    (localChart G U C).localN_flat q
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective (chartNMap G U C q)
      (chartNMap_bijective G U C q)).symm

end Projective.CommonResidue.GeometricSNC
namespace Projective.CommonResidue.GeometricSNC

open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

def regularToLog (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (MS G U q) (LS G U q) :=
  sectionMap G ((baseLinear G.toBase).map (regToLSheaf G q)) U

theorem regularToLog_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (q : Nat) (a : MS G U.val q) :
    restrictLS G h q (regularToLog G U.val q a) =
      regularToLog G V.val q (restrictMS G h q a) :=
  sectionMap_restrict G ((baseLinear G.toBase).map (regToLSheaf G q)) h a

def wedgeMS (U : G.X.Opens) (p q : Nat) (a : MS G U p) (b : MS G U q) :
    MS G U (p + q) :=
  (omegaLogWedge G.toBase (pairLogBoundary G) p q).val.app (op U)
    (sheafTensorSection (M G p) (M G q) (op U) a b)

def wedgeLS (U : G.X.Opens) (p q : Nat) (a : LS G U p) (b : LS G U q) :
    LS G U (p + q) :=
  (omegaLogWedge G.toBase (pairAugmentedBoundary G) p q).val.app (op U)
    (sheafTensorSection (L G p) (L G q) (op U) a b)

def wedgeNS (U : G.X.Opens) (p q : Nat) (a : NS G U p) (b : NS G U q) :
    NS G U (p + q) :=
  (omegaLogWedge (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
    (pairDivisorBoundary G) p q).val.app
      (op ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U))
    (sheafTensorSection (divisorLogSheaf G p) (divisorLogSheaf G q)
      (op ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U)) a b)

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

-- Upstream B: chartMMap_restrict; sectionRestrict_apply is definitional.
theorem chartM_restrict (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    restrictMS G h q (chartMMap G U C q a) =
      chartMMap G V C' q (actualMRestriction G h C C' q a) :=
  chartMMap_restrict G h C C' q a

-- Upstream B: chartPoleMap_restrict; the multiplier is literally v^(-s).
theorem chartPole_restrict (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q s : Nat) (a : LocalM (localChart G U C) q) :
    restrictPS G h q s (chartPoleMap G U C q s a) =
      chartPoleMap G V C' q s (poleNumeratorRestriction G h C C' q s a) :=
  chartPoleMap_restrict G h C C' q s a

-- Upstream B: chartEMap_restrict; sectionRestrict_apply is definitional.
theorem chartE_restrict (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalE (localChart G U C) q) :
    restrictES G h q (chartEMap G U C q a) =
      chartEMap G V C' q (actualFrameRestriction G h C C' q a) :=
  chartEMap_restrict G h C C' q a

-- Upstream B: chartLMap_restrict; sectionRestrict_apply is definitional.
theorem chartL_restrict (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (V : G.X.affineOpens) (h : V.val <= U.val) (C' : AdaptedChartOn G V)
    (q : Nat) (a : LocalL (localChart G U C) q) :
    restrictLS G h q (chartLMap G U C q a) =
      chartLMap G V C' q (actualLRestriction G h C C' q a) :=
  chartLMap_restrict G h C C' q a

end Projective.CommonResidue.GeometricSNC

/- Restriction compatibility for actual divisor sections. -/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (C : AdaptedChartOn G U)

/-- Divisor comparison commutes with every actual affine restriction. -/
theorem chartN_restrict (V : G.X.affineOpens) (h : V.val <= U.val)
    (C' : AdaptedChartOn G V) (q : Nat) (a : LocalN (localChart G U C) q) :
    restrictNS G h q (chartNMap G U C q a) =
      chartNMap G V C' q (actualNRestriction G h C C' q a) := by
  have hw := logDivisorRestriction_surjective R
    (localChart G U C).P (localChart G U C).y (localChart G U C).t q a
  let w := hw.choose
  let F : LocalN (localChart G U C) q → NS G V.val q :=
    fun z => restrictNS G h q (chartNMap G U C q z)
  let H : LocalN (localChart G U C) q → NS G V.val q :=
    fun z => chartNMap G V C' q (actualNRestriction G h C C' q z)
  have h0 := congrArg (restrictNS G h q) (chartNMap_quotient G U C q w).symm
  have h1 := (PresheafOfModules.naturality_apply (regularToDivisorSheaf G q).val
    (homOfLE h).op (chartMMap G U C q w)).symm
  have h2 := congrArg ((regularToDivisorSheaf G q).app V.val)
    (chartM_restrict G U C V h C' q w)
  have h3 := chartNMap_quotient G V C' q ((chartRestriction G h C C').pullM q w)
  have h4 := congrArg (chartNMap G V C' q)
    ((chartRestriction G h C C').pullN_logFormMap q w).symm
  have hc : F (logFormMap R (localChart G U C).P (localChart G U C).y
      (LocalDivRing (localChart G U C)) q w) =
    H (logFormMap R (localChart G U C).P (localChart G U C).y
      (LocalDivRing (localChart G U C)) q w) :=
    h0.trans (h1.trans (h2.trans (h3.trans h4)))
  exact (congrArg F hw.choose_spec).symm.trans (hc.trans (congrArg H hw.choose_spec))

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

/-- The inverse of the specified chart map, over the base ring. -/
def chartMEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalM (localChart G U C) q) (MS G U.val q) :=
  LinearEquiv.ofBijective (chartMMap G U C q) (chartMMap_bijective G U C q)

@[simp] theorem chartMEquiv_apply (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    chartMEquiv G U C q a = chartMMap G U C q a := rfl

@[simp] theorem chartMEquiv_symm_map (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    (chartMEquiv G U C q).symm (chartMMap G U C q a) = a :=
  (chartMEquiv G U C q).symm_apply_apply a

/-- The inverse of the specified chart map, over the base ring. -/
def chartLEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalL (localChart G U C) q) (LS G U.val q) :=
  LinearEquiv.ofBijective (chartLMap G U C q) (chartLMap_bijective G U C q)

@[simp] theorem chartLEquiv_apply (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) q) :
    chartLEquiv G U C q a = chartLMap G U C q a := rfl

@[simp] theorem chartLEquiv_symm_map (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) q) :
    (chartLEquiv G U C q).symm (chartLMap G U C q a) = a :=
  (chartLEquiv G U C q).symm_apply_apply a

/-- The inverse of the specified chart map, over the base ring. -/
def chartEEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalE (localChart G U C) q) (ES G U.val q) :=
  LinearEquiv.ofBijective (chartEMap G U C q) (chartEMap_bijective G U C q)

@[simp] theorem chartEEquiv_apply (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalE (localChart G U C) q) :
    chartEEquiv G U C q a = chartEMap G U C q a := rfl

@[simp] theorem chartEEquiv_symm_map (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalE (localChart G U C) q) :
    (chartEEquiv G U C q).symm (chartEMap G U C q a) = a :=
  (chartEEquiv G U C q).symm_apply_apply a

/-- The inverse of the specified chart map, over the base ring. -/
def chartNEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearEquiv (RingHom.id R) (LocalN (localChart G U C) q) (NS G U.val q) :=
  LinearEquiv.ofBijective (chartNMap G U C q) (chartNMap_bijective G U C q)

@[simp] theorem chartNEquiv_apply (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalN (localChart G U C) q) :
    chartNEquiv G U C q a = chartNMap G U C q a := rfl

@[simp] theorem chartNEquiv_symm_map (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalN (localChart G U C) q) :
    (chartNEquiv G U C q).symm (chartNMap G U C q a) = a :=
  (chartNEquiv G U C q).symm_apply_apply a

private def chartDerivativeM (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) : LinearMap (RingHom.id R) (MS G U.val q) (MS G U.val (q + 1)) :=
  (chartMMap G U C (q + 1)).comp
    ((localMD (localChart G U C) q).comp (chartMEquiv G U C q).symm.toLinearMap)

private theorem chartDerivativeM_map (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LocalM (localChart G U C) q) :
    chartDerivativeM G U C q (chartMMap G U C q a) =
      chartMMap G U C (q + 1) (localMD (localChart G U C) q a) := by
  simp only [chartDerivativeM, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chartMEquiv_symm_map]

private theorem chartDerivativeM_square (c e : AdaptedAffineChart G)
    (h : e.U.val <= c.U.val) (q : Nat) :
    CategoryStruct.comp
      (((baseLinear G.toBase).obj (M G q)).obj.map (homOfLE h).op)
      (ModuleCat.ofHom (chartDerivativeM G e.U e.chart q)) =
    CategoryStruct.comp (ModuleCat.ofHom (chartDerivativeM G c.U c.chart q))
      (((baseLinear G.toBase).obj (M G (q + 1))).obj.map (homOfLE h).op) := by
  ext x
  obtain ⟨a, rfl⟩ := (chartMMap_bijective G c.U c.chart q).2 x
  change chartDerivativeM G e.U e.chart q
      (restrictMS G h q (chartMMap G c.U c.chart q a)) =
    restrictMS G h (q + 1)
      (chartDerivativeM G c.U c.chart q (chartMMap G c.U c.chart q a))
  rw [chartM_restrict, chartDerivativeM_map, chartDerivativeM_map,
    chartM_restrict]
  exact congrArg (chartMMap G e.U e.chart (q + 1))
    (actualMRestriction_d G h c.chart e.chart q a).symm

/-- Exterior differentiation is glued as a morphism of base-ring sheaves. -/
def dMSheaf (q : Nat) :
    Quiver.Hom ((baseLinear G.toBase).obj (M G q))
      ((baseLinear G.toBase).obj (M G (q + 1))) :=
  glueAdaptedSectionMaps G (M G q) (M G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeM G c.U c.chart q))
    (fun c e h => chartDerivativeM_square G c e h q)

def dM (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (MS G U q) (MS G U (q + 1)) :=
  sectionMap G (dMSheaf G q) U

theorem chartM_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) q) :
    dM G U.val q (chartMMap G U C q a) =
      chartMMap G U C (q + 1) (localMD (localChart G U C) q a) := by
  have h := glueAdaptedSectionMaps_app G (M G q) (M G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeM G c.U c.chart q))
    (fun c e h => chartDerivativeM_square G c e h q)
    ({ U := U, chart := C } : AdaptedAffineChart G)
  change ((dMSheaf G q).hom.app (op U.val)).hom
    (chartMMap G U C q a) = _
  rw [show (dMSheaf G q).hom.app (op U.val) =
      ModuleCat.ofHom (chartDerivativeM G U C q) from h]
  exact chartDerivativeM_map G U C q a

theorem dMSheaf_sq (q : Nat) :
    CategoryStruct.comp (dMSheaf G q) (dMSheaf G (q + 1)) = 0 := by
  apply adaptedSheafHom_ext G (M G q) (M G (q + 1 + 1))
  intro c
  ext x
  obtain ⟨a, rfl⟩ := (chartMMap_bijective G c.U c.chart q).2 x
  change dM G c.U.val (q + 1) (dM G c.U.val q (chartMMap G c.U c.chart q a)) = 0
  rw [chartM_d, chartM_d, localMD_sq, map_zero]

theorem dM_sq (U : G.X.Opens) (q : Nat) (a : MS G U q) :
    dM G U (q + 1) (dM G U q a) = 0 := by
  exact congrArg (fun f : Quiver.Hom ((baseLinear G.toBase).obj (M G q))
      ((baseLinear G.toBase).obj (M G (q + 1 + 1))) =>
      (f.hom.app (op U)).hom a) (dMSheaf_sq G q)

theorem dM_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : MS G U q) :
    sectionRestrict G (M G (q + 1)) h (dM G U q a) =
      dM G V q (sectionRestrict G (M G q) h a) :=
  sectionMap_restrict G (dMSheaf G q) h a

private def chartDerivativeL (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) : LinearMap (RingHom.id R) (LS G U.val q) (LS G U.val (q + 1)) :=
  (chartLMap G U C (q + 1)).comp
    ((localLogD (localChart G U C) q).comp (chartLEquiv G U C q).symm.toLinearMap)

private theorem chartDerivativeL_map (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LocalL (localChart G U C) q) :
    chartDerivativeL G U C q (chartLMap G U C q a) =
      chartLMap G U C (q + 1) (localLogD (localChart G U C) q a) := by
  simp only [chartDerivativeL, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chartLEquiv_symm_map]

private theorem chartDerivativeL_square (c e : AdaptedAffineChart G)
    (h : e.U.val <= c.U.val) (q : Nat) :
    CategoryStruct.comp
      (((baseLinear G.toBase).obj (L G q)).obj.map (homOfLE h).op)
      (ModuleCat.ofHom (chartDerivativeL G e.U e.chart q)) =
    CategoryStruct.comp (ModuleCat.ofHom (chartDerivativeL G c.U c.chart q))
      (((baseLinear G.toBase).obj (L G (q + 1))).obj.map (homOfLE h).op) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := (chartLMap_bijective G c.U c.chart q).2 x
  let a := hx.choose
  let F : LS G c.U.val q → LS G e.U.val (q + 1) :=
    fun z => chartDerivativeL G e.U e.chart q (restrictLS G h q z)
  let H : LS G c.U.val q → LS G e.U.val (q + 1) :=
    fun z => restrictLS G h (q + 1) (chartDerivativeL G c.U c.chart q z)
  have h0 := congrArg (chartDerivativeL G e.U e.chart q)
    (chartL_restrict G c.U c.chart e.U h e.chart q a)
  have h1 := chartDerivativeL_map G e.U e.chart q
    (actualLRestriction G h c.chart e.chart q a)
  have h2 := congrArg (chartLMap G e.U e.chart (q + 1))
    (actualLRestriction_d G h c.chart e.chart q a).symm
  have h3 := (chartL_restrict G c.U c.chart e.U h e.chart (q + 1)
    (localLogD (localChart G c.U c.chart) q a)).symm
  have h4 := congrArg (restrictLS G h (q + 1))
    (chartDerivativeL_map G c.U c.chart q a).symm
  have hc : F (chartLMap G c.U c.chart q a) = H (chartLMap G c.U c.chart q a) :=
    h0.trans (h1.trans (h2.trans (h3.trans h4)))
  change F x = H x
  exact (congrArg F hx.choose_spec).symm.trans (hc.trans (congrArg H hx.choose_spec))

/-- Exterior differentiation is glued as a morphism of base-ring sheaves. -/
def dLSheaf (q : Nat) :
    Quiver.Hom ((baseLinear G.toBase).obj (L G q))
      ((baseLinear G.toBase).obj (L G (q + 1))) :=
  glueAdaptedSectionMaps G (L G q) (L G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeL G c.U c.chart q))
    (fun c e h => chartDerivativeL_square G c e h q)

def dL (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (LS G U q) (LS G U (q + 1)) :=
  sectionMap G (dLSheaf G q) U

theorem chartL_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) q) :
    dL G U.val q (chartLMap G U C q a) =
      chartLMap G U C (q + 1) (localLogD (localChart G U C) q a) := by
  have h := glueAdaptedSectionMaps_app G (L G q) (L G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeL G c.U c.chart q))
    (fun c e h => chartDerivativeL_square G c e h q)
    ({ U := U, chart := C } : AdaptedAffineChart G)
  have hv := congrArg (fun f : Quiver.Hom (LS G U.val q) (LS G U.val (q + 1)) =>
    f.hom (chartLMap G U C q a)) h
  exact hv.trans (chartDerivativeL_map G U C q a)

theorem dLSheaf_sq (q : Nat) :
    CategoryStruct.comp (dLSheaf G q) (dLSheaf G (q + 1)) = 0 := by
  apply adaptedSheafHom_ext G (L G q) (L G (q + 1 + 1))
  intro c
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := (chartLMap_bijective G c.U c.chart q).2 x
  let a := hx.choose
  let F : LS G c.U.val q → LS G c.U.val (q + 1 + 1) :=
    fun z => dL G c.U.val (q + 1) (dL G c.U.val q z)
  have h0 := congrArg (dL G c.U.val (q + 1)) (chartL_d G c.U c.chart q a)
  have h1 := chartL_d G c.U c.chart (q + 1) (localLogD (localChart G c.U c.chart) q a)
  have h2 := congrArg (chartLMap G c.U c.chart (q + 1 + 1))
    (localLogD_sq (localChart G c.U c.chart) q a)
  have hc : F (chartLMap G c.U c.chart q a) = 0 :=
    h0.trans (h1.trans (h2.trans (chartLMap G c.U c.chart (q + 1 + 1)).map_zero))
  change F x = 0
  exact (congrArg F hx.choose_spec).symm.trans hc

theorem dL_sq (U : G.X.Opens) (q : Nat) (a : LS G U q) :
    dL G U (q + 1) (dL G U q a) = 0 := by
  exact congrArg (fun f : Quiver.Hom ((baseLinear G.toBase).obj (L G q))
      ((baseLinear G.toBase).obj (L G (q + 1 + 1))) =>
      (f.hom.app (op U)).hom a) (dLSheaf_sq G q)

theorem dL_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : LS G U q) :
    sectionRestrict G (L G (q + 1)) h (dL G U q a) =
      dL G V q (sectionRestrict G (L G q) h a) :=
  sectionMap_restrict G (dLSheaf G q) h a

private def chartDerivativeE (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) : LinearMap (RingHom.id R) (ES G U.val q) (ES G U.val (q + 1)) :=
  (chartEMap G U C (q + 1)).comp
    ((localED (localChart G U C) q).comp (chartEEquiv G U C q).symm.toLinearMap)

private theorem chartDerivativeE_map (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LocalE (localChart G U C) q) :
    chartDerivativeE G U C q (chartEMap G U C q a) =
      chartEMap G U C (q + 1) (localED (localChart G U C) q a) := by
  simp only [chartDerivativeE, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chartEEquiv_symm_map]

private theorem chartDerivativeE_square (c e : AdaptedAffineChart G)
    (h : e.U.val <= c.U.val) (q : Nat) :
    CategoryStruct.comp
      (((baseLinear G.toBase).obj (E G q)).obj.map (homOfLE h).op)
      (ModuleCat.ofHom (chartDerivativeE G e.U e.chart q)) =
    CategoryStruct.comp (ModuleCat.ofHom (chartDerivativeE G c.U c.chart q))
      (((baseLinear G.toBase).obj (E G (q + 1))).obj.map (homOfLE h).op) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := (chartEMap_bijective G c.U c.chart q).2 x
  let a := hx.choose
  let F : ES G c.U.val q → ES G e.U.val (q + 1) :=
    fun z => chartDerivativeE G e.U e.chart q (restrictES G h q z)
  let H : ES G c.U.val q → ES G e.U.val (q + 1) :=
    fun z => restrictES G h (q + 1) (chartDerivativeE G c.U c.chart q z)
  have h0 := congrArg (chartDerivativeE G e.U e.chart q)
    (chartE_restrict G c.U c.chart e.U h e.chart q a)
  have h1 := chartDerivativeE_map G e.U e.chart q
    (actualFrameRestriction G h c.chart e.chart q a)
  have h2 := congrArg (chartEMap G e.U e.chart (q + 1))
    (actualFrameRestriction_d G h c.chart e.chart q a).symm
  have h3 := (chartE_restrict G c.U c.chart e.U h e.chart (q + 1)
    (localED (localChart G c.U c.chart) q a)).symm
  have h4 := congrArg (restrictES G h (q + 1))
    (chartDerivativeE_map G c.U c.chart q a).symm
  have hc : F (chartEMap G c.U c.chart q a) = H (chartEMap G c.U c.chart q a) :=
    h0.trans (h1.trans (h2.trans (h3.trans h4)))
  change F x = H x
  exact (congrArg F hx.choose_spec).symm.trans (hc.trans (congrArg H hx.choose_spec))

/-- Exterior differentiation is glued as a morphism of base-ring sheaves. -/
def dESheaf (q : Nat) :
    Quiver.Hom ((baseLinear G.toBase).obj (E G q))
      ((baseLinear G.toBase).obj (E G (q + 1))) :=
  glueAdaptedSectionMaps G (E G q) (E G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeE G c.U c.chart q))
    (fun c e h => chartDerivativeE_square G c e h q)

def dE (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (ES G U q) (ES G U (q + 1)) :=
  sectionMap G (dESheaf G q) U

theorem chartE_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalE (localChart G U C) q) :
    dE G U.val q (chartEMap G U C q a) =
      chartEMap G U C (q + 1) (localED (localChart G U C) q a) := by
  have h := glueAdaptedSectionMaps_app G (E G q) (E G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeE G c.U c.chart q))
    (fun c e h => chartDerivativeE_square G c e h q)
    ({ U := U, chart := C } : AdaptedAffineChart G)
  have hv := congrArg (fun f : Quiver.Hom (ES G U.val q) (ES G U.val (q + 1)) =>
    f.hom (chartEMap G U C q a)) h
  exact hv.trans (chartDerivativeE_map G U C q a)

theorem dESheaf_sq (q : Nat) :
    CategoryStruct.comp (dESheaf G q) (dESheaf G (q + 1)) = 0 := by
  apply adaptedSheafHom_ext G (E G q) (E G (q + 1 + 1))
  intro c
  ext x
  obtain ⟨a, rfl⟩ := (chartEMap_bijective G c.U c.chart q).2 x
  change dE G c.U.val (q + 1) (dE G c.U.val q (chartEMap G c.U c.chart q a)) = 0
  rw [chartE_d, chartE_d, localED_sq, map_zero]

theorem dE_sq (U : G.X.Opens) (q : Nat) (a : ES G U q) :
    dE G U (q + 1) (dE G U q a) = 0 := by
  exact congrArg (fun f : Quiver.Hom ((baseLinear G.toBase).obj (E G q))
      ((baseLinear G.toBase).obj (E G (q + 1 + 1))) =>
      (f.hom.app (op U)).hom a) (dESheaf_sq G q)

theorem dE_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : ES G U q) :
    sectionRestrict G (E G (q + 1)) h (dE G U q a) =
      dE G V q (sectionRestrict G (E G q) h a) :=
  sectionMap_restrict G (dESheaf G q) h a

private def chartDerivativeN (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) : LinearMap (RingHom.id R) (NS G U.val q) (NS G U.val (q + 1)) :=
  (chartNMap G U C (q + 1)).comp
    ((localND (localChart G U C) q).comp (chartNEquiv G U C q).symm.toLinearMap)

private theorem chartDerivativeN_map (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : LocalN (localChart G U C) q) :
    chartDerivativeN G U C q (chartNMap G U C q a) =
      chartNMap G U C (q + 1) (localND (localChart G U C) q a) := by
  simp only [chartDerivativeN, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chartNEquiv_symm_map]

private theorem chartDerivativeN_square (c e : AdaptedAffineChart G)
    (h : e.U.val <= c.U.val) (q : Nat) :
    CategoryStruct.comp
      (((baseLinear G.toBase).obj (N G q)).obj.map (homOfLE h).op)
      (ModuleCat.ofHom (chartDerivativeN G e.U e.chart q)) =
    CategoryStruct.comp (ModuleCat.ofHom (chartDerivativeN G c.U c.chart q))
      (((baseLinear G.toBase).obj (N G (q + 1))).obj.map (homOfLE h).op) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := (chartNMap_bijective G c.U c.chart q).2 x
  let a := hx.choose
  let F : NS G c.U.val q → NS G e.U.val (q + 1) :=
    fun z => chartDerivativeN G e.U e.chart q (restrictNS G h q z)
  let H : NS G c.U.val q → NS G e.U.val (q + 1) :=
    fun z => restrictNS G h (q + 1) (chartDerivativeN G c.U c.chart q z)
  have h0 := congrArg (chartDerivativeN G e.U e.chart q)
    (chartN_restrict G c.U c.chart e.U h e.chart q a)
  have h1 := chartDerivativeN_map G e.U e.chart q
    (actualNRestriction G h c.chart e.chart q a)
  have h2 := congrArg (chartNMap G e.U e.chart (q + 1))
    (actualNRestriction_d G h c.chart e.chart q a).symm
  have h3 := (chartN_restrict G c.U c.chart e.U h e.chart (q + 1)
    (localND (localChart G c.U c.chart) q a)).symm
  have h4 := congrArg (restrictNS G h (q + 1))
    (chartDerivativeN_map G c.U c.chart q a).symm
  have hc : F (chartNMap G c.U c.chart q a) = H (chartNMap G c.U c.chart q a) :=
    h0.trans (h1.trans (h2.trans (h3.trans h4)))
  change F x = H x
  exact (congrArg F hx.choose_spec).symm.trans (hc.trans (congrArg H hx.choose_spec))

/-- Exterior differentiation is glued as a morphism of base-ring sheaves. -/
def dNSheaf (q : Nat) :
    Quiver.Hom ((baseLinear G.toBase).obj (N G q))
      ((baseLinear G.toBase).obj (N G (q + 1))) :=
  glueAdaptedSectionMaps G (N G q) (N G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeN G c.U c.chart q))
    (fun c e h => chartDerivativeN_square G c e h q)

def dN (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (NS G U q) (NS G U (q + 1)) :=
  sectionMap G (dNSheaf G q) U

theorem chartN_d (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalN (localChart G U C) q) :
    dN G U.val q (chartNMap G U C q a) =
      chartNMap G U C (q + 1) (localND (localChart G U C) q a) := by
  have h := glueAdaptedSectionMaps_app G (N G q) (N G (q + 1))
    (fun c => ModuleCat.ofHom (chartDerivativeN G c.U c.chart q))
    (fun c e h => chartDerivativeN_square G c e h q)
    ({ U := U, chart := C } : AdaptedAffineChart G)
  have hv := congrArg (fun f : Quiver.Hom (NS G U.val q) (NS G U.val (q + 1)) =>
    f.hom (chartNMap G U C q a)) h
  exact hv.trans (chartDerivativeN_map G U C q a)

theorem dNSheaf_sq (q : Nat) :
    CategoryStruct.comp (dNSheaf G q) (dNSheaf G (q + 1)) = 0 := by
  apply adaptedSheafHom_ext G (N G q) (N G (q + 1 + 1))
  intro c
  ext x
  obtain ⟨a, rfl⟩ := (chartNMap_bijective G c.U c.chart q).2 x
  change dN G c.U.val (q + 1) (dN G c.U.val q (chartNMap G c.U c.chart q a)) = 0
  rw [chartN_d, chartN_d, localND_sq, map_zero]

theorem dN_sq (U : G.X.Opens) (q : Nat) (a : NS G U q) :
    dN G U (q + 1) (dN G U q a) = 0 := by
  exact congrArg (fun f : Quiver.Hom ((baseLinear G.toBase).obj (N G q))
      ((baseLinear G.toBase).obj (N G (q + 1 + 1))) =>
      (f.hom.app (op U)).hom a) (dNSheaf_sq G q)

theorem dN_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : NS G U q) :
    sectionRestrict G (N G (q + 1)) h (dN G U q a) =
      dN G V q (sectionRestrict G (N G q) h a) :=
  sectionMap_restrict G (dNSheaf G q) h a

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private def chartResidue (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) : LinearMap (RingHom.id R) (LS G U.val (q + 1)) (NS G U.val q) :=
  (chartNMap G U C q).comp
    ((localRes (localChart G U C) q).comp (chartLEquiv G U C (q + 1)).symm.toLinearMap)

private theorem chartResidue_map (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) (q + 1)) :
    chartResidue G U C q (chartLMap G U C (q + 1) a) =
      chartNMap G U C q (localRes (localChart G U C) q a) := by
  simp only [chartResidue, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chartLEquiv_symm_map]

set_option maxRecDepth 4096 in
private theorem chartResidue_square (c e : AdaptedAffineChart G)
    (h : e.U.val <= c.U.val) (q : Nat) :
    CategoryStruct.comp
      (((baseLinear G.toBase).obj (L G (q + 1))).obj.map (homOfLE h).op)
      (ModuleCat.ofHom (chartResidue G e.U e.chart q)) =
    CategoryStruct.comp (ModuleCat.ofHom (chartResidue G c.U c.chart q))
      (((baseLinear G.toBase).obj (N G q)).obj.map (homOfLE h).op) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := (chartLMap_bijective G c.U c.chart (q + 1)).2 x
  let a := hx.choose
  let F : LS G c.U.val (q + 1) -> NS G e.U.val q :=
    fun z => chartResidue G e.U e.chart q (restrictLS G h (q + 1) z)
  let H : LS G c.U.val (q + 1) -> NS G e.U.val q :=
    fun z => restrictNS G h q (chartResidue G c.U c.chart q z)
  have h0 := congrArg (chartResidue G e.U e.chart q)
    (chartL_restrict G c.U c.chart e.U h e.chart (q + 1) a)
  have h1 := chartResidue_map G e.U e.chart q
    (actualLRestriction G h c.chart e.chart (q + 1) a)
  have h2 := congrArg (chartNMap G e.U e.chart q)
    (actualRestriction_residue G h c.chart e.chart q a)
  have h3 := (chartN_restrict G c.U c.chart e.U h e.chart q
    (localRes (localChart G c.U c.chart) q a)).symm
  have h4 := congrArg (restrictNS G h q) (chartResidue_map G c.U c.chart q a).symm
  have hc : F (chartLMap G c.U c.chart (q + 1) a) =
      H (chartLMap G c.U c.chart (q + 1) a) :=
    h0.trans (h1.trans (h2.trans (h3.trans h4)))
  change F x = H x
  exact (congrArg F hx.choose_spec).symm.trans (hc.trans (congrArg H hx.choose_spec))

private def residueBaseSheaf (q : Nat) :
    Quiver.Hom ((baseLinear G.toBase).obj (L G (q + 1)))
      ((baseLinear G.toBase).obj (N G q)) :=
  glueAdaptedSectionMaps G (L G (q + 1)) (N G q)
    (fun c => ModuleCat.ofHom (chartResidue G c.U c.chart q))
    (fun c e h => chartResidue_square G c e h q)

set_option maxRecDepth 4096 in
private theorem residueBaseSheaf_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat)
    (a : LocalL (localChart G U C) (q + 1)) :
    sectionMap G (residueBaseSheaf G q) U.val (chartLMap G U C (q + 1) a) =
      chartNMap G U C q (localRes (localChart G U C) q a) := by
  have h := glueAdaptedSectionMaps_app G (L G (q + 1)) (N G q)
    (fun c => ModuleCat.ofHom (chartResidue G c.U c.chart q))
    (fun c e h => chartResidue_square G c e h q)
    ({ U := U, chart := C } : AdaptedAffineChart G)
  have hv := congrArg (fun f : Quiver.Hom (LS G U.val (q + 1)) (NS G U.val q) =>
    f.hom (chartLMap G U C (q + 1) a)) h
  exact hv.trans (chartResidue_map G U C q a)

private local instance sectionFunctionModule (F : G.X.Modules) (U : G.X.Opens) :
    Module (G.X.presheaf.obj (op U)) (F.val.obj (op U)) :=
  (F.val.obj (op U)).isModule

private local instance residueSectionFunctionModule (F : G.X.Modules) (U : G.X.Opens) :
    Module (G.X.presheaf.obj (op U)) (Sec G F U) :=
  (F.val.obj (op U)).isModule

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 4096 in
private theorem residueBaseSheaf_function_smul (U : G.X.Opens) (q : Nat)
    (a : G.X.presheaf.obj (op U)) (x : LS G U (q + 1)) :
    sectionMap G (residueBaseSheaf G q) U
      (show LS G U (q + 1) from SMul.smul a (show (L G (q + 1)).val.obj (op U) from x)) =
    (show NS G U q from SMul.smul a
      (show (N G q).val.obj (op U) from sectionMap G (residueBaseSheaf G q) U x)) := by
  apply adaptedSections_ext G (N G q) U
  intro c hc
  let a' : AffineSections G.X c.U := G.X.presheaf.map (homOfLE hc).op a
  let x' : LS G c.U.val (q + 1) := sectionRestrict G (L G (q + 1)) hc x
  have hloc : sectionMap G (residueBaseSheaf G q) c.U.val
      (functionSMul G (L G (q + 1)) c.U a' x') =
      functionSMul G (N G q) c.U a'
        (sectionMap G (residueBaseSheaf G q) c.U.val x') := by
    obtain ⟨w, hw⟩ := (chartLMap_bijective G c.U c.chart (q + 1)).2 x'
    have h0 := congrArg (fun z : LS G c.U.val (q + 1) =>
      sectionMap G (residueBaseSheaf G q) c.U.val
        (functionSMul G (L G (q + 1)) c.U a' z)) hw.symm
    have h1 := congrArg (sectionMap G (residueBaseSheaf G q) c.U.val)
      (chartLMap_smul G c.U c.chart (q + 1) a' w).symm
    have h2 := residueBaseSheaf_chart G c.U c.chart q (SMul.smul a' w)
    have h3 := congrArg (chartNMap G c.U c.chart q)
      (localRes_function_smul (localChart G c.U c.chart) q a' w)
    have h4 := chartNMap_smul G c.U c.chart q a'
      (localRes (localChart G c.U c.chart) q w)
    have h5 := congrArg (functionSMul G (N G q) c.U a')
      (residueBaseSheaf_chart G c.U c.chart q w).symm
    have h6 := congrArg (fun z : LS G c.U.val (q + 1) =>
      functionSMul G (N G q) c.U a'
        (sectionMap G (residueBaseSheaf G q) c.U.val z)) hw
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
  have h0 := sectionMap_restrict G (residueBaseSheaf G q) hc
    (show LS G U (q + 1) from SMul.smul a (show (L G (q + 1)).val.obj (op U) from x))
  have h1 := congrArg (sectionMap G (residueBaseSheaf G q) c.U.val)
    ((L G (q + 1)).val.map_smul (homOfLE hc).op a x)
  have h2 := congrArg (functionSMul G (N G q) c.U a')
    (sectionMap_restrict G (residueBaseSheaf G q) hc x).symm
  have h3 := ((N G q).val.map_smul (homOfLE hc).op a
    (sectionMap G (residueBaseSheaf G q) U x)).symm
  exact h0.trans (h1.trans (hloc.trans (h2.trans h3)))

/-- The glued normal-first residue is linear over the structure sheaf. -/
def residueSheaf (q : Nat) : Quiver.Hom (L G (q + 1)) (N G q) where
  val :=
    { app := fun U =>
        { hom' :=
          { toFun := sectionMap G (residueBaseSheaf G q) U.unop
            map_add' := (sectionMap G (residueBaseSheaf G q) U.unop).map_add
            map_smul' := fun a x => residueBaseSheaf_function_smul G U.unop q a x } }
      naturality := by
        intro U V i
        ext x
        exact (sectionMap_restrict G (residueBaseSheaf G q) i.unop.le x).symm }

def res (U : G.X.Opens) (q : Nat) :
    LinearMap (RingHom.id R) (LS G U (q + 1)) (NS G U q) :=
  sectionMap G ((baseLinear G.toBase).map (residueSheaf G q)) U

theorem chart_residue (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalL (localChart G U C) (q + 1)) :
    res G U.val q (chartLMap G U C (q + 1) a) =
      chartNMap G U C q (localRes (localChart G U C) q a) :=
  residueBaseSheaf_chart G U C q a

theorem res_function_smul (U : G.X.affineOpens) (q : Nat)
    (a : AffineSections G.X U) (x : LS G U.val (q + 1)) :
    res G U.val q (functionSMul G (L G (q + 1)) U a x) =
      functionSMul G (N G q) U a (res G U.val q x) :=
  ((residueSheaf G q).val.app (op U.val)).hom.map_smul a x

theorem residue_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : LS G U (q + 1)) :
    res G V q (sectionRestrict G (L G (q + 1)) h a) =
      sectionRestrict G (N G q) h (res G U q a) :=
  (sectionMap_restrict G ((baseLinear G.toBase).map (residueSheaf G q)) h a).symm

theorem residue_restrict (U : G.X.affineOpens) (V : G.X.affineOpens)
    (h : V.val <= U.val) (q : Nat) (a : LS G U.val (q + 1)) :
    res G V.val q (restrictLS G h (q + 1) a) =
      restrictNS G h q (res G U.val q a) :=
  residue_restrict_open G h q a

theorem residue_d_open (U : G.X.Opens) (q : Nat) (a : LS G U (q + 1)) :
    res G U (q + 1) (dL G U (q + 1) a) = -dN G U q (res G U q a) := by
  apply adaptedSections_ext G (N G (q + 1)) U
  intro c hc
  obtain ⟨w, hw⟩ := (chartLMap_bijective G c.U c.chart (q + 1)).2
    (sectionRestrict G (L G (q + 1)) hc a)
  have h0 := (residue_restrict_open G hc (q + 1) (dL G U (q + 1) a)).symm
  have h1 := congrArg (res G c.U.val (q + 1)) (dL_restrict_open G hc (q + 1) a)
  have h2 := congrArg (fun z : LS G c.U.val (q + 1) =>
    res G c.U.val (q + 1) (dL G c.U.val (q + 1) z)) hw.symm
  have h3 := congrArg (res G c.U.val (q + 1)) (chartL_d G c.U c.chart (q + 1) w)
  have h4 := chart_residue G c.U c.chart (q + 1)
    (localLogD (localChart G c.U c.chart) (q + 1) w)
  have h5 := congrArg (chartNMap G c.U c.chart (q + 1))
    (local_residue_d (localChart G c.U c.chart) q w)
  have h6 := (chartNMap G c.U c.chart (q + 1)).map_neg
    (localND (localChart G c.U c.chart) q (localRes (localChart G c.U c.chart) q w))
  have h7 := congrArg Neg.neg
    (chartN_d G c.U c.chart q (localRes (localChart G c.U c.chart) q w)).symm
  have h8 := congrArg (fun z : NS G c.U.val q => -dN G c.U.val q z)
    (chart_residue G c.U c.chart q w).symm
  have h9 := congrArg (fun z : LS G c.U.val (q + 1) =>
    -dN G c.U.val q (res G c.U.val q z)) hw
  have h10 := congrArg (fun z : NS G c.U.val q => -dN G c.U.val q z)
    (residue_restrict_open G hc q a)
  have h11 := congrArg Neg.neg (dN_restrict_open G hc q (res G U q a)).symm
  have h12 := (sectionRestrict G (N G (q + 1)) hc).map_neg (dN G U q (res G U q a))
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans
    (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans h12.symm)))))))))))

theorem residue_d (U : G.X.affineOpens) (q : Nat) (a : LS G U.val (q + 1)) :
    res G U.val (q + 1) (dL G U.val (q + 1) a) =
      -dN G U.val q (res G U.val q a) :=
  residue_d_open G U.val q a

theorem residue_d_zero_open (U : G.X.Opens) (a : LS G U 0) :
    res G U 0 (dL G U 0 a) = 0 := by
  apply adaptedSections_ext G (N G 0) U
  intro c hc
  have hw := (chartLMap_bijective G c.U c.chart 0).2
    (sectionRestrict G (L G 0) hc a)
  let w := hw.choose
  have h0 := (residue_restrict_open G hc 0 (dL G U 0 a)).symm
  have h1 := congrArg (res G c.U.val 0) (dL_restrict_open G hc 0 a)
  have h2 := congrArg (fun z : LS G c.U.val 0 =>
    res G c.U.val 0 (dL G c.U.val 0 z)) hw.choose_spec.symm
  have h3 := congrArg (res G c.U.val 0) (chartL_d G c.U c.chart 0 w)
  have h4 := chart_residue G c.U c.chart 0 (localLogD (localChart G c.U c.chart) 0 w)
  have h5 := congrArg (chartNMap G c.U c.chart 0)
    (local_residue_d_zero (localChart G c.U c.chart) w)
  have h6 := (chartNMap G c.U c.chart 0).map_zero
  have h7 := (sectionRestrict G (N G 0) hc).map_zero
  exact h0.trans (h1.trans (h2.trans (h3.trans
    (h4.trans (h5.trans (h6.trans h7.symm))))))

theorem residue_d_zero (U : G.X.affineOpens) (a : LS G U.val 0) :
    res G U.val 0 (dL G U.val 0 a) = 0 :=
  residue_d_zero_open G U.val a

theorem regularToLog_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : LocalM (localChart G U C) (q + 1)) :
    regularToLog G U.val (q + 1) (chartMMap G U C (q + 1) a) =
      chartLMap G U C (q + 1) (localRegularToLog (localChart G U C) q a) :=
  (chartLMap_reg G U C (q + 1) a _).symm

theorem regularToLog_injective_of_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) :
    Function.Injective (regularToLog G U.val (q + 1)) := by
  refine Function.Injective.of_comp_right (g := chartMMap G U C (q + 1)) ?_
    (chartMMap_bijective G U C (q + 1)).2
  intro a b h
  apply localRegularToLog_injective (localChart G U C) q
  apply (chartLMap_bijective G U C (q + 1)).1
  exact (regularToLog_chart G U C q a).symm.trans
    (h.trans (regularToLog_chart G U C q b))

theorem residue_exact_of_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) :
    Function.Exact (regularToLog G U.val (q + 1)) (res G U.val q) := by
  intro x
  obtain ⟨a, ha⟩ := (chartLMap_bijective G U C (q + 1)).2 x
  have hc : res G U.val q x = chartNMap G U C q (localRes (localChart G U C) q a) :=
    (congrArg (res G U.val q) ha.symm).trans (chart_residue G U C q a)
  constructor
  next =>
    intro h
    have hz : localRes (localChart G U C) q a = 0 :=
      (chartNMap_bijective G U C q).1
        (hc.symm.trans (h.trans (map_zero (chartNMap G U C q)).symm))
    obtain ⟨b, hb⟩ := (localResidueLinear_exact (localChart G U C) q a).mp hz
    exact Exists.intro (chartMMap G U C (q + 1) b)
      ((regularToLog_chart G U C q b).trans
        ((congrArg (chartLMap G U C (q + 1)) hb).trans ha))
  next =>
    rintro ⟨y, hy⟩
    obtain ⟨b, hb⟩ := (chartMMap_bijective G U C (q + 1)).2 y
    have he : localRegularToLog (localChart G U C) q b = a :=
      (chartLMap_bijective G U C (q + 1)).1
        ((regularToLog_chart G U C q b).symm.trans
          ((congrArg (regularToLog G U.val (q + 1)) hb).trans (hy.trans ha.symm)))
    have hz : localRes (localChart G U C) q a = 0 :=
      (localResidueLinear_exact (localChart G U C) q a).mpr (Exists.intro b he)
    exact hc.trans ((congrArg (chartNMap G U C q) hz).trans
      (map_zero (chartNMap G U C q)))

theorem residue_surjective_of_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) : Function.Surjective (res G U.val q) := by
  intro z
  obtain ⟨a, rfl⟩ := (chartNMap_bijective G U C q).2 z
  obtain ⟨w, hw⟩ := localRes_surjective (localChart G U C) q a
  exact Exists.intro (chartLMap G U C (q + 1) w)
    ((chart_residue G U C q w).trans (congrArg (chartNMap G U C q) hw))

theorem residue_shortExact_of_chart (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) :
    And (Function.Injective (regularToLog G U.val (q + 1)))
      (And (Function.Exact (regularToLog G U.val (q + 1)) (res G U.val q))
        (Function.Surjective (res G U.val q))) :=
  And.intro (regularToLog_injective_of_chart G U C q)
    (And.intro (residue_exact_of_chart G U C q) (residue_surjective_of_chart G U C q))

/-- The regular summand has zero normal-first residue. -/
theorem residue_regular (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (w : LocalM (localChart G U C) (q + 1)) :
    res G U.val q (regularToLog G U.val (q + 1) (chartMMap G U C (q + 1) w)) = 0 :=
  (residue_exact_of_chart G U C q _).mpr (Exists.intro _ rfl)

/-- The normal factor is the leftmost wedge factor, fixing the sign. -/
theorem residue_normal_first (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (w : LocalM (localChart G U C) q) :
    res G U.val q
      (leftWedgeL G U.val q (transverseLogSection G U C)
        ((regToLSheaf G q).app U.val (chartMMap G U C q w))) =
      (regularToDivisorSheaf G q).app U.val (chartMMap G U C q w) := by
  let z : LocalL (localChart G U C) (q + 1) :=
    Subtype.mk (logWedge R (localChart G U C).P
      (Localization.Away (localChart G U C).t) (localChart G U C).y
      (localChart G U C).t q w) (Submodule.mem_sup_right (Exists.intro w rfl))
  have h0 := congrArg (res G U.val q) (chartLMap_logWedge G U C q w z.property).symm
  have h1 := chart_residue G U C q z
  have h2 := congrArg (chartNMap G U C q)
    (localRes_eq_logFormMap (localChart G U C) q z w rfl)
  exact h0.trans (h1.trans (h2.trans (chartNMap_quotient G U C q w).symm))

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

-- Upstream B: logToE_natural and poleToE_natural.
theorem logToE_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q : Nat) (a : LS G U q) :
    sectionRestrict G (E G q) h (logToE G U q a) =
      logToE G V q (sectionRestrict G (L G q) h a) :=
  logToE_natural G h q a

theorem poleToE_restrict_open {U V : G.X.Opens} (h : V <= U)
    (q s : Nat) (a : PS G U q s) :
    sectionRestrict G (E G q) h (poleToE G U q s a) =
      poleToE G V q s (sectionRestrict G (PoleSheaf G q s) h a) :=
  poleToE_natural G h q s a

theorem logToE_restrict {U V : G.X.affineOpens} (h : V.val <= U.val)
    (q : Nat) (a : LS G U.val q) :
    restrictES G h q (logToE G U.val q a) =
      logToE G V.val q (restrictLS G h q a) :=
  logToE_restrict_open G h q a

-- Explicit U and V are required by the downstream .5.7--.5.9 interface.
theorem poleToE_restrict (U V : G.X.affineOpens) (h : V.val <= U.val)
    (q s : Nat) (a : PS G U.val q s) :
    restrictES G h q (poleToE G U.val q s a) =
      poleToE G V.val q s (restrictPS G h q s a) :=
  poleToE_restrict_open G h q s a

theorem dE_logToE (U : G.X.Opens) (q : Nat) (a : LS G U q) :
    dE G U q (logToE G U q a) =
      logToE G U (q + 1) (dL G U q a) := by
  apply adaptedSections_ext G (E G (q + 1)) U
  intro c hc
  obtain ⟨w, hw⟩ := (chartLMap_bijective G c.U c.chart q).2
    (sectionRestrict G (L G q) hc a)
  have h0 := dE_restrict_open G hc q (logToE G U q a)
  have h1 := congrArg (dE G c.U.val q) (logToE_restrict_open G hc q a)
  have h2 := congrArg (fun z : LS G c.U.val q => dE G c.U.val q (logToE G c.U.val q z))
    hw.symm
  have h3 := congrArg (dE G c.U.val q) (chart_logToE G c.U c.chart q w)
  have h4 := chartE_d G c.U c.chart q w.val
  have h5 := congrArg (chartEMap G c.U c.chart (q + 1))
    (localLogD_val (localChart G c.U c.chart) q w).symm
  have h6 := (chart_logToE G c.U c.chart (q + 1)
    (localLogD (localChart G c.U c.chart) q w)).symm
  have h7 := congrArg (logToE G c.U.val (q + 1)) (chartL_d G c.U c.chart q w).symm
  have h8 := congrArg (fun z : LS G c.U.val q =>
    logToE G c.U.val (q + 1) (dL G c.U.val q z)) hw
  have h9 := congrArg (logToE G c.U.val (q + 1)) (dL_restrict_open G hc q a).symm
  have h10 := (logToE_restrict_open G hc (q + 1) (dL G U q a)).symm
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans
    (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans h10)))))))))

theorem dE_mem_log (U : G.X.Opens) (q : Nat) (a : ES G U q)
    (ha : Membership.mem (LinearMap.range (logToE G U q)) a) :
    Membership.mem (LinearMap.range (logToE G U (q + 1))) (dE G U q a) := by
  obtain ⟨x, rfl⟩ := ha
  exact Exists.intro (dL G U q x) (dE_logToE G U q x).symm

theorem restrictES_mem_pole {U V : G.X.affineOpens} (h : V.val <= U.val)
    (q s : Nat) (a : ES G U.val q)
    (ha : Membership.mem (LinearMap.range (poleToE G U.val q s)) a) :
    Membership.mem (LinearMap.range (poleToE G V.val q s)) (restrictES G h q a) := by
  obtain ⟨x, rfl⟩ := ha
  exact Exists.intro (restrictPS G h q s x) (poleToE_restrict G U V h q s x).symm

@[simp] theorem sectionRestrict_apply_comp (F : G.X.Modules) {U V W : G.X.Opens}
    (h : V <= U) (k : W <= V) (x : Sec G F U) :
    sectionRestrict G F k (sectionRestrict G F h x) =
      sectionRestrict G F (k.trans h) x :=
  LinearMap.congr_fun (sectionRestrict_comp G F h k) x

/-- A section with unique local preimages has a global preimage.
This is the sheaf gluing argument, with no affine exactness assumption. -/
private theorem image_of_adapted_image (F H : G.X.Modules) (i : Quiver.Hom F H)
    (hinj : forall c : AdaptedAffineChart G,
      Function.Injective (sectionMap G ((baseLinear G.toBase).map i) c.U.val))
    (W : G.X.Opens) (x : Sec G H W)
    (hx : forall c : AdaptedAffineChart G, forall hc : c.U.val <= W,
      exists y : Sec G F c.U.val,
        sectionMap G ((baseLinear G.toBase).map i) c.U.val y =
          sectionRestrict G H hc x) :
    exists y : Sec G F W, sectionMap G ((baseLinear G.toBase).map i) W y = x := by
  classical
  let J := { c : AdaptedAffineChart G // c.U.val <= W }
  let O : J -> G.X.Opens := fun c => c.val.U.val
  let y : forall c : J, Sec G F (O c) := fun c => (hx c.val c.property).choose
  have hy (c : J) : sectionMap G ((baseLinear G.toBase).map i) (O c) (y c) =
      sectionRestrict G H c.property x := (hx c.val c.property).choose_spec
  have hcover : W <= iSup O := by
    intro z hz
    obtain ⟨V, ⟨hzV, ⟨hVW, hC⟩⟩⟩ :=
      exists_adaptedAffine_le G W z hz
    let c : J := Subtype.mk { U := V, chart := Classical.choice hC } hVW
    exact TopologicalSpace.Opens.mem_iSup.mpr (Exists.intro c hzV)
  have hcompatible : TopCat.Presheaf.IsCompatible
      ((baseLinear G.toBase).obj F).obj O y := by
    intro c e
    apply adaptedSections_ext G F (Min.min (O c) (O e))
    intro z hz
    apply hinj z
    change sectionMap G ((baseLinear G.toBase).map i) z.U.val
        (sectionRestrict G F hz (sectionRestrict G F inf_le_left (y c))) =
      sectionMap G ((baseLinear G.toBase).map i) z.U.val
        (sectionRestrict G F hz (sectionRestrict G F inf_le_right (y e)))
    rw [sectionRestrict_apply_comp, sectionRestrict_apply_comp,
      <- sectionMap_restrict, <- sectionMap_restrict, hy, hy,
      sectionRestrict_apply_comp, sectionRestrict_apply_comp]
  obtain ⟨a, ⟨ha, _⟩⟩ :=
    ((baseLinear G.toBase).obj F).existsUnique_gluing' O W
      (fun c => homOfLE c.property) hcover y hcompatible
  refine Exists.intro a ?_
  apply adaptedSections_ext G H W
  intro c hc
  rw [sectionMap_restrict]
  have hloc := ha (Subtype.mk c hc : J)
  change sectionRestrict G F hc a = y (Subtype.mk c hc) at hloc
  rw [hloc]
  exact hy (Subtype.mk c hc)

/-- A section of a fixed pole stage is determined by its meromorphic image. -/
theorem poleToE_injective_open (U : G.X.Opens) (q s : Nat) :
    Function.Injective (poleToE G U q s) := by
  intro a b hab
  apply adaptedSections_ext G (PoleSheaf G q s) U
  intro c hc
  apply poleToE_injective G c.U q s
  rw [← poleToE_restrict_open G hc, hab, poleToE_restrict_open G hc]

/-- Differentiation raises the ordinary pole order by at most one. -/
theorem dE_poleSucc_open (U : G.X.Opens) (q s : Nat)
    (a : PS G U q s) :
    exists b : PS G U (q + 1) (s + 1),
      dE G U q (poleToE G U q s a) =
        poleToE G U (q + 1) (s + 1) b := by
  have hloc : forall c : AdaptedAffineChart G, forall hc : c.U.val <= U,
      exists b : PS G c.U.val (q + 1) (s + 1),
        poleToE G c.U.val (q + 1) (s + 1) b =
          sectionRestrict G (E G (q + 1)) hc
            (dE G U q (poleToE G U q s a)) := by
    intro c hc
    obtain ⟨w, hw⟩ := (chartPoleMap_bijective G c.U c.chart q s).2
      (sectionRestrict G (PoleSheaf G q s) hc a)
    -- Project dependency: IntrinsicPrincipalPartDifferential.lean (transitive import).
    let b := Intrinsic.differentialNumerator R (localChart G c.U c.chart).P
      (localChart G c.U c.chart).y (localChart G c.U c.chart).t q s w
    refine Exists.intro (chartPoleMap G c.U c.chart (q + 1) (s + 1) b) ?_
    have h0 := chart_poleToE G c.U c.chart (q + 1) (s + 1) b
    have h1 := congrArg (chartEMap G c.U c.chart (q + 1))
      (Intrinsic.dE_divide R (localChart G c.U c.chart).P
        (Localization.Away (localChart G c.U c.chart).t)
        (localChart G c.U c.chart).y (localChart G c.U c.chart).t q s w).symm
    have h2 := (chartE_d G c.U c.chart q
      (divide R (localChart G c.U c.chart).P
        (Localization.Away (localChart G c.U c.chart).t)
        (localChart G c.U c.chart).y (localChart G c.U c.chart).t q s w)).symm
    have h3 := congrArg (dE G c.U.val q) (chart_poleToE G c.U c.chart q s w).symm
    have h4 := congrArg (fun z : PS G c.U.val q s =>
      dE G c.U.val q (poleToE G c.U.val q s z)) hw
    have h5 := congrArg (dE G c.U.val q) (poleToE_restrict_open G hc q s a).symm
    have h6 := (dE_restrict_open G hc q (poleToE G U q s a)).symm
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
  obtain ⟨b, hb⟩ := image_of_adapted_image G
    (PoleSheaf G (q + 1) (s + 1)) (E G (q + 1))
    (poleToESheaf G (q + 1) (s + 1))
    (fun c => poleToE_injective G c.U (q + 1) (s + 1)) U
    (dE G U q (poleToE G U q s a)) hloc
  exact Exists.intro b hb.symm

theorem dE_poleSucc (U : G.X.affineOpens) (q s : Nat)
    (a : PS G U.val q s) :
    exists b : PS G U.val (q + 1) (s + 1),
      dE G U.val q (poleToE G U.val q s a) =
        poleToE G U.val (q + 1) (s + 1) b :=
  dE_poleSucc_open G U.val q s a

private theorem localL_mem_pole (C : SmoothLogChart R) (q : Nat) (a : LocalL C q) :
    a.val ∈ pole R C.P (Localization.Away C.t) C.y C.t q q := by
  cases q with
  | zero => exact a.property
  | succ q =>
    have h := a.property
    change a.val ∈ LinearMap.range (reg R C.P (Localization.Away C.t) C.y (q + 1)) ⊔
      LinearMap.range (logWedge R C.P (Localization.Away C.t) C.y C.t q) at h
    suffices LinearMap.range (reg R C.P (Localization.Away C.t) C.y (q + 1)) ⊔
        LinearMap.range (logWedge R C.P (Localization.Away C.t) C.y C.t q) ≤
          pole R C.P (Localization.Away C.t) C.y C.t (q + 1) (q + 1) from this h
    apply sup_le
    · rintro _ ⟨w, rfl⟩
      exact ⟨C.t ^ (q + 1) • w, divide_mul R C.P (Localization.Away C.t) C.y C.t _ _ w⟩
    · rintro _ ⟨w, rfl⟩
      apply pole_mono R C.P (Localization.Away C.t) C.y C.t (q + 1)
        (Nat.succ_le_succ (Nat.zero_le q))
      exact ⟨logWedgeLeft R C.P C.y q (LogCotangent.d R C.P C.y C.t) w, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Logarithmic sections along the enlarged boundary have pole order at most their degree. -/
theorem logToE_mem_bounded (U : G.X.Opens) (q : Nat) (a : LS G U q) :
    logToE G U q a ∈ LinearMap.range (poleToE G U q q) := by
  apply image_of_adapted_image G (PoleSheaf G q q) (E G q)
    (poleToESheaf G q q) (fun c => poleToE_injective G c.U q q) U
  intro c hc
  obtain ⟨w, hw⟩ := (chartLMap_bijective G c.U c.chart q).2
    (sectionRestrict G (L G q) hc a)
  obtain ⟨b, hb⟩ := localL_mem_pole (localChart G c.U c.chart) q w
  refine ⟨chartPoleMap G c.U c.chart q q b, ?_⟩
  change poleToE G c.U.val q q _ = _
  calc
    _ = chartEMap G c.U c.chart q
        (divide R (localChart G c.U c.chart).P (Localization.Away (localChart G c.U c.chart).t)
          (localChart G c.U c.chart).y (localChart G c.U c.chart).t q q b) :=
      chart_poleToE G c.U c.chart q q b
    _ = chartEMap G c.U c.chart q w.val := congrArg (chartEMap G c.U c.chart q) hb
    _ = logToE G c.U.val q (chartLMap G c.U c.chart q w) :=
      (chart_logToE G c.U c.chart q w).symm
    _ = _ := (congrArg (logToE G c.U.val q) hw).trans (logToE_restrict_open G hc q a).symm

end Projective.CommonResidue.GeometricSNC


noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private theorem transverse_isUnit_of_missesDivisor (U : G.X.affineOpens)
    (C : AdaptedChartOn G U)
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x))) :
    IsUnit (localChart G U C).t := by
  let W : G.transverse.subscheme.Opens :=
    (TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U.val
  have hW : W = Bot.bot := by
    apply le_antisymm
    next =>
      intro x hx
      exact False.elim (hD x hx)
    next => exact bot_le
  letI : Subsingleton (AffineDivisorSections G U) :=
    CommRingCat.subsingleton_of_isTerminal
      (G.transverse.subscheme.sheaf.isTerminalOfEqEmpty hW)
  letI : Subsingleton (LocalDivRing (localChart G U C)) :=
    ⟨fun a b => (divisorRingMap_bijective G U C).1 (Subsingleton.elim _ _)⟩
  apply Ideal.span_singleton_eq_top.mp
  exact Ideal.Quotient.subsingleton_iff.mp inferInstance

private theorem localReg_surjective_of_isUnit (C : SmoothLogChart R)
    (ht : IsUnit C.t) (q : Nat) :
    Function.Surjective (reg R C.P (Localization.Away C.t) C.y q) := by
  letI := reg_isLocalizedModule R C.P (Localization.Away C.t) C.y C.t q
  intro x
  obtain ⟨ws, hws⟩ := IsLocalizedModule.surj (Submonoid.powers C.t)
    (reg R C.P (Localization.Away C.t) C.y q) x
  have hs : exists k : Nat, C.t ^ k = ws.2.val := ws.2.property
  have hu : IsUnit ws.2.val :=
    Eq.mp (congrArg IsUnit hs.choose_spec) (ht.pow hs.choose)
  obtain ⟨u, hu⟩ := hu
  refine Exists.intro (SMul.smul (Inv.inv u).val ws.1) ?_
  change SMul.smul ws.2.val x = reg R C.P (Localization.Away C.t) C.y q ws.1 at hws
  simp only [SMul.smul_eq_hSMul] at hws ⊢
  rw [map_smul, <- hws, <- hu, smul_smul, Units.inv_mul, one_smul]

private theorem localReg_mem_L (C : SmoothLogChart R) (q : Nat) (w : LocalM C q) :
    Membership.mem (LocalL C q) (reg R C.P (Localization.Away C.t) C.y q w) := by
  cases q with
  | zero =>
    exact Exists.intro w (by
      simp only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul])
  | succ q => exact Submodule.mem_sup_left (Exists.intro w rfl)

/-- Away from the actual transverse closed subscheme every meromorphic
section has a unique logarithmic preimage. -/
theorem logToE_surjective_open_of_missesDivisor (U : G.X.Opens)
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U ((closedInclusion G.transverse).base x)))
    (q : Nat) : Function.Surjective (logToE G U q) := by
  intro x
  apply image_of_adapted_image G (L G q) (E G q) (logToESheaf G q)
    (fun c => logToE_injective G c.U q) U x
  intro c hc
  have ht : IsUnit (localChart G c.U c.chart).t :=
    transverse_isUnit_of_missesDivisor G c.U c.chart (fun z hz => hD z (hc hz))
  obtain ⟨b, hb⟩ := (chartEMap_bijective G c.U c.chart q).2
    (sectionRestrict G (E G q) hc x)
  obtain ⟨w, hw⟩ := localReg_surjective_of_isUnit (localChart G c.U c.chart) ht q b
  have hmem : Membership.mem (LocalL (localChart G c.U c.chart) q) b :=
    Eq.mp (congrArg (fun z => Membership.mem
      (LocalL (localChart G c.U c.chart) q) z) hw)
      (localReg_mem_L (localChart G c.U c.chart) q w)
  refine Exists.intro (chartLMap G c.U c.chart q (Subtype.mk b hmem)) ?_
  exact (chart_logToE G c.U c.chart q (Subtype.mk b hmem)).trans hb

theorem logToE_surjective_of_missesDivisor (U : G.X.affineOpens)
    (hD : forall x : G.transverse.subscheme,
      Not (Membership.mem U.val ((closedInclusion G.transverse).base x)))
    (q : Nat) : Function.Surjective (logToE G U.val q) :=
  logToE_surjective_open_of_missesDivisor G U.val hD q

end Projective.CommonResidue.GeometricSNC


/-!
Graded multiplication, its local differential identity, and the induced
products on actual sheaves.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

section IntrinsicProducts

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {I : Type} (y : I -> A)

private def logarithmicProduct (p q : Nat) :
    LinearMap (RingHom.id A) (LogForms R A y p)
      (LinearMap (RingHom.id A) (LogForms R A y q) (LogForms R A y (p + q))) where
  toFun x :=
    { toFun := fun z =>
        GradedMonoid.GMul.mul (A := fun j : Nat => LogForms R A y j) x z
      map_add' z w := Subtype.ext (mul_add _ _ _)
      map_smul' a z := Subtype.ext (by
        simp only [Submodule.coe_smul, RingHom.id_apply, SetLike.coe_gMul,
          Algebra.mul_smul_comm]) }
  map_add' x z := by
    apply LinearMap.ext
    intro w
    exact Subtype.ext (add_mul (x : ExteriorAlgebra A (LogCotangent R A y)) z w)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (Algebra.smul_mul_assoc a
      (x : ExteriorAlgebra A (LogCotangent R A y)) z)

private theorem logarithmicProduct_val (p q : Nat)
    (a : LogForms R A y p) (b : LogForms R A y q) :
    (logarithmicProduct y p q a b).val = a.val * b.val := rfl

private def exteriorIotaLinear :
    LinearMap (RingHom.id A) (LogCotangent R A y)
      (ExteriorAlgebra A (LogCotangent R A y)) := by
  -- The escaped name is the ordinary exterior-algebra inclusion.
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `ExteriorAlgebra "\u03b9"))

private abbrev exteriorIota (x : LogCotangent R A y) :
    ExteriorAlgebra A (LogCotangent R A y) := exteriorIotaLinear y x

private def totalWedge (p : Nat) (v : Fin p -> LogCotangent R A y) :
    ExteriorAlgebra A (LogCotangent R A y) := (wedgeFin p v).val

private theorem totalWedge_zero (v : Fin 0 -> LogCotangent R A y) :
    totalWedge y 0 v = 1 := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `ExteriorAlgebra "\u03b9Multi_zero_apply"))

private theorem totalWedge_succ (p : Nat)
    (v : Fin (p + 1) -> LogCotangent R A y) :
    totalWedge y (p + 1) v =
      exteriorIota y (v 0) * totalWedge y p (Fin.tail v) := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `ExteriorAlgebra "\u03b9Multi_succ_apply"))

private theorem totalWedge_append (p q : Nat)
    (v : Fin p -> LogCotangent R A y) (w : Fin q -> LogCotangent R A y) :
    totalWedge y p v * totalWedge y q w =
      totalWedge y (p + q) (Fin.append v w) := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `ExteriorAlgebra "\u03b9Multi_mul_\u03b9Multi"))

private theorem exteriorIota_add (x z : LogCotangent R A y) :
    exteriorIota y (x + z) = exteriorIota y x + exteriorIota y z := by
  exact (exteriorIotaLinear y).map_add x z

private theorem exteriorIota_smul (a : A) (x : LogCotangent R A y) :
    exteriorIota y (SMul.smul a x) = SMul.smul a (exteriorIota y x) := by
  exact (exteriorIotaLinear y).map_smul a x

private theorem exteriorIota_anticomm (x z : LogCotangent R A y) :
    exteriorIota y x * exteriorIota y z =
      -(exteriorIota y z * exteriorIota y x) := by
  apply eq_neg_of_add_eq_zero_left
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.apply (<- Lean.Meta.mkConstWithFreshMVarLevels
      (Lean.Name.str `ExteriorAlgebra "\u03b9_add_mul_swap"))

private theorem totalWedge_mul_one (p : Nat)
    (v : Fin p -> LogCotangent R A y) (x : LogCotangent R A y) :
    totalWedge y p v * exteriorIota y x =
      SMul.smul ((-1 : A) ^ p) (exteriorIota y x * totalWedge y p v) := by
  simp only [SMul.smul_eq_hSMul]
  induction p with
  | zero => simp only [totalWedge_zero, one_mul, mul_one, pow_zero, one_smul]
  | succ p ih =>
      rw [totalWedge_succ, mul_assoc, ih (Fin.tail v), Algebra.mul_smul_comm,
        <- mul_assoc, exteriorIota_anticomm, neg_mul]
      simp only [pow_succ, mul_smul, neg_smul, one_smul, smul_neg, mul_assoc]

private theorem logarithmicProduct_generator (p q : Nat) (a b : A)
    (v : Fin p -> Sum A I) (w : Fin q -> Sum A I) :
    logarithmicProduct y p q
      (weightedLogWedge R A y p a v) (weightedLogWedge R A y q b w) =
      weightedLogWedge R A y (p + q) (a * b) (Fin.append v w) := by
  apply Subtype.ext
  change (SMul.smul a (totalWedge y p (fun i => logDifferentialGenerator R A y (v i)))) *
      (SMul.smul b (totalWedge y q (fun i => logDifferentialGenerator R A y (w i)))) = _
  simp only [SMul.smul_eq_hSMul]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    totalWedge_append]
  congr 1
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  next => intro j; simp only [Function.comp_apply, Fin.append_left]
  next => intro j; simp only [Function.comp_apply, Fin.append_right]

private theorem formDegreeCast_val {p q : Nat} (h : p = q)
    (a : LogForms R A y p) :
    (Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type)) h) a).val = a.val := by
  subst q
  rfl

private theorem formDegreeCast_zero {p q : Nat} (h : p = q) :
    Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type)) h)
      (0 : LogForms R A y p) = 0 := by
  subst q
  rfl

private theorem formDegreeCast_add {p q : Nat} (h : p = q)
    (a b : LogForms R A y p) :
    Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type)) h) (a + b) =
      Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type)) h) a +
      Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type)) h) b := by
  subst q
  rfl

private theorem scalarSign_square (p : Nat) :
    ((-1 : A) ^ p) * ((-1 : A) ^ p) = 1 := by
  rw [<- mul_pow]
  simp

private theorem intrinsic_wedge_leibniz (p q : Nat)
    (a : LogForms R A y p) (b : LogForms R A y q) :
    Intrinsic.dP R A y (p + q) (logarithmicProduct y p q a b) =
      Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type))
        (Nat.add_right_comm p 1 q))
        (logarithmicProduct y (p + 1) q (Intrinsic.dP R A y p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun j : Nat => (LogForms R A y j : Type))
          (Nat.add_assoc p q 1).symm)
          (logarithmicProduct y p (q + 1) a (Intrinsic.dP R A y q b))) := by
  simp only [SMul.smul_eq_hSMul]
  induction a using logForms_induction R A y p with
  | hz =>
      simp only [map_zero, LinearMap.zero_apply,
        (formDegreeCast_zero (R := R) y (Nat.add_right_comm p 1 q)),
        (formDegreeCast_zero (R := R) y (Nat.add_assoc p q 1).symm), zero_add, smul_zero]
  | ha a a' ha ha' =>
      simp only [map_add, LinearMap.add_apply, (formDegreeCast_add (R := R) y
        (Nat.add_right_comm p 1 q)), (formDegreeCast_add (R := R) y (Nat.add_assoc p q 1).symm), ha,
        ha', smul_add]
      abel
  | hv a v =>
      induction b using logForms_induction R A y q with
      | hz =>
          simp only [map_zero, LinearMap.zero_apply,
            (formDegreeCast_zero (R := R) y (Nat.add_right_comm p 1 q)),
            (formDegreeCast_zero (R := R) y (Nat.add_assoc p q 1).symm), zero_add, smul_zero]
      | ha b b' hb hb' =>
          simp only [map_add, LinearMap.add_apply,
            (formDegreeCast_add (R := R) y (Nat.add_right_comm p 1 q)),
            (formDegreeCast_add (R := R) y (Nat.add_assoc p q 1).symm), hb, hb', smul_add]
          abel
      | hv b w =>
          rw [logarithmicProduct_generator, Intrinsic.dP_generator,
            Intrinsic.dP_generator, Intrinsic.dP_generator]
          apply Subtype.ext
          simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul_of_tower,
            Fin.comp_cons, (formDegreeCast_val (R := R) y (Nat.add_right_comm p 1 q)),
            (formDegreeCast_val (R := R) y (Nat.add_assoc p q 1).symm),
            logarithmicProduct_val, weightedLogWedge, one_smul]
          change totalWedge y (p + q + 1)
              (Fin.cons (LogCotangent.d R A y (a * b))
                (fun j => logDifferentialGenerator R A y (Fin.append v w j))) =
            (totalWedge y (p + 1)
                (Fin.cons (LogCotangent.d R A y a)
                  (fun j => logDifferentialGenerator R A y (v j)))) *
              (SMul.smul b (totalWedge y q
                (fun j => logDifferentialGenerator R A y (w j)))) +
            SMul.smul ((-1 : R) ^ p)
              ((SMul.smul a (totalWedge y p
                  (fun j => logDifferentialGenerator R A y (v j)))) *
                totalWedge y (q + 1)
                  (Fin.cons (LogCotangent.d R A y b)
                    (fun j => logDifferentialGenerator R A y (w j))))
          have happ : (fun j => logDifferentialGenerator R A y (Fin.append v w j)) =
              Fin.append (fun j => logDifferentialGenerator R A y (v j))
                (fun j => logDifferentialGenerator R A y (w j)) := by
            funext j
            refine Fin.addCases ?_ ?_ j
            next => intro k; simp only [Function.comp_apply, Fin.append_left]
            next => intro k; simp only [Function.comp_apply, Fin.append_right]
          simp only [SMul.smul_eq_hSMul]
          rw [happ]
          simp only [totalWedge_succ, Fin.cons_zero, Fin.tail_cons]
          rw [<- totalWedge_append, Derivation.leibniz, exteriorIota_add]
          simp only [exteriorIota, map_smul]
          rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          simp only [<- mul_assoc]
          rw [totalWedge_mul_one]
          simp only [SMul.smul_eq_hSMul]
          have hsign (z : ExteriorAlgebra A (LogCotangent R A y)) :
              SMul.smul ((-1 : R) ^ p) z = SMul.smul ((-1 : A) ^ p) z := by
            simp only [SMul.smul_eq_hSMul]
            rw [<- algebraMap_smul A ((-1 : R) ^ p) z]
            simp only [map_pow, map_neg, map_one]
          simp only [SMul.smul_eq_hSMul] at hsign
          rw [hsign]
          have hcoeff : ((-1 : A) ^ p) * (a * ((-1 : A) ^ p)) = a := by
            rw [mul_left_comm, scalarSign_square, mul_one]
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            mul_assoc, hcoeff, scalarSign_square, one_smul]
          module

end IntrinsicProducts

section ActualProducts

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private local instance productsAffineBaseAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

local instance sectionModule (F : G.X.Modules) (U : G.X.Opens) :
    Module (G.X.presheaf.obj (op U)) (F.val.obj (op U)) :=
  (F.val.obj (op U)).isModule

private local instance nativeProductSectionModule {X : Scheme} (F : X.Modules)
    (U : X.Opensᵒᵖ) : Module (X.presheaf.obj U) (F.val.obj U) :=
  (F.val.obj U).isModule

private theorem nativeExteriorWeighted_append {X : Scheme} (Q : X.Modules)
    (p q : Nat) (U : X.Opensᵒᵖ) (a b : X.presheaf.obj U)
    (v : Fin p -> Q.val.obj U) (w : Fin q -> Q.val.obj U) :
    sheafExteriorWedgeBilinear Q p q U
      (a • sheafExteriorSection Q p U v) (b • sheafExteriorSection Q q U w) =
      (a * b) • sheafExteriorSection Q (p + q) U (Fin.append v w) := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm b a]
  exact congrArg (fun z => (a * b) • z)
    ((sheafExteriorWedge_tmul Q p q U
      (sheafExteriorSection Q p U v) (sheafExteriorSection Q q U w)).symm.trans
        (sheafExteriorWedge_section Q p q U v w))

private theorem nativeWedgeMS_formula (U : G.X.Opens) (p q : Nat)
    (a : MS G U p) (b : MS G U q) :
    wedgeMS G U p q a b =
      sheafExteriorWedgeBilinear (logCotangentSheaf G.toBase (pairLogBoundary G))
        p q (op U) a b :=
  sheafExteriorWedge_tmul (logCotangentSheaf G.toBase (pairLogBoundary G)) p q (op U) a b

private theorem nativeWedgeLS_formula (U : G.X.Opens) (p q : Nat)
    (a : LS G U p) (b : LS G U q) :
    wedgeLS G U p q a b =
      sheafExteriorWedgeBilinear (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
        p q (op U) a b :=
  sheafExteriorWedge_tmul (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
    p q (op U) a b

private theorem nativeWedgeNS_formula (U : G.X.Opens) (p q : Nat)
    (a : NS G U p) (b : NS G U q) :
    wedgeNS G U p q a b =
      sheafExteriorWedgeBilinear
        (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
          (pairDivisorBoundary G)) p q
        (op ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U)) a b :=
  sheafExteriorWedge_tmul
    (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
      (pairDivisorBoundary G)) p q
    (op ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).obj U)) a b

private theorem sectionRestrict_degree (F : Nat -> G.X.Modules)
    {U V : G.X.Opens} (h : V <= U) {p q : Nat} (e : p = q)
    (a : Sec G (F p) U) :
    sectionRestrict G (F q) h
      (Eq.mp (congrArg (fun k => (Sec G (F k) U : Type)) e) a) =
    Eq.mp (congrArg (fun k => (Sec G (F k) V : Type)) e)
      (sectionRestrict G (F p) h a) := by
  subst q
  rfl

private theorem wedgeMS_restrict_open {U V : G.X.Opens} (h : V <= U)
    (p q : Nat) (a : MS G U p) (b : MS G U q) :
    sectionRestrict G (M G (p + q)) h (wedgeMS G U p q a b) =
      wedgeMS G V p q (sectionRestrict G (M G p) h a)
        (sectionRestrict G (M G q) h b) := by
  simp only [nativeWedgeMS_formula]
  exact sheafExteriorWedge_restrict (logCotangentSheaf G.toBase (pairLogBoundary G))
      p q (homOfLE h).op a b

private theorem wedgeLS_restrict_open {U V : G.X.Opens} (h : V <= U)
    (p q : Nat) (a : LS G U p) (b : LS G U q) :
    sectionRestrict G (L G (p + q)) h (wedgeLS G U p q a b) =
      wedgeLS G V p q (sectionRestrict G (L G p) h a)
        (sectionRestrict G (L G q) h b) := by
  simp only [nativeWedgeLS_formula]
  exact sheafExteriorWedge_restrict
      (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
      p q (homOfLE h).op a b

private theorem wedgeNS_restrict_open {U V : G.X.Opens} (h : V <= U)
    (p q : Nat) (a : NS G U p) (b : NS G U q) :
    sectionRestrict G (N G (p + q)) h (wedgeNS G U p q a b) =
      wedgeNS G V p q (sectionRestrict G (N G p) h a)
        (sectionRestrict G (N G q) h b) := by
  simp only [nativeWedgeNS_formula]
  exact sheafExteriorWedge_restrict
      (logCotangentSheaf (CategoryStruct.comp (closedInclusion G.transverse) G.toBase)
        (pairDivisorBoundary G)) p q
      ((TopologicalSpace.Opens.map (closedInclusion G.transverse).base).map
        (homOfLE h)).op a b

private theorem chartMMap_degree (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    {p q : Nat} (h : p = q) (a : LocalM (localChart G U C) p) :
    chartMMap G U C q
      (Eq.mp (congrArg (fun k => (LocalM (localChart G U C) k : Type)) h) a) =
    Eq.mp (congrArg (fun k => (MS G U.val k : Type)) h)
      (chartMMap G U C p a) := by
  subst q
  rfl

private theorem chartNMap_degree (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    {p q : Nat} (h : p = q) (a : LocalN (localChart G U C) p) :
    chartNMap G U C q
      (Eq.mp (congrArg (fun k => (LocalN (localChart G U C) k : Type)) h) a) =
    Eq.mp (congrArg (fun k => (NS G U.val k : Type)) h)
      (chartNMap G U C p a) := by
  subst q
  rfl

private theorem chartMMap_product (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat) (a : LocalM (localChart G U C) p)
    (b : LocalM (localChart G U C) q) :
    chartMMap G U C (p + q) (logarithmicProduct C.y p q a b) =
      wedgeMS G U.val p q (chartMMap G U C p a) (chartMMap G U C q b) := by
  induction a using logForms_induction R (AffineSections G.X U) C.y p with
  | hz =>
      simp only [map_zero, LinearMap.zero_apply, nativeWedgeMS_formula]
  | ha a a' ha ha' =>
      simp only [map_add, LinearMap.add_apply, ha, ha', nativeWedgeMS_formula]
  | hv a v =>
      induction b using logForms_induction R (AffineSections G.X U) C.y q with
      | hz =>
          simp only [map_zero, LinearMap.zero_apply, nativeWedgeMS_formula]
      | ha b b' hb hb' =>
          simp only [map_add, LinearMap.add_apply, hb, hb', nativeWedgeMS_formula]
      | hv b w =>
          have hp := chartMMap_generator G U C p a v
          have hq := chartMMap_generator G U C q b w
          have hpq := chartMMap_generator G U C (p + q) (a * b) (Fin.append v w)
          have hc := congrArg (chartMMap G U C (p + q))
            (logarithmicProduct_generator (R := R) C.y p q a b v w)
          have hw : wedgeMS G U.val p q
              (adaptedLogWedgeSection G U C p a v)
              (adaptedLogWedgeSection G U C q b w) =
              adaptedLogWedgeSection G U C (p + q) (a * b) (Fin.append v w) := by
            rw [nativeWedgeMS_formula]
            change sheafExteriorWedgeBilinear
                (logCotangentSheaf G.toBase (pairLogBoundary G)) p q (op U.val)
                (a • sheafExteriorSection _ p (op U.val)
                  (fun i => adaptedLogSlot G U C (v i)))
                (b • sheafExteriorSection _ q (op U.val)
                  (fun i => adaptedLogSlot G U C (w i))) =
              (a * b) • sheafExteriorSection _ (p + q) (op U.val)
                (fun i => adaptedLogSlot G U C (Fin.append v w i))
            have happ : (fun i => adaptedLogSlot G U C (Fin.append v w i)) =
                Fin.append (fun i => adaptedLogSlot G U C (v i))
                  (fun i => adaptedLogSlot G U C (w i)) := by
              funext i
              refine Fin.addCases ?_ ?_ i
              next => intro j; simp only [Fin.append_left]
              next => intro j; simp only [Fin.append_right]
            rw [happ]
            exact nativeExteriorWeighted_append _ p q (op U.val) a b _ _
          exact hc.trans (hpq.trans
            ((congrArg₂ (wedgeMS G U.val p q) hp hq).trans hw).symm)

private theorem chartNMap_product (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat) (a : LocalN (localChart G U C) p)
    (b : LocalN (localChart G U C) q) :
    chartNMap G U C (p + q)
      (logarithmicProduct
        (fun i => algebraMap (localChart G U C).P
          (LocalDivRing (localChart G U C)) ((localChart G U C).y i)) p q a b) =
      wedgeNS G U.val p q (chartNMap G U C p a) (chartNMap G U C q b) := by
  let z := fun i => algebraMap (localChart G U C).P
    (LocalDivRing (localChart G U C)) ((localChart G U C).y i)
  induction a using logForms_induction R (LocalDivRing (localChart G U C)) z p with
  | hz =>
      simp only [map_zero, LinearMap.zero_apply, nativeWedgeNS_formula]
  | ha a a' ha ha' =>
      simp only [map_add, LinearMap.add_apply, ha, ha', nativeWedgeNS_formula]
  | hv a v =>
      induction b using logForms_induction R (LocalDivRing (localChart G U C)) z q with
      | hz =>
          simp only [map_zero, LinearMap.zero_apply, nativeWedgeNS_formula]
      | ha b b' hb hb' =>
          simp only [map_add, LinearMap.add_apply, hb, hb', nativeWedgeNS_formula]
      | hv b w =>
          have hp := chartNMap_generator G U C p a v
          have hq := chartNMap_generator G U C q b w
          have hpq := chartNMap_generator G U C (p + q) (a * b) (Fin.append v w)
          have hc := congrArg (chartNMap G U C (p + q))
            (logarithmicProduct_generator (R := R) z p q a b v w)
          have hw : wedgeNS G U.val p q
              (adaptedDivisorLogWedgeSection G U C p a v)
              (adaptedDivisorLogWedgeSection G U C q b w) =
              adaptedDivisorLogWedgeSection G U C (p + q) (a * b)
                (Fin.append v w) := by
            rw [nativeWedgeNS_formula]
            change sheafExteriorWedgeBilinear
                (logCotangentSheaf (closedInclusion G.transverse ≫ G.toBase)
                  (pairDivisorBoundary G)) p q
                (op (adaptedDivisorAffineOpen G U).val)
                (divisorRingMap G U C a • sheafExteriorSection _ p _
                  (fun i => adaptedDivisorLogSlot G U C (v i)))
                (divisorRingMap G U C b • sheafExteriorSection _ q _
                  (fun i => adaptedDivisorLogSlot G U C (w i))) =
              divisorRingMap G U C (a * b) • sheafExteriorSection _ (p + q) _
                (fun i => adaptedDivisorLogSlot G U C (Fin.append v w i))
            have happ : (fun i => adaptedDivisorLogSlot G U C (Fin.append v w i)) =
                Fin.append (fun i => adaptedDivisorLogSlot G U C (v i))
                  (fun i => adaptedDivisorLogSlot G U C (w i)) := by
              funext i
              refine Fin.addCases ?_ ?_ i
              next => intro j; simp only [Fin.append_left]
              next => intro j; simp only [Fin.append_right]
            rw [happ, map_mul]
            exact nativeExteriorWeighted_append _ p q _
              (divisorRingMap G U C a) (divisorRingMap G U C b) _ _
          exact hc.trans (hpq.trans
            ((congrArg₂ (wedgeNS G U.val p q) hp hq).trans hw).symm)

private def chartAugmentedMap (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) :
    LinearMap (RingHom.id R)
      (LogForms R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q)
      (LS G U.val q) :=
  (chartLMap G U C q).comp
    ((augmentedLogFormsEquiv G U C q).toLinearMap.restrictScalars R)

private theorem nativeChartAugmented_generator (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat) (a : AffineSections G.X U)
    (v : Fin q -> Sum (AffineSections G.X U) (Option (Fin C.r))) :
    chartAugmentedMap G U C q
      (weightedLogWedge R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q a v) =
      a • sheafExteriorSection (logCotangentSheaf G.toBase (pairAugmentedBoundary G))
        q (op U.val) (fun i => augmentedLogCotangentSection G U C
          (logDifferentialGenerator R (AffineSections G.X U)
            (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) (v i))) := by
  let z := LogResidueOne.boundary (AffineSections G.X U) C.y C.t
  let w := wedgeFin q (fun i => logDifferentialGenerator R (AffineSections G.X U) z (v i))
  have he := (augmentedLogFormsEquiv G U C q).map_smul a w
  have hs := chartLMap_smul G U C q a (augmentedLogFormsEquiv G U C q w)
  have hw := chartLMap_augmented_wedge G U C q
    (fun i => logDifferentialGenerator R (AffineSections G.X U) z (v i))
  exact (congrArg (chartLMap G U C q) he).trans
    (hs.trans (congrArg (functionSMul G (L G q) U a) hw))

private theorem chartAugmentedMap_product (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (p q : Nat)
    (a : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) p)
    (b : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    chartAugmentedMap G U C (p + q)
      (logarithmicProduct (LogResidueOne.boundary (AffineSections G.X U) C.y C.t)
        p q a b) =
      wedgeLS G U.val p q (chartAugmentedMap G U C p a)
        (chartAugmentedMap G U C q b) := by
  let z := LogResidueOne.boundary (AffineSections G.X U) C.y C.t
  induction a using logForms_induction R (AffineSections G.X U) z p with
  | hz => simp only [map_zero, LinearMap.zero_apply, nativeWedgeLS_formula]
  | ha a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', nativeWedgeLS_formula]
  | hv a v =>
      induction b using logForms_induction R (AffineSections G.X U) z q with
      | hz => simp only [map_zero, LinearMap.zero_apply, nativeWedgeLS_formula]
      | ha b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb', nativeWedgeLS_formula]
      | hv b w =>
          have hp := nativeChartAugmented_generator G U C p a v
          have hq := nativeChartAugmented_generator G U C q b w
          have hpq := nativeChartAugmented_generator G U C (p + q) (a * b)
            (Fin.append v w)
          have hc := congrArg (chartAugmentedMap G U C (p + q))
            (logarithmicProduct_generator (R := R) z p q a b v w)
          let slot := fun x => augmentedLogCotangentSection G U C
            (logDifferentialGenerator R (AffineSections G.X U) z x)
          have hw : wedgeLS G U.val p q
              (a • sheafExteriorSection _ p (op U.val) (fun i => slot (v i)))
              (b • sheafExteriorSection _ q (op U.val) (fun i => slot (w i))) =
              (a * b) • sheafExteriorSection _ (p + q) (op U.val)
                (fun i => slot (Fin.append v w i)) := by
            rw [nativeWedgeLS_formula]
            have happ : (fun i => slot (Fin.append v w i)) =
                Fin.append (fun i => slot (v i)) (fun i => slot (w i)) := by
              funext i
              refine Fin.addCases ?_ ?_ i
              next => intro j; simp only [Fin.append_left]
              next => intro j; simp only [Fin.append_right]
            rw [happ]
            exact nativeExteriorWeighted_append _ p q (op U.val) a b _ _
          exact hc.trans (hpq.trans
            ((congrArg₂ (wedgeLS G U.val p q) hp hq).trans hw).symm)

private theorem chartAugmentedMap_degree (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) {p q : Nat} (h : p = q)
    (a : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) p) :
    chartAugmentedMap G U C q
      (Eq.mp (congrArg (fun k =>
        (LogForms R (AffineSections G.X U)
          (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) k : Type)) h) a) =
    Eq.mp (congrArg (fun k => (LS G U.val k : Type)) h)
      (chartAugmentedMap G U C p a) := by
  subst q
  rfl

private theorem chartAugmentedMap_d (U : G.X.affineOpens)
    (C : AdaptedChartOn G U) (q : Nat)
    (a : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    dL G U.val q (chartAugmentedMap G U C q a) =
      chartAugmentedMap G U C (q + 1)
        (Intrinsic.dP R (AffineSections G.X U)
          (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q a) := by
  have h0 := chartL_d G U C q (augmentedLogFormsEquiv G U C q a)
  have h1 := congrArg (chartLMap G U C (q + 1)) (augmentedLogFormsEquiv_d G U C q a)
  exact h0.trans h1

private theorem dM_wedge_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat) (a : LocalM (localChart G U C) p)
    (b : LocalM (localChart G U C) q) :
    dM G U.val (p + q)
      (wedgeMS G U.val p q (chartMMap G U C p a) (chartMMap G U C q b)) =
    Eq.mp (congrArg (fun k : Nat => (MS G U.val k : Type))
      (Nat.add_right_comm p 1 q))
      (wedgeMS G U.val (p + 1) q (dM G U.val p (chartMMap G U C p a))
        (chartMMap G U C q b)) +
    SMul.smul ((-1 : R) ^ p)
      (Eq.mp (congrArg (fun k : Nat => (MS G U.val k : Type))
        (Nat.add_assoc p q 1).symm)
        (wedgeMS G U.val p (q + 1) (chartMMap G U C p a)
          (dM G U.val q (chartMMap G U C q b)))) := by
  have hd (j : Nat) (x : LocalM (localChart G U C) j) :
      chartMMap G U C (j + 1) (Intrinsic.dP R (AffineSections G.X U) C.y j x) =
        dM G U.val j (chartMMap G U C j x) :=
    (chartM_d G U C j x).symm
  have h := congrArg (chartMMap G U C (p + q + 1))
    (intrinsic_wedge_leibniz C.y p q a b)
  simpa only [SMul.smul_eq_hSMul, map_add, map_smul,
    chartMMap_degree G U C (Nat.add_right_comm p 1 q),
    chartMMap_degree G U C (Nat.add_assoc p q 1).symm, chartMMap_product,
    hd] using h

/-- The graded Leibniz identity for the actual ordinary logarithmic sheaf. -/
theorem dM_wedge (U : G.X.Opens) (p q : Nat)
    (a : MS G U p) (b : MS G U q) :
    dM G U (p + q) (wedgeMS G U p q a b) =
      Eq.mp (congrArg (fun k : Nat => (MS G U k : Type))
        (Nat.add_right_comm p 1 q))
        (wedgeMS G U (p + 1) q (dM G U p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun k : Nat => (MS G U k : Type))
          (Nat.add_assoc p q 1).symm)
          (wedgeMS G U p (q + 1) a (dM G U q b))) := by
  apply adaptedSections_ext G (M G (p + q + 1)) U
  intro c hc
  simp only [SMul.smul_eq_hSMul, map_add, map_smul,
    sectionRestrict_degree G (M G) hc (Nat.add_right_comm p 1 q),
    sectionRestrict_degree G (M G) hc (Nat.add_assoc p q 1).symm,
    wedgeMS_restrict_open, dM_restrict_open]
  obtain ⟨a', ha⟩ := (chartMMap_bijective G c.U c.chart p).2
    (sectionRestrict G (M G p) hc a)
  obtain ⟨b', hb⟩ := (chartMMap_bijective G c.U c.chart q).2
    (sectionRestrict G (M G q) hc b)
  rw [<- ha, <- hb]
  exact dM_wedge_chart G c.U c.chart p q a' b'

private theorem dN_wedge_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat) (a : LocalN (localChart G U C) p)
    (b : LocalN (localChart G U C) q) :
    dN G U.val (p + q)
      (wedgeNS G U.val p q (chartNMap G U C p a) (chartNMap G U C q b)) =
    Eq.mp (congrArg (fun k : Nat => (NS G U.val k : Type))
      (Nat.add_right_comm p 1 q))
      (wedgeNS G U.val (p + 1) q (dN G U.val p (chartNMap G U C p a))
        (chartNMap G U C q b)) +
    SMul.smul ((-1 : R) ^ p)
      (Eq.mp (congrArg (fun k : Nat => (NS G U.val k : Type))
        (Nat.add_assoc p q 1).symm)
        (wedgeNS G U.val p (q + 1) (chartNMap G U C p a)
          (dN G U.val q (chartNMap G U C q b)))) := by
  have hd (j : Nat) (x : LocalN (localChart G U C) j) :
      chartNMap G U C (j + 1)
        (Intrinsic.dP R (LocalDivRing (localChart G U C))
          (fun i => algebraMap (localChart G U C).P
            (LocalDivRing (localChart G U C)) ((localChart G U C).y i)) j x) =
        dN G U.val j (chartNMap G U C j x) :=
    (chartN_d G U C j x).symm
  have h := congrArg (chartNMap G U C (p + q + 1))
    (intrinsic_wedge_leibniz
      (fun i => algebraMap (localChart G U C).P
        (LocalDivRing (localChart G U C)) ((localChart G U C).y i)) p q a b)
  simpa only [SMul.smul_eq_hSMul, map_add, map_smul,
    chartNMap_degree G U C (Nat.add_right_comm p 1 q),
    chartNMap_degree G U C (Nat.add_assoc p q 1).symm, chartNMap_product,
    hd] using h

/-- The graded Leibniz identity for the actual pushed-forward divisor sheaf. -/
theorem dN_wedge (U : G.X.Opens) (p q : Nat)
    (a : NS G U p) (b : NS G U q) :
    dN G U (p + q) (wedgeNS G U p q a b) =
      Eq.mp (congrArg (fun k : Nat => (NS G U k : Type))
        (Nat.add_right_comm p 1 q))
        (wedgeNS G U (p + 1) q (dN G U p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun k : Nat => (NS G U k : Type))
          (Nat.add_assoc p q 1).symm)
          (wedgeNS G U p (q + 1) a (dN G U q b))) := by
  apply adaptedSections_ext G (N G (p + q + 1)) U
  intro c hc
  let ar := sectionRestrict G (N G p) hc a
  let br := sectionRestrict G (N G q) hc b
  let sign : R := (-1 : R) ^ p
  let c1 : NS G c.U.val (p + 1 + q) -> NS G c.U.val (p + q + 1) :=
    fun z => Eq.mp (congrArg (fun k : Nat => (NS G c.U.val k : Type))
      (Nat.add_right_comm p 1 q)) z
  let c2 : NS G c.U.val (p + (q + 1)) -> NS G c.U.val (p + q + 1) :=
    fun z => Eq.mp (congrArg (fun k : Nat => (NS G c.U.val k : Type))
      (Nat.add_assoc p q 1).symm) z
  let t1 : NS G U (p + 1 + q) -> NS G U (p + q + 1) :=
    fun z => Eq.mp (congrArg (fun k : Nat => (NS G U k : Type))
      (Nat.add_right_comm p 1 q)) z
  let t2 : NS G U (p + (q + 1)) -> NS G U (p + q + 1) :=
    fun z => Eq.mp (congrArg (fun k : Nat => (NS G U k : Type))
      (Nat.add_assoc p q 1).symm) z
  let F : NS G c.U.val p -> NS G c.U.val q -> NS G c.U.val (p + q + 1) :=
    fun x y => dN G c.U.val (p + q) (wedgeNS G c.U.val p q x y)
  let H : NS G c.U.val p -> NS G c.U.val q -> NS G c.U.val (p + q + 1) :=
    fun x y => c1 (wedgeNS G c.U.val (p + 1) q (dN G c.U.val p x) y) +
      SMul.smul sign (c2 (wedgeNS G c.U.val p (q + 1) x (dN G c.U.val q y)))
  have hlocal : forall x y, F x y = H x y := by
    refine ((chartNMap_bijective G c.U c.chart p).2.forall
      (p := fun x => forall y, F x y = H x y)).mpr ?_
    intro x
    refine ((chartNMap_bijective G c.U c.chart q).2.forall
      (p := fun y => F (chartNMap G c.U c.chart p x) y =
        H (chartNMap G c.U c.chart p x) y)).mpr ?_
    intro y
    exact dN_wedge_chart G c.U c.chart p q x y
  have hleft : sectionRestrict G (N G (p + q + 1)) hc
      (dN G U (p + q) (wedgeNS G U p q a b)) = F ar br :=
    (dN_restrict_open G hc (p + q) (wedgeNS G U p q a b)).trans
      (congrArg (dN G c.U.val (p + q)) (wedgeNS_restrict_open G hc p q a b))
  have h1 : sectionRestrict G (N G (p + q + 1)) hc
      (t1 (wedgeNS G U (p + 1) q (dN G U p a) b)) =
      c1 (wedgeNS G c.U.val (p + 1) q (dN G c.U.val p ar) br) :=
    (sectionRestrict_degree G (N G) hc (Nat.add_right_comm p 1 q)
      (wedgeNS G U (p + 1) q (dN G U p a) b)).trans
      ((congrArg c1 (wedgeNS_restrict_open G hc (p + 1) q (dN G U p a) b)).trans
        (congrArg (fun z : NS G c.U.val (p + 1) =>
          c1 (wedgeNS G c.U.val (p + 1) q z br)) (dN_restrict_open G hc p a)))
  have h2 : sectionRestrict G (N G (p + q + 1)) hc
      (t2 (wedgeNS G U p (q + 1) a (dN G U q b))) =
      c2 (wedgeNS G c.U.val p (q + 1) ar (dN G c.U.val q br)) :=
    (sectionRestrict_degree G (N G) hc (Nat.add_assoc p q 1).symm
      (wedgeNS G U p (q + 1) a (dN G U q b))).trans
      ((congrArg c2 (wedgeNS_restrict_open G hc p (q + 1) a (dN G U q b))).trans
        (congrArg (fun z : NS G c.U.val (q + 1) =>
          c2 (wedgeNS G c.U.val p (q + 1) ar z)) (dN_restrict_open G hc q b)))
  have ha := (sectionRestrict G (N G (p + q + 1)) hc).map_add
    (t1 (wedgeNS G U (p + 1) q (dN G U p a) b))
    (SMul.smul sign (t2 (wedgeNS G U p (q + 1) a (dN G U q b))))
  have hs := (sectionRestrict G (N G (p + q + 1)) hc).map_smul sign
    (t2 (wedgeNS G U p (q + 1) a (dN G U q b)))
  have hsum := congrArg₂ (fun x y : NS G c.U.val (p + q + 1) => x + y) h1
    (hs.trans (congrArg (fun z : NS G c.U.val (p + q + 1) => SMul.smul sign z) h2))
  exact hleft.trans ((hlocal ar br).trans (ha.trans hsum).symm)

private theorem dL_wedge_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat)
    (a : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) p)
    (b : LogForms R (AffineSections G.X U)
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q) :
    dL G U.val (p + q)
      (wedgeLS G U.val p q (chartAugmentedMap G U C p a)
        (chartAugmentedMap G U C q b)) =
    Eq.mp (congrArg (fun k : Nat => (LS G U.val k : Type))
      (Nat.add_right_comm p 1 q))
      (wedgeLS G U.val (p + 1) q (dL G U.val p (chartAugmentedMap G U C p a))
        (chartAugmentedMap G U C q b)) +
    SMul.smul ((-1 : R) ^ p)
      (Eq.mp (congrArg (fun k : Nat => (LS G U.val k : Type))
        (Nat.add_assoc p q 1).symm)
        (wedgeLS G U.val p (q + 1) (chartAugmentedMap G U C p a)
          (dL G U.val q (chartAugmentedMap G U C q b)))) := by
  have h := congrArg (chartAugmentedMap G U C (p + q + 1))
    (intrinsic_wedge_leibniz
      (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) p q a b)
  simpa only [SMul.smul_eq_hSMul, map_add, map_smul,
    chartAugmentedMap_degree G U C (Nat.add_right_comm p 1 q),
    chartAugmentedMap_degree G U C (Nat.add_assoc p q 1).symm,
    chartAugmentedMap_product, <- chartAugmentedMap_d] using h

/-- The graded Leibniz identity for forms logarithmic also along D. -/
theorem dL_wedge (U : G.X.Opens) (p q : Nat)
    (a : LS G U p) (b : LS G U q) :
    dL G U (p + q) (wedgeLS G U p q a b) =
      Eq.mp (congrArg (fun k : Nat => (LS G U k : Type))
        (Nat.add_right_comm p 1 q))
        (wedgeLS G U (p + 1) q (dL G U p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun k : Nat => (LS G U k : Type))
          (Nat.add_assoc p q 1).symm)
          (wedgeLS G U p (q + 1) a (dL G U q b))) := by
  apply adaptedSections_ext G (L G (p + q + 1)) U
  intro c hc
  simp only [SMul.smul_eq_hSMul, map_add, map_smul,
    sectionRestrict_degree G (L G) hc (Nat.add_right_comm p 1 q),
    sectionRestrict_degree G (L G) hc (Nat.add_assoc p q 1).symm,
    wedgeLS_restrict_open, dL_restrict_open]
  obtain ⟨a', ha⟩ := ((chartLMap_bijective G c.U c.chart p).2.comp
    (augmentedLogFormsEquiv G c.U c.chart p).surjective)
      (sectionRestrict G (L G p) hc a)
  obtain ⟨b', hb⟩ := ((chartLMap_bijective G c.U c.chart q).2.comp
    (augmentedLogFormsEquiv G c.U c.chart q).surjective)
      (sectionRestrict G (L G q) hc b)
  change chartAugmentedMap G c.U c.chart p a' = _ at ha
  change chartAugmentedMap G c.U c.chart q b' = _ at hb
  rw [<- ha, <- hb]
  exact dL_wedge_chart G c.U c.chart p q a' b'

end ActualProducts

section BilinearDescent

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

local instance bilinearSectionModule (F : G.X.Modules) (U : Opposite G.X.Opens) :
    Module (G.X.presheaf.obj U) (F.val.obj U) := (F.val.obj U).isModule

private def sectionPairPresheaf (F H : G.X.Modules) :
    CategoryTheory.Functor (Opposite G.X.Opens) Type where
  obj U := Prod (F.val.obj U : Type) (H.val.obj U : Type)
  map i := TypeCat.ofHom (fun x => (F.presheaf.map i x.1, H.presheaf.map i x.2))
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    change (F.presheaf.map (𝟙 U) x.1, H.presheaf.map (𝟙 U) x.2) = x
    rw [F.presheaf.map_id U, H.presheaf.map_id U]
    rfl
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    change (F.presheaf.map (i ≫ j) x.1, H.presheaf.map (i ≫ j) x.2) =
      (F.presheaf.map j (F.presheaf.map i x.1), H.presheaf.map j (H.presheaf.map i x.2))
    rw [F.presheaf.map_comp i j, H.presheaf.map_comp i j]
    rfl

private def sectionTypesSheaf (F : G.X.Modules) :
    TopCat.Sheaf Type (TopCat.of G.X) :=
  (sheafCompose _ (CategoryTheory.forget AddCommGrpCat)).obj
    ((SheafOfModules.toSheaf G.X.ringCatSheaf).obj F)

private def chartBilinearTransformation (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y)) :
    Quiver.Hom
      (((inducedFunctor (adaptedAffineBasis G)).op).comp (sectionPairPresheaf G F H))
      (((inducedFunctor (adaptedAffineBasis G)).op).comp (sectionTypesSheaf G J).obj) where
  app c := TypeCat.ofHom (fun x => b c.unop x.1 x.2)
  naturality c e i := by
    ext x
    have hi : i.unop.hom = homOfLE i.unop.hom.le := Subsingleton.elim _ _
    change b e.unop (F.val.map i.unop.hom.op x.1)
      (H.val.map i.unop.hom.op x.2) = J.val.map i.unop.hom.op (b c.unop x.1 x.2)
    rw [hi]
    exact (hb c.unop e.unop i.unop.hom.le x.1 x.2).symm

private def chartBilinearExtension (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y)) :
    Quiver.Hom (sectionPairPresheaf G F H) (sectionTypesSheaf G J).obj :=
  TopCat.Sheaf.restrictHomEquivHom (sectionPairPresheaf G F H) (sectionTypesSheaf G J)
    (adaptedAffineBasis_isBasis G) (chartBilinearTransformation G F H J b hb)

private def chartBilinearValue (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y))
    (U : G.X.Opens) (x : F.val.obj (op U)) (y : H.val.obj (op U)) : J.val.obj (op U) :=
  (chartBilinearExtension G F H J b hb).app (op U) (x, y)

private theorem chartBilinearValue_chart (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y))
    (c : AdaptedAffineChart G) (x : F.val.obj (op c.U.val))
    (y : H.val.obj (op c.U.val)) :
    chartBilinearValue G F H J b hb c.U.val x y = b c x y := by
  exact congrArg (fun f => f (x, y))
    (TopCat.Sheaf.extend_hom_app (sectionPairPresheaf G F H) (sectionTypesSheaf G J)
      (adaptedAffineBasis_isBasis G) (chartBilinearTransformation G F H J b hb) c)

private theorem chartBilinearValue_restrict (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y))
    {U V : G.X.Opens} (h : V <= U)
    (x : F.val.obj (op U)) (y : H.val.obj (op U)) :
    J.val.map (homOfLE h).op (chartBilinearValue G F H J b hb U x y) =
      chartBilinearValue G F H J b hb V
        (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y) :=
  (congrArg (fun f => f (x, y))
    ((chartBilinearExtension G F H J b hb).naturality (homOfLE h).op)).symm

set_option backward.isDefEq.respectTransparency false in
private def glueAdaptedBilinear (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y)) :
    Quiver.Hom (sheafTensor F H) J := by
  let B := chartBilinearValue G F H J b hb
  have haddR (U : G.X.Opens) (x : F.val.obj (op U)) (y z : H.val.obj (op U)) :
      B U x (y + z) = B U x y + B U x z := by
    apply adaptedSections_ext G J U
    intro c hc
    change J.val.map (homOfLE hc).op (B U x (y + z)) =
      J.val.map (homOfLE hc).op (B U x y + B U x z)
    simp only [SMul.smul_eq_hSMul, B, chartBilinearValue_restrict,
      (chartBilinearValue_chart G F H J b hb c), map_add]
  have haddL (U : G.X.Opens) (x z : F.val.obj (op U)) (y : H.val.obj (op U)) :
      B U (x + z) y = B U x y + B U z y := by
    apply adaptedSections_ext G J U
    intro c hc
    change J.val.map (homOfLE hc).op (B U (x + z) y) =
      J.val.map (homOfLE hc).op (B U x y + B U z y)
    simp only [SMul.smul_eq_hSMul, B, chartBilinearValue_restrict,
      (chartBilinearValue_chart G F H J b hb c),
      map_add, LinearMap.add_apply]
  have hsmulR (U : G.X.Opens) (r : G.X.presheaf.obj (op U))
      (x : F.val.obj (op U)) (y : H.val.obj (op U)) :
      B U x (SMul.smul r y) = SMul.smul r (B U x y) := by
    apply adaptedSections_ext G J U
    intro c hc
    change J.val.map (homOfLE hc).op (B U x (SMul.smul r y)) =
      J.val.map (homOfLE hc).op (SMul.smul r (B U x y))
    simp only [SMul.smul_eq_hSMul, B, chartBilinearValue_restrict, PresheafOfModules.map_smul,
      (chartBilinearValue_chart G F H J b hb c), map_smul, RingHom.id_apply]
    change (b c (F.val.map (homOfLE hc).op x))
        ((G.X.presheaf.map (homOfLE hc).op r) • H.val.map (homOfLE hc).op y) =
      (G.X.presheaf.map (homOfLE hc).op r) •
        b c (F.val.map (homOfLE hc).op x) (H.val.map (homOfLE hc).op y)
    exact (b c (F.val.map (homOfLE hc).op x)).map_smul _ _
  have hsmulL (U : G.X.Opens) (r : G.X.presheaf.obj (op U))
      (x : F.val.obj (op U)) (y : H.val.obj (op U)) :
      B U (SMul.smul r x) y = SMul.smul r (B U x y) := by
    apply adaptedSections_ext G J U
    intro c hc
    change J.val.map (homOfLE hc).op (B U (SMul.smul r x) y) =
      J.val.map (homOfLE hc).op (SMul.smul r (B U x y))
    simp only [SMul.smul_eq_hSMul, B, chartBilinearValue_restrict, PresheafOfModules.map_smul,
      (chartBilinearValue_chart G F H J b hb c), map_smul, RingHom.id_apply, LinearMap.smul_apply]
    change b c ((G.X.presheaf.map (homOfLE hc).op r) • F.val.map (homOfLE hc).op x)
        (H.val.map (homOfLE hc).op y) =
      (G.X.presheaf.map (homOfLE hc).op r) •
        b c (F.val.map (homOfLE hc).op x) (H.val.map (homOfLE hc).op y)
    exact congrArg (fun f => f (H.val.map (homOfLE hc).op y))
      ((b c).map_smul (G.X.presheaf.map (homOfLE hc).op r)
        (F.val.map (homOfLE hc).op x))
  refine (sheafTensorBilinearEquiv F H J).symm (Subtype.mk
    (fun U =>
      { toFun := fun x =>
          { toFun := B U.unop x
            map_add' := haddR U.unop x
            map_smul' := fun r y => hsmulR U.unop r x y }
        map_add' := fun x z => LinearMap.ext (haddL U.unop x z)
        map_smul' := fun r x => LinearMap.ext (hsmulL U.unop r x) }) ?_)
  intro U V i x y
  have hi : i = (homOfLE i.unop.le).op := Subsingleton.elim _ _
  rw [hi]
  exact chartBilinearValue_restrict G F H J b hb _ x y

set_option backward.isDefEq.respectTransparency false in
private theorem glueAdaptedBilinear_section (F H J : G.X.Modules)
    (b : forall c : AdaptedAffineChart G,
      LinearMap (RingHom.id (AffineSections G.X c.U)) (F.val.obj (op c.U.val))
        (LinearMap (RingHom.id (AffineSections G.X c.U))
          (H.val.obj (op c.U.val)) (J.val.obj (op c.U.val))))
    (hb : forall (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val) x y,
      J.val.map (homOfLE h).op (b c x y) =
        b e (F.val.map (homOfLE h).op x) (H.val.map (homOfLE h).op y))
    (U : G.X.Opens) (x : F.val.obj (op U)) (y : H.val.obj (op U)) :
    (glueAdaptedBilinear G F H J b hb).val.app (op U)
      (sheafTensorSection F H (op U) x y) = chartBilinearValue G F H J b hb U x y := by
  rw [<- sheafTensorBilinearEquiv_apply]
  unfold glueAdaptedBilinear
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

end BilinearDescent

section LocalMeromorphicAction

variable {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q] {I J : Type}

private theorem logarithmicProduct_wedgeFin (y : I -> P) (p q : Nat)
    (v : Fin p -> LogCotangent R P y) (w : Fin q -> LogCotangent R P y) :
    logarithmicProduct y p q (wedgeFin p v) (wedgeFin q w) =
      wedgeFin (p + q) (Fin.append v w) :=
  Subtype.ext (totalWedge_append y p q v w)

private theorem pull_product {y : I -> P} {z : J -> Q} {phi : AlgHom R P Q}
    (F : BoundaryFrameMap y z phi)
    (hz : forall j, IsSMulRegular (LogCotangent R Q z) (z j))
    (p q : Nat) (a : LogForms R P y p) (b : LogForms R P y q) :
    pull F (p + q) (logarithmicProduct y p q a b) =
      logarithmicProduct z p q (pull F p a) (pull F q b) := by
  induction a using logForms_induction R P y p with
  | hz => simp only [map_zero, LinearMap.zero_apply]
  | ha a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hv a v =>
      induction b using logForms_induction R P y q with
      | hz => simp only [map_zero, LinearMap.zero_apply]
      | ha b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
      | hv b w =>
          rw [logarithmicProduct_generator, pull_generator F hz,
            pull_generator F hz, pull_generator F hz]
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply,
            smul_smul, map_mul, logarithmicProduct_wedgeFin, mul_comm]
          congr 1
          congr 1
          funext i
          refine Fin.addCases ?_ ?_ i
          next => intro j; simp only [Function.comp_apply, Fin.append_left]
          next => intro j; simp only [Function.comp_apply, Fin.append_right]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
-- The two generator inductions elaborate the localization scalar tower.
private theorem regular_product (C : SmoothLogChart R) (p q : Nat)
    (a : LocalM C p) (b : LocalM C q) :
    reg R C.P (Localization.Away C.t) C.y (p + q)
      (logarithmicProduct C.y p q a b) =
    logarithmicProduct (fun i => algebraMap C.P (Localization.Away C.t) (C.y i))
      p q (reg R C.P (Localization.Away C.t) C.y p a)
        (reg R C.P (Localization.Away C.t) C.y q b) := by
  induction a using logForms_induction R C.P C.y p with
  | hz => simp only [map_zero, LinearMap.zero_apply]
  | ha a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hv a v =>
      induction b using logForms_induction R C.P C.y q with
      | hz => simp only [map_zero, LinearMap.zero_apply]
      | ha b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
      | hv b w =>
          rw [logarithmicProduct_generator]
          simp only [reg, logFormMap_weightedLogWedge,
            logarithmicProduct_generator, map_mul]
          congr 1
          funext i
          refine Fin.addCases ?_ ?_ i
          next => intro j; simp only [Function.comp_apply, Fin.append_left]
          next => intro j; simp only [Function.comp_apply, Fin.append_right]

private def localMeromorphicAction (C : SmoothLogChart R) (p q : Nat) :
    LinearMap (RingHom.id C.P) (LocalM C p)
      (LinearMap (RingHom.id C.P) (LocalE C q) (LocalE C (p + q))) :=
  ((LinearMap.restrictScalarsₗ (R := C.P) (S := Localization.Away C.t)
      (M := LocalE C q) (N := LocalE C (p + q)) (R₁ := C.P)).comp
      ((logarithmicProduct
        (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) p q).restrictScalars C.P)).comp
    (reg R C.P (Localization.Away C.t) C.y p)

private theorem localMeromorphicAction_natural {C C' : SmoothLogChart R}
    (f : LocalChartMap C C') (p q : Nat) (a : LocalM C p) (b : LocalE C q) :
    f.pullE (p + q) (localMeromorphicAction C p q a b) =
      localMeromorphicAction C' p q (f.pullM p a) (f.pullE q b) := by
  have h0 := pull_product f.boundaryLocalization C'.localization_boundary_regular p q
    (reg R C.P (Localization.Away C.t) C.y p a) b
  have h1 := congrArg (fun z : LocalE C' p =>
    logarithmicProduct
      (fun i => algebraMap C'.P (Localization.Away C'.t) (C'.y i)) p q z (f.pullE q b))
    (f.pullE_reg p a)
  exact h0.trans h1

set_option backward.isDefEq.respectTransparency false in
private theorem localMeromorphicAction_divide (C : SmoothLogChart R)
    (p q s : Nat) (a : LocalM C p) (b : LocalM C q) :
    localMeromorphicAction C p q a
      (divide R C.P (Localization.Away C.t) C.y C.t q s b) =
      divide R C.P (Localization.Away C.t) C.y C.t (p + q) s
        (logarithmicProduct C.y p q a b) := by
  change logarithmicProduct _ p q
      (reg R C.P (Localization.Away C.t) C.y p a)
      (SMul.smul (IsLocalization.Away.invSelf (S := Localization.Away C.t) C.t ^ s)
        (reg R C.P (Localization.Away C.t) C.y q b)) =
    SMul.smul (IsLocalization.Away.invSelf (S := Localization.Away C.t) C.t ^ s)
      (reg R C.P (Localization.Away C.t) C.y (p + q)
        (logarithmicProduct C.y p q a b))
  simp only [SMul.smul_eq_hSMul]
  rw [map_smul]
  exact congrArg
    (fun z : LocalE C (p + q) =>
      (IsLocalization.Away.invSelf (S := Localization.Away C.t) C.t ^ s) • z)
    (regular_product C p q a b).symm

private theorem localMeromorphicAction_d (C : SmoothLogChart R)
    (p q : Nat) (a : LocalM C p) (b : LocalE C q) :
    localED C (p + q) (localMeromorphicAction C p q a b) =
      Eq.mp (congrArg (fun j => (LocalE C j : Type)) (Nat.add_right_comm p 1 q))
        (localMeromorphicAction C (p + 1) q (localMD C p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun j => (LocalE C j : Type)) (Nat.add_assoc p q 1).symm)
          (localMeromorphicAction C p (q + 1) a (localED C q b))) := by
  have h := intrinsic_wedge_leibniz
    (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) p q
    (reg R C.P (Localization.Away C.t) C.y p a) b
  have hd : localED C p (reg R C.P (Localization.Away C.t) C.y p a) =
      reg R C.P (Localization.Away C.t) C.y (p + 1) (localMD C p a) :=
    (Intrinsic.logFormMap_dP R C.P C.y (Localization.Away C.t) p a).symm
  exact h.trans (congrArg
    (fun z : LocalE C (p + 1) =>
      Eq.mp (congrArg (fun j => (LocalE C j : Type)) (Nat.add_right_comm p 1 q))
        (logarithmicProduct
          (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) (p + 1) q z b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun j => (LocalE C j : Type)) (Nat.add_assoc p q 1).symm)
          (localMeromorphicAction C p (q + 1) a (localED C q b)))) hd)

end LocalMeromorphicAction

section ActionTransport

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private local instance actionAffineBaseAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

local instance actionSectionModule (F : G.X.Modules) (U : G.X.Opens) :
    Module (G.X.presheaf.obj (op U)) (F.val.obj (op U)) :=
  (F.val.obj (op U)).isModule

private def chartMFunctionEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((M G q).val.obj (op U.val)) := by
  let f : LinearMap (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((M G q).val.obj (op U.val)) :=
    { toFun := chartMMap G U C q
      map_add' := (chartMMap G U C q).map_add
      map_smul' := chartMMap_smul G U C q }
  exact LinearEquiv.ofBijective f (chartMMap_bijective G U C q)

private def chartEFunctionEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U) (q : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LocalE (localChart G U C) q) ((E G q).val.obj (op U.val)) := by
  let f : LinearMap (RingHom.id (AffineSections G.X U))
      (LocalE (localChart G U C) q) ((E G q).val.obj (op U.val)) :=
    { toFun := chartEMap G U C q
      map_add' := (chartEMap G U C q).map_add
      map_smul' := chartEMap_smul G U C q }
  exact LinearEquiv.ofBijective f (chartEMap_bijective G U C q)

private def chartPoleFunctionEquiv (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q s : Nat) :
    LinearEquiv (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((PoleSheaf G q s).val.obj (op U.val)) := by
  let f : LinearMap (RingHom.id (AffineSections G.X U))
      (LocalM (localChart G U C) q) ((PoleSheaf G q s).val.obj (op U.val)) :=
    { toFun := chartPoleMap G U C q s
      map_add' := (chartPoleMap G U C q s).map_add
      map_smul' := chartPoleMap_smul G U C q s }
  exact LinearEquiv.ofBijective f (chartPoleMap_bijective G U C q s)

private def transportBilinear {S V W Z V' W' Z' : Type} [CommRing S]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [AddCommGroup V'] [AddCommGroup W'] [AddCommGroup Z']
    [Module S V] [Module S W] [Module S Z]
    [Module S V'] [Module S W'] [Module S Z']
    (eV : LinearEquiv (RingHom.id S) V V')
    (eW : LinearEquiv (RingHom.id S) W W')
    (eZ : LinearEquiv (RingHom.id S) Z Z')
    (b : LinearMap (RingHom.id S) V (LinearMap (RingHom.id S) W Z)) :
    LinearMap (RingHom.id S) V' (LinearMap (RingHom.id S) W' Z') where
  toFun x := eZ.toLinearMap.comp ((b (eV.symm x)).comp eW.symm.toLinearMap)
  map_add' x y := by
    ext z
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' r x := by
    ext z
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem transportBilinear_apply {S V W Z V' W' Z' : Type} [CommRing S]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [AddCommGroup V'] [AddCommGroup W'] [AddCommGroup Z']
    [Module S V] [Module S W] [Module S Z]
    [Module S V'] [Module S W'] [Module S Z']
    (eV : LinearEquiv (RingHom.id S) V V')
    (eW : LinearEquiv (RingHom.id S) W W')
    (eZ : LinearEquiv (RingHom.id S) Z Z')
    (b : LinearMap (RingHom.id S) V (LinearMap (RingHom.id S) W Z))
    (x : V) (y : W) :
    transportBilinear eV eW eZ b (eV x) (eW y) = eZ (b x y) := by
  change eZ (b (eV.symm (eV x)) (eW.symm (eW y))) = eZ (b x y)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private def chartMeromorphicAction (c : AdaptedAffineChart G) (p q : Nat) :
    LinearMap (RingHom.id (AffineSections G.X c.U)) ((M G p).val.obj (op c.U.val))
      (LinearMap (RingHom.id (AffineSections G.X c.U))
        ((E G q).val.obj (op c.U.val)) ((E G (p + q)).val.obj (op c.U.val))) :=
  transportBilinear (chartMFunctionEquiv G c.U c.chart p)
    (chartEFunctionEquiv G c.U c.chart q) (chartEFunctionEquiv G c.U c.chart (p + q))
    (localMeromorphicAction (localChart G c.U c.chart) p q)

private theorem chartMeromorphicAction_map (c : AdaptedAffineChart G) (p q : Nat)
    (a : LocalM (localChart G c.U c.chart) p)
    (b : LocalE (localChart G c.U c.chart) q) :
    chartMeromorphicAction G c p q (chartMMap G c.U c.chart p a)
      (chartEMap G c.U c.chart q b) =
    chartEMap G c.U c.chart (p + q)
      (localMeromorphicAction (localChart G c.U c.chart) p q a b) :=
  transportBilinear_apply _ _ _ _ a b

private theorem chartMeromorphicAction_natural (p q : Nat)
    (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val)
    (a : (M G p).val.obj (op c.U.val)) (b : (E G q).val.obj (op c.U.val)) :
    (E G (p + q)).val.map (homOfLE h).op (chartMeromorphicAction G c p q a b) =
      chartMeromorphicAction G e p q ((M G p).val.map (homOfLE h).op a)
        ((E G q).val.map (homOfLE h).op b) := by
  obtain ⟨a', ha⟩ := (chartMMap_bijective G c.U c.chart p).2 a
  obtain ⟨b', hb⟩ := (chartEMap_bijective G c.U c.chart q).2 b
  subst a
  subst b
  let f := chartRestriction G h c.chart e.chart
  have hs := congrArg (fun z : (E G (p + q)).val.obj (op c.U.val) =>
    (E G (p + q)).val.map (homOfLE h).op z)
      (chartMeromorphicAction_map G c p q a' b')
  have he := chartEMap_restrict G h c.chart e.chart (p + q)
    (localMeromorphicAction (localChart G c.U c.chart) p q a' b')
  have hn := congrArg (chartEMap G e.U e.chart (p + q))
    (localMeromorphicAction_natural f p q a' b')
  have ht := (chartMeromorphicAction_map G e p q (f.pullM p a') (f.pullE q b')).symm
  have hm := chartMMap_restrict G h c.chart e.chart p a'
  have hb := chartEMap_restrict G h c.chart e.chart q b'
  have hr := congrArg₂ (fun x : (M G p).val.obj (op e.U.val) =>
    fun y : (E G q).val.obj (op e.U.val) => chartMeromorphicAction G e p q x y)
      hm.symm hb.symm
  exact hs.trans (he.trans (hn.trans (ht.trans hr)))

private def chartPoleAction (c : AdaptedAffineChart G) (p q s : Nat) :
    LinearMap (RingHom.id (AffineSections G.X c.U)) ((M G p).val.obj (op c.U.val))
      (LinearMap (RingHom.id (AffineSections G.X c.U))
        ((PoleSheaf G q s).val.obj (op c.U.val))
        ((PoleSheaf G (p + q) s).val.obj (op c.U.val))) :=
  transportBilinear (chartMFunctionEquiv G c.U c.chart p)
    (chartPoleFunctionEquiv G c.U c.chart q s)
    (chartPoleFunctionEquiv G c.U c.chart (p + q) s)
    (logarithmicProduct (localChart G c.U c.chart).y p q)

private theorem chartPoleAction_map (c : AdaptedAffineChart G) (p q s : Nat)
    (a : LocalM (localChart G c.U c.chart) p)
    (b : LocalM (localChart G c.U c.chart) q) :
    chartPoleAction G c p q s (chartMMap G c.U c.chart p a)
      (chartPoleMap G c.U c.chart q s b) =
      chartPoleMap G c.U c.chart (p + q) s
        (logarithmicProduct (localChart G c.U c.chart).y p q a b) :=
  transportBilinear_apply _ _ _ _ a b

private theorem chartPoleAction_natural (p q s : Nat)
    (c e : AdaptedAffineChart G) (h : e.U.val <= c.U.val)
    (a : (M G p).val.obj (op c.U.val))
    (b : (PoleSheaf G q s).val.obj (op c.U.val)) :
    (PoleSheaf G (p + q) s).val.map (homOfLE h).op (chartPoleAction G c p q s a b) =
      chartPoleAction G e p q s ((M G p).val.map (homOfLE h).op a)
        ((PoleSheaf G q s).val.map (homOfLE h).op b) := by
  obtain ⟨a', ha⟩ := (chartMMap_bijective G c.U c.chart p).2 a
  obtain ⟨b', hb⟩ := (chartPoleMap_bijective G c.U c.chart q s).2 b
  subst a
  subst b
  let f := chartRestriction G h c.chart e.chart
  let u := (Inv.inv f.transverseUnit).val ^ s
  have hs := congrArg (fun z : (PoleSheaf G (p + q) s).val.obj (op c.U.val) =>
    (PoleSheaf G (p + q) s).val.map (homOfLE h).op z)
      (chartPoleAction_map G c p q s a' b')
  have he := chartPoleMap_restrict G h c.chart e.chart (p + q) s
    (logarithmicProduct (localChart G c.U c.chart).y p q a' b')
  have hp : f.pullM (p + q)
      (logarithmicProduct (localChart G c.U c.chart).y p q a' b') =
      logarithmicProduct (localChart G e.U e.chart).y p q (f.pullM p a') (f.pullM q b') :=
    pull_product f.boundary (localChart G e.U e.chart).boundary_regular p q a' b'
  have hu := (congrArg (fun z : LocalM (localChart G e.U e.chart) (p + q) => u • z) hp).trans
    ((logarithmicProduct (localChart G e.U e.chart).y p q (f.pullM p a')).map_smul
      u (f.pullM q b')).symm
  have hn := congrArg (chartPoleMap G e.U e.chart (p + q) s) hu
  have ht := (chartPoleAction_map G e p q s (f.pullM p a') (u • f.pullM q b')).symm
  have hm := chartMMap_restrict G h c.chart e.chart p a'
  have hb := chartPoleMap_restrict G h c.chart e.chart q s b'
  have hr := congrArg₂ (fun x : (M G p).val.obj (op e.U.val) =>
    fun y : (PoleSheaf G q s).val.obj (op e.U.val) => chartPoleAction G e p q s x y)
      hm.symm hb.symm
  exact hs.trans (he.trans (hn.trans (ht.trans hr)))

end ActionTransport

section MeromorphicAction

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private local instance meromorphicAffineBaseAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

/-- Exterior multiplication of an M-form on each actual Cartier pole stage.
On a chart this is ordinary numerator wedge multiplication, with the same
Cartier frame in degree s. -/
def poleActionSheaf (p q s : Nat) :
    Quiver.Hom (sheafTensor (M G p) (PoleSheaf G q s)) (PoleSheaf G (p + q) s) :=
  glueAdaptedBilinear G (M G p) (PoleSheaf G q s) (PoleSheaf G (p + q) s)
    (fun c => chartPoleAction G c p q s) (chartPoleAction_natural G p q s)

/-- The action on the colimit, normalized by the actual pole-stage maps below. -/
def meromorphicActionSheaf (p q : Nat) :
    Quiver.Hom (sheafTensor (M G p) (E G q)) (E G (p + q)) :=
  glueAdaptedBilinear G (M G p) (E G q) (E G (p + q))
    (fun c => chartMeromorphicAction G c p q) (chartMeromorphicAction_natural G p q)

/-- Evaluation of the actual pole-stage action. -/
def actionMPS (U : G.X.Opens) (p q s : Nat)
    (a : MS G U p) (b : PS G U q s) : PS G U (p + q) s :=
  (poleActionSheaf G p q s).val.app (op U)
    (sheafTensorSection (M G p) (PoleSheaf G q s) (op U) a b)

/-- Evaluation of the actual action of M on meromorphic forms. -/
def actionMES (U : G.X.Opens) (p q : Nat)
    (a : MS G U p) (b : ES G U q) : ES G U (p + q) :=
  (meromorphicActionSheaf G p q).val.app (op U)
    (sheafTensorSection (M G p) (E G q) (op U) a b)

private theorem actionMES_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat) (a : LocalM (localChart G U C) p)
    (b : LocalE (localChart G U C) q) :
    actionMES G U.val p q (chartMMap G U C p a) (chartEMap G U C q b) =
      chartEMap G U C (p + q) (localMeromorphicAction (localChart G U C) p q a b) := by
  have h1 := glueAdaptedBilinear_section G (M G p) (E G q) (E G (p + q))
    (fun c => chartMeromorphicAction G c p q) (chartMeromorphicAction_natural G p q)
    U.val (chartMMap G U C p a) (chartEMap G U C q b)
  have h2 := chartBilinearValue_chart G (M G p) (E G q) (E G (p + q))
    (fun c => chartMeromorphicAction G c p q) (chartMeromorphicAction_natural G p q)
    (AdaptedAffineChart.mk U C) (chartMMap G U C p a) (chartEMap G U C q b)
  exact h1.trans (h2.trans
    (chartMeromorphicAction_map G (AdaptedAffineChart.mk U C) p q a b))

private theorem actionMPS_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q s : Nat) (a : LocalM (localChart G U C) p)
    (b : LocalM (localChart G U C) q) :
    actionMPS G U.val p q s (chartMMap G U C p a) (chartPoleMap G U C q s b) =
      chartPoleMap G U C (p + q) s (logarithmicProduct (localChart G U C).y p q a b) := by
  rw [actionMPS, poleActionSheaf, glueAdaptedBilinear_section]
  rw [chartBilinearValue_chart G _ _ _ _ _ (AdaptedAffineChart.mk U C)]
  exact chartPoleAction_map G (AdaptedAffineChart.mk U C) p q s a b

/-- On an actual adapted frame, the stage action is wedge on numerators
and identity on the reciprocal Cartier factor. -/
theorem poleActionSheaf_chart_frame (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q s : Nat) (a : LocalM (localChart G U C) p)
    (b : LocalM (localChart G U C) q) :
    actionMPS G U.val p q s (chartMMap G U C p a) (chartPoleMap G U C q s b) =
      sheafTensorSection (M G (p + q)) (cartierTwist (pairTwistData G) s) (op U.val)
        (wedgeMS G U.val p q (chartMMap G U C p a) (chartMMap G U C q b))
        (adaptedTwistFrame G U C s) := by
  have h0 := actionMPS_chart G U C p q s a b
  have h1 := chartPoleMap_generator G U C (p + q) s
    (logarithmicProduct (localChart G U C).y p q a b)
  have h2 := congrArg (fun z : MS G U.val (p + q) =>
    sheafTensorSection (M G (p + q)) (cartierTwist (pairTwistData G) s) (op U.val)
      z (adaptedTwistFrame G U C s)) (chartMMap_product G U C p q a b)
  exact h0.trans (h1.trans h2)

private theorem actionMES_restrict_open {U V : G.X.Opens} (h : V <= U)
    (p q : Nat) (a : MS G U p) (b : ES G U q) :
    sectionRestrict G (E G (p + q)) h (actionMES G U p q a b) =
      actionMES G V p q (sectionRestrict G (M G p) h a)
        (sectionRestrict G (E G q) h b) := by
  simp only [actionMES, meromorphicActionSheaf, glueAdaptedBilinear_section]
  exact chartBilinearValue_restrict G _ _ _ _ _ h a b

private theorem actionMPS_restrict_open {U V : G.X.Opens} (h : V <= U)
    (p q s : Nat) (a : MS G U p) (b : PS G U q s) :
    sectionRestrict G (PoleSheaf G (p + q) s) h (actionMPS G U p q s a b) =
      actionMPS G V p q s (sectionRestrict G (M G p) h a)
        (sectionRestrict G (PoleSheaf G q s) h b) := by
  simp only [actionMPS, poleActionSheaf, glueAdaptedBilinear_section]
  exact chartBilinearValue_restrict G _ _ _ _ _ h a b

/-- The meromorphic action is induced by the actual maps on every pole stage. -/
theorem actionMES_poleToE (U : G.X.Opens) (p q s : Nat)
    (a : MS G U p) (b : PS G U q s) :
    actionMES G U p q a (poleToE G U q s b) =
      poleToE G U (p + q) s (actionMPS G U p q s a b) := by
  apply adaptedSections_ext G (E G (p + q)) U
  intro c hc
  obtain ⟨a', ha⟩ := (chartMMap_bijective G c.U c.chart p).2
    (sectionRestrict G (M G p) hc a)
  obtain ⟨b', hb⟩ := (chartPoleMap_bijective G c.U c.chart q s).2
    (sectionRestrict G (PoleSheaf G q s) hc b)
  have hleft := actionMES_restrict_open G hc p q a (poleToE G U q s b)
  have harg := (poleToE_restrict_open G hc q s b).trans
    ((congrArg (poleToE G c.U.val q s) hb.symm).trans
      (chart_poleToE G c.U c.chart q s b'))
  have hchart := congrArg₂
    (fun x : MS G c.U.val p => fun y : ES G c.U.val q => actionMES G c.U.val p q x y)
    ha.symm harg
  have hlocal := (actionMES_chart G c.U c.chart p q a'
    (divide R (localChart G c.U c.chart).P (Localization.Away (localChart G c.U c.chart).t)
      (localChart G c.U c.chart).y (localChart G c.U c.chart).t q s b')).trans
    (congrArg (chartEMap G c.U c.chart (p + q))
      (localMeromorphicAction_divide (localChart G c.U c.chart) p q s a' b'))
  have hrightlocal := (actionMPS_restrict_open G hc p q s a b).trans
    ((congrArg₂
      (fun x : MS G c.U.val p => fun y : PS G c.U.val q s =>
        actionMPS G c.U.val p q s x y) ha.symm hb.symm).trans
      (actionMPS_chart G c.U c.chart p q s a' b'))
  have hright := (poleToE_restrict_open G hc (p + q) s (actionMPS G U p q s a b)).trans
    ((congrArg (poleToE G c.U.val (p + q) s) hrightlocal).trans
      (chart_poleToE G c.U c.chart (p + q) s
        (logarithmicProduct (localChart G c.U c.chart).y p q a' b')))
  exact (hleft.trans (hchart.trans hlocal)).trans hright.symm

/-- The same colimit compatibility as an equality of actual sheaf maps. -/
theorem meromorphicActionSheaf_poleToE (p q s : Nat) :
    CategoryStruct.comp
      (sheafTensorMap (CategoryStruct.id (M G p)) (poleToESheaf G q s))
      (meromorphicActionSheaf G p q) =
    CategoryStruct.comp (poleActionSheaf G p q s) (poleToESheaf G (p + q) s) := by
  apply (sheafTensorBilinearEquiv _ _ _).injective
  apply Subtype.ext
  funext U
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp only [sheafTensorBilinearEquiv_apply]
  change (meromorphicActionSheaf G p q).val.app U
      ((sheafTensorMap (CategoryStruct.id (M G p)) (poleToESheaf G q s)).val.app U
        (sheafTensorSection (M G p) (PoleSheaf G q s) U a b)) =
    (poleToESheaf G (p + q) s).val.app U
      ((poleActionSheaf G p q s).val.app U
        (sheafTensorSection (M G p) (PoleSheaf G q s) U a b))
  rw [sheafTensorMap_section]
  exact actionMES_poleToE G U.unop p q s a b

private theorem localMeromorphic_fraction (C : SmoothLogChart R) (q : Nat)
    (b : LocalE C q) :
    exists s : Nat, exists a : LocalM C q,
      b = divide R C.P (Localization.Away C.t) C.y C.t q s a := by
  letI := reg_isLocalizedModule R C.P (Localization.Away C.t) C.y C.t q
  obtain ⟨pair, hpair⟩ :=
    IsLocalizedModule.surj (Submonoid.powers C.t)
      (reg R C.P (Localization.Away C.t) C.y q) b
  obtain ⟨s, hs⟩ :=
    (Submonoid.mem_powers_iff pair.2.val C.t).mp pair.2.property
  refine Exists.intro s (Exists.intro pair.1 ?_)
  have hd : SMul.smul (C.t ^ s) b =
      reg R C.P (Localization.Away C.t) C.y q pair.1 := by
    rw [hs]
    exact hpair
  have hu : IsUnit (algebraMap C.P (Localization.Away C.t) (C.t ^ s)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit C.t).pow s
  apply hu.isSMulRegular (LocalE C q)
  change SMul.smul (C.t ^ s) b =
    SMul.smul (C.t ^ s) (divide R C.P (Localization.Away C.t) C.y C.t q s pair.1)
  simp only [SMul.smul_eq_hSMul]
  rw [divide_denom]
  exact hd

/-- The stage normalization determines the action uniquely. This proves
that the preceding basis construction is the action induced on the same
filtered colimit E, rather than an additional choice of multiplication. -/
theorem meromorphicActionSheaf_unique (p q : Nat)
    (f : Quiver.Hom (sheafTensor (M G p) (E G q)) (E G (p + q)))
    (hf : forall s : Nat,
      CategoryStruct.comp
        (sheafTensorMap (CategoryStruct.id (M G p)) (poleToESheaf G q s)) f =
      CategoryStruct.comp (poleActionSheaf G p q s) (poleToESheaf G (p + q) s)) :
    f = meromorphicActionSheaf G p q := by
  apply (sheafTensorBilinearEquiv _ _ _).injective
  apply Subtype.ext
  funext U
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp only [sheafTensorBilinearEquiv_apply]
  apply adaptedSections_ext G (E G (p + q)) U.unop
  intro c hc
  have hrestrict (g : Quiver.Hom (sheafTensor (M G p) (E G q)) (E G (p + q))) :
      sectionRestrict G (E G (p + q)) hc
        (g.val.app U (sheafTensorSection (M G p) (E G q) U a b)) =
      g.val.app (op c.U.val)
        (sheafTensorSection (M G p) (E G q) (op c.U.val)
          (sectionRestrict G (M G p) hc a) (sectionRestrict G (E G q) hc b)) := by
    change (E G (p + q)).val.map (homOfLE hc).op
      (g.val.app U (sheafTensorSection _ _ U a b)) = _
    rw [<- PresheafOfModules.naturality_apply, sheafTensorSection_restrict]
    rfl
  rw [hrestrict, hrestrict]
  obtain ⟨b', hb⟩ := (chartEMap_bijective G c.U c.chart q).2
    (sectionRestrict G (E G q) hc b)
  obtain ⟨s, ⟨z, hz⟩⟩ :=
    localMeromorphic_fraction (localChart G c.U c.chart) q b'
  have hrep : sectionRestrict G (E G q) hc b =
      poleToE G c.U.val q s (chartPoleMap G c.U c.chart q s z) := by
    rw [<- hb, hz, chart_poleToE]
  rw [hrep]
  have hstage := congrArg (fun g => g.val.app (op c.U.val)
    (sheafTensorSection (M G p) (PoleSheaf G q s) (op c.U.val)
      (sectionRestrict G (M G p) hc a) (chartPoleMap G c.U c.chart q s z))) (hf s)
  change f.val.app (op c.U.val)
      ((sheafTensorMap (CategoryStruct.id (M G p)) (poleToESheaf G q s)).val.app
        (op c.U.val)
        (sheafTensorSection _ _ (op c.U.val)
          (sectionRestrict G (M G p) hc a) (chartPoleMap G c.U c.chart q s z))) = _ at hstage
  rw [sheafTensorMap_section] at hstage
  exact hstage.trans
    (actionMES_poleToE G c.U.val p q s
      (sectionRestrict G (M G p) hc a) (chartPoleMap G c.U c.chart q s z)).symm

private theorem chartEMap_degree (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    {p q : Nat} (h : p = q) (a : LocalE (localChart G U C) p) :
    chartEMap G U C q
      (Eq.mp (congrArg (fun k => (LocalE (localChart G U C) k : Type)) h) a) =
    Eq.mp (congrArg (fun k => (ES G U.val k : Type)) h) (chartEMap G U C p a) := by
  subst q
  rfl

private theorem dE_action_chart (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (p q : Nat) (a : LocalM (localChart G U C) p)
    (b : LocalE (localChart G U C) q) :
    dE G U.val (p + q)
      (actionMES G U.val p q (chartMMap G U C p a) (chartEMap G U C q b)) =
      Eq.mp (congrArg (fun j => (ES G U.val j : Type)) (Nat.add_right_comm p 1 q))
        (actionMES G U.val (p + 1) q (dM G U.val p (chartMMap G U C p a))
          (chartEMap G U C q b)) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun j => (ES G U.val j : Type)) (Nat.add_assoc p q 1).symm)
          (actionMES G U.val p (q + 1) (chartMMap G U C p a)
            (dE G U.val q (chartEMap G U C q b)))) := by
  have h := congrArg (chartEMap G U C (p + q + 1))
    (localMeromorphicAction_d (localChart G U C) p q a b)
  simpa only [SMul.smul_eq_hSMul, map_add, map_smul,
    chartEMap_degree G U C (Nat.add_right_comm p 1 q),
    chartEMap_degree G U C (Nat.add_assoc p q 1).symm,
    <- actionMES_chart, <- chartE_d, <- chartM_d] using h

/-- Leibniz for the M-action on E, built on the pole stages and induced on E. -/
theorem dE_action (U : G.X.Opens) (p q : Nat)
    (a : MS G U p) (b : ES G U q) :
    dE G U (p + q) (actionMES G U p q a b) =
      Eq.mp (congrArg (fun j => (ES G U j : Type)) (Nat.add_right_comm p 1 q))
        (actionMES G U (p + 1) q (dM G U p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun j => (ES G U j : Type)) (Nat.add_assoc p q 1).symm)
          (actionMES G U p (q + 1) a (dE G U q b))) := by
  apply adaptedSections_ext G (E G (p + q + 1)) U
  intro c hc
  simp only [SMul.smul_eq_hSMul, map_add, map_smul,
    sectionRestrict_degree G (E G) hc (Nat.add_right_comm p 1 q),
    sectionRestrict_degree G (E G) hc (Nat.add_assoc p q 1).symm,
    actionMES_restrict_open, dM_restrict_open, dE_restrict_open]
  obtain ⟨a', ha⟩ := (chartMMap_bijective G c.U c.chart p).2
    (sectionRestrict G (M G p) hc a)
  obtain ⟨b', hb⟩ := (chartEMap_bijective G c.U c.chart q).2
    (sectionRestrict G (E G q) hc b)
  rw [<- ha, <- hb]
  exact dE_action_chart G c.U c.chart p q a' b'

/-- The permitted action form of the E Leibniz requirement. The first input
is an M-form, and the product is the constructed actionMES. -/
theorem dE_wedge (U : G.X.Opens) (p q : Nat)
    (a : MS G U p) (b : ES G U q) :
    dE G U (p + q) (actionMES G U p q a b) =
      Eq.mp (congrArg (fun j => (ES G U j : Type)) (Nat.add_right_comm p 1 q))
        (actionMES G U (p + 1) q (dM G U p a) b) +
      SMul.smul ((-1 : R) ^ p)
        (Eq.mp (congrArg (fun j => (ES G U j : Type)) (Nat.add_assoc p q 1).symm)
          (actionMES G U p (q + 1) a (dE G U q b))) :=
  dE_action G U p q a b

end MeromorphicAction

end Projective.CommonResidue.GeometricSNC


/- Normalization of an ordinary differential in the first wedge slot. -/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private local instance firstWedgeAffineBaseAlgebra (U : G.X.affineOpens) :
    Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

/-- Ordinary differentiation in the first wedge slot agrees with the intrinsic chart wedge. -/
theorem chartMMap_dLeftWedge (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (t : AffineSections G.X U) (a : LocalM (localChart G U C) q) :
    Eq.mp (congrArg (fun j => (MS G U.val j : Type)) (Nat.add_comm 1 q))
      (wedgeMS G U.val 1 q
        ((omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t)
        (chartMMap G U C q a)) =
      chartMMap G U C (q + 1)
        (logWedgeLeft R (AffineSections G.X U) C.y q
          (LogCotangent.d R (AffineSections G.X U) C.y t) a) := by
  let P := AffineSections G.X U
  let d := LogCotangent.d R P C.y t
  have hone : chartMMap G U C 1 (wedgeFin 1 (fun _ => d)) =
      (omegaLogDerivation G.toBase (pairLogBoundary G)).ordinary.d t := by
    let F := logCotangentSheaf G.toBase (pairLogBoundary G)
    let e := omegaLogOneIso G.toBase (pairLogBoundary G)
    let w := sheafExteriorSection F 1 (op U.val)
      (fun _ => logCotangentD G.toBase (pairLogBoundary G) (op U.val) t)
    have hmap := chartMMap_wedge G U C 1 (fun _ => d)
    have hslot := congrArg (fun z : F.val.obj (op U.val) =>
      sheafExteriorSection F 1 (op U.val) (fun _ => z))
      (logCotangentSection_d G U C t)
    have hcancel : e.inv.val.app (op U.val) (e.hom.val.app (op U.val) w) = w :=
      congrArg (fun f : Quiver.Hom (M G 1) (M G 1) => f.val.app (op U.val) w)
        e.hom_inv_id
    have hone := congrArg (e.inv.val.app (op U.val))
      (sheafExteriorOneIso_section F (op U.val)
        (fun _ => logCotangentD G.toBase (pairLogBoundary G) (op U.val) t))
    exact hmap.trans (hslot.trans (hcancel.symm.trans hone))
  have hprod : Eq.mp
      (congrArg (fun j => (LocalM (localChart G U C) j : Type)) (Nat.add_comm 1 q))
      (logarithmicProduct C.y 1 q (wedgeFin 1 (fun _ => d)) a) =
        logWedgeLeft R P C.y q d a := by
    apply Subtype.ext
    rw [formDegreeCast_val (R := R) C.y (Nat.add_comm 1 q), logarithmicProduct_val]
    have hd : (wedgeFin 1 (fun _ => d)).val = exteriorIota C.y d := by
      change totalWedge C.y (0 + 1) (fun _ => d) = _
      rw [totalWedge_succ, totalWedge_zero, mul_one]
    rw [hd]
    induction a using logForms_induction R P C.y q with
    | hz => simp only [map_zero, ZeroMemClass.coe_zero, mul_zero]
    | ha a b ha hb => simp only [map_add, Submodule.coe_add, mul_add, ha, hb]
    | hv c v =>
        change exteriorIota C.y d *
            (SMul.smul c (wedgeFin q (fun j => logDifferentialGenerator R P C.y (v j))).val) =
          (logWedgeLeft R P C.y q d
            (SMul.smul c (wedgeFin q (fun j => logDifferentialGenerator R P C.y (v j))))).val
        simp only [SMul.smul_eq_hSMul]
        rw [map_smul, wedgeFin_cons]
        change exteriorIota C.y d *
            (SMul.smul c (totalWedge C.y q (fun j => logDifferentialGenerator R P C.y (v j)))) =
          SMul.smul c (totalWedge C.y (q + 1)
            (Fin.cons d (fun j => logDifferentialGenerator R P C.y (v j))))
        rw [totalWedge_succ]
        simp only [SMul.smul_eq_hSMul, Fin.cons_zero, Fin.tail_cons, Algebra.mul_smul_comm]
  let castS : MS G U.val (1 + q) → MS G U.val (q + 1) :=
    fun z => Eq.mp (congrArg (fun j => (MS G U.val j : Type)) (Nat.add_comm 1 q)) z
  have h0 := congrArg (fun z : MS G U.val 1 =>
    castS (wedgeMS G U.val 1 q z (chartMMap G U C q a))) hone.symm
  have h1 := congrArg castS
    (chartMMap_product G U C 1 q (wedgeFin 1 (fun _ => d)) a).symm
  have h2 := (chartMMap_degree G U C (Nat.add_comm 1 q)
    (logarithmicProduct C.y 1 q (wedgeFin 1 (fun _ => d)) a)).symm
  have h3 := congrArg (chartMMap G U C (q + 1)) hprod
  exact h0.trans (h1.trans (h2.trans h3))

end Projective.CommonResidue.GeometricSNC
