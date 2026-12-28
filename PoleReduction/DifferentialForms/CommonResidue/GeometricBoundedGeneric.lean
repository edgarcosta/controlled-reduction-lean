import PoleReduction.DifferentialForms.CommonResidue.GeometricBoundedComplex
import PoleReduction.DifferentialForms.CommonResidue.GeometricLogBaseChange

/-! # Generic pullback of the bounded differential and logarithmic inclusion -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (U : G.X.affineOpens) (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- The geometric Cartier pullback commutes with the differential on bounded sections. -/
theorem genericPole_dPole (q s : Nat) (x : PS G U.val q s) :
    genericPole G U K (q + 1) (s + 1) (dPole G U.val q s x) =
      dPole (genericPair G K) (genericOpen G K U).val q s (genericPole G U K q s x) := by
  apply poleToEK_injective G U K (q + 1) (s + 1)
  rw [← generic_poleToE, poleToE_dPole, genericE_d]
  change dEK G U K q (genericE G U K q (poleToE G U.val q s x)) =
    poleToE (genericPair G K) (genericOpen G K U).val (q + 1) (s + 1) _
  rw [poleToE_dPole, generic_poleToE]
  rfl

/-- Generic pullback preserves the bounded representative of a logarithmic section. -/
theorem genericPole_logToBounded (q : Nat) (x : LS G U.val q) :
    genericPole G U K q q (logToBounded G U.val q x) =
      logToBounded (genericPair G K) (genericOpen G K U).val q (genericL G U K q x) := by
  apply poleToEK_injective G U K q q
  rw [← generic_poleToE, poleToE_logToBounded, generic_logToE]
  exact (poleToE_logToBounded (genericPair G K) (genericOpen G K U).val q
    (genericL G U K q x)).symm

omit [IsDomain R] in
private def genericBoundedComponent (q : Nat) :
    (boundedDeRham G).X q ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (genericProjection G K).base).obj
        ((CechCoefficients.forgetSheaf (algebraMap R K) (TopCat.of (genericPair G K).X)).obj
          ((boundedDeRham (genericPair G K)).X q)) :=
  (baseLinear G.toBase).map (genericPoleSheafHom G K q q) ≫
    (baseLinearPushforwardIso G.toBase ((genericProjection G K) ≫ G.toBase)
      (genericProjection G K) rfl (PoleSheaf (genericPair G K) q q)).hom ≫
    (TopCat.Sheaf.pushforward (ModuleCat R) (genericProjection G K).base).map
      (baseLinearRestrictScalarsIso ((genericProjection G K) ≫ G.toBase)
        (genericPair G K).toBase (generic_base_square G K)
        (PoleSheaf (genericPair G K) q q)).hom

/-- The actual generic pullback of the bounded Cartier-twisted complex. -/
def genericBoundedPullback :
    boundedDeRham G ⟶
      (rSheafComplexPushforward R (genericProjection G K).base).obj
        ((CechCoefficients.forgetComplex (algebraMap R K) (TopCat.of (genericPair G K).X)).obj
          (boundedDeRham (genericPair G K))) :=
  CochainComplex.ofHom (fun q => genericBoundedComponent G K q) (fun q => by
    change genericBoundedComponent G K q ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (genericProjection G K).base).map
        ((CechCoefficients.forgetSheaf (algebraMap R K) (TopCat.of (genericPair G K).X)).map
          ((boundedDeRham (genericPair G K)).d q (q + 1))) =
      (boundedDeRham G).d q (q + 1) ≫ genericBoundedComponent G K (q + 1)
    simp only [boundedDeRham, CochainComplex.of_d]
    apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ _ (adaptedAffineBasis_isBasis G)
    intro c
    ext x
    exact (genericPole_dPole G c.U K q q x).symm)

end Projective.CommonResidue.GeometricSNC
