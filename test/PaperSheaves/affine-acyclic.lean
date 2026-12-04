import PoleReduction.DifferentialForms.AffineSheafCohomology

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Projective.GeometricCohomology

set_option backward.isDefEq.respectTransparency false

namespace PaperSheaves.AffineAcyclic

variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) (M : X.Modules)

def openRestriction :
    (moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι) ≅
      U.sheafRestrict.obj ((moduleSheafToAbelian X).obj M) :=
  moduleSheafOpenRestrictIso U M

theorem openRestriction_app (V : U.toScheme.Opens) :
    (openRestriction U M).hom.hom.app (op V) = 𝟙 _ := rfl

variable
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})]

def spectrumTransport (r : Nat) :
    Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r ≃+
      Sheaf.H.{w} ((moduleSheafToAbelian (Spec Γ(X, U))).obj
        (M.restrict hU.fromSpec)) r :=
  affineOpenSpectrumCohomologyEquiv U hU M r

theorem spectrumTransport_apply (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    spectrumTransport U hU M r x =
      Sheaf.H.map (affineOpenSpectrumSheafIso U hU M).inv r
        (sheafHCohomologyIso (Scheme.forgetToTop.mapIso hU.isoSpec)
          ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r x) := rfl

theorem spectrumTransport_leftInverse (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    (spectrumTransport U hU M r).symm (spectrumTransport U hU M r x) = x :=
  (spectrumTransport U hU M r).symm_apply_apply x

theorem tildeTransport_fromTilde (hM : M.IsQuasicoherent) (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    Sheaf.H.map ((moduleSheafToAbelian (Spec Γ(X, U))).map
      (M.restrict hU.fromSpec).fromTildeΓ) r
        (affineOpenTildeCohomologyEquiv U hU M hM r x) =
      spectrumTransport U hU M r x := by
  let : M.IsQuasicoherent := hM
  change affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r
    ((affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r).symm
      (spectrumTransport U hU M r x)) = _
  exact (affineTildeCohomologyEquiv (M.restrict hU.fromSpec) r).apply_symm_apply _

omit [HasExt.{w} (Sheaf (Opens.grothendieckTopology (Spec Γ(X, U))) AddCommGrpCat.{u})] in
theorem openCohomologyTransport_apply (r : Nat)
    (x : Sheaf.H.{w} ((moduleSheafToAbelian U.toScheme).obj (M.restrict U.ι)) r) :
    moduleSheafOpenRestrictCohomologyEquiv U M r x =
      Sheaf.H.map (moduleSheafOpenRestrictIso U M).hom r x := by
  exact (Sheaf.H.map_id_apply x).symm

end PaperSheaves.AffineAcyclic
