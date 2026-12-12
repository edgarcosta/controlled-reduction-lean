import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Colimits of quasicoherent modules on an affine scheme

The native tilde counit identifies a quasicoherent diagram and its colimit
vertex with their affine presentations. Full faithfulness of tilde then
reflects the colimit of the diagram of global section modules.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Projective.CommonResidue.GeometricSNC

/-- Global sections preserve a colimit whose diagram and vertex are quasicoherent. -/
def affineQuasicoherentSections_isColimit (A : CommRingCat.{0})
    {J : Type} [Category.{0} J] (D : J ⥤ (Spec A).Modules) (C : Cocone D)
    [∀ j, (D.obj j).IsQuasicoherent] [C.pt.IsQuasicoherent] (hC : IsColimit C) :
    IsColimit ((moduleSpecΓFunctor (R := A)).mapCocone C) := by
  let S := moduleSpecΓFunctor (R := A)
  let T := tilde.functor A
  let e0 : (D ⋙ S) ⋙ T ⟶ D :=
    Functor.whiskerLeft D (tilde.adjunction (R := A)).counit
  letI (j : J) : IsIso (e0.app j) := by
    change IsIso (D.obj j).fromTildeΓ
    infer_instance
  letI : IsIso e0 := NatIso.isIso_of_isIso_app e0
  let e := asIso e0
  let C' := (Cocone.precompose e.hom).obj C
  have hC' : IsColimit C' := (IsColimit.precomposeHomEquiv e C).symm hC
  letI : IsIso C.pt.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent C.pt
  let ec : T.mapCocone (S.mapCocone C) ≅ C' :=
    Cocone.ext (asIso C.pt.fromTildeΓ) (by
      intro j
      exact (tilde.adjunction (R := A)).counit.naturality (C.ι.app j))
  exact isColimitOfReflects T (IsColimit.ofIsoColimit hC' ec.symm)

end Projective.CommonResidue.GeometricSNC
