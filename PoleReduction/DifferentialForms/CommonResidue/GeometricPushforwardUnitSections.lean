import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of the pushforward unit square

The native pushforward comparisons transport the pullback unit around a
commuting square of schemes. On sections the only transport is restriction
along the equality of the two inverse-image opens.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.CommonResidue.GeometricSNC

/-- Equality transport of a pushforward object is the native comparison. -/
theorem pushforwardObjectEqToHom {X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : f = g) (F : X.Modules) :
    eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj F) h) =
      (Scheme.Modules.pushforwardCongr h).hom.app F := by
  cases h
  apply Scheme.Modules.hom_ext
  intro U
  simp only [eqToHom_refl, Scheme.Modules.Hom.id_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Push the pullback unit through the native comparisons for a commuting square. -/
def pushforwardUnitSectionsMap {X Y X' Y' : Scheme.{0}}
    (i : Y ⟶ X) (g : Y' ⟶ Y) (j : Y' ⟶ X') (f : X' ⟶ X)
    (h : g ≫ i = j ≫ f) (F : Y.Modules) :
    (Scheme.Modules.pushforward i).obj F ⟶
      (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback g).obj F)) :=
  (Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) ≫
    (Scheme.Modules.pushforwardComp g i).hom.app _ ≫
      eqToHom (congrArg
        (fun k => (Scheme.Modules.pushforward k).obj ((Scheme.Modules.pullback g).obj F)) h) ≫
        (Scheme.Modules.pushforwardComp j f).inv.app _

/-- Evaluation of the unit square on a section of an arbitrary open. -/
theorem pushforwardUnitSectionsMap_app {X Y X' Y' : Scheme.{0}}
    (i : Y ⟶ X) (g : Y' ⟶ Y) (j : Y' ⟶ X') (f : X' ⟶ X)
    (h : g ≫ i = j ≫ f) (F : Y.Modules) (U : X.Opens)
    (a : F.val.obj (op (i ⁻¹ᵁ U))) :
    (pushforwardUnitSectionsMap i g j f h F).app U a =
      ((Scheme.Modules.pullback g).obj F).presheaf.map
        (eqToHom (congrArg (fun k : Y' ⟶ X => k ⁻¹ᵁ U) h).symm).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app (i ⁻¹ᵁ U) a) := by
  simp only [pushforwardUnitSectionsMap,
    pushforwardObjectEqToHom h ((Scheme.Modules.pullback g).obj F),
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app]
  rfl

end Projective.CommonResidue.GeometricSNC
