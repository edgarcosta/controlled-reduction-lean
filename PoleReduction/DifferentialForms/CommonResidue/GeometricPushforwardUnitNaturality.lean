import PoleReduction.DifferentialForms.CommonResidue.GeometricPushforwardUnitSections

/-!
# Naturality of the native pushforward unit square

Postcomposing the pullback unit square by a sheaf morphism is its adjoint
transported through the same pushforward composition comparisons.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Projective.CommonResidue.GeometricSNC

/-- Postcomposition of the unit square is the corresponding adjoint square. -/
theorem pushforwardUnitSectionsMap_adjunction {X Y X' Y' : Scheme.{0}}
    (i : Y ⟶ X) (g : Y' ⟶ Y) (j : Y' ⟶ X') (f : X' ⟶ X)
    (h : g ≫ i = j ≫ f) (F : Y.Modules) (H : Y'.Modules)
    (m : (Scheme.Modules.pullback g).obj F ⟶ H) :
    pushforwardUnitSectionsMap i g j f h F ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pushforward j).map m) =
      (Scheme.Modules.pushforward i).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ m) ≫
        (Scheme.Modules.pushforwardComp g i).hom.app H ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pushforward k).obj H) h) ≫
            (Scheme.Modules.pushforwardComp j f).inv.app H := by
  let A := (Scheme.Modules.pullback g).obj F
  let u := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
  let T := (Scheme.Modules.pushforwardComp g i).hom ≫
    (Scheme.Modules.pushforwardCongr h).hom ≫ (Scheme.Modules.pushforwardComp j f).inv
  have hn : T.app A ≫ (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pushforward j).map m) =
      (Scheme.Modules.pushforward i).map ((Scheme.Modules.pushforward g).map m) ≫
        T.app H := (T.naturality m).symm
  have h1 := congrArg (fun z => (Scheme.Modules.pushforward i).map u ≫ z) hn
  have h2 := congrArg (fun z => z ≫ T.app H)
    ((Scheme.Modules.pushforward i).map_comp u ((Scheme.Modules.pushforward g).map m)).symm
  have hs : (Scheme.Modules.pushforward i).map u ≫ T.app A ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pushforward j).map m) =
      (Scheme.Modules.pushforward i).map
        (u ≫ (Scheme.Modules.pushforward g).map m) ≫ T.app H :=
    h1.trans ((Category.assoc _ _ _).symm.trans h2)
  simpa only [pushforwardUnitSectionsMap, pushforwardObjectEqToHom h A,
    pushforwardObjectEqToHom h H, Adjunction.homEquiv_unit,
    T, A, u, NatTrans.comp_app, Category.assoc] using hs

end Projective.CommonResidue.GeometricSNC
