import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Base-ring module sheaves retain the sections and restrictions of an actual module sheaf. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {X : Scheme}
  (pX : X ⟶ Spec (CommRingCat.of R))

instance : Preadditive (TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of X)) :=
  inferInstanceAs (Preadditive (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)))

def baseScalarMap : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ pX.appTop).hom

set_option backward.isDefEq.respectTransparency false in
def baseLinear : X.Modules ⥤ TopCat.Sheaf (ModuleCat R) (TopCat.of X) :=
  SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (op ⊤) (isTerminalTop.op _) ⋙
    sheafCompose _ (ModuleCat.restrictScalars (baseScalarMap pX))

instance : (baseLinear pX).Additive where
  map_add := by
    intro M N φ ψ
    rfl

theorem baseLinear_sections (M : X.Modules) (U : X.Opens) :
    (((baseLinear pX).obj M).obj.obj (op U) : Type) = (M.val.obj (op U) : Type) := rfl

theorem baseLinear_restriction (M : X.Modules) {U V : X.Opens} (i : U ⟶ V)
    (x : ((baseLinear pX).obj M).obj.obj (op V)) :
    (((baseLinear pX).obj M).obj.map i.op).hom x = M.presheaf.map i.op x := rfl

theorem baseLinear_map {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens)
    (x : ((baseLinear pX).obj M).obj.obj (op U)) :
    (((baseLinear pX).map φ).hom.app (op U)).hom x = φ.app U x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem baseLinear_smul (M : X.Modules) (U : X.Opens) (r : R)
    (x : ((baseLinear pX).obj M).obj.obj (op U)) :
    r • x = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (baseScalarMap pX r)) •
      (show M.val.obj (op U) from x) := rfl

end Projective.GeometricCohomology
