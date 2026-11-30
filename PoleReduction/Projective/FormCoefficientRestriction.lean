import PoleReduction.DifferentialForms.KaehlerFormMaps

/-!
# Restriction of coefficient scalars on actual relative form modules

The differential base is unchanged. The original coefficient action is
through the actual algebra maps into the source and target rings. The
scalar comparison is proved explicitly through the algebra towers.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

universe u
variable (R K A B : Type u) [CommRing R] [CommRing K] [CommRing A] [CommRing B]
  [Algebra R K] [Algebra R A] [Algebra R B] [Algebra K A] [Algebra K B]
  [IsScalarTower R K A] [IsScalarTower R K B]

local instance (priority := 3000) restrictionSourceBaseModule (q : Nat) :
    Module R (Forms K A q) := formsScalarModule K A R q

local instance (priority := 3000) restrictionTargetBaseModule (q : Nat) :
    Module R (Forms K B q) := formsScalarModule K B R q

local instance (priority := 3100) restrictionSourceCoefficientModule (q : Nat) :
    Module K (Forms K A q) := coefficientModule K A q

local instance (priority := 3100) restrictionTargetCoefficientModule (q : Nat) :
    Module K (Forms K B q) := coefficientModule K B q

/-- A coefficient-linear map is linear for the original actual base action on relative forms. -/
def formCoefficientRestrictScalars (q r : Nat) (g : Forms K A q →ₗ[K] Forms K B r) :
    Forms K A q →ₗ[R] Forms K B r where
  toFun := g
  map_add' := g.map_add
  map_smul' c w := by
    change g ((algebraMap R A c) • w) = (algebraMap R B c) • g w
    rw [IsScalarTower.algebraMap_apply R K A, IsScalarTower.algebraMap_apply R K B]
    exact g.map_smul (algebraMap R K c) w

@[simp]
theorem formCoefficientRestrictScalars_apply (q r : Nat)
    (g : Forms K A q →ₗ[K] Forms K B r) (w : Forms K A q) :
    formCoefficientRestrictScalars R K A B q r g w = g w := rfl

end Projective.DifferentialForms
