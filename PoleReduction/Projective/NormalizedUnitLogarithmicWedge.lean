import PoleReduction.Projective.StandardIntersectionLogarithmicRatioWedge
import PoleReduction.DifferentialForms.RelativeFormBaseChange

/-!
# Normalized actual unit-logarithmic wedges

Multiplication by a base coefficient in each vector gives its degree-th
power on the exterior form. Actual pullback preserves these wedges, and
their exterior derivative vanishes in every localized polynomial chart.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

universe u v
variable (K : Type u) (A B : Type v) [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

/-- A wedge of normalized actual logarithmic unit vectors. -/
def normalizedUnitLogarithmicWedge (c : K) (q : Nat) (u : Fin q → Aˣ) : Forms K A q :=
  exteriorPower.ιMulti A q (fun k => c • ((↑(u k)⁻¹ : A) • D K A (u k : A)))

/-- A common base scalar on every vector gives its literal exterior-degree power. -/
theorem normalizedUnitLogarithmicWedge_eq (c : K) (q : Nat) (u : Fin q → Aˣ) :
    normalizedUnitLogarithmicWedge K A c q u =
      c ^ q • exteriorPower.ιMulti A q (fun k => (↑(u k)⁻¹ : A) • D K A (u k : A)) := by
  have hv : (fun k => c • ((↑(u k)⁻¹ : A) • D K A (u k : A))) =
      fun k => algebraMap K A c • ((↑(u k)⁻¹ : A) • D K A (u k : A)) := by
    exact funext fun k => (IsScalarTower.algebraMap_smul A c _).symm
  rw [normalizedUnitLogarithmicWedge, hv, AlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
  exact IsScalarTower.algebraMap_smul A (c ^ q) _

/-- The normalized unit vector is exactly its normalized actual one-form. -/
theorem normalizedUnitLogarithmicVector_form (c : K) (u : Aˣ) :
    (exteriorPower.oneEquiv A (KaehlerDifferential K A)).symm
      (c • ((↑u⁻¹ : A) • D K A (u : A))) = c • unitLogarithmicForm K A u := by
  let E := (exteriorPower.oneEquiv A (KaehlerDifferential K A)).symm.toLinearMap
  exact (E.map_smul_of_tower c _).trans
    (congrArg (fun w => c • w) (E.map_smul _ _))

/-- Actual pullback preserves a wedge of logarithmic unit vectors. -/
theorem formMapOfHom_unitLogarithmicWedge (h : A →ₐ[K] B) (q : Nat) (u : Fin q → Aˣ) :
    formMapOfHom K A B h q
      (exteriorPower.ιMulti A q (fun k => (↑(u k)⁻¹ : A) • D K A (u k : A))) =
      exteriorPower.ιMulti B q (fun k =>
        (↑(Units.map h.toMonoidHom (u k))⁻¹ : B) •
          D K B (Units.map h.toMonoidHom (u k) : B)) := by
  rw [formMapOfHom_smul_exact_wedge]
  rfl

/-- Actual pullback keeps every normalized exterior coefficient. -/
theorem formMapOfHom_normalizedUnitLogarithmicWedge (h : A →ₐ[K] B)
    (c : K) (q : Nat) (u : Fin q → Aˣ) :
    formMapOfHom K A B h q (normalizedUnitLogarithmicWedge K A c q u) =
      normalizedUnitLogarithmicWedge K B c q (fun k => Units.map h.toMonoidHom (u k)) := by
  rw [normalizedUnitLogarithmicWedge_eq, map_smul, formMapOfHom_unitLogarithmicWedge,
    normalizedUnitLogarithmicWedge_eq]

section Differential

variable {sigma : Type*} [Fintype sigma] [LinearOrder sigma]
  [Algebra (MvPolynomial sigma K) A] [IsScalarTower K (MvPolynomial sigma K) A]
  (g : MvPolynomial sigma K) [IsLocalization.Away g A]

/-- All normalized unit-logarithmic wedges are closed for the actual localized derivative. -/
theorem exteriorDerivative_normalizedUnitLogarithmicWedge
    (c : K) (q : Nat) (u : Fin q → Aˣ) :
    exteriorDerivative K A g q (normalizedUnitLogarithmicWedge K A c q u) = 0 := by
  rw [normalizedUnitLogarithmicWedge_eq, map_smul,
    exteriorDerivative_unitLogarithmic_wedge]
  exact smul_zero _

end Differential
end Projective.DifferentialForms
