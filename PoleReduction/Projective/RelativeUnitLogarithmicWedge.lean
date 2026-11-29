import PoleReduction.Projective.NormalizedUnitLogarithmicWedge

/-! # Actual logarithmic unit wedges under coefficient extension -/

noncomputable section
open scoped BigOperators
open KaehlerDifferential

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
  [IsScalarTower R A B] [IsScalarTower R S B] [SMulCommClass S A B]

/-- Coefficient extension preserves literal coefficient-weighted exact wedges. -/
theorem relativeFormMap_smul_exact_wedge (q : Nat) (a t : Fin q → A) :
    relativeFormMap R S A B q
      (exteriorPower.ιMulti A q (fun k => a k • D R A (t k))) =
      exteriorPower.ιMulti B q (fun k => algebraMap A B (a k) • D S B (algebraMap A B (t k))) := by
  rw [AlternatingMap.map_smul_univ, relativeFormMap_smul,
    relativeFormMap_exact_wedge, AlternatingMap.map_smul_univ, map_prod]

/-- Coefficient extension retains every actual logarithmic unit vector in the wedge. -/
theorem relativeFormMap_unitLogarithmicWedge (q : Nat) (u : Fin q → Aˣ) :
    relativeFormMap R S A B q
      (exteriorPower.ιMulti A q (fun k => (↑(u k)⁻¹ : A) • D R A (u k : A))) =
      exteriorPower.ιMulti B q (fun k =>
        (↑(Units.map (algebraMap A B).toMonoidHom (u k))⁻¹ : B) •
          D S B (Units.map (algebraMap A B).toMonoidHom (u k) : B)) := by
  rw [relativeFormMap_smul_exact_wedge]
  rfl

end Projective.DifferentialForms

namespace Projective.DifferentialForms

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Actual algebra restriction preserves coefficient-weighted exact wedges. -/
theorem formMap_smul_exact_wedge (q : Nat) (a t : Fin q → A) :
    formMap R A B q (exteriorPower.ιMulti A q (fun k => a k • D R A (t k))) =
      exteriorPower.ιMulti B q (fun k => algebraMap A B (a k) • D R B (algebraMap A B (t k))) := by
  rw [formMap_ιMulti]
  congr 1
  funext k
  rw [map_smul, KaehlerDifferential.map_D]
  exact (IsScalarTower.algebraMap_smul B (a k) _).symm

/-- The actual regular inclusion preserves the logarithmic wedge of units. -/
theorem formMap_unitLogarithmicWedge (q : Nat) (u : Fin q → Aˣ) :
    formMap R A B q
      (exteriorPower.ιMulti A q (fun k => (↑(u k)⁻¹ : A) • D R A (u k : A))) =
      exteriorPower.ιMulti B q (fun k =>
        (↑(Units.map (algebraMap A B).toMonoidHom (u k))⁻¹ : B) •
          D R B (Units.map (algebraMap A B).toMonoidHom (u k) : B)) := by
  rw [formMap_smul_exact_wedge]
  rfl

end Projective.DifferentialForms
