import PoleReduction.DifferentialForms.EulerPoleReduction

/-! # Functorial maps on actual Kähler exterior powers and exact classes

An algebra map carries an exact wedge to an exact wedge. This permits the
homogeneous cone identity to be specialized to genuine affine chart algebras.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

section Scalars

variable (R A S : Type*) [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra S A]

local instance (priority := 100) formsScalarModule (q : ℕ) : Module S (Forms R A q) :=
  Module.compHom _ (algebraMap S A)

local instance (priority := 100) formsScalarTower (q : ℕ) : IsScalarTower S A (Forms R A q) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable {R A S}

local instance (priority := 100) formsTower [Algebra R S] [IsScalarTower R S A] (q : ℕ) :
    IsScalarTower R S (Forms R A q) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r w
  change (algebraMap S A (algebraMap R S r)) • w = (algebraMap R A r) • w
  rw [← IsScalarTower.algebraMap_apply R S A]

end Scalars

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The alternating pullback map before using the universal exterior power. -/
def formMapAlternating (q : ℕ) : Ω[A⁄R] [⋀^Fin q]→ₗ[A] Forms R B q where
  toMultilinearMap :=
    ((exteriorPower.ιMulti B q (M := Ω[B⁄R])).toMultilinearMap.restrictScalars A).compLinearMap
    (fun _ => KaehlerDifferential.map R R A B)
  map_eq_zero_of_eq' _ _ _ hv hij :=
    (exteriorPower.ιMulti B q).map_eq_zero_of_eq _ (congrArg _ hv) hij

/-- Pullback of differential forms along the given algebra map. -/
def formMap (q : ℕ) : Forms R A q →ₗ[R] Forms R B q := by
  let F : Forms R A q →ₗ[A] Forms R B q :=
    exteriorPower.alternatingMapLinearEquiv (formMapAlternating R A B q)
  exact
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun r w => by
        change F ((algebraMap R A r) • w) = (algebraMap R B r) • F w
        rw [map_smul]
        change (algebraMap A B (algebraMap R A r)) • F w = (algebraMap R B r) • F w
        rw [← IsScalarTower.algebraMap_apply R A B] }

theorem formMap_ιMulti (q : ℕ) (v : Fin q → Ω[A⁄R]) :
    formMap R A B q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti B q (fun i => KaehlerDifferential.map R R A B (v i)) := by
  change exteriorPower.alternatingMapLinearEquiv (formMapAlternating R A B q)
    (exteriorPower.ιMulti A q v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem formMap_smul (q : ℕ) (a : A) (w : Forms R A q) :
    formMap R A B q (a • w) = algebraMap A B a • formMap R A B q w := by
  change exteriorPower.alternatingMapLinearEquiv (formMapAlternating R A B q) (a • w) = _
  rw [map_smul]
  rfl

theorem formMap_exact {n : ℕ} {w : Forms R A (n + 1)}
    (hw : w ∈ exactDifferentialSpan R A n) :
    formMap R A B (n + 1) w ∈ exactDifferentialSpan R B n := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t, rfl⟩ := hw
    rw [formMap_ιMulti]
    simp only [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨fun i => algebraMap A B (t i), rfl⟩
  | zero => simpa only [map_zero] using (exactDifferentialSpan R B n).zero_mem
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (exactDifferentialSpan R B n).add_mem ha hb
  | smul a _ _ h =>
    rw [map_smul]
    exact (exactDifferentialSpan R B n).smul_mem a h

/-- The induced map on positive-degree form classes modulo exact wedges. -/
def exactQuotientMap (n : ℕ) : ExactQuotient R A n →ₗ[R] ExactQuotient R B n :=
  Submodule.mapQ (exactDifferentialSpan R A n) (exactDifferentialSpan R B n)
    (formMap R A B (n + 1)) (fun _ hw => formMap_exact R A B hw)

theorem exactQuotientMap_mkQ (n : ℕ) (w : Forms R A (n + 1)) :
    exactQuotientMap R A B n ((exactDifferentialSpan R A n).mkQ w) =
      (exactDifferentialSpan R B n).mkQ (formMap R A B (n + 1) w) := rfl

variable {n : ℕ} [Algebra (MvPolynomial (Fin (n + 2)) R) A]
  [Algebra (MvPolynomial (Fin (n + 2)) R) B]
  [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) B]
  [IsScalarTower (MvPolynomial (Fin (n + 2)) R) A B]

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) B] in
theorem formMap_eulerVolumeForm :
    formMap R A B (n + 1) (eulerVolumeForm R A (n := n)) = eulerVolumeForm R B := by
  simp only [eulerVolumeForm, map_sum, map_zsmul, formMap_smul, formMap_ιMulti,
    KaehlerDifferential.map_D, Fin.removeNth, polynomialCoordinates,
    ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin (n + 2)) R) A B]

omit [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) A]
    [IsScalarTower R (MvPolynomial (Fin (n + 2)) R) B] in
theorem formMap_eulerPoleForm (u : A) (b : MvPolynomial (Fin (n + 2)) R) (k : ℕ) :
    formMap R A B (n + 1) (eulerPoleForm R A u b k) =
      eulerPoleForm R B (algebraMap A B u) b k := by
  simp only [eulerPoleForm, formMap_smul, formMap_eulerVolumeForm, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin (n + 2)) R) A B]

end Projective.DifferentialForms
