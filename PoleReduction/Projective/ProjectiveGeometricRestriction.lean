import PoleReduction.Projective.ProjectiveSheafComparison
import PoleReduction.Projective.AmbientStandardCechGenericRestrictionBoundary
import PoleReduction.Projective.WittCharacteristicZero
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Restriction to the actual generic projective complement

The cocycle-boundary theorem makes restriction zero on positive-degree Cech homology.
The comparison square transports this vanishing to pullback along the open immersion.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- The chain map to the generic complement sends every positive-degree homology class to zero. -/
theorem tensorAmbientComplementMap_homology_succ_eq_zero
    (R K : Type) [CommRing R] [Field K] [Algebra R K] [CharZero K]
    [IsDomain R] [IsFractionRing R K]
    (n : Nat) {d : Nat} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : Nat) :
    HomologicalComplex.homologyMap
      (tensorAmbientComplementMap R K (n + 1) f hf 0) (q + 1) = 0 := by
  let C := tensorAmbientStandardCechTotalComplex R K (n + 1) 0
  let D := standardCechTotalComplex R K (n + 1) f hf 0
  let F : C ⟶ D := tensorAmbientComplementMap R K (n + 1) f hf 0
  change HomologicalComplex.homologyMap F (q + 1) = 0
  apply (cancel_epi (C.homologyπ (q + 1))).1
  rw [HomologicalComplex.homologyπ_naturality, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change D.homologyπ (q + 1)
    (HomologicalComplex.cyclesMap F (q + 1) z) = 0
  have hz : tensorAmbientStandardCechTotalDifferential R K (n + 1) 0 (q + 1)
      (C.iCycles (q + 1) z) = 0 := by
    calc
      tensorAmbientStandardCechTotalDifferential R K (n + 1) 0 (q + 1)
          (C.iCycles (q + 1) z) =
          C.d (q + 1) ((q + 1) + 1) (C.iCycles (q + 1) z) :=
        (ConcreteCategory.congr_hom
          (tensorAmbientStandardCechTotalComplex_d R K (n + 1) 0 (q + 1))
          (C.iCycles (q + 1) z)).symm
      _ = 0 :=
        ConcreteCategory.congr_hom
          (C.iCycles_d (q + 1) ((q + 1) + 1)) z
  obtain ⟨χ, hχ⟩ := ambientStandardCechGeneric_restriction_boundary R K n f hf hd q
    (C.iCycles (q + 1) z) hz
  have hcycle : HomologicalComplex.cyclesMap F (q + 1) z =
      D.toCycles q (q + 1) χ := by
    apply (ModuleCat.mono_iff_injective (D.iCycles (q + 1))).mp inferInstance
    calc
      D.iCycles (q + 1) (HomologicalComplex.cyclesMap F (q + 1) z) =
          F.f (q + 1) (C.iCycles (q + 1) z) :=
        ConcreteCategory.congr_hom
          (HomologicalComplex.cyclesMap_i F (q + 1)) z
      _ = tensorAmbientStandardCechTotalToComplement R K (n + 1) f hf 0 (q + 1)
          (C.iCycles (q + 1) z) := rfl
      _ = standardCechTotalDifferential R K (n + 1) f hf 0 q χ := hχ.symm
      _ = D.d q (q + 1) χ :=
        (ConcreteCategory.congr_hom
          (standardCechTotalComplex_d R K (n + 1) f hf 0 q) χ).symm
      _ = D.iCycles (q + 1) (D.toCycles q (q + 1) χ) :=
        (ConcreteCategory.congr_hom (D.toCycles_i q (q + 1)) χ).symm
  rw [hcycle]
  exact ConcreteCategory.congr_hom (D.toCycles_comp_homologyπ q (q + 1)) χ

/-- Pullback to the generic complement vanishes in every positive degree. -/
theorem projective_restriction_succ_eq_zero
    (R K : Type) [CommRing R] [Field K] [Algebra R K] [CharZero K]
    [IsDomain R] [IsFractionRing R K]
    (n : Nat) {d : Nat} (f : Coordinates R (n + 1))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (q : Nat) :
    deRhamPullback
      (pY := toBase K (n + 1))
      (pX := complementToBase K (n + 1) (MvPolynomial.map (algebraMap R K) f))
      (complementOpen K (n + 1) (MvPolynomial.map (algebraMap R K) f)).ι
      rfl (q + 1) = 0 := by
  have h : ModuleCat.ofHom (deRhamPullback
      (pY := toBase K (n + 1))
      (pX := complementToBase K (n + 1) (MvPolynomial.map (algebraMap R K) f))
      (complementOpen K (n + 1) (MvPolynomial.map (algebraMap R K) f)).ι
      rfl (q + 1)) = 0 := by
    apply (cancel_epi (PsiP R K (n + 1) (q + 1)).hom).1
    rw [← legacyTensorComparison_square R K (n + 1) f hf hd (q + 1),
      tensorAmbientComplementMap_homology_succ_eq_zero R K n f hf hd q,
      zero_comp, comp_zero]
  exact congrArg
    (fun u : ModuleCat.of K (HdR (toBase K (n + 1)) (q + 1)) ⟶
      ModuleCat.of K (HdR
        (complementToBase K (n + 1) (MvPolynomial.map (algebraMap R K) f)) (q + 1)) =>
      u.hom) h

/-- Middle-degree pullback to the generic complement of a smooth Witt-ring divisor vanishes. -/
theorem projective_middle_restriction
    (p : Nat) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (n : Nat) (hn : 1 ≤ n) (d : Nat) (hd : 2 ≤ d)
    (f : Coordinates (WittVector p k) n) (hf : f.IsHomogeneous d)
    [AlgebraicGeometry.Smooth (divisorToBase (WittVector p k) n f hf)] :
    deRhamPullback
      (pY := toBase (FractionRing (WittVector p k)) n)
      (pX := complementToBase (FractionRing (WittVector p k)) n
        (MvPolynomial.map
          (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f))
      (complementOpen (FractionRing (WittVector p k)) n
        (MvPolynomial.map
          (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f)).ι
      rfl n = 0 := by
  let : CharZero (FractionRing (WittVector p k)) :=
    Projective.wittFractionField_charZero
      (p := p) (k := k) (FractionRing (WittVector p k))
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ n =>
      exact projective_restriction_succ_eq_zero
        (WittVector p k) (FractionRing (WittVector p k)) n f hf
        (lt_of_lt_of_le (by decide : 0 < 2) hd) n

end Projective.GeometricCohomology
