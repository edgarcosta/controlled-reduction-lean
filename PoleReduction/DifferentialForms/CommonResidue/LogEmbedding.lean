import PoleReduction.DifferentialForms.CommonResidue.LogBasis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Logarithmic forms inside differentials of the boundary complement

Inverting the product of the boundary equations makes each logarithmic
symbol an ordinary differential divided by its equation. On a coordinate
chart the images form a basis over the localization. If the product is a
nonzerodivisor, this comparison is injective in every exterior degree.
-/

noncomputable section

open KaehlerDifferential
open scoped BigOperators TensorProduct

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I : Type*} [Fintype I] (y : I → A)
variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [IsLocalization.Away (∏ i, y i) B]

/-- Each boundary equation becomes a unit on the complement. -/
def boundaryUnit (i : I) : Bˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := B) (∏ i, y i)
    (Finset.dvd_prod_of_mem y (Finset.mem_univ i))).unit

@[simp] theorem boundaryUnit_val (i : I) :
    (boundaryUnit A y B i : B) = algebraMap A B (y i) := IsUnit.unit_spec _

/-- The intrinsic logarithmic cotangent map to the boundary complement. -/
def logEmbedding : LogCotangent R A y →ₗ[A] Ω[B⁄R] :=
  LogCotangent.liftLinear (KaehlerDifferential.map R R A B)
    (fun i => (↑(boundaryUnit A y B i)⁻¹ : B) • D R B (algebraMap A B (y i))) (by
      intro i
      rw [KaehlerDifferential.map_D, ← algebraMap_smul B, smul_smul,
        ← boundaryUnit_val A y B i, Units.mul_inv, one_smul])

@[simp] theorem logEmbedding_ofKaehler (w : Ω[A⁄R]) :
    logEmbedding R A y B (LogCotangent.ofKaehler R A y w) =
      KaehlerDifferential.map R R A B w := by
  simp [logEmbedding]

@[simp] theorem logEmbedding_dlog (i : I) :
    logEmbedding R A y B (LogCotangent.dlog R A y i) =
      (↑(boundaryUnit A y B i)⁻¹ : B) • D R B (algebraMap A B (y i)) := by
  simp [logEmbedding]

/-- The alternating wedge over the localization, viewed over the original ring. -/
def localizedWedge (q : ℕ) : Ω[B⁄R] [⋀^Fin q]→ₗ[A] (⋀[B]^q Ω[B⁄R]) where
  toMultilinearMap := (exteriorPower.ιMulti B q).toMultilinearMap.restrictScalars A
  map_eq_zero_of_eq' := (exteriorPower.ιMulti B q).map_eq_zero_of_eq

/-- The comparison on exterior powers, retaining linearity over the original ring. -/
def logFormsEmbedding (q : ℕ) : LogForms R A y q →ₗ[A] (⋀[B]^q Ω[B⁄R]) :=
  exteriorPower.alternatingMapLinearEquiv
    ((localizedWedge R A B q).compLinearMap (logEmbedding R A y B))

@[simp] theorem logFormsEmbedding_ιMulti (q : ℕ) (v : Fin q → LogCotangent R A y) :
    logFormsEmbedding R A y B q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti B q (fun i => logEmbedding R A y B (v i)) := by
  change ((exteriorPower.alternatingMapLinearEquiv
    ((localizedWedge R A B q).compLinearMap (logEmbedding R A y B)))
    (exteriorPower.ιMulti A q v)) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

variable {σ : Type*} (b : Module.Basis σ A Ω[A⁄R])

/-- Ordinary differential coordinates remain a basis after localization. -/
def localizedCotangentBasis : Module.Basis σ B Ω[B⁄R] := by
  letI : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := B) (.powers (∏ i, y i))
  exact (b.baseChange B).map (tensorKaehlerEquivOfFormallyEtale R A B)

@[simp] theorem localizedCotangentBasis_apply (j : σ) :
    localizedCotangentBasis R A y B b j = KaehlerDifferential.map R R A B (b j) := by
  simp [localizedCotangentBasis, Module.Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]

variable (e : I ↪ σ)

/-- The unit by which each ordinary coordinate is rescaled. -/
def localizedLogFactor (j : σ) : Bˣ := by
  classical
  exact if h : j ∈ Set.range e then boundaryUnit A y B h.choose else 1

@[simp] theorem localizedLogFactor_boundary (i : I) :
    localizedLogFactor A y B e (e i) = boundaryUnit A y B i := by
  have h : e i ∈ Set.range e := ⟨i, rfl⟩
  rw [localizedLogFactor, dite_eq_left h, e.injective h.choose_spec]

@[simp] theorem localizedLogFactor_complement (j : σ) (h : j ∉ Set.range e) :
    localizedLogFactor A y B e j = 1 := by
  classical
  exact dite_eq_right h

/-- The logarithmic coordinate basis on the boundary complement. -/
def localizedLogBasis : Module.Basis σ B Ω[B⁄R] :=
  (localizedCotangentBasis R A y B b).unitsSMul
    (fun j => (localizedLogFactor A y B e j)⁻¹)

variable (x : σ → A) (hb : ∀ j, b j = D R A (x j)) (hy : ∀ i, y i = x (e i))

include hb hy in
theorem logEmbedding_basis (j : σ) :
    logEmbedding R A y B (logBasis y b e x hb hy j) = localizedLogBasis R A y B b e j := by
  classical
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    simp [localizedLogBasis, Module.Basis.unitsSMul_apply, Units.smul_def, hb, hy]
  · simp [logBasis_complement y b e x hb hy j h, localizedLogBasis,
      Module.Basis.unitsSMul_apply, h]

/-- Regularity of the boundary product makes the coefficient map injective. -/
theorem boundaryLocalization_injective (h : (∏ i, y i) ∈ nonZeroDivisors A) :
    Function.Injective (algebraMap A B) :=
  IsLocalization.injective B (Submonoid.powers_le.mpr h)

include hb hy in
theorem logEmbedding_injective (h : (∏ i, y i) ∈ nonZeroDivisors A) :
    Function.Injective (logEmbedding R A y B) := by
  have hlin : LinearIndependent A (localizedLogBasis R A y B b e) :=
    LinearIndependent.restrict_scalars
      (by simpa only [Algebra.smul_def, mul_one] using boundaryLocalization_injective A y B h)
      (localizedLogBasis R A y B b e).linearIndependent
  have he : logEmbedding R A y B =
      (logBasis y b e x hb hy).constr A (localizedLogBasis R A y B b e) := by
    apply (logBasis y b e x hb hy).ext
    intro j
    rw [Module.Basis.constr_basis]
    exact logEmbedding_basis R A y B b e x hb hy j
  rw [he]
  exact Module.Basis.injective_constr_of_linearIndependent _ hlin

include hb hy in
theorem logFormsEmbedding_injective (h : (∏ i, y i) ∈ nonZeroDivisors A) (q : ℕ) :
    Function.Injective (logFormsEmbedding R A y B q) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let bs := (logBasis y b e x hb hy).exteriorPower q
  let bt := (localizedLogBasis R A y B b e).exteriorPower q
  have hlin : LinearIndependent A bt :=
    LinearIndependent.restrict_scalars
      (by simpa only [Algebra.smul_def, mul_one] using boundaryLocalization_injective A y B h)
      bt.linearIndependent
  have he : logFormsEmbedding R A y B q = bs.constr A bt := by
    apply bs.ext
    intro s
    rw [Module.Basis.constr_basis]
    simp only [bs, bt, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, logFormsEmbedding_ιMulti]
    congr 1
    funext i
    exact logEmbedding_basis R A y B b e x hb hy _
  rw [he]
  exact Module.Basis.injective_constr_of_linearIndependent _ hlin

end Projective.CommonResidue
