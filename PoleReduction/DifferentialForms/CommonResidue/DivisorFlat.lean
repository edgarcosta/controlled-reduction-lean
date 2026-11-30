import PoleReduction.DifferentialForms.CommonResidue.LogChartData
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Free

/-! # The logarithmic cotangent module of a divisor smooth over its boundary ring

Let `S = R[Y_i : i in I]` act on `C`, with `C` formally smooth over `S`, and take the
boundary equations `y_i = image of Y_i`. The first fundamental sequence
`0 -> C (x)_S Omega_(S/R) -> Omega_(C/R) -> Omega_(C/S) -> 0` is split exact, and
replacing `dY_i` by `dlog y_i` identifies `LogCotangent R C y` with
`(I ->0 C) x Omega_(C/S)`, a projective `C`-module.

For chart data `D`, `C = P/(t)` is finitely presented, hence smooth and flat over
`S`, and flat over `R`. These are the inputs of `divForms_flat` and
`isSMulRegular_divisor_boundary`.
-/

noncomputable section
open MvPolynomial
universe u

namespace Projective.CommonResidue

open KaehlerDifferential
open scoped TensorProduct

/-- Coordinates containing the boundary differentials make the log module a projective retract. -/
private theorem projective_logCotangent_of_coordinates
    {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    {I : Type*} (y : I → C) {P : Type*}
    [AddCommGroup P] [Module C P] [Module.Projective C P]
    (e : Ω[C⁄R] ≃ₗ[C] ((I →₀ C) × P))
    (he : ∀ i, e (D R C (y i)) = (Finsupp.single i 1, 0)) :
    Module.Projective C (LogCotangent R C y) := by
  classical
  let ell : (I →₀ C) →ₗ[C] LogCotangent R C y :=
    Finsupp.linearCombination C (LogCotangent.dlog R C y)
  let mult : (I →₀ C) →ₗ[C] (I →₀ C) :=
    Finsupp.linearCombination C (fun i => Finsupp.single i (y i))
  let left : (I →₀ C) →ₗ[C] Ω[C⁄R] :=
    e.symm.toLinearMap.comp (LinearMap.inl C (I →₀ C) P)
  let right : P →ₗ[C] Ω[C⁄R] :=
    e.symm.toLinearMap.comp (LinearMap.inr C (I →₀ C) P)
  have hleft (i : I) : left (Finsupp.single i 1) = D R C (y i) := by
    apply e.injective
    change e (e.symm (Finsupp.single i 1, 0)) = e (D R C (y i))
    rw [e.apply_symm_apply, he i]
  have hleft' (i : I) (c : C) :
      left (Finsupp.single i c) = c • D R C (y i) := by
    calc
      left (Finsupp.single i c) = left (c • Finsupp.single i (1 : C)) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = c • D R C (y i) := by rw [map_smul, hleft i]
  have hell : ell.comp mult = (LogCotangent.ofKaehler R C y).comp left := by
    apply Finsupp.lhom_ext
    intro i c
    change ell (mult (Finsupp.single i c)) =
      LogCotangent.ofKaehler R C y (left (Finsupp.single i c))
    rw [hleft' i c]
    simp only [mult, ell, Finsupp.linearCombination_single, map_smul,
      LogCotangent.relation, LogCotangent.d_apply]
  have hdecomp (w : Ω[C⁄R]) : left ((e w).1) + right ((e w).2) = w := by
    change e.symm ((e w).1, 0) + e.symm (0, (e w).2) = w
    rw [← map_add]
    have hw : ((e w).1, (0 : P)) + (0, (e w).2) = e w := by
      apply Prod.ext
      · exact add_zero _
      · exact zero_add _
    rw [hw]
    exact e.symm_apply_apply w
  let f : Ω[C⁄R] →ₗ[C] ((I →₀ C) × P) :=
    ((mult.comp (LinearMap.fst C (I →₀ C) P)).prod
      (LinearMap.snd C (I →₀ C) P)).comp e.toLinearMap
  have hrel (i : I) :
      y i • (Finsupp.single i (1 : C), (0 : P)) = f (D R C (y i)) := by
    change (y i • Finsupp.single i (1 : C), y i • (0 : P)) =
      (mult ((e (D R C (y i))).1), (e (D R C (y i))).2)
    rw [he i]
    apply Prod.ext
    · change y i • Finsupp.single i (1 : C) = mult (Finsupp.single i 1)
      simp only [mult, Finsupp.linearCombination_single, one_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    · exact smul_zero _
  let phi : LogCotangent R C y →ₗ[C] ((I →₀ C) × P) :=
    LogCotangent.liftLinear f (fun i => (Finsupp.single i 1, 0)) hrel
  let psi : ((I →₀ C) × P) →ₗ[C] LogCotangent R C y :=
    ell.coprod ((LogCotangent.ofKaehler R C y).comp right)
  have hsplit : psi.comp phi = LinearMap.id := by
    apply LogCotangent.linearMap_ext
    · intro w
      simp only [LinearMap.comp_apply, LinearMap.id_apply, phi,
        LogCotangent.liftLinear_ofKaehler]
      change ell (mult ((e w).1)) +
        LogCotangent.ofKaehler R C y (right ((e w).2)) =
          LogCotangent.ofKaehler R C y w
      have hpoint : ell (mult ((e w).1)) =
          LogCotangent.ofKaehler R C y (left ((e w).1)) :=
        congrArg (fun k : (I →₀ C) →ₗ[C] LogCotangent R C y => k ((e w).1)) hell
      rw [hpoint, ← map_add, hdecomp w]
    · intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, phi,
        LogCotangent.liftLinear_dlog]
      change ell (Finsupp.single i 1) + LogCotangent.ofKaehler R C y (right 0) =
        LogCotangent.dlog R C y i
      simp only [ell, Finsupp.linearCombination_single, one_smul, map_zero, add_zero]
  exact Module.Projective.of_split phi psi hsplit

/-- A divisor formally smooth over the polynomial ring in its boundary equations has a
projective logarithmic cotangent module. -/
theorem logCotangent_projective_of_formallySmooth {R C : Type*} [CommRing R] [CommRing C]
    [Algebra R C] {I : Type*} [Algebra (MvPolynomial I R) C]
    [IsScalarTower R (MvPolynomial I R) C] [Algebra.FormallySmooth (MvPolynomial I R) C] :
    Module.Projective C (LogCotangent R C (fun i => algebraMap (MvPolynomial I R) C (X i))) := by
  classical
  let S := MvPolynomial I R
  have : Module.Projective C Ω[C⁄S] := inferInstance
  have : Subsingleton (Algebra.H1Cotangent S C) := inferInstance
  let iota : C ⊗[S] Ω[S⁄R] →ₗ[C] Ω[C⁄R] :=
    KaehlerDifferential.mapBaseChange R S C
  let pi : Ω[C⁄R] →ₗ[C] Ω[C⁄S] := KaehlerDifferential.map R S C C
  have hiota : Function.Injective iota := by
    intro x z hxz
    have hzero : iota (x - z) = 0 := by
      rw [map_sub, hxz, sub_self]
    obtain ⟨a, ha⟩ :=
      (Algebra.H1Cotangent.exact_δ_mapBaseChange R S C (x - z)).mp hzero
    apply sub_eq_zero.mp
    calc
      x - z = Algebra.H1Cotangent.δ R S C a := ha.symm
      _ = 0 := by rw [Subsingleton.elim a 0, map_zero]
  let b : C ⊗[S] Ω[S⁄R] ≃ₗ[C] (I →₀ C) :=
    (Algebra.TensorProduct.basis C (KaehlerDifferential.mvPolynomialBasis R I)).repr
  have hb (i : I) (c : C) :
      b.symm (Finsupp.single i c) = c ⊗ₜ[S] D R S (X i) := by
    change (Algebra.TensorProduct.basis C
      (KaehlerDifferential.mvPolynomialBasis R I)).repr.symm _ = _
    rw [Algebra.TensorProduct.basis_repr_symm_apply,
      KaehlerDifferential.mvPolynomialBasis_repr_symm_single, one_smul]
  let a : (I →₀ C) →ₗ[C] Ω[C⁄R] := iota.comp b.symm.toLinearMap
  have ha_injective : Function.Injective a := by
    intro x z hxz
    apply b.symm.injective
    exact hiota hxz
  have ha_single (i : I) (c : C) :
      a (Finsupp.single i c) = c • D R C (algebraMap S C (X i)) := by
    change iota (b.symm (Finsupp.single i c)) = _
    rw [hb]
    change KaehlerDifferential.mapBaseChange R S C (c ⊗ₜ[S] D R S (X i)) = _
    rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  have hex : Function.Exact a pi := by
    intro w
    constructor
    · intro hw
      obtain ⟨v, hv⟩ := (KaehlerDifferential.exact_mapBaseChange_map R S C w).mp hw
      refine ⟨b v, ?_⟩
      change iota (b.symm (b v)) = w
      rw [b.symm_apply_apply]
      exact hv
    · rintro ⟨v, rfl⟩
      exact (KaehlerDifferential.exact_mapBaseChange_map R S C (a v)).mpr
        ⟨b.symm v, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property pi
    (LinearMap.id : Ω[C⁄S] →ₗ[C] Ω[C⁄S])
    (KaehlerDifferential.map_surjective R S C)
  obtain ⟨e, ha, _⟩ := hex.splitSurjectiveEquiv ha_injective ⟨s, hs⟩
  apply projective_logCotangent_of_coordinates
    (fun i : I => algebraMap S C (X i)) e
  intro i
  have hai : a (Finsupp.single i 1) = D R C (algebraMap S C (X i)) := by
    rw [ha_single, one_smul]
  rw [← hai]
  rw [ha]
  exact e.apply_symm_apply (Finsupp.single i 1, 0)

namespace LogChartData

variable {R : Type u} [CommRing R] (D : LogChartData R)

/-- The logarithmic cotangent module of the divisor of a chart is projective. -/
theorem divisor_logCotangent_projective :
    Module.Projective (D.P ⧸ Ideal.span {D.t})
      (LogCotangent R (D.P ⧸ Ideal.span {D.t})
        (fun i => algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i))) := by
  have : Module.Projective (D.P ⧸ Ideal.span {D.t})
      (LogCotangent R (D.P ⧸ Ideal.span {D.t})
        (fun i : D.I =>
          algebraMap (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) (X i))) :=
    logCotangent_projective_of_formallySmooth
  have hy :
      (fun i : D.I =>
        algebraMap (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) (X i)) =
      (fun i => algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i)) := by
    funext i
    calc
      algebraMap (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) (X i) =
          algebraMap D.P (D.P ⧸ Ideal.span {D.t})
            (algebraMap (MvPolynomial D.I R) D.P (X i)) :=
        IsScalarTower.algebraMap_apply
          (MvPolynomial D.I R) D.P (D.P ⧸ Ideal.span {D.t}) (X i)
      _ = algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i) :=
        congrArg (algebraMap D.P (D.P ⧸ Ideal.span {D.t})) (D.hyS i)
  exact Module.Projective.of_equiv
    (LogCotangent.boundaryEquiv R (D.P ⧸ Ideal.span {D.t})
      (fun i : D.I =>
        algebraMap (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) (X i)) hy)

/-- The divisor of a chart is flat over the polynomial ring in the boundary equations:
it is finitely presented and formally smooth over it. -/
theorem divisor_flat_boundary :
    Module.Flat (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) := by
  have : Algebra.FinitePresentation R (MvPolynomial D.σ R) :=
    Algebra.FinitePresentation.mvPolynomial R R D.σ
  have : Algebra.FinitePresentation (MvPolynomial D.σ R) D.P :=
    IsLocalization.Away.finitePresentation D.f
  have : Algebra.FinitePresentation R D.P :=
    Algebra.FinitePresentation.trans R (MvPolynomial D.σ R) D.P
  have : Algebra.FinitePresentation R (D.P ⧸ Ideal.span {D.t}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton D.t)
  have : Algebra.FinitePresentation (MvPolynomial D.I R)
      (D.P ⧸ Ideal.span {D.t}) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation
      R (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t})
  have : Algebra.Smooth (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) := {}
  exact Algebra.Smooth.flat (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t})

/-- The divisor of a chart is flat over `R`. -/
theorem divisor_flat : Module.Flat R (D.P ⧸ Ideal.span {D.t}) := by
  have : Module.Flat (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t}) :=
    D.divisor_flat_boundary
  exact Module.Flat.trans R (MvPolynomial D.I R) (D.P ⧸ Ideal.span {D.t})

end LogChartData

end Projective.CommonResidue
