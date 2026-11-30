import PoleReduction.DifferentialForms.CommonResidue.LogChartData
import PoleReduction.DifferentialForms.CommonResidue.TheoremLogCharts
import PoleReduction.DifferentialForms.CommonResidue.LogFormTransport
import PoleReduction.Projective.SmoothDivisorFormScalarExtension
import Mathlib.RingTheory.Flat.TorsionFree
import PoleReduction.DifferentialForms.CommonResidue.DivisorFlat

/-! # Divisor differentials and generic logarithmic forms

The residue sequence defines the divisor differential. Its compatibility with the
chart differential passes to the generic fiber, where residue anticommutes with
the differential. Flatness also gives injectivity into generic divisor forms.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxSynthPendingDepth 8

noncomputable section
open MvPolynomial
open scoped TensorProduct
universe u

namespace Projective.CommonResidue

namespace ChartBaseChange

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- A linear map carrying one submodule into another does so after base change. -/
theorem map_mem (p : Submodule R M) (s : Submodule R N) (f : M →ₗ[R] N)
    (hf : ∀ x, x ∈ p → f x ∈ s) (x : K ⊗[R] M) (hx : x ∈ p.baseChange K) :
    f.baseChange K x ∈ s.baseChange K := by
  have hle : p.baseChange K ≤ (s.baseChange K).comap (f.baseChange K) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    change f.baseChange K (1 ⊗ₜ[R] m) ∈ s.baseChange K
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hf m hm)
  exact hle hx

/-- Induction on a base-changed submodule, using its pure tensors. -/
theorem induction (p : Submodule R M) {P : p.baseChange K → Prop}
    (hzero : P 0)
    (htmul : ∀ (a : K) (m : p),
      P ⟨a ⊗ₜ[R] (m : M), Submodule.tmul_mem_baseChange_of_mem a m.property⟩)
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : p.baseChange K) : P x := by
  obtain ⟨z, rfl⟩ := Submodule.toBaseChange_surjective K p x
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using hzero
  | tmul a m => exact htmul a m
  | add z w hz hw => simpa only [map_add] using hadd _ _ hz hw

/-- Linear maps on a base-changed submodule are determined by pure tensors. -/
theorem ext (p : Submodule R M) {V : Type*} [AddCommGroup V] [Module K V]
    (f g : p.baseChange K →ₗ[K] V)
    (h : ∀ (a : K) (m : p),
      f ⟨a ⊗ₜ[R] (m : M), Submodule.tmul_mem_baseChange_of_mem a m.property⟩ =
        g ⟨a ⊗ₜ[R] (m : M), Submodule.tmul_mem_baseChange_of_mem a m.property⟩) :
    f = g := by
  apply LinearMap.ext
  intro x
  refine induction K p (P := fun x => f x = g x) ?_ h ?_ x
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

end ChartBaseChange

section BoundaryRegularity

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable {I σ : Type*} (y : I → A) [Fintype σ] [LinearOrder σ]
variable [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
variable (f : MvPolynomial σ R) [IsLocalization.Away f A]
variable (e : I ↪ σ)
variable (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

include f e hy in
/-- Boundary coordinates act regularly on a chart's logarithmic cotangent module. -/
theorem logCotangent_boundary_regular (i : I) :
    IsSMulRegular (LogCotangent R A y) (y i) := by
  let : Module.Free A (LogCotangent R A y) :=
    Module.Free.of_basis (logCoordinateBasis R A y f e hy)
  let : Module.Flat A (LogCotangent R A y) := Module.Flat.of_projective
  have hx : MvPolynomial.X (e i) ∈ nonZeroDivisors (MvPolynomial σ R) :=
    (MvPolynomial.isRegular_X (R := R) (n := e i)).mem_nonZeroDivisors
  have hy' : y i ∈ nonZeroDivisors A := by
    rw [hy i]
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) A hx
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors hy'

end BoundaryRegularity

end Projective.CommonResidue

namespace Projective.CommonResidue

section DifferentialHelpers

variable {B : Type*} [CommRing B] {M : Type*} [AddCommGroup M] [Module B M]

/-- Swapping the first two entries of an exterior product changes its sign. -/
private theorem iotaMulti_cons_swap (q : ℕ) (a b : M) (v : Fin q → M) :
    exteriorPower.ιMulti B (q + 1 + 1) (Fin.cons a (Fin.cons b v)) =
      -exteriorPower.ιMulti B (q + 1 + 1) (Fin.cons b (Fin.cons a v)) := by
  classical
  have h01 : (0 : Fin (q + 1 + 1)) ≠ 1 := by
    exact Fin.zero_ne_one
  have hv : (Fin.cons b (Fin.cons a v)) ∘ Equiv.swap 0 1 =
      Fin.cons a (Fin.cons b v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero,
        Fin.cons_one]
    · refine Fin.cases ?_ (fun j => ?_) j
      · change (Fin.cons b (Fin.cons a v) : Fin (q + 1 + 1) → M) (Equiv.swap 0 1 1) = b
        simp only [Equiv.swap_apply_right, Fin.cons_zero]
      · simp only [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _),
          Fin.cons_succ]
  simpa only [hv] using
    (exteriorPower.ιMulti B (q + 1 + 1)).map_swap
      (Fin.cons b (Fin.cons a v)) h01

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I : Type*} (y : I → A)

/-- Prepending a differential generator prepends its index to a weighted wedge. -/
theorem logWedgeLeft_weightedLogWedge (q : ℕ) (v : Sum A I) (a : A)
    (w : Fin q → Sum A I) :
    logWedgeLeft R A y q (logDifferentialGenerator R A y v)
        (weightedLogWedge R A y q a w) =
      weightedLogWedge R A y (q + 1) a (Fin.cons v w) := by
  simp only [weightedLogWedge, map_smul, logWedgeLeft_ιMulti, Fin.comp_cons]

variable [Finite I] {σ : Type*} [Fintype σ] [LinearOrder σ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A] (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

/-- Each differential generator satisfies the closed one-form Leibniz identity. -/
theorem logExteriorDerivative_wedge_generator (q : ℕ) (v : Sum A I)
    (w : LogForms R A y q) :
    logExteriorDerivative R A y f e hy (q + 1)
        (logWedgeLeft R A y q (logDifferentialGenerator R A y v) w) =
      -(logWedgeLeft R A y (q + 1) (logDifferentialGenerator R A y v)
        (logExteriorDerivative R A y f e hy q w)) := by
  apply logForms_induction R A y q (p := fun w =>
    logExteriorDerivative R A y f e hy (q + 1)
      (logWedgeLeft R A y q (logDifferentialGenerator R A y v) w) =
    -(logWedgeLeft R A y (q + 1) (logDifferentialGenerator R A y v)
      (logExteriorDerivative R A y f e hy q w))) ?_ ?_ ?_ w
  · simp only [map_zero, neg_zero]
  · intro w z hw hz
    simp only [map_add, hw, hz, neg_add]
  · intro a u
    rw [logWedgeLeft_weightedLogWedge, logExteriorDerivative_generator,
      logExteriorDerivative_generator, logWedgeLeft_weightedLogWedge]
    simp only [weightedLogWedge, one_smul, Fin.comp_cons]
    exact iotaMulti_cons_swap q (LogCotangent.d R A y a)
      (logDifferentialGenerator R A y v) (logDifferentialGenerator R A y ∘ u)

end DifferentialHelpers

end Projective.CommonResidue

/-! ## Part D: chart-local identities -/

namespace Projective.CommonResidue

namespace LogChartData

attribute [local irreducible] residueEquiv

variable {R : Type u} [CommRing R] (D : LogChartData R)

/-- Regular logarithmic forms on the chart. -/
abbrev RegForms (q : ℕ) := LogForms R D.P D.y q

/-- Logarithmic forms with arbitrary poles along the divisor. -/
abbrev IntForms (q : ℕ) := LogForms R D.A (fun i => algebraMap D.P D.A (D.y i)) q

/-- Logarithmic forms on the divisor. -/
abbrev DivForms (q : ℕ) := LogForms R (D.P ⧸ Ideal.span {D.t})
  (fun i => algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i)) q

/-- The differential of a logarithmic generator has the expected negative sign. -/
theorem dE_logWedge (q : ℕ) (w : D.RegForms q) :
    dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA (q + 1)
        (logWedge R D.P D.A D.y D.t q w) =
      logWedge R D.P D.A D.y D.t (q + 1) (-(dP R D.P D.y D.f D.e D.hy q w)) := by
  have hd : dP R D.P D.y D.f D.e D.hy (q + 1)
      (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w) =
      -(logWedgeLeft R D.P D.y (q + 1) (LogCotangent.d R D.P D.y D.t)
        (dP R D.P D.y D.f D.e D.hy q w)) :=
    logExteriorDerivative_wedge_generator R D.P D.y D.f D.e D.hy q (.inl D.t) w
  have hn : differentialNumerator R D.P D.y D.f D.e D.hy D.t (q + 1) 1
      (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w) =
      D.t • logWedgeLeft R D.P D.y (q + 1) (LogCotangent.d R D.P D.y D.t)
        (-(dP R D.P D.y D.f D.e D.hy q w)) := by
    simp only [differentialNumerator, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, hd, logWedgeLeft_self, one_smul, sub_zero,
      map_neg]
  change dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA (q + 1)
      (divide R D.P D.A D.y D.t (q + 1) 1
        (logWedgeLeft R D.P D.y q (LogCotangent.d R D.P D.y D.t) w)) =
      divide R D.P D.A D.y D.t (q + 1 + 1) 1
        (logWedgeLeft R D.P D.y (q + 1) (LogCotangent.d R D.P D.y D.t)
          (-(dP R D.P D.y D.f D.e D.hy q w)))
  rw [dE_divide R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA D.t, hn,
    divide_succ_mul]

/-- The differential modulo regular forms preserves the geometric logarithmic image:
`d(dt/t wedge w) = dt/t wedge (-dw)` modulo regular forms. -/
theorem quotientD_logGenerator (q : ℕ) (w : D.RegForms q) :
    quotientD R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1)
        (logGenerator R D.P D.A D.y D.t q w) =
      logGenerator R D.P D.A D.y D.t (q + 1) (-(dP R D.P D.y D.f D.e D.hy q w)) := by
  change quotientD R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1)
      (classOf R D.P D.A D.y (q + 1) (logWedge R D.P D.A D.y D.t q w)) =
      classOf R D.P D.A D.y (q + 1 + 1)
        (logWedge R D.P D.A D.y D.t (q + 1)
          (-(dP R D.P D.y D.f D.e D.hy q w)))
  rw [quotientD_classOf, D.dE_logWedge]

/-- The quotient differential preserves the image of logarithmic generators. -/
theorem quotientD_mem_range_logGenerator (q : ℕ)
    (x : LinearMap.range (logGenerator R D.P D.A D.y D.t q)) :
    quotientD R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1) x ∈
      LinearMap.range (logGenerator R D.P D.A D.y D.t (q + 1)) := by
  obtain ⟨w, hw⟩ := x.property
  rw [← hw, D.quotientD_logGenerator q w]
  exact ⟨_, rfl⟩

/-- The integral differential on divisor forms, transported through the residue
isomorphism: `dDiv (Res a) = -Res (d a)` on the geometric logarithmic image. -/
def dDiv (q : ℕ) : D.DivForms q →ₗ[R] D.DivForms (q + 1) :=
  -(((residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy (q + 1)).toLinearMap.comp
    (((quotientD R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1)).comp
      ((LinearMap.range (logGenerator R D.P D.A D.y D.t q)).subtype.restrictScalars R)).codRestrict
      ((LinearMap.range (logGenerator R D.P D.A D.y D.t (q + 1))).restrictScalars R)
      (D.quotientD_mem_range_logGenerator q))).comp
    (residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q).symm.toLinearMap)

/-- The divisor differential is the restriction of the chart differential:
`dDiv (w|_D) = (dw)|_D`. -/
theorem dDiv_logFormMap (q : ℕ) (w : D.RegForms q) :
    D.dDiv q (logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) q w) =
      logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) (q + 1)
        (dP R D.P D.y D.f D.e D.hy q w) := by
  have hr : (residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q).symm
      (logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) q w) =
      logGeneratorInRange R D.P D.A D.y D.t q w := by
    exact (residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q).symm_apply_eq.mpr
      (residue_generator R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q w).symm
  have hs :
      (⟨quotientD R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1)
          (logGenerator R D.P D.A D.y D.t q w),
        D.quotientD_mem_range_logGenerator q
          (logGeneratorInRange R D.P D.A D.y D.t q w)⟩ :
        LinearMap.range (logGenerator R D.P D.A D.y D.t (q + 1))) =
      logGeneratorInRange R D.P D.A D.y D.t (q + 1)
        (-(dP R D.P D.y D.f D.e D.hy q w)) := by
    apply Subtype.ext
    exact D.quotientD_logGenerator q w
  unfold dDiv
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hr]
  change -(residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy (q + 1))
      (⟨quotientD R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1)
          (logGenerator R D.P D.A D.y D.t q w),
        D.quotientD_mem_range_logGenerator q
          (logGeneratorInRange R D.P D.A D.y D.t q w)⟩ :
        LinearMap.range (logGenerator R D.P D.A D.y D.t (q + 1))) = _
  exact (congrArg (fun z =>
    -(residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy (q + 1)) z) hs).trans
      (by rw [residue_generator R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy];
          simp only [map_neg, neg_neg])

attribute [local irreducible] dDiv resL

/-- The quotient class of a regular form is zero. -/
theorem classOf_eq_zero_of_mem_regular (q : ℕ) (x : D.IntForms q)
    (hx : x ∈ LinearMap.range (reg R D.P D.A D.y q)) :
    classOf R D.P D.A D.y q x = 0 := by
  change x ∈ ((LinearMap.range (reg R D.P D.A D.y q)).mkQ).ker
  rw [Submodule.ker_mkQ]
  exact hx

/-- The integral exterior derivative preserves forms logarithmic along the divisor. -/
theorem dE_mem_L (q : ℕ) (x : D.IntForms q) (hx : x ∈ L R D.P D.A D.y D.t q) :
    dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q x ∈
      L R D.P D.A D.y D.t (q + 1) := by
  cases q with
  | zero =>
    obtain ⟨w, hw⟩ := hx
    have hreg : x ∈ LinearMap.range (reg R D.P D.A D.y 0) := by
      refine ⟨w, ?_⟩
      simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
    exact (show LinearMap.range (reg R D.P D.A D.y 1) ≤
        L R D.P D.A D.y D.t 1 from le_sup_left)
      (dE_mem_regular R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA 0 x hreg)
  | succ q =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, rfl⟩ := hb
    rw [map_add, D.dE_logWedge]
    apply Submodule.add_mem
    · exact (show LinearMap.range (reg R D.P D.A D.y (q + 1 + 1)) ≤
          L R D.P D.A D.y D.t (q + 1 + 1) from le_sup_left)
        (dE_mem_regular R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA (q + 1) a ha)
    · exact (show LinearMap.range (logWedge R D.P D.A D.y D.t (q + 1)) ≤
          L R D.P D.A D.y D.t (q + 1 + 1) from le_sup_right)
        ⟨-(dP R D.P D.y D.f D.e D.hy q w), rfl⟩

/-- A logarithmic class represented by a generator has the corresponding residue. -/
theorem resL_eq_logFormMap (q : ℕ) (x : L R D.P D.A D.y D.t (q + 1))
    (w : D.RegForms q)
    (hx : classOf R D.P D.A D.y (q + 1) x = logGenerator R D.P D.A D.y D.t q w) :
    resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q x =
      logFormMap R D.P D.y (D.P ⧸ Ideal.span {D.t}) q w := by
  have hc : logClass R D.P D.A D.y D.t q x =
      logGeneratorInRange R D.P D.A D.y D.t q w := Subtype.ext hx
  unfold resL
  change (residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q)
    (logClass R D.P D.A D.y D.t q x) = _
  exact (congrArg (residueEquiv R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q) hc).trans
    (residue_generator R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q w)

/-- The integral residue anticommutes with the exterior derivative. -/
theorem resL_dE (q : ℕ) (x : L R D.P D.A D.y D.t (q + 1)) :
    resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy (q + 1)
        ⟨dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA (q + 1) x,
          D.dE_mem_L (q + 1) x x.property⟩ =
      -D.dDiv q (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q x) := by
  unfold dDiv resL
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, neg_neg]
  congr 1

/-- The differential of an integral logarithmic function has zero residue. -/
theorem resL_dE_zero (x : L R D.P D.A D.y D.t 0) :
    resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy 0
        ⟨dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA 0 x,
          D.dE_mem_L 0 x x.property⟩ = 0 := by
  obtain ⟨w, hw⟩ := x.property
  have hx : (x : D.IntForms 0) ∈ LinearMap.range (reg R D.P D.A D.y 0) := by
    refine ⟨w, ?_⟩
    simpa only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] using hw
  have hc : classOf R D.P D.A D.y 1
      (dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA 0 x) =
      logGenerator R D.P D.A D.y D.t 0 0 := by
    rw [map_zero]
    exact D.classOf_eq_zero_of_mem_regular 1 _
      (dE_mem_regular R D.P D.A D.y D.f D.g D.e D.eA D.hy D.hyA 0 x hx)
  rw [D.resL_eq_logFormMap 0 _ 0 hc, map_zero]

/-- Boundary coordinates act regularly before inverting the divisor equation. -/
theorem isSMulRegular_regular_boundary (j : D.I) :
    IsSMulRegular (LogCotangent R D.P D.y) (D.y j) :=
  logCotangent_boundary_regular R D.P D.y D.f D.e D.hy j

/-- Inverting an already invertible equation does not add logarithmic forms. -/
theorem reg_surjective_of_isUnit (ht : IsUnit D.t) (q : ℕ) :
    Function.Surjective (reg R D.P D.A D.y q) := by
  let : IsLocalizedModule (Submonoid.powers D.t) (reg R D.P D.A D.y q) :=
    reg_isLocalizedModule R D.P D.A D.y D.t q
  intro x
  obtain ⟨⟨w, s⟩, hs⟩ :=
    IsLocalizedModule.surj (Submonoid.powers D.t) (reg R D.P D.A D.y q) x
  have hsunit : IsUnit (s : D.P) := by
    obtain ⟨n, hn⟩ := s.property
    rw [← hn]
    exact ht.pow n
  obtain ⟨v, hv⟩ := hsunit
  refine ⟨(↑(v⁻¹) : D.P) • w, ?_⟩
  rw [map_smul, ← hs]
  change (↑(v⁻¹) : D.P) • ((s : D.P) • x) = x
  rw [← hv, smul_smul, Units.inv_mul, one_smul]

variable (K : Type u) [Field K] [Algebra R K]

/-- The generic differential on divisor forms. -/
def dDivK (q : ℕ) : H R K D.P D.y D.t q →ₗ[K] H R K D.P D.y D.t (q + 1) :=
  (D.dDiv q).baseChange K

/-- The divisor differential commutes with extension to the generic fiber. -/
theorem divToK_dDiv (q : ℕ) (x : D.DivForms q) :
    divToK R K D.P D.y D.t (q + 1) (D.dDiv q x) = D.dDivK K q (divToK R K D.P D.y D.t q x) := by
  simp [divToK, dDivK]

/-- Divisor forms are flat over `R`. Formal smoothness over the boundary polynomial
ring makes the logarithmic cotangent module projective. -/
theorem divForms_flat (q : ℕ) : Module.Flat R (D.DivForms q) := by
  let C := D.P ⧸ Ideal.span {D.t}
  let yC : D.I → C := fun i => algebraMap D.P C (D.y i)
  let : Module.Projective C (LogCotangent R C yC) :=
    D.divisor_logCotangent_projective
  let : Module.Projective C (D.DivForms q) :=
    Projective.DifferentialForms.exteriorPower_projective C
      (LogCotangent R C yC) q
  let : Module.Flat C (D.DivForms q) := Module.Flat.of_projective
  let : Module.Flat R C := D.divisor_flat
  exact Module.Flat.trans R C (D.DivForms q)

/-- Integral divisor forms inject into their generic fiber. -/
theorem divToK_injective (hK : Function.Injective (algebraMap R K)) (q : ℕ) :
    Function.Injective (divToK R K D.P D.y D.t q) := by
  let : Module.Flat R (D.DivForms q) := D.divForms_flat q
  have h := Module.Flat.rTensor_preserves_injective_linearMap
    (M := D.DivForms q) (Algebra.linearMap R K) hK
  have h' := h.comp (TensorProduct.lid R (D.DivForms q)).symm.injective
  change Function.Injective
    (fun x : D.DivForms q => (1 : K) ⊗ₜ[R] x)
  convert h' using 1
  funext x
  simp only [Function.comp_apply, TensorProduct.lid_symm_apply,
    LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

/-- The boundary equations act injectively on the divisor's logarithmic cotangent
module. -/
theorem isSMulRegular_divisor_boundary (j : D.I) :
    IsSMulRegular (LogCotangent R (D.P ⧸ Ideal.span {D.t})
        (fun i => algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y i)))
      (algebraMap D.P (D.P ⧸ Ideal.span {D.t}) (D.y j)) := by
  let C := D.P ⧸ Ideal.span {D.t}
  let yC : D.I → C := fun i => algebraMap D.P C (D.y i)
  let : Module.Flat (MvPolynomial D.I R) C := D.divisor_flat_boundary
  let : Module.Projective C (LogCotangent R C yC) :=
    D.divisor_logCotangent_projective
  let : Module.Flat C (LogCotangent R C yC) := Module.Flat.of_projective
  have hx : IsSMulRegular (MvPolynomial D.I R) (MvPolynomial.X j) :=
    isLeftRegular_iff.mp (MvPolynomial.isRegular_X (R := R) (n := j)).left
  have hc : IsSMulRegular C
      (algebraMap (MvPolynomial D.I R) C (MvPolynomial.X j)) :=
    IsSMulRegular.of_flat (S := C) hx
  have hmap : algebraMap (MvPolynomial D.I R) C (MvPolynomial.X j) = yC j := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial D.I R) D.P C, D.hyS j]
  rw [hmap] at hc
  have hleft : IsLeftRegular (yC j) := isLeftRegular_iff.mpr hc
  have hregular : IsRegular (yC j) :=
    ⟨hleft, hleft.right_of_commute (Commute.all _)⟩
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors hregular.mem_nonZeroDivisors

/-- The boundary equations act injectively on the logarithmic cotangent module of the
localized chart, which is free over a localization of a polynomial ring. -/
theorem isSMulRegular_boundary (j : D.I) :
    IsSMulRegular (LogCotangent R D.A (fun i => algebraMap D.P D.A (D.y i)))
      (algebraMap D.P D.A (D.y j)) := by
  exact logCotangent_boundary_regular R D.A
    (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA j

/-- When the equation is a unit, the divisor is empty and carries no forms. -/
theorem subsingleton_H_of_isUnit (ht : IsUnit D.t) (q : ℕ) :
    Subsingleton (H R K D.P D.y D.t q) := by
  have htop : Ideal.span ({D.t} : Set D.P) = ⊤ :=
    Ideal.span_singleton_eq_top.mpr ht
  let : Subsingleton (D.P ⧸ Ideal.span {D.t}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  let : Subsingleton (D.DivForms q) :=
    Module.subsingleton (D.P ⧸ Ideal.span {D.t}) (D.DivForms q)
  change Subsingleton (K ⊗[R] D.DivForms q)
  infer_instance

variable [Module.Flat R K]

/-- The generic differential on the chart. -/
abbrev dK (q : ℕ) : EK R K D.P D.A D.y q →ₗ[K] EK R K D.P D.A D.y (q + 1) :=
  Projective.CommonResidue.dK R K D.P D.A D.y D.g D.eA D.hyA q

/-- The generic forms logarithmic along the divisor. -/
abbrev LK (q : ℕ) : Submodule K (EK R K D.P D.A D.y q) :=
  Projective.CommonResidue.LK R K D.P D.A D.y D.t q

/-- The generic residue. -/
abbrev resK (q : ℕ) : D.LK K (q + 1) →ₗ[K] H R K D.P D.y D.t q :=
  Projective.CommonResidue.resK R K D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q

attribute [local irreducible] Projective.CommonResidue.resK

/-- The generic residue on a pure tensor is the tensor of the integral residue. -/
theorem resK_tmul (q : ℕ) (a : K) (x : L R D.P D.A D.y D.t (q + 1)) :
    D.resK K q
        ⟨a ⊗ₜ[R] (x : D.IntForms (q + 1)),
          Submodule.tmul_mem_baseChange_of_mem a x.property⟩ =
      a ⊗ₜ[R] resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q x := by
  unfold LogChartData.resK Projective.CommonResidue.resK
  change ((resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q).baseChange K)
      ((Submodule.toBaseChange.toLinearEquiv K
        ((L R D.P D.A D.y D.t (q + 1)).restrictScalars R)).symm
          ⟨a ⊗ₜ[R] (x : D.IntForms (q + 1)), _⟩) = _
  exact (congrArg
    ((resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q).baseChange K)
    (Submodule.toBaseChange.toLinearEquiv_symm_apply K
      ((L R D.P D.A D.y D.t (q + 1)).restrictScalars R) a ⟨x.val, x.property⟩)).trans
    (LinearMap.baseChange_tmul _ a _)

/-- The generic chart differential squares to zero. -/
theorem dK_dK (q : ℕ) (x : EK R K D.P D.A D.y q) : D.dK K (q + 1) (D.dK K q x) = 0 := by
  have hd :
      (dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA (q + 1)).comp
        (dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q) = 0 := by
    apply LinearMap.ext
    intro w
    exact logExteriorDerivative_sq R D.A
      (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q w
  have hk := congrArg
    (fun f : D.IntForms q →ₗ[R] D.IntForms (q + 1 + 1) => f.baseChange K) hd
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at hk
  exact LinearMap.congr_fun hk x

/-- The generic differential preserves forms logarithmic along the divisor. -/
theorem dK_mem_LK (q : ℕ) (x : EK R K D.P D.A D.y q) (hx : x ∈ D.LK K q) :
    D.dK K q x ∈ D.LK K (q + 1) := by
  exact ChartBaseChange.map_mem K
    ((L R D.P D.A D.y D.t q).restrictScalars R)
    ((L R D.P D.A D.y D.t (q + 1)).restrictScalars R)
    (dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q)
    (D.dE_mem_L q) x hx

/-- The generic differential restricted to the logarithmic submodules. -/
def differentialOnLK (q : ℕ) : D.LK K q →ₗ[K] D.LK K (q + 1) :=
  ((D.dK K q).comp (D.LK K q).subtype).codRestrict (D.LK K (q + 1))
    (fun x => D.dK_mem_LK K q x x.property)

/-- The restricted generic differential acts on the form factor of a pure tensor. -/
theorem differentialOnLK_tmul (q : ℕ) (a : K) (x : L R D.P D.A D.y D.t q) :
    D.differentialOnLK K q
        ⟨a ⊗ₜ[R] (x : D.IntForms q),
          Submodule.tmul_mem_baseChange_of_mem a x.property⟩ =
      ⟨a ⊗ₜ[R]
          dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q x,
        Submodule.tmul_mem_baseChange_of_mem a (D.dE_mem_L q x x.property)⟩ := by
  apply Subtype.ext
  exact LinearMap.baseChange_tmul
    (dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q) a x

set_option maxHeartbeats 400000 in
-- Identifying the tensor images of logarithmic submodules exceeds the default budget.
private theorem resK_dK_tmul (q : ℕ) (a : K)
    (m : L R D.P D.A D.y D.t (q + 1)) :
    D.resK K (q + 1) (D.differentialOnLK K (q + 1)
      ⟨a ⊗ₜ[R] (m : D.IntForms (q + 1)),
        Submodule.tmul_mem_baseChange_of_mem a m.property⟩) =
      -D.dDivK K q (D.resK K q
        ⟨a ⊗ₜ[R] (m : D.IntForms (q + 1)),
          Submodule.tmul_mem_baseChange_of_mem a m.property⟩) := by
  rw [D.differentialOnLK_tmul K (q + 1) a m]
  have hleft := D.resK_tmul K (q + 1) a
    ⟨_, D.dE_mem_L (q + 1) m m.property⟩
  have hright := D.resK_tmul K q a m
  refine hleft.trans ?_
  calc
    _ = a ⊗ₜ[R] (-D.dDiv q
        (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q m)) :=
      congrArg (fun z : D.DivForms (q + 1) => a ⊗ₜ[R] z) (D.resL_dE q m)
    _ = -(a ⊗ₜ[R] D.dDiv q
        (resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q m)) :=
      TensorProduct.tmul_neg _ _
    _ = -D.dDivK K q (a ⊗ₜ[R]
        resL R D.P D.A D.y D.t D.hyS D.ht D.f D.e D.hy q m) := rfl
    _ = _ := congrArg (fun z : H R K D.P D.y D.t q => -D.dDivK K q z) hright.symm

/-- `Res d = -d Res`. -/
theorem resK_dK (q : ℕ) (x : D.LK K (q + 1)) :
    D.resK K (q + 1) ⟨D.dK K (q + 1) x, D.dK_mem_LK K (q + 1) x x.property⟩ =
      -D.dDivK K q (D.resK K q x) := by
  have heq : (D.resK K (q + 1)).comp (D.differentialOnLK K (q + 1)) =
      -((D.dDivK K q).comp (D.resK K q)) := by
    apply ChartBaseChange.ext K
      ((L R D.P D.A D.y D.t (q + 1)).restrictScalars R)
    intro a m
    exact D.resK_dK_tmul K q a ⟨m.val, m.property⟩
  exact LinearMap.congr_fun heq x

/-- A logarithmic function is regular along `D`, so its differential has no residue. -/
theorem resK_dK_zero (x : D.LK K 0) :
    D.resK K 0 ⟨D.dK K 0 x, D.dK_mem_LK K 0 x x.property⟩ = 0 := by
  have heq : (D.resK K 0).comp (D.differentialOnLK K 0) = 0 := by
    apply ChartBaseChange.ext K ((L R D.P D.A D.y D.t 0).restrictScalars R)
    intro a m
    change ↥(L R D.P D.A D.y D.t 0) at m
    change D.resK K 0
      (D.differentialOnLK K 0 ⟨a ⊗ₜ[R] (m : D.IntForms 0), _⟩) = 0
    rw [D.differentialOnLK_tmul K 0 a ⟨m.val, m.property⟩,
      D.resK_tmul K 0 a ⟨_, D.dE_mem_L 0 m m.property⟩, D.resL_dE_zero, TensorProduct.tmul_zero]
  exact LinearMap.congr_fun heq x

/-- When the equation is a unit, every generic form is logarithmic. -/
theorem mem_LK_of_isUnit (ht : IsUnit D.t) (q : ℕ) (x : EK R K D.P D.A D.y q) :
    x ∈ D.LK K q := by
  have hL : L R D.P D.A D.y D.t q = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨w, rfl⟩ := D.reg_surjective_of_isUnit ht q z
    cases q with
    | zero =>
      refine ⟨w, ?_⟩
      simp only [divide, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul]
    | succ q =>
      exact (show LinearMap.range (reg R D.P D.A D.y (q + 1)) ≤
          L R D.P D.A D.y D.t (q + 1) from le_sup_left) ⟨w, rfl⟩
  change x ∈ ((L R D.P D.A D.y D.t q).restrictScalars R).baseChange K
  rw [hL, Submodule.restrictScalars_top, Submodule.baseChange_top]
  exact Submodule.mem_top

end LogChartData

end Projective.CommonResidue


