import PoleReduction.DifferentialForms.CommonResidue.LogCotangent

/-! # A basis of logarithmic differentials on a coordinate chart

When boundary equations are part of a differential coordinate basis, the
presentation replaces their ordinary differentials by logarithmic symbols.
This gives a basis without any regularity assumption on the equations.
-/

noncomputable section

open KaehlerDifferential

namespace Projective.CommonResidue

variable {R A I σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (y : I → A) (b : Module.Basis σ A Ω[A⁄R]) (e : I ↪ σ)

/-- The factor relating an ordinary coordinate differential to a logarithmic basis vector. -/
def logBasisFactor (j : σ) : A := by
  classical
  exact if h : j ∈ Set.range e then y h.choose else 1

/-- Boundary coordinates use logarithmic symbols; the remaining coordinates use ordinary forms. -/
def logBasisVector (j : σ) : LogCotangent R A y := by
  classical
  exact if h : j ∈ Set.range e then LogCotangent.dlog R A y h.choose
    else LogCotangent.ofKaehler R A y (b j)

@[simp] theorem logBasisFactor_boundary (i : I) : logBasisFactor y e (e i) = y i := by
  have h : e i ∈ Set.range e := ⟨i, rfl⟩
  rw [logBasisFactor, dite_eq_left h, e.injective h.choose_spec]

@[simp] theorem logBasisVector_boundary (i : I) :
    logBasisVector y b e (e i) = LogCotangent.dlog R A y i := by
  have h : e i ∈ Set.range e := ⟨i, rfl⟩
  rw [logBasisVector, dite_eq_left h, e.injective h.choose_spec]

@[simp] theorem logBasisFactor_complement (j : σ) (h : j ∉ Set.range e) :
    logBasisFactor y e j = 1 := by
  classical
  exact dite_eq_right h

@[simp] theorem logBasisVector_complement (j : σ) (h : j ∉ Set.range e) :
    logBasisVector y b e j = LogCotangent.ofKaehler R A y (b j) := by
  classical
  exact dite_eq_right h

variable (x : σ → A) (hb : ∀ j, b j = D R A (x j)) (hy : ∀ i, y i = x (e i))

include hb hy in
private theorem boundary_differential (i : I) : D R A (y i) = b (e i) := by
  rw [hy i, hb]

/-- Coordinates on the logarithmic cotangent presentation. -/
def logRepr : LogCotangent R A y →ₗ[A] (σ →₀ A) :=
  LogCotangent.liftLinear
    (b.constr A (fun j => logBasisFactor y e j • Finsupp.single j 1))
    (fun i => Finsupp.single (e i) 1) (by
      intro i
      rw [boundary_differential y b e x hb hy, Module.Basis.constr_basis,
        logBasisFactor_boundary])

@[simp] theorem logRepr_dlog (i : I) :
    logRepr y b e x hb hy (LogCotangent.dlog R A y i) = Finsupp.single (e i) 1 := by
  simp [logRepr]

@[simp] theorem logRepr_ofKaehler_basis (j : σ) :
    logRepr y b e x hb hy (LogCotangent.ofKaehler R A y (b j)) =
      logBasisFactor y e j • Finsupp.single j 1 := by
  simp [logRepr]

include hb hy in
theorem ofKaehler_basis (j : σ) :
    LogCotangent.ofKaehler R A y (b j) = logBasisFactor y e j • logBasisVector y b e j := by
  classical
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [logBasisFactor_boundary, logBasisVector_boundary, LogCotangent.relation,
      LogCotangent.d_apply, boundary_differential y b e x hb hy]
  · simp [h]

/-- Logarithmic coordinates give a linear equivalence with the free coordinate module. -/
def logReprEquiv : LogCotangent R A y ≃ₗ[A] (σ →₀ A) := by
  classical
  let f := logRepr y b e x hb hy
  let g := Finsupp.linearCombination A (logBasisVector y b e)
  have hfg : f.comp g = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro j a
    suffices h : f (logBasisVector y b e j) = Finsupp.single j 1 by
      simp [g, h, Finsupp.smul_single]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [f]
    · simp [f, hj]
  have hgf : g.comp f = LinearMap.id := by
    apply LogCotangent.linearMap_ext
    · have he : (g.comp f).comp (LogCotangent.ofKaehler R A y) =
          LogCotangent.ofKaehler R A y := by
        apply b.ext
        intro j
        simp only [LinearMap.comp_apply, f, logRepr_ofKaehler_basis, map_smul]
        simp only [g, Finsupp.linearCombination_single, one_smul]
        exact (ofKaehler_basis y b e x hb hy j).symm
      exact LinearMap.congr_fun he
    · intro i
      simp [f, g]
  exact LinearEquiv.ofLinearMap f g hfg hgf

/-- The logarithmic coordinate basis, with the same indices as the ordinary coordinate basis. -/
def logBasis : Module.Basis σ A (LogCotangent R A y) :=
  Module.Basis.ofRepr (logReprEquiv y b e x hb hy)

@[simp] theorem logBasis_apply (j : σ) :
    logBasis y b e x hb hy j = logBasisVector y b e j := by
  simp [logBasis, logReprEquiv]

@[simp] theorem logBasis_boundary (i : I) :
    logBasis y b e x hb hy (e i) = LogCotangent.dlog R A y i := by
  simp

@[simp] theorem logBasis_complement (j : σ) (h : j ∉ Set.range e) :
    logBasis y b e x hb hy j = LogCotangent.ofKaehler R A y (b j) := by
  simp [h]

end Projective.CommonResidue
