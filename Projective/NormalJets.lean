import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Compatible sections of finite normal jets

If the quotient `A / I` is formally smooth over `R`, it admits compatible
`R`-algebra sections into all `A / I^(s+1)`. Each successive transition is
surjective with square-zero kernel. The sections are constructed recursively
by formal smoothness; compatibility is a conclusion of the construction.

The ideal need not be principal, and neither a characteristic hypothesis nor
a nonzerodivisor hypothesis is used in this module. Compatibility is along
the jet truncation maps; no compatibility between different charts is asserted.
-/

noncomputable section

namespace Projective.NormalJets

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- The jet of order `s` along `I`, before any element of `I` is inverted. -/
abbrev Jet (A : Type*) [CommRing A] (I : Ideal A) (s : ℕ) := A ⧸ I ^ (s + 1)

/-- Reduction from a higher jet to a lower jet. -/
def truncate (I : Ideal A) {s t : ℕ} (h : s ≤ t) : Jet A I t →ₐ[R] Jet A I s :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))

/-- The successive transition from order `s+1` to order `s`. -/
def transition (I : Ideal A) (s : ℕ) : Jet A I (s + 1) →ₐ[R] Jet A I s :=
  truncate R I (Nat.le_succ s)

/-- Reduction of a finite jet to the original quotient `A / I`. -/
def reduction (I : Ideal A) (s : ℕ) : Jet A I s →ₐ[R] A ⧸ I :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_self (Nat.succ_ne_zero s))

@[simp]
theorem truncate_mk (I : Ideal A) {s t : ℕ} (h : s ≤ t) (a : A) :
    truncate R I h (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

@[simp]
theorem transition_mk (I : Ideal A) (s : ℕ) (a : A) :
    transition R I s (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

@[simp]
theorem reduction_mk (I : Ideal A) (s : ℕ) (a : A) :
    reduction R I s (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk I a := rfl

theorem truncate_surjective (I : Ideal A) {s t : ℕ} (h : s ≤ t) :
    Function.Surjective (truncate R I h) :=
  Ideal.Quotient.factor_surjective
    (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))

theorem transition_surjective (I : Ideal A) (s : ℕ) :
    Function.Surjective (transition R I s) := truncate_surjective R I _

@[simp]
theorem truncate_refl (I : Ideal A) (s : ℕ) :
    truncate R I (le_refl s) = AlgHom.id R (Jet A I s) := by
  exact Ideal.Quotient.factorₐ_refl _

@[simp]
theorem truncate_comp (I : Ideal A) {s t u : ℕ} (hst : s ≤ t) (htu : t ≤ u) :
    (truncate R I hst).comp (truncate R I htu) = truncate R I (hst.trans htu) := by
  exact Ideal.Quotient.factorₐ_comp R _ _

@[simp]
theorem reduction_comp_truncate (I : Ideal A) {s t : ℕ} (h : s ≤ t) :
    (reduction R I s).comp (truncate R I h) = reduction R I t := by
  exact Ideal.Quotient.factorₐ_comp R _ _

@[simp]
theorem reduction_comp_transition (I : Ideal A) (s : ℕ) :
    (reduction R I s).comp (transition R I s) = reduction R I (s + 1) :=
  reduction_comp_truncate R I _

/-- The kernel at each successive jet transition has square zero. -/
theorem transition_ker_square (I : Ideal A) (s : ℕ) :
    RingHom.ker (transition R I s : Jet A I (s + 1) →+* Jet A I s) ^ 2 = ⊥ := by
  change RingHom.ker (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (Nat.add_le_add_right (Nat.le_succ s) 1))) ^ 2 = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact Ideal.pow_le_pow_right (by omega)

theorem transition_ker_isNilpotent (I : Ideal A) (s : ℕ) :
    IsNilpotent (RingHom.ker (transition R I s : Jet A I (s + 1) →+* Jet A I s)) :=
  ⟨2, transition_ker_square R I s⟩

/-- The order-zero section is the canonical identification `A / I = A / I^1`. -/
def initialSection (I : Ideal A) : A ⧸ I →ₐ[R] Jet A I 0 :=
  Ideal.Quotient.factorₐ R (by simp)

@[simp]
theorem reduction_comp_initialSection (I : Ideal A) :
    (reduction R I 0).comp (initialSection R I) = AlgHom.id R (A ⧸ I) := by
  rw [reduction, initialSection, Ideal.Quotient.factorₐ_comp]
  exact Ideal.Quotient.factorₐ_refl _

variable (I : Ideal A) [Algebra.FormallySmooth R (A ⧸ I)]

/-- Compatible sections, chosen one jet order at a time by formal smoothness. -/
def sections : (s : ℕ) → A ⧸ I →ₐ[R] Jet A I s
  | 0 => initialSection R I
  | s + 1 => Algebra.FormallySmooth.liftOfSurjective (sections s) (transition R I s)
      (transition_surjective R I s) (transition_ker_isNilpotent R I s)

@[simp]
theorem transition_comp_sections (s : ℕ) :
    (transition R I s).comp (sections R I (s + 1)) = sections R I s := by
  exact Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _

@[simp]
theorem reduction_comp_sections (s : ℕ) :
    (reduction R I s).comp (sections R I s) = AlgHom.id R (A ⧸ I) := by
  induction s with
  | zero => exact reduction_comp_initialSection R I
  | succ s hs =>
    rw [← reduction_comp_transition R I s, AlgHom.comp_assoc,
      transition_comp_sections, hs]

@[simp]
theorem truncate_comp_sections {s t : ℕ} (h : s ≤ t) :
    (truncate R I h).comp (sections R I t) = sections R I s := by
  induction t, h using Nat.le_induction with
  | base => rw [truncate_refl, AlgHom.id_comp]
  | succ t h ih =>
    rw [← truncate_comp R I h (Nat.le_succ t), AlgHom.comp_assoc]
    change (truncate R I h).comp
      ((transition R I t).comp (sections R I (t + 1))) = _
    rw [transition_comp_sections, ih]

theorem sections_injective (s : ℕ) : Function.Injective (sections R I s) := by
  have h : Function.LeftInverse (reduction R I s) (sections R I s) := fun b =>
    AlgHom.congr_fun (reduction_comp_sections R I s) b
  exact h.injective

/-- Formal smoothness supplies one system, compatible at all finite orders. -/
theorem exists_compatible_sections :
    ∃ σ : (s : ℕ) → A ⧸ I →ₐ[R] Jet A I s,
      (∀ s, (reduction R I s).comp (σ s) = AlgHom.id R (A ⧸ I)) ∧
      (∀ s, (transition R I s).comp (σ (s + 1)) = σ s) :=
  ⟨sections R I, reduction_comp_sections R I, transition_comp_sections R I⟩

end Projective.NormalJets
