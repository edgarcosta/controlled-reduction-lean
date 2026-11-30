import PoleReduction.DifferentialForms.IntegralJacobianReduction
import PoleReduction.DifferentialForms.PolynomialPoleReduction
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # Integral Jacobian reduction over Witt vectors -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- The Witt reduction map has the required principal kernel. -/
theorem witt_constantCoeff_eq_zero_iff_dvd (r : WittVector p k) :
    WittVector.constantCoeff r = 0 ↔ (p : WittVector p k) ∣ r := by
  change r ∈ RingHom.ker WittVector.constantCoeff ↔ _
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton]

theorem witt_p_mem_jacobson :
    (p : WittVector p k) ∈ Ideal.jacobson (⊥ : Ideal (WittVector p k)) := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact (WittVector.irreducible p).not_isUnit

/-- A residue-field coordinate-power certificate yields an integral homogeneous
Jacobian decomposition over the Witt vectors. -/
theorem witt_homogeneous_jacobian_decomposition {n D : ℕ}
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j =>
      pderiv j (map WittVector.constantCoeff f)))
    (b : MvPolynomial (Fin n) (WittVector p k)) (m : ℕ) (hb : b.IsHomogeneous m)
    (hm : n * (D - 2) < m) :
    ∃ a : Fin n → MvPolynomial (Fin n) (WittVector p k),
      (∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ)
        ((m : ℤ) - ((D - 1 : ℕ) : ℤ))) ∧
      ∑ i, a i * pderiv i f = b :=
  integral_homogeneous_jacobian_decomposition (R := WittVector p k) (K := k)
    WittVector.constantCoeff (WittVector.constantCoeff_surjective p) (p : WittVector p k)
    (fun r => witt_constantCoeff_eq_zero_iff_dvd r)
    (witt_p_mem_jacobson (p := p) (k := k)) f hf hpowers b m hb hm

end Projective.Koszul

namespace Projective.DifferentialForms

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {A : Type*} [CommRing A] [Algebra (WittVector p k) A] {n D : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) (WittVector p k)) A]
  [IsScalarTower (WittVector p k) (MvPolynomial (Fin (n + 1)) (WittVector p k)) A]

/-- The localized one-step identity has an integral lower-pole numerator.
Only the displayed pole-index factor remains; no denominator was used to
construct the numerator coefficients. -/
theorem witt_homogeneous_localized_reduction
    (f : MvPolynomial (Fin (n + 1)) (WittVector p k)) [IsLocalization.Away f A]
    (hD : 1 ≤ D) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j =>
      pderiv j (map WittVector.constantCoeff f)))
    (b : MvPolynomial (Fin (n + 1)) (WittVector p k)) (m : ℕ) (hb : b.IsHomogeneous m)
    (hm : (n + 1) * (D - 2) < m) (l : ℕ) :
    ∃ b' : MvPolynomial (Fin (n + 1)) (WittVector p k),
      b'.IsWeightedHomogeneous (1 : Fin (n + 1) → ℤ) ((m : ℤ) - (D : ℤ)) ∧
      l • (exactDifferentialSpan (WittVector p k) A n).mkQ
          (poleForm (WittVector p k) A (IsLocalization.Away.invSelf (S := A) f) b (l + 1)) =
        (exactDifferentialSpan (WittVector p k) A n).mkQ
          (poleForm (WittVector p k) A (IsLocalization.Away.invSelf (S := A) f) b' l) := by
  obtain ⟨a, ha, hsum⟩ := Koszul.witt_homogeneous_jacobian_decomposition f hf hpowers b m hb hm
  refine ⟨numeratorDivergence (WittVector p k) a, ?_,
    localized_polynomial_pole_reduction (WittVector p k) A f b a hsum l⟩
  have h := numeratorDivergence_homogeneous (WittVector p k) a
    ((m : ℤ) - ((D - 1 : ℕ) : ℤ)) ha
  convert h using 1
  omega

end Projective.DifferentialForms
