import PoleReduction.DifferentialForms.JacobianIdeal
import PoleReduction.DifferentialForms.WittChartReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Integral chart reduction from projective smoothness

This module connects the scheme-theoretic smoothness results in the original
project to the integral Koszul and chart-reduction continuation. The residue
Jacobian hypothesis is proved from smoothness when the degree is prime to p.
The resulting identities remain in the explicitly defined exact-wedge quotient;
no global de Rham comparison or sharp denominator bound is asserted here.
-/

noncomputable section
open MvPolynomial AlgebraicGeometry

namespace Projective.Hypersurface

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
  {n d : ℕ}

omit [PerfectRing K p] in
/-- Smoothness of the actual projective divisor supplies positive coordinate
powers in the residue Jacobian ideal, provided p does not divide the degree. -/
theorem witt_coordinate_powers_of_smooth
    (f : Coordinates (WittVector p K) n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase (WittVector p K) n f hf)] (hd : ¬p ∣ d)
    (i : Fin (n + 1)) :
    ∃ e : ℕ, 0 < e ∧ X i ^ e ∈ jacobianIdeal K n (map WittVector.constantCoeff f) := by
  exact coordinate_powers_mem_jacobian_of_smooth (WittVector p K) n f hf h0
    (L := AlgebraicClosure K) WittVector.constantCoeff
    ((CharP.cast_eq_zero_iff (AlgebraicClosure K) p d).not.mpr hd) i

/-- The numerator map has a fixed integral linear right inverse above the
Jacobian cutoff, with residue-field containment now derived from smoothness. -/
theorem witt_homogeneousSplitting_of_smooth
    (f : Coordinates (WittVector p K) n) (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (divisorToBase (WittVector p K) n f hf)] (hd : ¬p ∣ d)
    (m : ℕ) (hm : (n + 1) * (d - 2) < m) :
    Nonempty (Koszul.HomogeneousSplitting
      (fun i => pderiv i f) (d - 1) (fun _ => hf.pderiv) m) := by
  apply Koszul.witt_homogeneousSplitting_nonempty f hf _ m hm
  intro i
  obtain ⟨e, _, he⟩ := witt_coordinate_powers_of_smooth f hf h0 hd i
  exact ⟨e, he⟩

end Projective.Hypersurface

namespace Projective.DifferentialForms

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
  {n d m : ℕ}

set_option maxHeartbeats 1600000 in
-- Elaborating the concrete localizations and their scalar towers exceeds the default limit.
/-- One integral splitting works for every numerator and every actual
dehomogenized localization. The pole-index factor need not be a unit. -/
theorem witt_splitting_reduces_all_charts_of_smooth
    (f : Hypersurface.Coordinates (WittVector p K) (n + 1))
    (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (Hypersurface.divisorToBase (WittVector p K) (n + 1) f hf)]
    (hd : ¬p ∣ d) (hcut : (n + 2) * (d - 2) < m) :
    ∃ s : Koszul.HomogeneousSplitting
        (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m,
      (∀ b : Koszul.coefficientSpace (WittVector p K) (Fin (n + 2)) (m : ℤ),
        (s.reductionOperator b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
          ((m : ℤ) - (d : ℤ))) ∧
      ∀ (i : Fin (n + 2))
        (b : Koszul.coefficientSpace (WittVector p K) (Fin (n + 2)) (m : ℤ))
        (l : ℕ), m + (n + 2) = (l + 1) * d →
        let A := Localization.Away (dehomogenize (WittVector p K) i f)
        let u := IsLocalization.Away.invSelf (S := A) (dehomogenize (WittVector p K) i f)
        l • (exactDifferentialSpan (WittVector p K) A n).mkQ
            (poleForm (WittVector p K) A u (dehomogenize (WittVector p K) i b.val) (l + 1)) =
          (exactDifferentialSpan (WittVector p K) A n).mkQ
            (poleForm (WittVector p K) A u
              (dehomogenize (WittVector p K) i (s.reductionOperator b)) l) := by
  have hdpos : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    exact hd (by simp [this])
  obtain ⟨s⟩ := Hypersurface.witt_homogeneousSplitting_of_smooth f hf h0 hd m hcut
  refine ⟨s, ?_, ?_⟩
  · intro b
    have h := s.reductionOperator_homogeneous b
    convert h using 1
    omega
  · intro i b l hm
    exact dehomogenized_splitting_pole_reduction (WittVector p K)
      (Localization.Away (dehomogenize (WittVector p K) i f))
      i f hdpos hf s b l hm _
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)

/-- Projective smoothness and a prime-to-p degree yield an integral lower-pole
numerator on any receiving chart algebra where the chart equation is a unit. -/
theorem witt_dehomogenized_reduction_of_smooth
    (A : Type*) [CommRing A] [Algebra (WittVector p K) A]
    [Algebra (MvPolynomial (Fin (n + 1)) (WittVector p K)) A]
    [IsScalarTower (WittVector p K) (MvPolynomial (Fin (n + 1)) (WittVector p K)) A]
    (i : Fin (n + 2)) (f : Hypersurface.Coordinates (WittVector p K) (n + 1))
    (hf : f.IsHomogeneous d) (h0 : f ≠ 0)
    [Smooth (Hypersurface.divisorToBase (WittVector p K) (n + 1) f hf)]
    (hd : ¬p ∣ d)
    (b : MvPolynomial (Fin (n + 2)) (WittVector p K)) (hb : b.IsHomogeneous m)
    (hcut : (n + 2) * (d - 2) < m)
    (l : ℕ) (hm : m + (n + 2) = (l + 1) * d)
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) (WittVector p K)) A
      (dehomogenize (WittVector p K) i f) = 1) :
    ∃ b' : MvPolynomial (Fin (n + 2)) (WittVector p K),
      b'.IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ) ((m : ℤ) - (d : ℤ)) ∧
      l • (exactDifferentialSpan (WittVector p K) A n).mkQ
          (poleForm (WittVector p K) A u (dehomogenize (WittVector p K) i b) (l + 1)) =
        (exactDifferentialSpan (WittVector p K) A n).mkQ
          (poleForm (WittVector p K) A u (dehomogenize (WittVector p K) i b') l) := by
  have hdpos : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    exact hd (by simp [this])
  apply witt_dehomogenized_reduction A i f hdpos hf _ b hb hcut l hm u hu
  intro j
  obtain ⟨e, _, he⟩ := Hypersurface.witt_coordinate_powers_of_smooth f hf h0 hd j
  exact ⟨e, he⟩

end Projective.DifferentialForms
