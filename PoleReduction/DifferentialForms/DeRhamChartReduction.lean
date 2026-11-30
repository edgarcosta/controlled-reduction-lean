import PoleReduction.DifferentialForms.LocalizedDeRhamNaturality
import PoleReduction.DifferentialForms.SmoothWittReduction

/-! # Integral chart reduction in actual top de Rham cohomology -/

noncomputable section
open MvPolynomial AlgebraicGeometry

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {n d m : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

/-- A fixed integral splitting realizes the pole step in the cohomology of the
actual chart de Rham complex. -/
theorem dehomogenized_splitting_deRham_reduction
    (i : Fin (n + 2)) (f : MvPolynomial (Fin (n + 2)) R)
    [IsLocalization.Away (dehomogenize R i f) A]
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d) :
    let u := IsLocalization.Away.invSelf (S := A) (dehomogenize R i f)
    k • topDeRhamClass R A (dehomogenize R i f) n (by simp)
        (poleForm R A u (dehomogenize R i b.val) (k + 1)) =
      topDeRhamClass R A (dehomogenize R i f) n (by simp)
        (poleForm R A u (dehomogenize R i (s.reductionOperator b)) k) := by
  have h := dehomogenized_splitting_pole_reduction R A i f hd hf s b k hm
    (IsLocalization.Away.invSelf (S := A) (dehomogenize R i f))
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
  simpa only [topDeRhamClass, LinearMap.comp_apply, LinearEquiv.coe_coe, map_nsmul] using
    congrArg (topDeRhamIso R A (dehomogenize R i f) n (by simp)).symm.toLinearEquiv h

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 1600000 in
-- Concrete chart localizations introduce several nested coefficient-ring scalar towers.
/-- Smoothness supplies one integral operator whose reduction identity holds
in top de Rham cohomology on every chart and for every numerator. -/
theorem witt_splitting_reduces_all_charts_in_deRham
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
        (k : ℕ), m + (n + 2) = (k + 1) * d →
        let g := dehomogenize (WittVector p K) i f
        let A := Localization.Away g
        let u := IsLocalization.Away.invSelf (S := A) g
        k • topDeRhamClass (WittVector p K) A g n (by simp)
            (poleForm (WittVector p K) A u (dehomogenize (WittVector p K) i b.val) (k + 1)) =
          topDeRhamClass (WittVector p K) A g n (by simp)
            (poleForm (WittVector p K) A u
              (dehomogenize (WittVector p K) i (s.reductionOperator b)) k) := by
  obtain ⟨s, hs, _⟩ := witt_splitting_reduces_all_charts_of_smooth f hf h0 hd hcut
  refine ⟨s, hs, ?_⟩
  intro i b k hm
  have hdpos : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    exact hd (by simp [this])
  exact dehomogenized_splitting_deRham_reduction (WittVector p K)
    (Localization.Away (dehomogenize (WittVector p K) i f)) i f hdpos hf s b k hm

end Projective.DifferentialForms
