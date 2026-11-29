import PoleReduction.DifferentialForms.EulerChartReduction

/-! # Pole reduction in the dehomogenized polynomial chart

Dehomogenization is an actual algebra homomorphism. The target identity lives
in exterior powers of the differentials of an algebra over the chart ring,
and in particular in the localization of that ring away from the chart equation.
-/

noncomputable section
open scoped BigOperators
open KaehlerDifferential MvPolynomial

namespace Projective.DifferentialForms

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Set x_i = 1 and rename the remaining variables in their existing order. -/
def dehomogenize (i : Fin (n + 2)) :
    MvPolynomial (Fin (n + 2)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  aeval (i.insertNth 1 (fun j => X j))

theorem dehomogenize_X_self (i : Fin (n + 2)) : dehomogenize R i (X i) = 1 := by
  simp [dehomogenize]

theorem dehomogenize_X_succAbove (i : Fin (n + 2)) (j : Fin (n + 1)) :
    dehomogenize R i (X (i.succAbove j)) = X j := by
  simp [dehomogenize]

variable (A : Type*) [CommRing A] [Algebra R A]
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

/-- The actual affine chart identity obtained by setting one coordinate to 1. -/
theorem dehomogenized_pole_reduction
    (i : Fin (n + 2)) (f b : MvPolynomial (Fin (n + 2)) R)
    (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ j, a j * pderiv j f = b) (k : ℕ)
    (ha : ∀ j, (a j).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)))
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) R) A
      (dehomogenize R i f) = 1) :
    k • (exactDifferentialSpan R A n).mkQ
        (poleForm R A u (dehomogenize R i b) (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (poleForm R A u (dehomogenize R i (numeratorDivergence R a)) k) := by
  let P := MvPolynomial (Fin (n + 2)) R
  let Q := MvPolynomial (Fin (n + 1)) R
  let g : P →ₐ[R] A := (IsScalarTower.toAlgHom R Q A).comp (dehomogenize R i)
  let : Algebra P A := g.toRingHom.toAlgebra
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have hcoord : polynomialCoordinates R A i = 1 := by
    change algebraMap Q A (dehomogenize R i (X i)) = 1
    rw [dehomogenize_X_self, map_one]
  have hform (c : P) (l : ℕ) : chartPoleForm R A i u c l =
      poleForm R A u (dehomogenize R i c) l := by
    unfold chartPoleForm poleForm volumeForm
    congr 2
    funext j
    change D R A (algebraMap Q A (dehomogenize R i (X (i.succAbove j)))) = _
    rw [dehomogenize_X_succAbove]
  have h := chart_pole_reduction R A f b d hf a hsum k ha u hu i hcoord
  simpa only [hform] using h

/-- Pole reduction in the localization of the dehomogenized chart ring. -/
theorem dehomogenized_localized_pole_reduction
    (i : Fin (n + 2)) (f b : MvPolynomial (Fin (n + 2)) R)
    [IsLocalization.Away (dehomogenize R i f) A]
    (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin (n + 2) → MvPolynomial (Fin (n + 2)) R)
    (hsum : ∑ j, a j * pderiv j f = b) (k : ℕ)
    (ha : ∀ j, (a j).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
      ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ))) :
    k • (exactDifferentialSpan R A n).mkQ
        (poleForm R A (IsLocalization.Away.invSelf (S := A) (dehomogenize R i f))
          (dehomogenize R i b) (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (poleForm R A (IsLocalization.Away.invSelf (S := A) (dehomogenize R i f))
          (dehomogenize R i (numeratorDivergence R a)) k) :=
  dehomogenized_pole_reduction R A i f b d hf a hsum k ha _
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)

/-- The fixed integral numerator operator realizes reduction on every chart. -/
theorem dehomogenized_splitting_pole_reduction {d m : ℕ}
    (i : Fin (n + 2)) (f : MvPolynomial (Fin (n + 2)) R)
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s : Koszul.HomogeneousSplitting (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d)
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) R) A
      (dehomogenize R i f) = 1) :
    k • (exactDifferentialSpan R A n).mkQ
        (poleForm R A u (dehomogenize R i b.val) (k + 1)) =
      (exactDifferentialSpan R A n).mkQ
        (poleForm R A u (dehomogenize R i (s.reductionOperator b)) k) := by
  have hdeg : (m : ℤ) - ((d - 1 : ℕ) : ℤ) =
      (k : ℤ) * (d : ℤ) - (n + 1 : ℕ) := by
    have hm' : (m : ℤ) + ((n : ℤ) + 2) = ((k : ℤ) + 1) * (d : ℤ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub hd]
    push_cast
    nlinarith only [hm']
  have ha (j : Fin (n + 2)) :
      (s.coefficient j b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((k : ℤ) * (d : ℤ) - (n + 1 : ℕ)) := by
    have hj : (s.coefficient j b).IsWeightedHomogeneous (1 : Fin (n + 2) → ℤ)
        ((m : ℤ) - ((d - 1 : ℕ) : ℤ)) := (s.sectionMap b j).property
    simpa only [hdeg] using hj
  simpa only [Koszul.HomogeneousSplitting.reductionOperator_apply, numeratorDivergence] using
    dehomogenized_pole_reduction R A i f b.val d hf
      (fun j => s.coefficient j b) (s.equation b) k ha u hu

/-- The reduced chart class is independent of the integral splitting. -/
theorem dehomogenized_splitting_class_independent {d m : ℕ}
    (i : Fin (n + 2)) (f : MvPolynomial (Fin (n + 2)) R)
    (hd : 1 ≤ d) (hf : f.IsHomogeneous d)
    (s t : Koszul.HomogeneousSplitting
      (fun j => pderiv j f) (d - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 2)) (m : ℤ))
    (k : ℕ) (hm : m + (n + 2) = (k + 1) * d)
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) R) A
      (dehomogenize R i f) = 1) :
    (exactDifferentialSpan R A n).mkQ
        (poleForm R A u (dehomogenize R i (s.reductionOperator b)) k) =
      (exactDifferentialSpan R A n).mkQ
        (poleForm R A u (dehomogenize R i (t.reductionOperator b)) k) :=
  (dehomogenized_splitting_pole_reduction R A i f hd hf s b k hm u hu).symm.trans
    (dehomogenized_splitting_pole_reduction R A i f hd hf t b k hm u hu)

end Projective.DifferentialForms
