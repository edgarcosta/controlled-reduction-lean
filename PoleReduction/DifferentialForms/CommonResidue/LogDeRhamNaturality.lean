import PoleReduction.DifferentialForms.CommonResidue.LogDeRham

/-! # Functoriality of the logarithmic exterior derivative

The generator formula makes logarithmic differentiation compatible with
restriction along an algebra map. The source and target
may use different polynomial coordinate presentations.
-/

noncomputable section

namespace Projective.CommonResidue

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {I σ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  (y : I → A)
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (e : I ↪ σ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

variable (V : Type*) [CommRing V] [Algebra R V] [Algebra A V] [IsScalarTower R A V]
  {τ : Type*} [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial τ R) V] [IsScalarTower R (MvPolynomial τ R) V]
  (g : MvPolynomial τ R) [IsLocalization.Away g V]
  (eV : I ↪ τ)
  (hyV : ∀ i, algebraMap A V (y i) =
    algebraMap (MvPolynomial τ R) V (MvPolynomial.X (eV i)))

/-- Logarithmic differentiation commutes with restriction, in particular along localizations. -/
theorem logFormMap_exteriorDerivative (q : ℕ) (w : LogForms R A y q) :
    logFormMap R A y V (q + 1) (logExteriorDerivative R A y f e hy q w) =
      logExteriorDerivative R V (fun i => algebraMap A V (y i)) g eV hyV q
        (logFormMap R A y V q w) := by
  induction w using logForms_induction R A y q with
  | hz => simp
  | ha w z hw hz => simp only [map_add, hw, hz]
  | hv a v =>
    rw [logExteriorDerivative_generator, logFormMap_weightedLogWedge,
      logFormMap_weightedLogWedge, logExteriorDerivative_generator, map_one]
    congr 1
    exact Fin.comp_cons _ _ _

end Projective.CommonResidue
