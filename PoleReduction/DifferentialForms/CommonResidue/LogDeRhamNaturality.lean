import PoleReduction.DifferentialForms.CommonResidue.LogDeRham

/-! # Functoriality of the logarithmic exterior derivative

The generator formula makes logarithmic differentiation compatible with
restriction and extension of the coefficient ring. The source and target
may use different polynomial coordinate presentations.
-/

noncomputable section

open scoped BigOperators TensorProduct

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
  classical
  let b := (logCoordinateBasis R A y f e hy).exteriorPower q
  rw [← b.sum_repr w, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨v, hv⟩ := logExteriorBasis_is_weightedLogWedge R A y f e hy q s
  rw [show b s = _ from hv]
  simp only [weightedLogWedge, one_smul]
  change logFormMap R A y V (q + 1)
    (logExteriorDerivative R A y f e hy q (weightedLogWedge R A y q (b.repr w s) v)) =
    logExteriorDerivative R V (fun i => algebraMap A V (y i)) g eV hyV q
      (logFormMap R A y V q (weightedLogWedge R A y q (b.repr w s) v))
  rw [logExteriorDerivative_generator, logFormMap_weightedLogWedge,
    logFormMap_weightedLogWedge, logExteriorDerivative_generator, map_one]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

end Projective.CommonResidue

namespace Projective.CommonResidue

variable (R S A V : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing V]
  [Algebra R S] [Algebra R A] [Algebra R V] [Algebra S V] [Algebra A V]
  [IsScalarTower R S V] [IsScalarTower R A V]
  {I : Type*} (y : I → A) [Algebra.IsPushout R S A V]

/-- Pullback of logarithmic forms when the coefficient ring changes. -/
def logRelativeFormMap (q : ℕ) : LogForms R A y q →ₗ[A]
    LogForms S V (fun i => algebraMap A V (y i)) q :=
  ((logBaseChangeEquiv R S A V y q).toLinearMap.restrictScalars A).comp
    (TensorProduct.mk A V (LogForms R A y q) 1)

@[simp] theorem logRelativeFormMap_ιMulti (q : ℕ) (v : Fin q → LogCotangent R A y) :
    logRelativeFormMap R S A V y q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti V q (fun i => logCotangentScalarMap R S A V y (v i)) :=
  (logBaseChangeEquiv_tmul_ιMulti R S A V y q 1 v).trans (one_smul _ _)

omit [Algebra.IsPushout R S A V] in
@[simp] theorem logCotangentScalarMap_generator (v : Sum A I) :
    logCotangentScalarMap R S A V y (logDifferentialGenerator R A y v) =
      logDifferentialGenerator S V (fun i => algebraMap A V (y i))
        (v.map (algebraMap A V) id) := by
  cases v with
  | inl a => exact logCotangentScalarMap_d R S A V y a
  | inr i => exact logCotangentScalarMap_dlog R S A V y i

@[simp] theorem logRelativeFormMap_weightedLogWedge (q : ℕ) (a : A)
    (v : Fin q → Sum A I) :
    logRelativeFormMap R S A V y q (weightedLogWedge R A y q a v) =
      weightedLogWedge S V (fun i => algebraMap A V (y i)) q (algebraMap A V a)
        (fun j => (v j).map (algebraMap A V) id) := by
  simp only [weightedLogWedge, map_smul, logRelativeFormMap_ιMulti,
    Function.comp_apply, logCotangentScalarMap_generator, algebraMap_smul]
  rfl

/-- Constants from the new coefficient ring act on the comparison as scalars. -/
@[simp] theorem logBaseChangeEquiv_scalar_tmul (q : ℕ) (c : S) (w : LogForms R A y q) :
    logBaseChangeEquiv R S A V y q ((algebraMap S V c) ⊗ₜ[A] w) =
      c • logRelativeFormMap R S A V y q w := by
  have hc : (algebraMap S V c) ⊗ₜ[A] w =
      (algebraMap S V c) • ((1 : V) ⊗ₜ[A] w) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hc, map_smul, algebraMap_smul]
  rfl

variable {σ τ : Type*} [Finite I] [Fintype σ] [LinearOrder σ]
  [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ S) V] [IsScalarTower S (MvPolynomial τ S) V]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ S) [IsLocalization.Away g V]
  (e : I ↪ σ) (eV : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))
  (hyV : ∀ i, algebraMap A V (y i) =
    algebraMap (MvPolynomial τ S) V (MvPolynomial.X (eV i)))

/-- Pullback to the new coefficient ring commutes with logarithmic differentiation. -/
theorem logRelativeFormMap_exteriorDerivative (q : ℕ) (w : LogForms R A y q) :
    logRelativeFormMap R S A V y (q + 1) (logExteriorDerivative R A y f e hy q w) =
      logExteriorDerivative S V (fun i => algebraMap A V (y i)) g eV hyV q
        (logRelativeFormMap R S A V y q w) := by
  classical
  let b := (logCoordinateBasis R A y f e hy).exteriorPower q
  rw [← b.sum_repr w, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨v, hv⟩ := logExteriorBasis_is_weightedLogWedge R A y f e hy q s
  rw [show b s = _ from hv]
  simp only [weightedLogWedge, one_smul]
  change logRelativeFormMap R S A V y (q + 1)
    (logExteriorDerivative R A y f e hy q (weightedLogWedge R A y q (b.repr w s) v)) =
    logExteriorDerivative S V (fun i => algebraMap A V (y i)) g eV hyV q
      (logRelativeFormMap R S A V y q (weightedLogWedge R A y q (b.repr w s) v))
  rw [logExteriorDerivative_generator, logRelativeFormMap_weightedLogWedge,
    logRelativeFormMap_weightedLogWedge, logExteriorDerivative_generator, map_one]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

/-- The base change comparison intertwines the differentials on pure scalar tensors. -/
theorem logBaseChangeEquiv_exteriorDerivative (q : ℕ) (c : S) (w : LogForms R A y q) :
    logBaseChangeEquiv R S A V y (q + 1)
        ((algebraMap S V c) ⊗ₜ[A] logExteriorDerivative R A y f e hy q w) =
      logExteriorDerivative S V (fun i => algebraMap A V (y i)) g eV hyV q
        (logBaseChangeEquiv R S A V y q ((algebraMap S V c) ⊗ₜ[A] w)) := by
  rw [logBaseChangeEquiv_scalar_tmul, logBaseChangeEquiv_scalar_tmul, map_smul,
    logRelativeFormMap_exteriorDerivative R S A V y f g e eV hy hyV]

end Projective.CommonResidue
