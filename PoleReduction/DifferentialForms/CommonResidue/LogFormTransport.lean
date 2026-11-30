import PoleReduction.DifferentialForms.CommonResidue.LogDeRhamNaturality

/-! # Pullback with an explicit algebra homomorphism

An algebra homomorphism sends each boundary equation to its image.
In particular an algebra equivalence transports logarithmic forms to
the corresponding boundary equations on its target.
-/

noncomputable section

namespace Projective.CommonResidue

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Type*} (y : I → A)

/-- Pullback of logarithmic forms, with the algebra homomorphism explicit. -/
def logFormMapOfHom (h : A →ₐ[R] B) (q : ℕ) :
    LogForms R A y q →ₗ[R] LogForms R B (fun i => h (y i)) q := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact (logFormMap R A y B q).restrictScalars R

/-- Pullback carries the scalar coefficient through the supplied homomorphism. -/
theorem logFormMapOfHom_smul (h : A →ₐ[R] B) (q : ℕ) (a : A) (w : LogForms R A y q) :
    logFormMapOfHom R A B y h q (a • w) = h a • logFormMapOfHom R A B y h q w := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact (logFormMap R A y B q).map_smul a w

/-- Ordinary and logarithmic generators are transported to the image boundary. -/
theorem logFormMapOfHom_weightedLogWedge (h : A →ₐ[R] B) (q : ℕ) (a : A)
    (v : Fin q → Sum A I) :
    logFormMapOfHom R A B y h q (weightedLogWedge R A y q a v) =
      weightedLogWedge R B (fun i => h (y i)) q (h a)
        (fun j => (v j).map h id) := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact logFormMap_weightedLogWedge R A y B q a v

variable {σ τ : Type*} [Finite I] [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]
  [Algebra (MvPolynomial τ R) B] [IsScalarTower R (MvPolynomial τ R) B]
  (f : MvPolynomial σ R) [IsLocalization.Away f A]
  (g : MvPolynomial τ R) [IsLocalization.Away g B]
  (e : I ↪ σ) (eB : I ↪ τ)
  (hy : ∀ i, y i = algebraMap (MvPolynomial σ R) A (MvPolynomial.X (e i)))

/-- Pullback commutes with the logarithmic exterior derivative on the transported boundary. -/
theorem logFormMapOfHom_exteriorDerivative (h : A →ₐ[R] B)
    (hyB : ∀ i, h (y i) = algebraMap (MvPolynomial τ R) B (MvPolynomial.X (eB i)))
    (q : ℕ) (w : LogForms R A y q) :
    logFormMapOfHom R A B y h (q + 1) (logExteriorDerivative R A y f e hy q w) =
      logExteriorDerivative R B (fun i => h (y i)) g eB hyB q
        (logFormMapOfHom R A B y h q w) := by
  let : Algebra A B := h.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (h.commutes r).symm)
  exact logFormMap_exteriorDerivative R A y f e hy B g eB hyB q w

end Projective.CommonResidue
