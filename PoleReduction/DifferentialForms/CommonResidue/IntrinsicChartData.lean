import PoleReduction.DifferentialForms.CommonResidue.LogarithmicStage

/-! Smooth boundary charts and their intrinsic logarithmic modules. -/

noncomputable section

namespace Projective.CommonResidue.GeometricSNC

structure SmoothLogChart (R : Type) [CommRing R] where
  P : Type
  [ringP : CommRing P]
  [algP : Algebra R P]
  I : Type
  [finiteI : Finite I]
  y : I -> P
  t : P
  [boundaryAlg : Algebra (MvPolynomial I R) P]
  [boundaryTower : IsScalarTower R (MvPolynomial I R) P]
  hy : forall i, algebraMap (MvPolynomial I R) P (MvPolynomial.X i) = y i
  ambientSmooth : Algebra.Smooth (MvPolynomial I R) P
  transverseSmooth : Algebra.Smooth (MvPolynomial I R)
    (HasQuotient.Quotient P (Ideal.span ({t} : Set P)))
  transverseRegular : Function.Injective (fun a : P => t * a)

attribute [instance] SmoothLogChart.ringP SmoothLogChart.algP SmoothLogChart.finiteI
  SmoothLogChart.boundaryAlg SmoothLogChart.boundaryTower

variable {R : Type} [CommRing R] (C : SmoothLogChart R)

abbrev LocalM (q : Nat) := LogForms R C.P C.y q

abbrev LocalE (q : Nat) := LogForms R (Localization.Away C.t)
  (fun i => algebraMap C.P (Localization.Away C.t) (C.y i)) q

abbrev LocalL (q : Nat) := L R C.P (Localization.Away C.t) C.y C.t q

abbrev LocalN (q : Nat) := LogForms R (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P)))
  (fun i => algebraMap C.P (HasQuotient.Quotient C.P (Ideal.span ({C.t} : Set C.P))) (C.y i)) q

end Projective.CommonResidue.GeometricSNC
