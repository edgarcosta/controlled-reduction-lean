import PoleReduction.Toric.ToricSupport
import PoleReduction.Arithmetic.PoleDenominators
import PoleReduction.DifferentialForms.KaehlerFormMaps
import PoleReduction.Toric.LogarithmicPoleReduction
import PoleReduction.DifferentialForms.LaurentDenominatorClearing

/-!
# Actual Laurent representatives when the pole is already bounded

For an arbitrary Laurent equation over its original coefficient ring, this file
constructs the actual torus complement after coefficient extension. If m <= N,
then h = f^(N-m) g has support in N times the Newton polytope and gives exactly
the same top differential form. The single global primitive is zero.

This result makes no nondegeneracy assumption because it only raises a pole
presentation. It does not prove the requested all-pole toric reduction theorem.
-/

noncomputable section

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {n : Nat}
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]

/-- Raising a pole presentation is an equality of actual logarithmic forms. -/
theorem logarithmicPoleForm_raisePole (x : Fin (n + 1) -> Units A)
    (f u a : A) (hu : u * f = 1) {m N : Nat} (hm : m <= N) :
    logarithmicPoleForm R A x u a m =
      logarithmicPoleForm R A x u (f ^ (N - m) * a) N := by
  unfold logarithmicPoleForm
  congr 1
  have hp : f ^ (N - m) * u ^ (N - m) = 1 := by
    rw [<- mul_pow, mul_comm f u, hu, one_pow]
  calc
    a * u ^ m = (f ^ (N - m) * u ^ (N - m)) * (a * u ^ m) := by
      rw [hp, one_mul]
    _ = (f ^ (N - m) * a) * (u ^ (N - m) * u ^ m) := by ring
    _ = (f ^ (N - m) * a) * u ^ N := by
      rw [<- pow_add, Nat.sub_add_cancel hm]

end Projective.DifferentialForms

namespace Projective.Toric

open Projective.DifferentialForms

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] {n : Nat}

/-- Coefficient extension for finite Laurent polynomials. -/
def laurentBaseChange : RingHom
    (AddMonoidAlgebra R (Fin (n + 1) -> Int))
    (AddMonoidAlgebra K (Fin (n + 1) -> Int)) :=
  AddMonoidAlgebra.mapRingHom _ (algebraMap R K)

/-- A polynomial equation obtained from the generic Laurent equation by a unit monomial. -/
def presentationEquation (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    MvPolynomial (Fin (n + 1)) K :=
  CHK.clearedPolynomial K (laurentBaseChange R K f)

/-- The actual generic torus complement, in the supplied polynomial presentation. -/
abbrev LaurentComplementPresentation (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :=
  CHK.TorusRing K (presentationEquation R K f)

/-- The original Laurent complement and the polynomial presentation are isomorphic. -/
def laurentComplementPresentationEquiv (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    AlgEquiv K (Localization.Away (laurentBaseChange R K f))
      (LaurentComplementPresentation R K f) :=
  CHK.laurentComplementTorusEquiv K (laurentBaseChange R K f)

/-- Evaluation of integral Laurent numerators on the actual generic complement. -/
def integralLaurentEvaluation (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    AlgHom R (AddMonoidAlgebra R (Fin (n + 1) -> Int))
      (LaurentComplementPresentation R K f) :=
  CHK.evalAlgHom R (LaurentComplementPresentation R K f)
    (CHK.torusCoordinateUnit K (presentationEquation R K f))

/-- This evaluation explicitly agrees with coefficient extension followed by evaluation. -/
theorem integralLaurentEvaluation_baseChange
    (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    CHK.evalAlgHom K (LaurentComplementPresentation R K f)
        (CHK.torusCoordinateUnit K (presentationEquation R K f))
        (laurentBaseChange R K g) = integralLaurentEvaluation R K f g := by
  exact AddMonoidAlgebra.lift_mapRingHom_algebraMap _ g

/-- The inverse of the original Laurent equation, rather than the cleared equation. -/
def laurentEquationInverse (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    LaurentComplementPresentation R K f :=
  (CHK.clearedTorus_equation_isUnit K (laurentBaseChange R K f)).unit.inv

/-- The inverse in the pole form multiplies the evaluated original equation to one. -/
theorem laurentEquationInverse_spec (f : AddMonoidAlgebra R (Fin (n + 1) -> Int)) :
    laurentEquationInverse R K f * integralLaurentEvaluation R K f f = 1 := by
  rw [<- integralLaurentEvaluation_baseChange R K f f]
  exact (CHK.clearedTorus_equation_isUnit K (laurentBaseChange R K f)).unit.inv_val

/-- A Laurent pole form as an actual exterior power of relative Kaehler differentials. -/
def laurentPoleForm (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) (m : Nat) :
    Forms K (LaurentComplementPresentation R K f) (n + 1) :=
  logarithmicPoleForm K (LaurentComplementPresentation R K f)
    (CHK.torusCoordinateUnit K (presentationEquation R K f))
    (laurentEquationInverse R K f) (integralLaurentEvaluation R K f g) m

/-- Integer scaling of a numerator is literal integer scaling of its actual form. -/
theorem laurentPoleForm_nsmul
    (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) (m c : Nat) :
    laurentPoleForm R K f (HSMul.hSMul c g) m =
      HSMul.hSMul c (laurentPoleForm R K f g m) := by
  simp only [laurentPoleForm, map_nsmul, logarithmicPoleForm, smul_mul_assoc, smul_assoc]

/-- The explicit integral numerator gives the same actual form at a larger pole. -/
theorem laurentPoleForm_raisePole
    (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) {m N : Nat} (hm : m <= N) :
    laurentPoleForm R K f g m = laurentPoleForm R K f (f ^ (N - m) * g) N := by
  unfold laurentPoleForm
  rw [map_mul, map_pow]
  exact logarithmicPoleForm_raisePole K (LaurentComplementPresentation R K f)
    (CHK.torusCoordinateUnit K (presentationEquation R K f))
    (integralLaurentEvaluation R K f f) (laurentEquationInverse R K f)
    (integralLaurentEvaluation R K f g) (laurentEquationInverse_spec R K f) hm

/-- A supported Laurent numerator at pole at most the dimension has an integral
bounded numerator and one global regular primitive. The primitive is zero. -/
theorem smallPole_boundedRepresentative
    (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) {m : Nat} (hm : m <= n + 1)
    (hg : SupportedIn (newtonPolytope f) m g) :
    Exists fun h : AddMonoidAlgebra R (Fin (n + 1) -> Int) =>
      And (SupportedIn (newtonPolytope f) (n + 1) h)
        (Exists fun xi : Forms K (LaurentComplementPresentation R K f) n =>
          laurentPoleForm R K f g m = laurentPoleForm R K f h (n + 1) +
            exteriorDerivative K (LaurentComplementPresentation R K f)
              (CHK.torusDenominator K (presentationEquation R K f)) n xi) := by
  refine Exists.intro (f ^ (n + 1 - m) * g)
    (And.intro (supportedIn_raisePole f g hm hg) ?_)
  refine Exists.intro 0 ?_
  simpa only [map_zero, add_zero] using laurentPoleForm_raisePole R K f g hm

/-- Any natural scalar, in particular p raised to the pole exponent, preserves
this bounded-pole conclusion with integral Newton support and a global primitive. -/
theorem smallPole_scaledBoundedRepresentative
    (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) {m : Nat} (hm : m <= n + 1)
    (hg : SupportedIn (newtonPolytope f) m g) (c : Nat) :
    Exists fun h : AddMonoidAlgebra R (Fin (n + 1) -> Int) =>
      And (SupportedIn (newtonPolytope f) (n + 1) h)
        (Exists fun xi : Forms K (LaurentComplementPresentation R K f) n =>
          HSMul.hSMul c (laurentPoleForm R K f g m) =
            laurentPoleForm R K f h (n + 1) +
              exteriorDerivative K (LaurentComplementPresentation R K f)
                (CHK.torusDenominator K (presentationEquation R K f)) n xi) := by
  have hs : SupportedIn (newtonPolytope f) m (HSMul.hSMul c g) := by
    simpa only [Nat.cast_smul_eq_nsmul R] using supportedIn_smul hg (c : R)
  simpa only [laurentPoleForm_nsmul] using
    smallPole_boundedRepresentative R K f (HSMul.hSMul c g) hm hs

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

/-- The exact pole-exponent scaling in the bounded-pole range, on actual forms.
No primality hypothesis is needed because the unscaled representative is integral. -/
theorem smallPole_poleExponent_boundedRepresentative
    (f g : AddMonoidAlgebra R (Fin (n + 1) -> Int)) {m : Nat} (hm : m <= n + 1)
    (hg : SupportedIn (newtonPolytope f) m g) (p : Nat) :
    Exists fun h : AddMonoidAlgebra R (Fin (n + 1) -> Int) =>
      And (SupportedIn (newtonPolytope f) (n + 1) h)
        (Exists fun xi : Forms K (LaurentComplementPresentation R K f) n =>
          HSMul.hSMul ((p : K) ^ Projective.poleExponent p (n + 1) m)
              (laurentPoleForm R K f g m) =
            laurentPoleForm R K f h (n + 1) +
              exteriorDerivative K (LaurentComplementPresentation R K f)
                (CHK.torusDenominator K (presentationEquation R K f)) n xi) := by
  have hn (v : Forms K (LaurentComplementPresentation R K f) (n + 1)) :
      HSMul.hSMul ((p : K) ^ Projective.poleExponent p (n + 1) m) v =
        HSMul.hSMul (p ^ Projective.poleExponent p (n + 1) m) v := by
    rw [<- Nat.cast_pow]
    exact Nat.cast_smul_eq_nsmul K _ _
  simpa only [hn] using
    smallPole_scaledBoundedRepresentative R K f g hm hg
      (p ^ Projective.poleExponent p (n + 1) m)

end Projective.Toric
