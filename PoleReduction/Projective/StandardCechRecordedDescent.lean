import PoleReduction.Projective.StandardCechRecordedForms
import PoleReduction.Projective.StandardRecordedReduction
import PoleReduction.Projective.StandardCechTotalComplex
import PoleReduction.Projective.StandardIntersectionFunctionRegularity

/-!
# Geometric descent of actual recorded Cech defects

At each degree the complete alternating defect is reduced once on each
intersection. Its differential is logarithmic by the preceding cocycle
equation; no condition is imposed on the differentials of its individual
summands. The construction retains the integral summands and exact history
lengths, and supplies an explicit actual total-boundary witness.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace Projective.Hypersurface

open DifferentialForms LogarithmicPrincipalParts LogarithmicLocalizedForms

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] LocalParameterBaseChange.complementAlgebra
  LocalParameterBaseChange.complementScalarTower
  LocalParameterBaseChange.divisorAlgebra LocalParameterBaseChange.divisorScalarTower
  TensorPrincipalPartBaseChange.complementBaseScalarTower
  TensorPrincipalPartBaseChange.tensorComplementIsLocalization
  TensorPrincipalPartBaseChange.tensorComplementMapIsLocalization
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] principalPartBaseChangeFormTower
  principalPartBaseChangeCoefficientTower principalPartBaseChangeIntermediateTower
  principalPartBaseChangeRelativeTower deRhamStandardIntersectionCoefficientSMul
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
  NormalJetExterior.formIntermediateTower
attribute [local instance] LocalizedPresentationBaseChange.polynomialAlgebra
  LocalizedPresentationBaseChange.polynomialScalarTower
  LocalizedPresentationBaseChange.isLocalization

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Logarithmic membership of every actual component of the finite total diagonal. -/
def StandardCechTotalLogarithmic (a q : Nat) :
    StandardCechTotalForms R K n f hf a q → Prop :=
  match q with
  | 0 => fun rho => rho ∈ standardCechLogarithmicForms R K n f hf a 0
  | q + 1 => fun rho =>
      rho.1 ∈ standardCechLogarithmicForms R K n f hf a (q + 1) ∧
        StandardCechTotalLogarithmic (a + 1) q rho.2

/-- The next actual defect when subtracting `T((-1)^a beta)`. -/
def standardCechNextDefect (a q : Nat) (beta : StandardCechForms R K n f hf a q) :
    StandardCechForms R K n f hf (a + 1) q :=
  (-1 : K) ^ (a + 1) • standardCechDelta R K n f hf a q beta

/-- A defect formed by alternating restriction is automatically delta-closed. -/
theorem standardCechNextDefect_delta (a q : Nat)
    (beta : StandardCechForms R K n f hf a q) :
    standardCechDelta R K n f hf (a + 1) q
      (standardCechNextDefect R K n f hf a q beta) = 0 := by
  simp [standardCechNextDefect, standardCechDelta_sq]

/-- The derivative of the next total defect is the signed restriction of the
logarithmic remainder, provided the incoming defect is delta-closed. -/
theorem standardCechNextDefect_derivative (a q : Nat)
    (alpha : StandardCechForms R K n f hf a (q + 1))
    (beta : StandardCechForms R K n f hf a q)
    (halpha : standardCechDelta R K n f hf a (q + 1) alpha = 0) :
    standardCechExteriorDerivative R K n f hf (a + 1) q
        (standardCechNextDefect R K n f hf a q beta) =
      (-1 : K) ^ a • standardCechDelta R K n f hf a (q + 1)
        (alpha - standardCechExteriorDerivative R K n f hf a q beta) := by
  simp [standardCechNextDefect, standardCechExteriorDerivative_delta, halpha,
    pow_succ]

/-- Logarithmicity is proved for the derivative of the complete next defect. -/
theorem standardCechNextDefect_derivative_logarithmic (a q : Nat)
    (alpha : StandardCechForms R K n f hf a (q + 1))
    (beta : StandardCechForms R K n f hf a q)
    (halpha : standardCechDelta R K n f hf a (q + 1) alpha = 0)
    (hlog : alpha - standardCechExteriorDerivative R K n f hf a q beta ∈
      standardCechLogarithmicForms R K n f hf a (q + 1)) :
    standardCechExteriorDerivative R K n f hf (a + 1) q
        (standardCechNextDefect R K n f hf a q beta) ∈
      standardCechLogarithmicForms R K n f hf (a + 1) (q + 1) := by
  rw [standardCechNextDefect_derivative R K n f hf a q alpha beta halpha]
  exact Submodule.smul_mem _ _
    (standardCechDelta_mem_logarithmic R K n f hf a (q + 1) _ hlog)

variable [IsDomain R] [Module.Flat R K] [CharZero K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R n f hf)]

attribute [local instance] standardIntersectionTensorDivisor_formallySmooth

set_option maxHeartbeats 1000000 in
-- The intrinsic residue equation elaborates the actual tensor and quotient form modules.
/-- The literal residue equation, named to retain its exact module instances
when used as a dependent structure field. -/
abbrev StandardCechResidueFormula (c : R) (m a q : Nat)
    (rho : StandardCechForms R K n f hf a (q + 1))
    (incoming : StandardCechRecordedForms R n f hf c m a a (q + 1))
    (logarithmic : rho ∈ standardCechLogarithmicForms R K n f hf a (q + 1))
    (ambient : ∀ I : StandardCechIndex n a, (incoming I).Index →
      Forms R (StandardIntersectionRing R n I.val.val) q) : Prop :=
  ∀ I : StandardCechIndex n a,
    standardIntersectionTensorIntrinsicResidue R K n f hf I.val hf0 q
        ⟨(regularLocalizedForms K (TensorStandardIntersectionRing R K n I.val)
          (TensorStandardComplementIntersectionRing R K n f hf I.val) (q + 1)).mkQ
            (rho I), logarithmic I⟩ =
      ∑ j : (incoming I).Index,
        (algebraMap R K ((incoming I).records j).denominator)⁻¹ •
          relativeFormMap R K (StandardDivisorIntersectionRing R n f hf I.val)
            ((TensorStandardIntersectionRing R K n I.val) ⧸ Ideal.span
              {algebraMap (StandardIntersectionRing R n I.val.val)
                (TensorStandardIntersectionRing R K n I.val)
                  (standardIntersectionEquation R n f hf I.val)}) q
            (formMap R (StandardIntersectionRing R n I.val.val)
              (StandardDivisorIntersectionRing R n f hf I.val) q (ambient I j))

set_option maxHeartbeats 1000000 in
-- The transparent formula avoids reconstructing its coefficient actions in every projection.
/-- The actual integral residue numerators and incoming histories retained at one degree. -/
structure StandardCechResidueWitness (c : R) (m a q : Nat)
    (rho : StandardCechForms R K n f hf a (q + 1)) where
  incoming : StandardCechRecordedForms R n f hf c m a a (q + 1)
  logarithmic : rho ∈ standardCechLogarithmicForms R K n f hf a (q + 1)
  ambient : ∀ I : StandardCechIndex n a, (incoming I).Index →
    Forms R (StandardIntersectionRing R n I.val.val) q
  residue_eq : StandardCechResidueFormula R K n f hf hf0 c m a q
    rho incoming logarithmic ambient

/-- Every positive exterior degree has retained residue records; the terminal
function is regular and therefore has no residue contribution. -/
def StandardCechResidueWitnesses (c : R) (m a q : Nat) :
    StandardCechTotalForms R K n f hf a q → Prop :=
  match q with
  | 0 => fun rho => ∀ I : StandardCechIndex n a,
      rho I ∈ regularLocalizedForms K (TensorStandardIntersectionRing R K n I.val)
        (TensorStandardComplementIntersectionRing R K n f hf I.val) 0
  | q + 1 => fun rho =>
      Nonempty (StandardCechResidueWitness R K n f hf hf0 c m a q rho.1) ∧
        StandardCechResidueWitnesses c m (a + 1) q rho.2

omit [CharZero K] in
private theorem sign_mul_self (a : Nat) : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by
  rw [← pow_add, (Even.add_self a).neg_one_pow]

set_option maxHeartbeats 2000000 in
-- The recursive choices retain dependent integral witnesses on the actual intersection rings.
/-- Actual descending local integrations construct a logarithmic diagonal and
an explicit total primitive. Every residue uses incoming histories whose
length equals the actual Cech degree, and the terminal function is regular. -/
theorem standardCechRecordedDescent_exists (c : R) (m : Nat)
    (hc : algebraMap R K c ≠ 0) (hm : 1 ≤ m) (a q : Nat)
    (x : StandardCechRecordedForms R n f hf c m a a q)
    (hdelta : standardCechDelta R K n f hf a q (x.value K) = 0)
    (hd : standardCechExteriorDerivative R K n f hf a q (x.value K) ∈
      standardCechLogarithmicForms R K n f hf a (q + 1)) :
    ∃ rho : StandardCechTotalForms R K n f hf a q,
      ∃ tau : StandardCechPrimitiveForms R K n f hf a q,
        StandardCechTotalLogarithmic R K n f hf a q rho ∧
        StandardCechResidueWitnesses R K n f hf hf0 c m a q rho ∧
        rho = standardCechTotalHead R K n f hf a q (x.value K) -
          standardCechPrimitiveDifferential R K n f hf a q tau := by
  induction q generalizing a with
  | zero =>
      refine ⟨x.value K, PUnit.unit, ?_, ?_, ?_⟩
      · intro I
        exact standardIntersectionTensorFunction_logarithmic_of_logarithmic_differential
          R K n f hf I.val hf0 ((x I).value K) (hd I)
      · intro I
        exact standardIntersectionTensorFunction_regular_of_logarithmic_differential
          R K n f hf I.val hf0 ((x I).value K) (hd I)
      · change x.value K = x.value K - (0 : StandardCechForms R K n f hf a 0)
        exact (sub_zero (x.value K)).symm
  | succ q ih =>
      have hex (I : StandardCechIndex n a) :=
        standardRecordedForm_exists_reduction R K n f hf I.val hf0 hc hm (x I) (hd I)
      let gamma (I : StandardCechIndex n a) := Classical.choose (hex I)
      have hgamma (I : StandardCechIndex n a) :=
        Classical.choose (Classical.choose_spec (hex I))
      have hw (I : StandardCechIndex n a) :=
        Classical.choose_spec (Classical.choose_spec (hex I))
      let w (I : StandardCechIndex n a) := Classical.choose (hw I)
      have hlogWitness (I : StandardCechIndex n a) := Classical.choose_spec (hw I)
      let hlog (I : StandardCechIndex n a) := Classical.choose (hlogWitness I)
      have hres (I : StandardCechIndex n a) := Classical.choose_spec (hlogWitness I)
      let beta' : StandardCechRecordedForms R n f hf c m (a + 1) a q :=
        fun I => (x I).correction (gamma I) (hgamma I)
      let next : StandardCechRecordedForms R n f hf c m (a + 1) (a + 1) q :=
        beta'.delta.sign (a + 1)
      have hnext : next.value K =
          standardCechNextDefect R K n f hf a q (beta'.value K) := by
        simp [next, standardCechNextDefect]
      have hnextdelta : standardCechDelta R K n f hf (a + 1) q (next.value K) = 0 := by
        rw [hnext]
        exact standardCechNextDefect_delta R K n f hf a q (beta'.value K)
      have hrholog : x.value K -
          standardCechExteriorDerivative R K n f hf a q (beta'.value K) ∈
            standardCechLogarithmicForms R K n f hf a (q + 1) := by
        intro I
        exact hlog I
      have hnextd : standardCechExteriorDerivative R K n f hf (a + 1) q
          (next.value K) ∈ standardCechLogarithmicForms R K n f hf (a + 1) (q + 1) := by
        rw [hnext]
        exact standardCechNextDefect_derivative_logarithmic
          R K n f hf a q (x.value K) (beta'.value K) hdelta hrholog
      obtain ⟨tail, tauTail, htailLog, htailRes, htailEq⟩ :=
        ih (a + 1) next hnextdelta hnextd
      let headResidue : StandardCechResidueWitness R K n f hf hf0 c m a q
          (x.value K - standardCechExteriorDerivative R K n f hf a q (beta'.value K)) :=
        { incoming := x
          logarithmic := hrholog
          ambient := w
          residue_eq := hres }
      refine ⟨(x.value K - standardCechExteriorDerivative R K n f hf a q
          (beta'.value K), tail),
        standardCechPrimitiveCons R K n f hf a q ((-1 : K) ^ a • beta'.value K) tauTail,
        ⟨hrholog, htailLog⟩, ⟨⟨headResidue⟩, htailRes⟩, ?_⟩
      conv_rhs => rw [standardCechTotalHead_succ, standardCechPrimitiveDifferential_cons]
      apply Prod.ext
      · change x.value K - standardCechExteriorDerivative R K n f hf a q
            (beta'.value K) = x.value K - (-1 : K) ^ a •
              standardCechExteriorDerivative R K n f hf a q
                ((-1 : K) ^ a • beta'.value K)
        rw [map_smul, smul_smul, sign_mul_self, one_smul]
      · change tail = 0 - (standardCechTotalHead R K n f hf (a + 1) q
            (standardCechDelta R K n f hf a q ((-1 : K) ^ a • beta'.value K)) +
          standardCechPrimitiveDifferential R K n f hf (a + 1) q tauTail)
        rw [zero_sub, htailEq, hnext]
        simp [standardCechNextDefect, pow_succ, sub_eq_add_neg, neg_add_rev, add_comm]

/-- A closed initial actual cochain acquires a logarithmic total cocycle with
the same class, witnessed by an explicit total boundary and retained residues. -/
theorem standardCechRecordedDescent_cocycle (c : R) (m : Nat)
    (hc : algebraMap R K c ≠ 0) (hm : 1 ≤ m) (a q : Nat)
    (x : StandardCechRecordedForms R n f hf c m a a q)
    (hdelta : standardCechDelta R K n f hf a q (x.value K) = 0)
    (hd : standardCechExteriorDerivative R K n f hf a q (x.value K) = 0) :
    ∃ rho : StandardCechTotalForms R K n f hf a q,
      ∃ tau : StandardCechPrimitiveForms R K n f hf a q,
        StandardCechTotalLogarithmic R K n f hf a q rho ∧
        StandardCechResidueWitnesses R K n f hf hf0 c m a q rho ∧
        standardCechTotalDifferential R K n f hf a q rho = 0 ∧
        rho = standardCechTotalHead R K n f hf a q (x.value K) -
          standardCechPrimitiveDifferential R K n f hf a q tau := by
  have hdlog : standardCechExteriorDerivative R K n f hf a q (x.value K) ∈
      standardCechLogarithmicForms R K n f hf a (q + 1) := by
    rw [hd]
    exact Submodule.zero_mem _
  obtain ⟨rho, tau, hlog, hres, heq⟩ := standardCechRecordedDescent_exists
    R K n f hf hf0 c m hc hm a q x hdelta hdlog
  refine ⟨rho, tau, hlog, hres, ?_, heq⟩
  rw [heq, map_sub, standardCechTotalDifferential_primitive, sub_zero,
    standardCechTotalDifferential_head, hd, hdelta]
  simp only [smul_zero, map_zero]
  rfl

end Projective.Hypersurface
