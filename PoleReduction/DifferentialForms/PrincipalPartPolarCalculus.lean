import PoleReduction.DifferentialForms.PrincipalPartLogProjection
import PoleReduction.DifferentialForms.NormalPoleCoefficientDifferential
import PoleReduction.DifferentialForms.PrincipalPartDifferential
import PoleReduction.DifferentialForms.FinitePolarPrimitive

/-! # Actual principal-part differentiation and finite polar primitives

The finite Laurent coordinates identify the independently constructed bounded
principal-part derivative with the finite coefficient differential. The zero
normal coefficient therefore has the normal-first negative residue sign.
Scaled and unit-weight primitives are transported back into the original
bounded principal-part modules, with an ordinary pole bound one lower.

The residue candidate uses the selected compatible normal splitting. This
file does not identify splittings on different charts or construct an
intrinsic logarithmic residue sequence.
-/

noncomputable section
set_option maxSynthPendingDepth 8
-- Original form quotients and their finite coordinates retain nested scalar towers.
set_option maxRecDepth 2048

namespace Projective.PrincipalPartPolarCalculus

open DifferentialForms NormalPrincipalPartCoordinates
open PolynomialCoefficientSequences (BaseForms)

attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] NormalJetExterior.formCoefficientTower
attribute [local instance 2100] NormalJetExterior.formIntermediateTower

universe u v
variable (R : Type u) (P A : Type v) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  {σ τ : Type*} [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ]
  [Algebra (MvPolynomial σ R) P] [IsScalarTower R (MvPolynomial σ R) P]
  [Algebra (MvPolynomial τ R) A] [IsScalarTower R (MvPolynomial τ R) A]
  (f : MvPolynomial σ R) [IsLocalization.Away f P]
  (g : MvPolynomial τ R) [IsLocalization.Away g A]
  (t : P) [IsLocalization.Away t A]
  [Algebra.FormallySmooth R (P ⧸ Ideal.span {t})]
  (ht : Function.Injective (t * ·))
  (hinj : ∀ q, Function.Injective (formMapAlgebraLinear R P A q))

local notation "B" => P ⧸ Ideal.span (Singleton.singleton t)
local notation "G" => fun q : ℕ => (Forms R B q : Type _)
local notation "dB" => CoefficientDeRham.differential R P f t ht
local notation "coord" => NormalPolarPrincipalPartCoordinates.finitePrincipalPartCoordinates
  R P t ht A
local notation "coordZero" => NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates
  R P t ht A
local notation "residue" => NormalPolarPrincipalPartCoordinates.residueCandidate R P t ht A

/-- Actual finite polar coordinates retain the original numerator-jet equivalence. -/
theorem coordinates_numerator (q m : ℕ) (z : PoleNumeratorJet R P t (q + 1) m) :
    coord q m (hinj (q + 1))
        (poleNumeratorJetEquivPrincipalParts R P A t (q + 1) m (hinj (q + 1)) z) =
      ((fun i => (PolynomialFormSequences.finiteEquiv R B q m
          (numeratorNormalEquiv R P t ht (q + 1) m z)).1 i.rev),
        (fun i => (PolynomialFormSequences.finiteEquiv R B q m
          (numeratorNormalEquiv R P t ht (q + 1) m z)).2 i.rev)) := by
  have h := finitePrincipalPartCoordinates_numerator R P t ht A q m (hinj (q + 1)) z
  exact Prod.ext (funext (fun i => congrFun (congrArg Prod.fst h) i.rev))
    (funext (fun i => congrFun (congrArg Prod.snd h) i.rev))

/-- The degree-zero actual polar coordinates retain the original numerator class. -/
theorem coordinates_zero_numerator (m : ℕ) (z : PoleNumeratorJet R P t 0 m) :
    coordZero m (hinj 0)
        (poleNumeratorJetEquivPrincipalParts R P A t 0 m (hinj 0) z) =
      fun i => PolynomialFormSequences.finiteZeroEquiv R B m
        (numeratorNormalEquiv R P t ht 0 m z) i.rev := by
  funext i
  rw [NormalPolarPrincipalPartCoordinates.finiteZeroPrincipalPartCoordinates_apply]
  exact congrFun (finiteZeroPrincipalPartCoordinates_numerator R P t ht A m (hinj 0) z) i.rev

set_option maxHeartbeats 1000000 in
-- Actual quotient differentiation crosses the numerator and finite exterior coordinate equivalences.
/-- The actual bounded principal-part derivative is the finite polar differential. -/
theorem boundedDifferential_coordinates (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) m) :
    coord (q + 1) (m + 1) (hinj (q + 2))
        (boundedPrincipalPartDifferential R P A f g t (q + 1) m x) =
      PolarCoefficientComplex.positive R G dB m q (coord q m (hinj (q + 1)) x) := by
  obtain ⟨z, rfl⟩ :=
    (poleNumeratorJetEquivPrincipalParts R P A t (q + 1) m (hinj (q + 1))).surjective x
  rw [← poleNumeratorJetEquivPrincipalParts_differential R P A f g t (q + 1) m
    (hinj (q + 1)) (hinj (q + 2)),
    coordinates_numerator R P A t ht hinj (q + 1) (m + 1),
    coordinates_numerator R P A t ht hinj q m]
  have h := NormalPoleCoefficientDifferential.differential_polarCoefficients
    R P f t ht q m (numeratorNormalEquiv R P t ht (q + 1) m z)
  have hd := NormalPoleNumerator.differential_coordinate R P f t ht (q + 1) m z
  exact (congrArg
    (fun y : PolynomialCoefficientExterior.FormJet R B (q + 2) (m + 1) =>
      ((fun i : Fin (m + 1) =>
        (PolynomialFormSequences.finiteEquiv R B (q + 1) (m + 1) y).1 i.rev),
        (fun i : Fin (m + 1) =>
          (PolynomialFormSequences.finiteEquiv R B (q + 1) (m + 1) y).2 i.rev))) hd).symm.trans h

set_option maxHeartbeats 1000000 in
-- The degree-zero boundary retains the same original quotient and coefficient scalar towers.
/-- Degree zero has the independent actual finite polar boundary formula. -/
theorem boundedDifferential_zero_coordinates (m : ℕ)
    (x : polePrincipalParts R P A t 0 m) :
    coord 0 (m + 1) (hinj 1)
        (boundedPrincipalPartDifferential R P A f g t 0 m x) =
      PolarCoefficientComplex.degreeZero R G dB m (coordZero m (hinj 0) x) := by
  obtain ⟨z, rfl⟩ :=
    (poleNumeratorJetEquivPrincipalParts R P A t 0 m (hinj 0)).surjective x
  rw [← poleNumeratorJetEquivPrincipalParts_differential R P A f g t 0 m
    (hinj 0) (hinj 1), coordinates_numerator R P A t ht hinj 0 (m + 1),
    coordinates_zero_numerator R P A t ht hinj m]
  have h := NormalPoleCoefficientDifferential.differential_zero_polarCoefficients
    R P f t ht m (numeratorNormalEquiv R P t ht 0 m z)
  have hd := NormalPoleNumerator.differential_coordinate R P f t ht 0 m z
  exact (congrArg
    (fun y : PolynomialCoefficientExterior.FormJet R B 1 (m + 1) =>
      ((fun i : Fin (m + 1) => (PolynomialFormSequences.finiteEquiv R B 0 (m + 1) y).1 i.rev),
        (fun i : Fin (m + 1) => (PolynomialFormSequences.finiteEquiv R B 0 (m + 1) y).2 i.rev)))
    hd).symm.trans h

/-- Closedness of an actual bounded principal part is detected by its finite coefficients. -/
theorem boundedDifferential_eq_zero_iff (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) m) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m x = 0 ↔
      PolarCoefficientComplex.positive R G dB m q (coord q m (hinj (q + 1)) x) = 0 := by
  constructor
  · intro hx
    rw [← boundedDifferential_coordinates R P A f g t ht hinj, hx, map_zero]
  · intro hx
    apply (coord (q + 1) (m + 1) (hinj (q + 2))).injective
    rw [boundedDifferential_coordinates, map_zero, hx]

/-- In the chosen normal splitting, the actual finite residue candidate has the
normal-first negative coefficient differential. -/
theorem residue_boundedDifferential (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    residue (q + 1) (m + 1) (hinj (q + 2))
        (boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1) x) =
      -dB q (residue q m (hinj (q + 1)) x) := by
  change PolarCoefficientComplex.residue R G (m + 1) (q + 1)
      (coord (q + 1) (m + 2) (hinj (q + 2))
        (boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1) x)) = _
  rw [boundedDifferential_coordinates]
  exact PolarCoefficientComplex.residue_positive R G dB m q (coord q (m + 1) (hinj (q + 1)) x)

/-- The actual principal part of the differential of a function has zero residue candidate. -/
theorem residue_boundedDifferential_zero (m : ℕ) (x : polePrincipalParts R P A t 0 m) :
    residue 0 m (hinj 1) (boundedPrincipalPartDifferential R P A f g t 0 m x) = 0 := by
  change PolarCoefficientComplex.residue R G m 0
      (coord 0 (m + 1) (hinj 1) (boundedPrincipalPartDifferential R P A f g t 0 m x)) = 0
  rw [boundedDifferential_zero_coordinates]
  exact PolarCoefficientComplex.residue_degreeZero R G dB m (coordZero m (hinj 0) x)

include ht hinj in
/-- A closed actual function principal part vanishes when its positive weights
are units. This includes the empty order-zero stage. -/
theorem unit_closed_degreeZero_eq_zero (m : ℕ) (u : Fin m → Rˣ)
    (hu : ∀ i : Fin m, (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t 0 m)
    (hx : boundedPrincipalPartDifferential R P A f g t 0 m x = 0) : x = 0 := by
  apply (coordZero m (hinj 0)).injective
  rw [map_zero]
  funext i
  have hD := boundedDifferential_zero_coordinates R P A f g t ht hinj m x
  rw [hx, map_zero] at hD
  have hn := congrArg (fun y => y.2 i.succ) hD.symm
  change PolarCoefficientComplex.normalWeight R (Forms R B 0) m
      (coordZero m (hinj 0) x) i.succ = 0 at hn
  rw [PolarCoefficientComplex.normalWeight_succ, neg_eq_zero] at hn
  have hu0 : (u i : R) • (coordZero m (hinj 0) x) i = 0 := by
    exact (congrArg (fun r : R => r • (coordZero m (hinj 0) x) i) (hu i)).trans
      ((Nat.cast_smul_eq_nsmul R (i.val + 1) ((coordZero m (hinj 0) x) i)).trans hn)
  have h := congrArg (fun z : Forms R B 0 => (↑((u i)⁻¹) : R) • z) hu0
  have hi : (↑((u i)⁻¹) : R) * (u i : R) = 1 := by simp
  have hs : (↑((u i)⁻¹) : R) • ((u i : R) • (coordZero m (hinj 0) x) i) =
      (coordZero m (hinj 0) x) i :=
    (smul_smul (↑((u i)⁻¹) : R) (u i : R) ((coordZero m (hinj 0) x) i)).trans
      ((congrArg (fun r : R => r • (coordZero m (hinj 0) x) i) hi).trans
        (one_smul R ((coordZero m (hinj 0) x) i)))
  exact hs.symm.trans (h.trans (smul_zero (↑((u i)⁻¹) : R)))

/-- Logarithmic differentiation of a function forces its actual principal part
to vanish when the finite positive weights are units. -/
theorem unit_logarithmic_differential_degreeZero_eq_zero (m : ℕ) (u : Fin m → Rˣ)
    (hu : ∀ i : Fin m, (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t 0 m)
    (hx : boundedPrincipalPartDifferential R P A f g t 0 m x =
      logarithmicPart R P A t ht hinj 0 m
        (boundedPrincipalPartDifferential R P A f g t 0 m x)) : x = 0 := by
  apply unit_closed_degreeZero_eq_zero R P A f g t ht hinj m u hu x
  rw [hx]
  change residueSection R P A t ht hinj 0 m
      (residue 0 m (hinj 1) (boundedPrincipalPartDifferential R P A f g t 0 m x)) = 0
  rw [residue_boundedDifferential_zero, map_zero]

/-- The finite degree-one primitive transported into the actual lower-pole function module. -/
def primitiveDegreeOne (m : ℕ) (c : Fin (m + 1) → R) :
    polePrincipalParts R P A t 1 (m + 1) →ₗ[R] polePrincipalParts R P A t 0 m :=
  (coordZero m (hinj 0)).symm.toLinearMap.comp
    ((FinitePolarPrimitive.primitiveDegreeOne R G m c).comp
      (coord 0 (m + 1) (hinj 1)).toLinearMap)

/-- The finite higher primitive in the actual principal-part module one degree
and one ordinary pole lower. -/
def primitivePositive (q m : ℕ) (c : Fin (m + 1) → R) :
    polePrincipalParts R P A t (q + 2) (m + 1) →ₗ[R]
      polePrincipalParts R P A t (q + 1) m :=
  (coord q m (hinj (q + 1))).symm.toLinearMap.comp
    ((FinitePolarPrimitive.primitivePositive R G m q c).comp
      (coord (q + 1) (m + 1) (hinj (q + 2))).toLinearMap)

@[simp]
theorem primitiveDegreeOne_coordinates (m : ℕ) (c : Fin (m + 1) → R)
    (x : polePrincipalParts R P A t 1 (m + 1)) :
    coordZero m (hinj 0) (primitiveDegreeOne R P A t ht hinj m c x) =
      FinitePolarPrimitive.primitiveDegreeOne R G m c (coord 0 (m + 1) (hinj 1) x) := by
  simp only [primitiveDegreeOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

@[simp]
theorem primitivePositive_coordinates (q m : ℕ) (c : Fin (m + 1) → R)
    (x : polePrincipalParts R P A t (q + 2) (m + 1)) :
    coord q m (hinj (q + 1)) (primitivePositive R P A t ht hinj q m c x) =
      FinitePolarPrimitive.primitivePositive R G m q c
        (coord (q + 1) (m + 1) (hinj (q + 2)) x) := by
  simp only [primitivePositive, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- A closed degree-one actual principal part with zero residue has a scaled
lower-pole primitive when the used weights are cleared and its top tangent vanishes. -/
theorem scaled_primitiveDegreeOne_of_top (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t 1 (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x = 0)
    (hr : residue 0 m (hinj 1) x = 0)
    (htop : C • (coord 0 (m + 1) (hinj 1) x).1 (Fin.last m) = 0) :
    boundedPrincipalPartDifferential R P A f g t 0 m
        (primitiveDegreeOne R P A t ht hinj m c x) = C • x := by
  apply (coord 0 (m + 1) (hinj 1)).injective
  rw [boundedDifferential_zero_coordinates, primitiveDegreeOne_coordinates, map_smul]
  exact FinitePolarPrimitive.scaled_primitiveDegreeOne_of_top R G dB m C c hc
    (coord 0 (m + 1) (hinj 1) x)
    ((boundedDifferential_eq_zero_iff R P A f g t ht hinj 0 (m + 1) x).mp hx) hr htop

/-- The higher-degree actual primitive clears only its used weights; the
possible top tangential torsion is retained as an explicit hypothesis. -/
theorem scaled_primitivePositive_of_top (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 2) (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x = 0)
    (hr : residue (q + 1) m (hinj (q + 2)) x = 0)
    (htop : C • (coord (q + 1) (m + 1) (hinj (q + 2)) x).1 (Fin.last m) = 0) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m
        (primitivePositive R P A t ht hinj q m c x) = C • x := by
  apply (coord (q + 1) (m + 1) (hinj (q + 2))).injective
  rw [boundedDifferential_coordinates, primitivePositive_coordinates, map_smul]
  exact FinitePolarPrimitive.scaled_primitivePositive_of_top R G dB m q C c hc
    (coord (q + 1) (m + 1) (hinj (q + 2)) x)
    ((boundedDifferential_eq_zero_iff R P A f g t ht hinj (q + 1) (m + 1) x).mp hx) hr htop

/-- Clearing every positive weight also clears the possible top tangential
torsion, giving an actual lower-pole primitive in degree zero. -/
theorem scaled_primitiveDegreeOne (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t 1 (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x = 0)
    (hr : residue 0 m (hinj 1) x = 0) :
    boundedPrincipalPartDifferential R P A f g t 0 m
        (primitiveDegreeOne R P A t ht hinj m c x) = C • x := by
  apply scaled_primitiveDegreeOne_of_top R P A f g t ht hinj m C c (fun i => hc i.castSucc)
    x hx hr
  exact FinitePolarPrimitive.scaled_top_eq_zero R G dB m 0 C c hc
    (coord 0 (m + 1) (hinj 1) x)
    ((boundedDifferential_eq_zero_iff R P A f g t ht hinj 0 (m + 1) x).mp hx)

/-- Every positive weight may be cleared integrally before constructing the
actual higher-degree lower-pole primitive. -/
theorem scaled_primitivePositive (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 2) (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x = 0)
    (hr : residue (q + 1) m (hinj (q + 2)) x = 0) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m
        (primitivePositive R P A t ht hinj q m c x) = C • x := by
  apply scaled_primitivePositive_of_top R P A f g t ht hinj q m C c (fun i => hc i.castSucc)
    x hx hr
  exact FinitePolarPrimitive.scaled_top_eq_zero R G dB m (q + 1) C c hc
    (coord (q + 1) (m + 1) (hinj (q + 2)) x)
    ((boundedDifferential_eq_zero_iff R P A f g t ht hinj (q + 1) (m + 1) x).mp hx)

/-- Unit positive weights give an exact actual function primitive with one lower pole. -/
theorem unit_primitiveDegreeOne (m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t 1 (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x = 0)
    (hr : residue 0 m (hinj 1) x = 0) :
    boundedPrincipalPartDifferential R P A f g t 0 m
        (primitiveDegreeOne R P A t ht hinj m (fun i => ↑((u i)⁻¹)) x) = x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  exact (scaled_primitiveDegreeOne R P A f g t ht hinj m 1 _ hc x hx hr).trans
    (one_smul R x)

/-- Unit positive weights give an exact higher actual primitive with one lower pole. -/
theorem unit_primitivePositive (q m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t (q + 2) (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x = 0)
    (hr : residue (q + 1) m (hinj (q + 2)) x = 0) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m
        (primitivePositive R P A t ht hinj q m (fun i => ↑((u i)⁻¹)) x) = x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  exact (scaled_primitivePositive R P A f g t ht hinj q m 1 _ hc x hx hr).trans
    (one_smul R x)

/-- The selected actual logarithmic projection commutes with the independently
constructed bounded principal-part differential. -/
theorem boundedDifferential_logarithmicPart (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1)
        (logarithmicPart R P A t ht hinj q m x) =
      logarithmicPart R P A t ht hinj (q + 1) (m + 1)
        (boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1) x) := by
  apply (coord (q + 1) (m + 2) (hinj (q + 2))).injective
  rw [boundedDifferential_coordinates, logarithmicPart_coordinates,
    logarithmicPart_coordinates, boundedDifferential_coordinates]
  exact FinitePolarLogReduction.positive_logarithmicPart R G dB m q
    (coord q (m + 1) (hinj (q + 1)) x)

/-- Logarithmic differentiation of an actual principal part is detected by
the finite positive-weight criterion in its selected normal coordinates. -/
theorem boundedDifferential_eq_logarithmicPart_iff (q m : ℕ)
    (x : polePrincipalParts R P A t (q + 1) (m + 1)) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1) x =
        logarithmicPart R P A t ht hinj (q + 1) (m + 1)
          (boundedPrincipalPartDifferential R P A f g t (q + 1) (m + 1) x) ↔
      PolarCoefficientComplex.positive R G dB (m + 1) q
          (coord q (m + 1) (hinj (q + 1)) x) =
        FinitePolarLogReduction.logarithmicPart R G (m + 1) (q + 1)
          (PolarCoefficientComplex.positive R G dB (m + 1) q
            (coord q (m + 1) (hinj (q + 1)) x)) := by
  constructor
  · intro hx
    have h := congrArg (coord (q + 1) (m + 2) (hinj (q + 2))) hx
    simpa only [boundedDifferential_coordinates, logarithmicPart_coordinates] using h
  · intro hx
    apply (coord (q + 1) (m + 2) (hinj (q + 2))).injective
    simpa only [boundedDifferential_coordinates, logarithmicPart_coordinates] using hx

set_option maxHeartbeats 1000000 in
-- Scalar clearing is transported through the actual quotient and its logarithmic projection.
/-- Degree-one actual logarithmic reduction requires only the used weights
and the displayed top-tangent condition, without closedness of the input. -/
theorem scaled_reductionDegreeOne_of_top (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t 1 (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x =
      logarithmicPart R P A t ht hinj 1 (m + 1)
        (boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x))
    (htop : C • (coord 0 (m + 1) (hinj 1) x).1 (Fin.last m) = 0) :
    boundedPrincipalPartDifferential R P A f g t 0 m
        (primitiveDegreeOne R P A t ht hinj m c x) =
      C • (x - logarithmicPart R P A t ht hinj 0 m x) := by
  apply (coord 0 (m + 1) (hinj 1)).injective
  rw [boundedDifferential_zero_coordinates, primitiveDegreeOne_coordinates,
    map_smul, map_sub, logarithmicPart_coordinates]
  exact FinitePolarLogReduction.scaled_reductionDegreeOne_of_top R G dB m C c hc
    (coord 0 (m + 1) (hinj 1) x)
    ((boundedDifferential_eq_logarithmicPart_iff R P A f g t ht hinj 0 m x).mp hx) htop

set_option maxHeartbeats 1000000 in
-- Adjacent exterior degrees retain the original quotient scalar actions during projection transport.
/-- Higher actual logarithmic reduction has one lower ordinary pole, retaining
the explicit top-tangent and lower-weight scalar conditions. -/
theorem scaled_reductionPositive_of_top (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin m, c i.castSucc * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 2) (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x =
      logarithmicPart R P A t ht hinj (q + 2) (m + 1)
        (boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x))
    (htop : C • (coord (q + 1) (m + 1) (hinj (q + 2)) x).1 (Fin.last m) = 0) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m
        (primitivePositive R P A t ht hinj q m c x) =
      C • (x - logarithmicPart R P A t ht hinj (q + 1) m x) := by
  apply (coord (q + 1) (m + 1) (hinj (q + 2))).injective
  rw [boundedDifferential_coordinates, primitivePositive_coordinates,
    map_smul, map_sub, logarithmicPart_coordinates]
  exact FinitePolarLogReduction.scaled_reductionPositive_of_top R G dB m q C c hc
    (coord (q + 1) (m + 1) (hinj (q + 2)) x)
    ((boundedDifferential_eq_logarithmicPart_iff R P A f g t ht hinj (q + 1) m x).mp hx) htop

set_option maxHeartbeats 1000000 in
-- The actual logarithmic difference is compared through its finite coefficient equivalence.
/-- Clearing all weights gives actual degree-one logarithmic reduction without
any separate top-tangent assumption. -/
theorem scaled_reductionDegreeOne (m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t 1 (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x =
      logarithmicPart R P A t ht hinj 1 (m + 1)
        (boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x)) :
    boundedPrincipalPartDifferential R P A f g t 0 m
        (primitiveDegreeOne R P A t ht hinj m c x) =
      C • (x - logarithmicPart R P A t ht hinj 0 m x) := by
  apply (coord 0 (m + 1) (hinj 1)).injective
  rw [boundedDifferential_zero_coordinates, primitiveDegreeOne_coordinates,
    map_smul, map_sub, logarithmicPart_coordinates]
  exact FinitePolarLogReduction.scaled_reductionDegreeOne R G dB m C c hc
    (coord 0 (m + 1) (hinj 1) x)
    ((boundedDifferential_eq_logarithmicPart_iff R P A f g t ht hinj 0 m x).mp hx)

set_option maxHeartbeats 1000000 in
-- Finite coefficient comparison retains both actual exterior degrees and the scaled logarithmic part.
/-- Clearing all weights gives actual logarithmic reduction in every higher degree. -/
theorem scaled_reductionPositive (q m : ℕ) (C : R) (c : Fin (m + 1) → R)
    (hc : ∀ i : Fin (m + 1), c i * ((i.val + 1 : ℕ) : R) = C)
    (x : polePrincipalParts R P A t (q + 2) (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x =
      logarithmicPart R P A t ht hinj (q + 2) (m + 1)
        (boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x)) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m
        (primitivePositive R P A t ht hinj q m c x) =
      C • (x - logarithmicPart R P A t ht hinj (q + 1) m x) := by
  apply (coord (q + 1) (m + 1) (hinj (q + 2))).injective
  rw [boundedDifferential_coordinates, primitivePositive_coordinates,
    map_smul, map_sub, logarithmicPart_coordinates]
  exact FinitePolarLogReduction.scaled_reductionPositive R G dB m q C c hc
    (coord (q + 1) (m + 1) (hinj (q + 2)) x)
    ((boundedDifferential_eq_logarithmicPart_iff R P A f g t ht hinj (q + 1) m x).mp hx)

/-- Unit weights give an actual lower-pole degree-zero correction leaving precisely
the selected logarithmic part of a degree-one input. -/
theorem unit_reductionDegreeOne (m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t 1 (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x =
      logarithmicPart R P A t ht hinj 1 (m + 1)
        (boundedPrincipalPartDifferential R P A f g t 1 (m + 1) x)) :
    boundedPrincipalPartDifferential R P A f g t 0 m
        (primitiveDegreeOne R P A t ht hinj m (fun i => ↑((u i)⁻¹)) x) =
      x - logarithmicPart R P A t ht hinj 0 m x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  exact (scaled_reductionDegreeOne R P A f g t ht hinj m 1 _ hc x hx).trans
    (one_smul R (x - logarithmicPart R P A t ht hinj 0 m x))

/-- Unit weights give an actual lower-pole correction leaving precisely the
selected logarithmic part in every higher degree. -/
theorem unit_reductionPositive (q m : ℕ) (u : Fin (m + 1) → Rˣ)
    (hu : ∀ i : Fin (m + 1), (u i : R) = ((i.val + 1 : ℕ) : R))
    (x : polePrincipalParts R P A t (q + 2) (m + 1))
    (hx : boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x =
      logarithmicPart R P A t ht hinj (q + 2) (m + 1)
        (boundedPrincipalPartDifferential R P A f g t (q + 2) (m + 1) x)) :
    boundedPrincipalPartDifferential R P A f g t (q + 1) m
        (primitivePositive R P A t ht hinj q m (fun i => ↑((u i)⁻¹)) x) =
      x - logarithmicPart R P A t ht hinj (q + 1) m x := by
  have hc (i : Fin (m + 1)) : (↑((u i)⁻¹) : R) * ((i.val + 1 : ℕ) : R) = 1 := by
    rw [← hu]
    simp
  exact (scaled_reductionPositive R P A f g t ht hinj q m 1 _ hc x hx).trans
    (one_smul R (x - logarithmicPart R P A t ht hinj (q + 1) m x))

end Projective.PrincipalPartPolarCalculus
