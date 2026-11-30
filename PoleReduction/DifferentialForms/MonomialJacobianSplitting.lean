import PoleReduction.DifferentialForms.GriffithsMonomialLifts
import PoleReduction.DifferentialForms.IntegralReductionSplitting

/-! # Fixed integral decompositions with selected monomial remainders

Every full homogeneous numerator has a fixed linear decomposition into selected
residue-basis monomial lifts and homogeneous Jacobian terms. The construction
uses freeness of the full numerator module, not of the Jacobian quotient.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module
open scoped BigOperators

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] {n D : ℕ}

local instance monomialIndexFintype (f : MvPolynomial (Fin n) (WittVector p k)) (q : ℤ) :
    Fintype (wittJacobianMonomialIndex f q) := Fintype.ofFinite _

/-- Form a homogeneous polynomial from the selected integral monomial lifts. -/
def wittMonomialCombination (f : MvPolynomial (Fin n) (WittVector p k)) (m : ℕ) :
    (wittJacobianMonomialIndex f (m : ℤ) → WittVector p k) →ₗ[WittVector p k]
      coefficientSpace (WittVector p k) (Fin n) (m : ℤ) where
  toFun c := ∑ u, c u • wittJacobianMonomialLift f (m : ℤ) u
  map_add' c e := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The combined monomial-remainder and Jacobian numerator map. -/
def monomialJacobianCombination
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (m : ℕ) :
    ((wittJacobianMonomialIndex f (m : ℤ) → WittVector p k) ×
      ((i : Fin n) → coefficientSpace (WittVector p k) (Fin n)
        ((m : ℤ) - ((D - 1 : ℕ) : ℤ)))) →ₗ[WittVector p k]
      coefficientSpace (WittVector p k) (Fin n) (m : ℤ) :=
  (wittMonomialCombination f m).comp (LinearMap.fst _ _ _) +
    (homogeneousCombination (fun i => pderiv i f) (D - 1) (fun _ => hf.pderiv) m).comp
      (LinearMap.snd _ _ _)

/-- Its value is the displayed monomial remainder plus the actual Jacobian combination. -/
theorem monomialJacobianCombination_val
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (m : ℕ)
    (c : wittJacobianMonomialIndex f (m : ℤ) → WittVector p k)
    (a : (i : Fin n) → coefficientSpace (WittVector p k) (Fin n)
      ((m : ℤ) - ((D - 1 : ℕ) : ℤ))) :
    (monomialJacobianCombination f hf m (c, a)).val =
      (wittMonomialCombination f m c).val + ∑ i, (a i).val * pderiv i f := rfl

/-- A fixed linear decomposition of all degree-m numerators. -/
structure MonomialJacobianSplitting
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (m : ℕ) where
  sectionMap : coefficientSpace (WittVector p k) (Fin n) (m : ℤ) →ₗ[WittVector p k]
    ((wittJacobianMonomialIndex f (m : ℤ) → WittVector p k) ×
      ((i : Fin n) → coefficientSpace (WittVector p k) (Fin n)
        ((m : ℤ) - ((D - 1 : ℕ) : ℤ))))
  right_inv : (monomialJacobianCombination f hf m).comp sectionMap = LinearMap.id

section Existence
variable [CharP k p] [PerfectRing k p]

/-- Nakayama generation of the quotient makes the full homogeneous combination surjective. -/
theorem monomialJacobianCombination_surjective
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (m : ℕ) :
    Function.Surjective (monomialJacobianCombination f hf m) := by
  classical
  let R := WittVector p k
  let I := Ideal.span (Set.range fun i => pderiv i f)
  intro b
  let z : quotientPiece I (m : ℤ) := ⟨I.mkQ b.val, ⟨b, rfl⟩⟩
  have hz : z ∈ Submodule.span R (Set.range (wittJacobianMonomialClass f (m : ℤ))) := by
    rw [wittJacobianMonomialClass_span f hf]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hz
  let r := wittMonomialCombination f m c
  have he : I.mkQ r.val = I.mkQ b.val := by
    have h := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    calc
      I.mkQ r.val =
          ∑ u, c u • I.mkQ (wittJacobianMonomialLift f (m : ℤ) u).val := by
        change I.mkQ ((∑ u, c u • wittJacobianMonomialLift f (m : ℤ) u).val) = _
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        change (I.mkQ.restrictScalars R) (∑ u, c u •
          (wittJacobianMonomialLift f (m : ℤ) u).val) = _
        rw [map_sum]
        exact Finset.sum_congr rfl (fun u _ => (I.mkQ.restrictScalars R).map_smul _ _)
      _ = I.mkQ b.val := h
  have hmem : b.val - r.val ∈ I :=
    (Submodule.Quotient.eq I).mp he.symm
  have hhom : (b.val - r.val).IsHomogeneous m :=
    homogeneous_nat_of_int (b.property.sub r.property)
  obtain ⟨a, ha, hsum⟩ := homogeneous_ideal_decomposition (fun i => pderiv i f)
    (D - 1) (fun _ => hf.pderiv) (b.val - r.val) m hhom hmem
  refine ⟨(c, fun i => ⟨a i, ha i⟩), Subtype.ext ?_⟩
  rw [monomialJacobianCombination_val]
  change r.val + ∑ i, a i * pderiv i f = b.val
  rw [hsum]
  abel

/-- There is one integral linear section for the full homogeneous numerator module. -/
theorem monomialJacobianSplitting_nonempty
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (m : ℕ) :
    Nonempty (MonomialJacobianSplitting f hf m) := by
  obtain ⟨s, hs⟩ := (monomialJacobianCombination f hf m).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (monomialJacobianCombination_surjective f hf m))
  exact ⟨⟨s, hs⟩⟩

/-- Choose the section once, before applying it to any numerator. -/
def wittMonomialJacobianSplitting
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (m : ℕ) :
    MonomialJacobianSplitting f hf m := (monomialJacobianSplitting_nonempty f hf m).some

end Existence

namespace MonomialJacobianSplitting

variable {f : MvPolynomial (Fin n) (WittVector p k)} {hf : f.IsHomogeneous D} {m : ℕ}

/-- The selected monomial coefficients, as a linear map of the original numerator. -/
def remainderCoefficients (s : MonomialJacobianSplitting f hf m) :
    coefficientSpace (WittVector p k) (Fin n) (m : ℤ) →ₗ[WittVector p k]
      (wittJacobianMonomialIndex f (m : ℤ) → WittVector p k) :=
  (LinearMap.fst _ _ _).comp s.sectionMap

/-- The selected monomial remainder, as a homogeneous linear map. -/
def remainder (s : MonomialJacobianSplitting f hf m) :
    coefficientSpace (WittVector p k) (Fin n) (m : ℤ) →ₗ[WittVector p k]
      coefficientSpace (WittVector p k) (Fin n) (m : ℤ) :=
  (wittMonomialCombination f m).comp s.remainderCoefficients

/-- Each Jacobian coefficient is homogeneous and linear in the original numerator. -/
def coefficient (s : MonomialJacobianSplitting f hf m) (i : Fin n) :
    coefficientSpace (WittVector p k) (Fin n) (m : ℤ) →ₗ[WittVector p k]
      MvPolynomial (Fin n) (WittVector p k) :=
  (coefficientSpace (WittVector p k) (Fin n) ((m : ℤ) - ((D - 1 : ℕ) : ℤ))).subtype.comp
    ((LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp s.sectionMap))

/-- The chosen monomial remainder plus Jacobian terms is the original numerator. -/
theorem equation (s : MonomialJacobianSplitting f hf m)
    (b : coefficientSpace (WittVector p k) (Fin n) (m : ℤ)) :
    (s.remainder b).val + ∑ i, s.coefficient i b * pderiv i f = b.val :=
  congrArg Subtype.val (LinearMap.congr_fun s.right_inv b)

/-- Every Jacobian coefficient has the required homogeneous degree. -/
theorem coefficient_homogeneous (s : MonomialJacobianSplitting f hf m)
    (b : coefficientSpace (WittVector p k) (Fin n) (m : ℤ)) (i : Fin n) :
    (s.coefficient i b).IsWeightedHomogeneous (1 : Fin n → ℤ)
      ((m : ℤ) - ((D - 1 : ℕ) : ℤ)) :=
  ((s.sectionMap b).2 i).property

/-- Divergence of the selected Jacobian coefficients. -/
def reductionOperator (s : MonomialJacobianSplitting f hf m) :
    coefficientSpace (WittVector p k) (Fin n) (m : ℤ) →ₗ[WittVector p k]
      MvPolynomial (Fin n) (WittVector p k) :=
  ∑ i, (pderiv i).toLinearMap.comp (s.coefficient i)

/-- Its formula uses the actual ordinary partial derivatives. -/
theorem reductionOperator_apply (s : MonomialJacobianSplitting f hf m)
    (b : coefficientSpace (WittVector p k) (Fin n) (m : ℤ)) :
    s.reductionOperator b = ∑ i, pderiv i (s.coefficient i b) := by
  simp only [reductionOperator, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]

/-- The divergence lowers the homogeneous degree by D, including negative zero pieces. -/
theorem reductionOperator_homogeneous (s : MonomialJacobianSplitting f hf m)
    (hD : 1 ≤ D) (b : coefficientSpace (WittVector p k) (Fin n) (m : ℤ)) :
    (s.reductionOperator b).IsWeightedHomogeneous (1 : Fin n → ℤ) ((m : ℤ) - (D : ℤ)) := by
  rw [reductionOperator_apply]
  have he : (m : ℤ) - ((D - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - (D : ℤ) := by
    rw [Nat.cast_sub hD]
    ring
  rw [← he]
  apply Submodule.sum_mem (coefficientSpace (WittVector p k) (Fin n) _)
  intro i _
  exact DifferentialForms.pderiv_weighted_homogeneous (WittVector p k)
    (s.coefficient_homogeneous b i) i

end MonomialJacobianSplitting

section IntegerDegree
variable [CharP k p] [PerfectRing k p]

/-- Every integer-degree numerator decomposes into the selected monomial lifts
and homogeneous Jacobian terms. Negative degrees give the zero decomposition. -/
theorem exists_witt_monomialJacobian_decomposition
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D)
    (q : ℤ) (b : coefficientSpace (WittVector p k) (Fin n) q) :
    ∃ (c : wittJacobianMonomialIndex f q → WittVector p k)
      (a : Fin n → MvPolynomial (Fin n) (WittVector p k)),
      (∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ)
        (q - ((D - 1 : ℕ) : ℤ))) ∧
      (∑ u, c u • (wittJacobianMonomialLift f q u).val) +
        ∑ i, a i * pderiv i f = b.val := by
  classical
  by_cases hq : 0 ≤ q
  · lift q to ℕ using hq
    let s := wittMonomialJacobianSplitting f hf q
    refine ⟨s.remainderCoefficients b, fun i => s.coefficient i b,
      fun i => s.coefficient_homogeneous b i, ?_⟩
    have h := s.equation b
    simpa only [MonomialJacobianSplitting.remainder, LinearMap.comp_apply,
      wittMonomialCombination, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sum, Submodule.coe_smul] using h
  · have hb : b.val = 0 :=
      coefficientsHomogeneous_eq_zero_of_neg 0 q (lt_of_not_ge hq) b.val b.property
    refine ⟨0, 0, fun _ => ?_, ?_⟩
    · exact (coefficientSpace (WittVector p k) (Fin n)
        (q - ((D - 1 : ℕ) : ℤ))).zero_mem
    · simp [hb]

end IntegerDegree
end Projective.Koszul
