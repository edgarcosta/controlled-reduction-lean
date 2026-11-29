import PoleReduction.DifferentialForms.WittJacobianReduction
import Mathlib.Algebra.Module.Projective

/-! # Fixed integral linear splittings and their reduction operators -/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

variable {R σ : Type*} [CommRing R]

instance coefficientSpace_free (q : ℤ) : Module.Free R (coefficientSpace R σ q) := by
  rw [coefficientSpace, weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_basis (basisRestrictSupport R _)

variable {n : ℕ}

/-- The homogeneous numerator map whose integral right inverse is a splitting. -/
def homogeneousCombination (g : Fin n → MvPolynomial (Fin n) R)
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℕ) :
    ((i : Fin n) → coefficientSpace R (Fin n) ((m : ℤ) - (d : ℤ))) →ₗ[R]
      coefficientSpace R (Fin n) (m : ℤ) where
  toFun a := ⟨∑ i, (a i).val * g i, by
    apply Submodule.sum_mem
    intro i _
    have h := (a i).property.mul (homogeneous_int_of_nat (hg i))
    simpa only [coefficientSpace, mem_weightedHomogeneousSubmodule, sub_add_cancel] using h⟩
  map_add' a b := by
    apply Subtype.ext
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    apply Subtype.ext
    simp [Finset.smul_sum]

/-- A fixed integral linear choice of numerator coefficients. -/
structure HomogeneousSplitting (g : Fin n → MvPolynomial (Fin n) R)
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℕ) where
  sectionMap : coefficientSpace R (Fin n) (m : ℤ) →ₗ[R]
    ((i : Fin n) → coefficientSpace R (Fin n) ((m : ℤ) - (d : ℤ)))
  right_inv : (homogeneousCombination g d hg m).comp sectionMap = LinearMap.id

theorem homogeneousSplitting_nonempty
    (g : Fin n → MvPolynomial (Fin n) R)
    (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (m : ℕ)
    (hmem : ∀ b : MvPolynomial (Fin n) R, b.IsHomogeneous m → b ∈ Ideal.span (Set.range g)) :
    Nonempty (HomogeneousSplitting g d hg m) := by
  have hsurj : Function.Surjective (homogeneousCombination g d hg m) := by
    intro b
    obtain ⟨a, ha, hsum⟩ := homogeneous_ideal_decomposition g d hg b.val m
      (homogeneous_nat_of_int b.property) (hmem b.val (homogeneous_nat_of_int b.property))
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext hsum⟩
  obtain ⟨s, hs⟩ := (homogeneousCombination g d hg m).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨⟨s, hs⟩⟩

namespace HomogeneousSplitting

variable {g : Fin n → MvPolynomial (Fin n) R} {d m : ℕ}
  {hg : ∀ i, (g i).IsHomogeneous d}

def coefficient (s : HomogeneousSplitting g d hg m) (i : Fin n) :
    coefficientSpace R (Fin n) (m : ℤ) →ₗ[R] MvPolynomial (Fin n) R :=
  (coefficientSpace R (Fin n) ((m : ℤ) - (d : ℤ))).subtype.comp
    ((LinearMap.proj i).comp s.sectionMap)

theorem equation (s : HomogeneousSplitting g d hg m)
    (b : coefficientSpace R (Fin n) (m : ℤ)) :
    ∑ i, s.coefficient i b * g i = b.val :=
  congrArg Subtype.val (LinearMap.congr_fun s.right_inv b)

/-- The numerator of the reduction operator, before division by the pole index. -/
def reductionOperator (s : HomogeneousSplitting g d hg m) :
    coefficientSpace R (Fin n) (m : ℤ) →ₗ[R] MvPolynomial (Fin n) R :=
  ∑ i, (pderiv i).toLinearMap.comp (s.coefficient i)

theorem reductionOperator_apply (s : HomogeneousSplitting g d hg m)
    (b : coefficientSpace R (Fin n) (m : ℤ)) :
    s.reductionOperator b = ∑ i, pderiv i (s.coefficient i b) := by
  simp [reductionOperator]

theorem reductionOperator_homogeneous (s : HomogeneousSplitting g d hg m)
    (b : coefficientSpace R (Fin n) (m : ℤ)) :
    (s.reductionOperator b).IsWeightedHomogeneous (1 : Fin n → ℤ)
      ((m : ℤ) - (d : ℤ) - 1) := by
  rw [reductionOperator_apply]
  apply Submodule.sum_mem (weightedHomogeneousSubmodule R (1 : Fin n → ℤ) _)
  intro i _
  exact DifferentialForms.pderiv_weighted_homogeneous R (s.sectionMap b i).property i

end HomogeneousSplitting

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- The residue criterion produces a fixed integral linear splitting, not just
an individual decomposition for each numerator. -/
theorem witt_homogeneousSplitting_nonempty {D : ℕ}
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j =>
      pderiv j (map WittVector.constantCoeff f)))
    (m : ℕ) (hm : n * (D - 2) < m) :
    Nonempty (HomogeneousSplitting (fun i => pderiv i f) (D - 1) (fun _ => hf.pderiv) m) := by
  apply homogeneousSplitting_nonempty
  intro b hb
  obtain ⟨a, _, ha⟩ := witt_homogeneous_jacobian_decomposition f hf hpowers b m hb hm
  rw [← ha]
  exact Submodule.sum_mem _ (fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))

end Projective.Koszul

namespace Projective.DifferentialForms

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {n D m : ℕ}
  [Algebra (MvPolynomial (Fin (n + 1)) R) A]
  [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

/-- Every fixed splitting gives the same reduction identity on the actual forms. -/
theorem splitting_pole_reduction
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f.IsHomogeneous D)
    (s : Koszul.HomogeneousSplitting (fun i => pderiv i f) (D - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 1)) (m : ℤ))
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) R) A f = 1) (l : ℕ) :
    l • (exactDifferentialSpan R A n).mkQ (poleForm R A u b.val (l + 1)) =
      (exactDifferentialSpan R A n).mkQ (poleForm R A u (s.reductionOperator b) l) := by
  simpa only [Koszul.HomogeneousSplitting.reductionOperator_apply, numeratorDivergence] using
    polynomial_pole_reduction R A f b.val (fun i => s.coefficient i b) (s.equation b) u hu l

/-- The reduced form class is independent of the chosen integral splitting. -/
theorem splitting_reduction_class_independent
    (f : MvPolynomial (Fin (n + 1)) R) (hf : f.IsHomogeneous D)
    (s t : Koszul.HomogeneousSplitting
      (fun i => pderiv i f) (D - 1) (fun _ => hf.pderiv) m)
    (b : Koszul.coefficientSpace R (Fin (n + 1)) (m : ℤ))
    (u : A) (hu : u * algebraMap (MvPolynomial (Fin (n + 1)) R) A f = 1) (l : ℕ) :
    (exactDifferentialSpan R A n).mkQ (poleForm R A u (s.reductionOperator b) l) =
      (exactDifferentialSpan R A n).mkQ (poleForm R A u (t.reductionOperator b) l) :=
  (splitting_pole_reduction R A f hf s b u hu l).symm.trans
    (splitting_pole_reduction R A f hf t b u hu l)

end Projective.DifferentialForms
