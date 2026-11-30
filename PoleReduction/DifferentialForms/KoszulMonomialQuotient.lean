import PoleReduction.DifferentialForms.KoszulGradedComplex
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Homogeneous pieces of a quotient by coordinate powers -/

noncomputable section
open MvPolynomial

namespace Projective.Koszul

variable {R σ : Type*} [CommRing R]

/-- The coordinate-power ideal used for the Hilbert-function comparison. -/
def coordinatePowerIdeal (R σ : Type*) [CommRing R] (d : ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range fun i : σ => (X i ^ d : MvPolynomial σ R))

theorem mem_coordinatePowerIdeal_iff (d : ℕ) (p : MvPolynomial σ R) :
    p ∈ coordinatePowerIdeal R σ d ↔ ∀ m ∈ p.support, ∃ i, d ≤ m i := by
  classical
  have hI : coordinatePowerIdeal R σ d =
      Ideal.span ((fun m => monomial m (1 : R)) '' Set.range fun i : σ => Finsupp.single i d) := by
    simp only [coordinatePowerIdeal, ← Set.range_comp, Function.comp_def, ← X_pow_eq_monomial]
  rw [hI, mem_ideal_span_monomial_image]
  constructor
  · intro hp m hm
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hp m hm
    exact ⟨i, by simpa using hi i⟩
  · intro hp m hm
    obtain ⟨i, hi⟩ := hp m hm
    refine ⟨Finsupp.single i d, Set.mem_range_self i, ?_⟩
    intro j
    by_cases hij : i = j
    · subst j; simpa using hi
    · simp [hij]

/-- Retain precisely the monomials in S. -/
def selectMonomials (S : Set (σ →₀ ℕ)) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := by
  classical
  exact (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ
    Finsupp.restrictDom R R S ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem coeff_selectMonomials (S : Set (σ →₀ ℕ)) [DecidablePred (· ∈ S)]
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (selectMonomials S p).coeff m = if m ∈ S then p.coeff m else 0 := by
  classical
  simp [selectMonomials, MvPolynomial, Finsupp.filter_apply]

def boundedExponents (σ : Type*) (d : ℕ) : Set (σ →₀ ℕ) := {m | ∀ i, m i < d}

def boundedMonomials (σ : Type*) (d : ℕ) (q : ℤ) : Set (σ →₀ ℕ) :=
  {m | (m.degree : ℤ) = q ∧ m ∈ boundedExponents σ d}

theorem sub_select_bounded_mem (d : ℕ) (p : MvPolynomial σ R) :
    p - selectMonomials (boundedExponents σ d) p ∈ coordinatePowerIdeal R σ d := by
  classical
  apply (mem_coordinatePowerIdeal_iff d _).mpr
  intro m hm
  by_contra h
  have hb : m ∈ boundedExponents σ d := by
    intro i
    exact Nat.lt_of_not_ge (fun hi => h ⟨i, hi⟩)
  have hc : (p - selectMonomials (boundedExponents σ d) p).coeff m = 0 := by
    simp only [coeff_sub, coeff_selectMonomials, ite_eq_left hb, sub_self]
  exact mem_support_iff.mp hm hc

theorem select_bounded_mem_restrictSupport (d : ℕ) (q : ℤ) (p : MvPolynomial σ R)
    (hp : p.IsWeightedHomogeneous (1 : σ → ℤ) q) :
    selectMonomials (boundedExponents σ d) p ∈ restrictSupport R (boundedMonomials σ d q) := by
  classical
  apply (mem_restrictSupport_iff R).mpr
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_selectMonomials] at hc
  split_ifs at hc with hb
  · exact ⟨by rw [← weight_one_int]; exact hp hc, hb⟩
  · exact False.elim (hc rfl)

theorem eq_zero_of_mem_coordinatePowerIdeal_of_bounded (d : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ coordinatePowerIdeal R σ d) (hb : p ∈ restrictSupport R (boundedExponents σ d)) :
    p = 0 := by
  apply MvPolynomial.ext
  intro m
  change p.coeff m = 0
  by_contra hm
  obtain ⟨i, hi⟩ := (mem_coordinatePowerIdeal_iff d p).mp hp m (mem_support_iff.mpr hm)
  have hlt := hb (mem_support_iff.mpr hm) i
  omega

theorem bounded_support_homogeneous (d : ℕ) (q : ℤ) (p : MvPolynomial σ R)
    (hp : p ∈ restrictSupport R (boundedMonomials σ d q)) :
    p.IsWeightedHomogeneous (1 : σ → ℤ) q := by
  intro m hm
  rw [weight_one_int]
  exact (hp (mem_support_iff.mpr hm)).1

/-- The surviving degree-q monomials map into the degree-q quotient image. -/
def boundedPieceToQuotient (d : ℕ) (q : ℤ) :
    restrictSupport R (boundedMonomials σ d q) →ₗ[R]
      quotientPiece (coordinatePowerIdeal R σ d) q where
  toFun p := ⟨(coordinatePowerIdeal R σ d).mkQ p,
    ⟨⟨p.val, bounded_support_homogeneous d q p.val p.property⟩, rfl⟩⟩
  map_add' a b := Subtype.ext (map_add ((coordinatePowerIdeal R σ d).mkQ) a.val b.val)
  map_smul' a b := Subtype.ext
    (map_smul ((coordinatePowerIdeal R σ d).mkQ.restrictScalars R) a b.val)

theorem boundedPieceToQuotient_injective (d : ℕ) (q : ℤ) :
    Function.Injective (boundedPieceToQuotient (R := R) (σ := σ) d q) := by
  intro a b hab
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_coordinatePowerIdeal_of_bounded d (a.val - b.val)
  · exact (Submodule.Quotient.eq _).mp (congrArg Subtype.val hab)
  · have hsub := Submodule.sub_mem
      (restrictSupport R (boundedMonomials σ d q)) a.property b.property
    exact restrictSupport_mono R (fun _ h => h.2) hsub

theorem boundedPieceToQuotient_surjective (d : ℕ) (q : ℤ) :
    Function.Surjective (boundedPieceToQuotient (R := R) (σ := σ) d q) := by
  intro z
  obtain ⟨p, hp⟩ := z.property
  refine ⟨⟨selectMonomials (boundedExponents σ d) p.val,
    select_bounded_mem_restrictSupport d q p.val p.property⟩, Subtype.ext ?_⟩
  change (coordinatePowerIdeal R σ d).mkQ
    (selectMonomials (boundedExponents σ d) p.val) = z.val
  apply Eq.trans _ hp
  apply (Submodule.Quotient.eq _).mpr
  change selectMonomials (boundedExponents σ d) p.val - p.val ∈ coordinatePowerIdeal R σ d
  have h := (coordinatePowerIdeal R σ d).neg_mem (sub_select_bounded_mem d p.val)
  simpa only [neg_sub] using h

/-- A concrete monomial model for every homogeneous piece of the coordinate-power quotient. -/
def boundedPieceEquiv (d : ℕ) (q : ℤ) :
    restrictSupport R (boundedMonomials σ d q) ≃ₗ[R] quotientPiece (coordinatePowerIdeal R σ d) q :=
  LinearEquiv.ofBijective (boundedPieceToQuotient d q)
    ⟨boundedPieceToQuotient_injective d q, boundedPieceToQuotient_surjective d q⟩

def boundedPieceBasis (d : ℕ) (q : ℤ) :
    Module.Basis (boundedMonomials σ d q) R (quotientPiece (coordinatePowerIdeal R σ d) q) :=
  (MvPolynomial.basisRestrictSupport R _).map (boundedPieceEquiv d q)

theorem finrank_quotientPiece_coordinatePowerIdeal {K : Type*} [Field K] (d : ℕ) (q : ℤ) :
    Module.finrank K (quotientPiece (coordinatePowerIdeal K σ d) q) =
      Nat.card (boundedMonomials σ d q) := by
  rw [← (boundedPieceEquiv (R := K) (σ := σ) d q).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)

instance boundedMonomials_finite [Finite σ] (d : ℕ) (q : ℤ) :
    Finite (boundedMonomials σ d q) := by
  apply Set.Finite.to_subtype
  apply (Finsupp.finite_of_degree_le q.toNat).subset
  intro m hm
  have hq := hm.1
  change m.degree ≤ q.toNat
  omega

theorem degree_le_of_bounded [Fintype σ] (d : ℕ) (m : σ →₀ ℕ)
    (hm : m ∈ boundedExponents σ d) : m.degree ≤ Fintype.card σ * (d - 1) := by
  rw [Finsupp.degree_eq_sum]
  calc
    ∑ i, m i ≤ ∑ _i : σ, (d - 1) := Finset.sum_le_sum (fun i _ => by
      have h := hm i
      omega)
    _ = Fintype.card σ * (d - 1) := by simp

theorem boundedMonomials_eq_empty_of_gt [Fintype σ] (d : ℕ) (q : ℤ)
    (hq : (Fintype.card σ * (d - 1) : ℕ) < q) : boundedMonomials σ d q = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro m hm
  have hle := degree_le_of_bounded d m hm.2
  have hdeg := hm.1
  omega

def topExponent (σ : Type*) [Finite σ] (d : ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => d - 1)

theorem boundedMonomials_top [Fintype σ] (d : ℕ) (hd : 0 < d) :
    boundedMonomials σ d (Fintype.card σ * (d - 1) : ℕ) = {topExponent σ d} := by
  ext m
  constructor
  · intro hm
    apply Set.mem_singleton_iff.mpr
    apply Finsupp.ext
    intro i
    have hle (j : σ) (_ : j ∈ Finset.univ) : m j ≤ d - 1 := by
      have h := hm.2 j
      omega
    have hsum : ∑ j, m j = ∑ _j : σ, (d - 1) := by
      have hdeg : m.degree = Fintype.card σ * (d - 1) := by exact_mod_cast hm.1
      simpa [Finsupp.degree_eq_sum] using hdeg
    have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
    exact hi
  · rintro rfl
    constructor
    · simp [topExponent, Finsupp.degree_eq_sum]
    · intro i
      change d - 1 < d
      omega

end Projective.Koszul
