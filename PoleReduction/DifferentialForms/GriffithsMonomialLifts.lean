import PoleReduction.DifferentialForms.GradedMonomialBasis
import PoleReduction.DifferentialForms.SmoothWittReduction

/-! # Integral lifts of actual residue quotient monomial bases

The same exponent vectors give integral generators of each homogeneous quotient
piece by Nakayama. This is generation of the Jacobian quotient; no cohomology
lattice identification or independence over the integral ring is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module
open scoped BigOperators

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module

variable {R K σ ι : Type*} [CommRing R] [Field K]

/-- Coefficient reduction preserves the exact integer homogeneous degree. -/
theorem homogeneous_map_of_weighted (φ : R →+* K) {p : MvPolynomial σ R} {q : ℤ}
    (hp : p.IsWeightedHomogeneous (1 : σ → ℤ) q) :
    (map φ p).IsWeightedHomogeneous (1 : σ → ℤ) q := by
  intro u hu
  apply hp
  intro hz
  exact hu (by rw [coeff_map, hz, map_zero])

/-- The index set selected from the actual residue quotient. -/
abbrev residueMonomialIndex (φ : R →+* K) (g : ι → MvPolynomial σ R) (q : ℤ) :=
  quotientMonomialBasisIndex K σ (Ideal.span (Set.range fun i => map φ (g i))) q

/-- Lift the selected residue exponent vector with coefficient one. -/
def liftedResidueMonomial (φ : R →+* K) (g : ι → MvPolynomial σ R) (q : ℤ)
    (u : residueMonomialIndex φ g q) : coefficientSpace R σ q :=
  homogeneousMonomial R σ q u.val

/-- Its class in the actual integral homogeneous quotient piece. -/
def liftedResidueClass (φ : R →+* K) (g : ι → MvPolynomial σ R) (q : ℤ)
    (u : residueMonomialIndex φ g q) : quotientPiece (Ideal.span (Set.range g)) q :=
  quotientMonomial R σ (Ideal.span (Set.range g)) q u.val

/-- The chosen lifts reduce to exactly the chosen residue-field basis vectors. -/
theorem liftedResidueMonomial_reduces (φ : R →+* K) (g : ι → MvPolynomial σ R) (q : ℤ)
    (u : residueMonomialIndex φ g q) :
    (Ideal.span (Set.range fun i => map φ (g i))).mkQ
        (map φ (liftedResidueMonomial φ g q u).val) =
      (quotientMonomialBasis K σ (Ideal.span (Set.range fun i => map φ (g i))) q u).val := by
  rw [quotientMonomialBasis_val]
  simp only [liftedResidueMonomial, homogeneousMonomial_val, map_monomial, map_one]

/-- Residue monomial bases lift to integral generators in every integer degree. -/
theorem quotientMonomial_span_of_residue_basis [Finite σ] [Finite ι]
    (φ : R →+* K) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r) (hπ : π ∈ Ideal.jacobson (⊥ : Ideal R))
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (q : ℤ)
    {β : Type*} (v : β → degreeMonomials σ q)
    (B : Basis β K (quotientPiece (Ideal.span (Set.range fun i => map φ (g i))) q))
    (hv : ∀ i, B i = quotientMonomial K σ _ q (v i)) :
    Submodule.span R (Set.range fun i => quotientMonomial R σ (Ideal.span (Set.range g)) q (v i)) =
      ⊤ := by
  classical
  let I := Ideal.span (Set.range g)
  let J := Ideal.span (Set.range fun i => map φ (g i))
  let M := quotientPiece I q
  let N : Submodule R M := Submodule.span R (Set.range fun i => quotientMonomial R σ I q (v i))
  let : Finite β := Module.Finite.finite_basis B
  let : Fintype β := Fintype.ofFinite β
  have hmap_smul (a : R) (P : MvPolynomial σ R) :
      map φ (a • P) = φ a • map φ P := by
    rw [← C_mul', map_mul, map_C, C_mul']
  apply top_le_iff.mp
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {π}) Module.Finite.fg_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  intro z _
  obtain ⟨p, hp⟩ := z.property
  let zbar : quotientPiece J q := ⟨J.mkQ (map φ p.val),
    ⟨⟨map φ p.val, homogeneous_map_of_weighted φ p.property⟩, rfl⟩⟩
  choose a ha using fun u : β => hφ (B.repr zbar u)
  let c : MvPolynomial σ R := ∑ u : β, a u • monomial (v u).val 1
  have hc : c.IsWeightedHomogeneous (1 : σ → ℤ) q := by
    apply Submodule.sum_mem (coefficientSpace R σ q)
    intro u _
    exact Submodule.smul_mem _ _ (isWeightedHomogeneous_monomial _ _ _ (v u).property)
  let y : M := ∑ u : β, a u • quotientMonomial R σ I q (v u)
  have hy : y ∈ N := by
    apply Submodule.sum_mem
    intro u _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))
  have hyval : y.val = I.mkQ c := by
    simp only [y, Submodule.coe_sum, Submodule.coe_smul]
    change (∑ u : β, a u • I.mkQ (monomial (v u).val 1)) =
      (I.mkQ.restrictScalars R) (∑ u : β, a u • monomial (v u).val 1)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun u _ =>
      ((I.mkQ.restrictScalars R).map_smul (a u) _).symm)
  have hres : map φ (p.val - c) ∈ J := by
    apply (Submodule.Quotient.mk_eq_zero J).mp
    change J.mkQ (map φ (p.val - c)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    have hb := congrArg Subtype.val (B.sum_repr zbar)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hb
    change (∑ u : β, (B.repr zbar u) • (B u).val) = J.mkQ (map φ p.val) at hb
    calc
      J.mkQ (map φ p.val) = ∑ u : β, (B.repr zbar u) • (B u).val := hb.symm
      _ = J.mkQ (map φ c) := by
        simp only [c, map_sum, hmap_smul, map_monomial, map_one]
        change (∑ u : β, (B.repr zbar u) • (B u).val) =
          ∑ u : β, (J.mkQ.restrictScalars K) (φ (a u) • monomial (v u).val 1)
        apply Finset.sum_congr rfl
        intro u _
        rw [map_smul, ha]
        rw [hv]
        rfl
  obtain ⟨b, t, hb, hpt⟩ := lift_ideal_membership_mod_scalar φ hφ π hker g (p.val - c) hres
  let proj : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
    weightedHomogeneousComponent (1 : σ → ℤ) q
  have hproj : p.val - c = proj b + π • proj t := by
    have h := congrArg proj hpt
    simpa only [proj, map_sub, map_add, map_smul,
      p.property.weightedHomogeneousComponent_same, hc.weightedHomogeneousComponent_same] using h
  have hb' : proj b ∈ I := weightedComponent_mem_ideal g d hg hb q
  let w : M := ⟨I.mkQ (proj t),
    ⟨⟨proj t, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩, rfl⟩⟩
  have hz : z = y + π • w := by
    apply Subtype.ext
    change z.val = y.val + π • I.mkQ (proj t)
    rw [← hp, hyval]
    have h := congrArg (I.mkQ.restrictScalars R) hproj
    have hbzero : I.mkQ (proj b) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hb'
    simp only [map_sub, map_add, map_smul, LinearMap.restrictScalars_apply, hbzero, zero_add] at h
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  refine Submodule.mem_sup.mpr ⟨y, hy, π • w, ?_, hz.symm⟩
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π)) Submodule.mem_top

/-- The selected residue monomials lift to integral generators in every integer degree. -/
theorem liftedResidueClass_span [Finite σ] [Finite ι]
    (φ : R →+* K) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r) (hπ : π ∈ Ideal.jacobson (⊥ : Ideal R))
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d) (q : ℤ) :
    Submodule.span R (Set.range (liftedResidueClass φ g q)) = ⊤ :=
  quotientMonomial_span_of_residue_basis φ hφ π hker hπ g d hg q Subtype.val
    (quotientMonomialBasis K σ _ q) (quotientMonomialBasis_apply K σ _ q)

section Witt

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {n D : ℕ}

/-- The selected residue Jacobian monomial exponents, for the actual polynomial. -/
abbrev wittJacobianMonomialIndex (f : MvPolynomial (Fin n) (WittVector p k)) (q : ℤ) :=
  residueMonomialIndex WittVector.constantCoeff (fun i => pderiv i f) q

/-- Lift those exact exponent vectors with coefficient one over the Witt vectors. -/
abbrev wittJacobianMonomialLift (f : MvPolynomial (Fin n) (WittVector p k)) (q : ℤ)
    (u : wittJacobianMonomialIndex f q) :=
  liftedResidueMonomial WittVector.constantCoeff (fun i => pderiv i f) q u

/-- The selected lifted class in the actual integral Jacobian quotient piece. -/
abbrev wittJacobianMonomialClass (f : MvPolynomial (Fin n) (WittVector p k)) (q : ℤ)
    (u : wittJacobianMonomialIndex f q) :=
  liftedResidueClass WittVector.constantCoeff (fun i => pderiv i f) q u

omit [CharP k p] [PerfectRing k p] in
/-- Coefficient reduction of partials is the actual residue Jacobian ideal. -/
theorem wittJacobian_residueIdeal (f : MvPolynomial (Fin n) (WittVector p k)) :
    Ideal.span (Set.range fun i => map WittVector.constantCoeff (pderiv i f)) =
      Ideal.span (Set.range fun i => pderiv i (map WittVector.constantCoeff f)) := by
  simp only [pderiv_map]

/-- The chosen residue monomials generate every integral homogeneous Jacobian piece. -/
theorem wittJacobianMonomialClass_span
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D) (q : ℤ) :
    Submodule.span (WittVector p k) (Set.range (wittJacobianMonomialClass f q)) = ⊤ :=
  liftedResidueClass_span WittVector.constantCoeff (WittVector.constantCoeff_surjective p)
    (p : WittVector p k) witt_constantCoeff_eq_zero_iff_dvd witt_p_mem_jacobson
    (fun i => pderiv i f) (D - 1) (fun _ => hf.pderiv) q

omit [CharP k p] [PerfectRing k p] in
/-- The lifted generating family has exactly the residue Jacobian Hilbert count. -/
theorem wittJacobianMonomialIndex_card
    (f : MvPolynomial (Fin n) (WittVector p k)) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈
      Ideal.span (Set.range fun j => pderiv j (map WittVector.constantCoeff f))) (q : ℤ) :
    Nat.card (wittJacobianMonomialIndex f q) =
      Nat.card (boundedMonomials (Fin n) (D - 1) q) := by
  have h := jacobianMonomialBasisIndex_card k (map WittVector.constantCoeff f)
    (hf.map WittVector.constantCoeff) hpowers q
  simpa only [wittJacobianMonomialIndex, residueMonomialIndex, pderiv_map] using h

omit [CharP k p] [PerfectRing k p] in
/-- Negative degrees have no selected Witt monomials. -/
theorem wittJacobianMonomialIndex_isEmpty
    (f : MvPolynomial (Fin n) (WittVector p k)) {q : ℤ} (hq : q < 0) :
    IsEmpty (wittJacobianMonomialIndex f q) :=
  quotientMonomialBasisIndex_isEmpty k (Fin n) _ hq

omit [PerfectRing k p] in
/-- Actual divisor smoothness supplies the count for the selected integral generators. -/
theorem wittJacobianMonomialIndex_card_of_smooth
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (q : ℤ) :
    Nat.card (wittJacobianMonomialIndex f q) =
      Nat.card (boundedMonomials (Fin (n + 1)) (D - 1) q) := by
  apply wittJacobianMonomialIndex_card f hf _ q
  intro i
  obtain ⟨e, _, he⟩ := Hypersurface.witt_coordinate_powers_of_smooth f hf h0 hD i
  exact ⟨e, he⟩

end Witt

end Projective.Koszul
