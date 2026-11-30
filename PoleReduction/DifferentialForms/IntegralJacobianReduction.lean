import PoleReduction.DifferentialForms.KoszulQuotientDimension
import Mathlib.RingTheory.Nakayama

/-! # Integral homogeneous numerator decompositions

Nakayama's lemma lifts vanishing of a residue-field homogeneous quotient piece
to the coefficient ring. The reduction map is surjective, its kernel is generated
by one element, and that element belongs to the Jacobson radical.
-/

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace Projective.Koszul

variable {R S σ ι : Type*} [CommRing R] [CommRing S]

theorem homogeneous_nat_of_int {p : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (1 : σ → ℤ) (m : ℤ)) : p.IsHomogeneous m := by
  intro u hu
  have h := hp hu
  rw [weight_one_int] at h
  have hn : u.degree = m := by exact_mod_cast h
  simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hn

/-- Lifting ideal membership from the residue ring leaves a scalar multiple
of the uniformizer. This lemma does not use homogeneity. -/
theorem lift_ideal_membership_mod_scalar [Finite ι]
    (φ : R →+* S) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r)
    (g : ι → MvPolynomial σ R) (p : MvPolynomial σ R)
    (hp : map φ p ∈ Ideal.span (Set.range fun i => map φ (g i))) :
    ∃ b q : MvPolynomial σ R, b ∈ Ideal.span (Set.range g) ∧ p = b + π • q := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ S)).mp hp
  choose a ha using fun i => map_surjective φ hφ (c i)
  let b := ∑ i, a i * g i
  have hb : b ∈ Ideal.span (Set.range g) :=
    Submodule.sum_mem _ (fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))
  have hzero : map φ (p - b) = 0 := by
    rw [map_sub, sub_eq_zero]
    change map φ p = map φ (∑ i, a i * g i)
    rw [map_sum]
    simp only [map_mul, ha]
    simpa only [smul_eq_mul] using hc.symm
  obtain ⟨q, hq⟩ := (C_dvd_iff_map_hom_eq_zero φ π hker (p - b)).mpr hzero
  refine ⟨b, q, hb, ?_⟩
  rw [C_mul'] at hq
  exact (sub_eq_iff_eq_add.mp hq).trans (add_comm _ _)

/-- Vanishing of one residue homogeneous piece lifts by Nakayama. -/
theorem homogeneous_mem_ideal_of_residue_mixed [Finite σ] [Finite ι]
    (φ : R →+* S) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r) (hπ : π ∈ Ideal.jacobson (⊥ : Ideal R))
    (g : ι → MvPolynomial σ R) (d : ι → ℕ) (hg : ∀ i, (g i).IsHomogeneous (d i))
    (m : ℕ)
    (hres : ∀ p : MvPolynomial σ R, p.IsHomogeneous m →
      map φ p ∈ Ideal.span (Set.range fun i => map φ (g i)))
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range g) := by
  let I := Ideal.span (Set.range g)
  let M := quotientPiece I (m : ℤ)
  have hdiv (z : M) : ∃ w : M, π • w = z := by
    obtain ⟨q, hq⟩ := z.property
    obtain ⟨b, c, hb, he⟩ := lift_ideal_membership_mod_scalar φ hφ π hker g q.val
      (hres q.val (homogeneous_nat_of_int q.property))
    let proj : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
      weightedHomogeneousComponent (1 : σ → ℤ) (m : ℤ)
    have hproj : q.val = proj b + π • proj c := by
      have h := congrArg proj he
      simpa only [proj, map_add, map_smul, q.property.weightedHomogeneousComponent_same] using h
    have hb' : proj b ∈ I := weightedComponent_mem_ideal_mixed g d hg hb (m : ℤ)
    let w : M := ⟨I.mkQ (proj c),
      ⟨⟨proj c, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩, rfl⟩⟩
    refine ⟨w, Subtype.ext ?_⟩
    change π • I.mkQ (proj c) = z.val
    rw [← hq]
    change π • I.mkQ (proj c) = I.mkQ q.val
    have hbzero : I.mkQ (proj b) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hb'
    rw [hproj, map_add, hbzero, zero_add]
    exact (map_smul (I.mkQ.restrictScalars R) π (proj c)).symm
  have htop : (⊤ : Submodule R M) ≤ (Ideal.span {π}) • (⊤ : Submodule R M) := by
    intro z _
    obtain ⟨w, rfl⟩ := hdiv z
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π))
      (Submodule.mem_top : w ∈ ⊤)
  have heq := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (Ideal.span {π}) (⊤ : Submodule R M) Module.Finite.fg_top htop
    ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  let z : M := ⟨I.mkQ p, ⟨⟨p, homogeneous_int_of_nat hp⟩, rfl⟩⟩
  have hz : z = 0 := (Submodule.mem_bot R).mp (heq ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule R M)))
  have hv := congrArg Subtype.val hz
  exact (Submodule.Quotient.mk_eq_zero I).mp hv

/-- Vanishing of one residue homogeneous piece lifts for generators of one degree. -/
theorem homogeneous_mem_ideal_of_residue [Finite σ] [Finite ι]
    (φ : R →+* S) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r) (hπ : π ∈ Ideal.jacobson (⊥ : Ideal R))
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (m : ℕ)
    (hres : ∀ p : MvPolynomial σ R, p.IsHomogeneous m →
      map φ p ∈ Ideal.span (Set.range fun i => map φ (g i)))
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range g) :=
  homogeneous_mem_ideal_of_residue_mixed φ hφ π hker hπ g (fun _ => d) hg m hres p hp

variable {K : Type*} [Field K] {n : ℕ}

/-- The sharp field cutoff yields ideal membership over the integral ring. -/
theorem homogeneous_mem_ideal_above_residue
    (φ : R →+* K) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r) (hπ : π ∈ Ideal.jacobson (⊥ : Ideal R))
    (g : Fin n → MvPolynomial (Fin n) R) (d : ℕ) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range fun j => map φ (g j)))
    (p : MvPolynomial (Fin n) R) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : n * (d - 1) < m) : p ∈ Ideal.span (Set.range g) := by
  apply homogeneous_mem_ideal_of_residue φ hφ π hker hπ g d hg m ?_ p hp
  intro q hq
  exact homogeneous_mem_ideal_above (fun j => map φ (g j)) hpowers d
    (fun i => (hg i).map φ) (map φ q) m (hq.map φ) hm

/-- Integral homogeneous Jacobian decomposition, with a residue-field
coordinate-power hypothesis and no denominator in its coefficients. -/
theorem integral_homogeneous_jacobian_decomposition {D : ℕ}
    (φ : R →+* K) (hφ : Function.Surjective φ) (π : R)
    (hker : ∀ r : R, φ r = 0 ↔ π ∣ r) (hπ : π ∈ Ideal.jacobson (⊥ : Ideal R))
    (f : MvPolynomial (Fin n) R) (hf : f.IsHomogeneous D)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈
      Ideal.span (Set.range fun j => pderiv j (map φ f)))
    (p : MvPolynomial (Fin n) R) (m : ℕ) (hp : p.IsHomogeneous m)
    (hm : n * (D - 2) < m) :
    ∃ a : Fin n → MvPolynomial (Fin n) R,
      (∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ) ((m : ℤ) - ((D - 1 : ℕ) : ℤ))) ∧
      ∑ i, a i * pderiv i f = p := by
  apply homogeneous_ideal_decomposition (fun i => pderiv i f) (D - 1)
    (fun _ => hf.pderiv) p m hp
  exact homogeneous_mem_ideal_above_residue φ hφ π hker hπ (fun i => pderiv i f)
    (D - 1) (fun _ => hf.pderiv) (by simpa only [pderiv_map] using hpowers) p m hp
    (by simpa only [Nat.sub_sub, Nat.reduceAdd] using hm)

end Projective.Koszul
