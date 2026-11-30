import PoleReduction.Projective.IntegralMonomialBasis
import PoleReduction.DifferentialForms.GriffithsMonomialLifts
import PoleReduction.DifferentialForms.IntegralReductionSplitting
import PoleReduction.DifferentialForms.KoszulResidueDimensions
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.WittVector.Domain

/-! # Integral monomial complements

Assume the generators have a common positive degree and their residue ideal contains
a power of every coordinate. Nakayama generation and the generic-fiber Hilbert count
make the selected residue monomials a basis over the Witt ring. Projectivity then
gives linear remainders in their span and homogeneous generator coefficients.
-/

noncomputable section
open MvPolynomial Module
open scoped BigOperators

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module

variable {R : Type*} [CommRing R] {N : ℕ}

/-- A homogeneous remainder and coefficients for the part in the generated ideal. -/
structure RemainderSplitting (g : Fin N → MvPolynomial (Fin N) R) (d : ℕ) (q : ℤ) where
  remainder : coefficientSpace R (Fin N) q →ₗ[R] coefficientSpace R (Fin N) q
  coeff : Fin N → coefficientSpace R (Fin N) q →ₗ[R]
    coefficientSpace R (Fin N) (q - (d : ℤ))
  equation : ∀ h, (remainder h).val + ∑ i, (coeff i h).val * g i = h.val
  kills : ∀ h, h.val ∈ Ideal.span (Set.range g) → remainder h = 0

namespace RemainderSplitting
variable {g : Fin N → MvPolynomial (Fin N) R} {d : ℕ} {q : ℤ}

theorem sub_remainder_mem (s : RemainderSplitting g d q)
    (h : coefficientSpace R (Fin N) q) :
    (h - s.remainder h).val ∈ Ideal.span (Set.range g) := by
  have heq : (h - s.remainder h).val = ∑ i, (s.coeff i h).val * g i := by
    change h.val - (s.remainder h).val = _
    apply sub_eq_iff_eq_add.mpr
    exact (s.equation h).symm.trans (add_comm _ _)
  rw [heq]
  exact sum_mem fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

theorem idempotent (s : RemainderSplitting g d q) (h : coefficientSpace R (Fin N) q) :
    s.remainder (s.remainder h) = s.remainder h := by
  have hk := s.kills (h - s.remainder h) (s.sub_remainder_mem h)
  rw [map_sub, sub_eq_zero] at hk
  exact hk.symm

theorem remainder_eq_zero_iff (s : RemainderSplitting g d q)
    (h : coefficientSpace R (Fin N) q) :
    s.remainder h = 0 ↔ h.val ∈ Ideal.span (Set.range g) := by
  constructor
  · intro hh
    simpa only [hh, sub_zero] using s.sub_remainder_mem h
  · exact s.kills h

/-- The complement maps to the actual homogeneous quotient by the quotient map. -/
def quotientEquiv (s : RemainderSplitting g d q) :
    LinearMap.range s.remainder ≃ₗ[R] quotientPiece (Ideal.span (Set.range g)) q := by
  let I := Ideal.span (Set.range g)
  let f : LinearMap.range s.remainder →ₗ[R] quotientPiece I q :=
    (quotientProjection I q).rangeRestrict.comp (LinearMap.range s.remainder).subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    have hxy' : I.mkQ x.val = I.mkQ y.val := congrArg Subtype.val hxy
    have hm : (x - y).val ∈ I := (Submodule.Quotient.eq I).mp hxy'
    have hx' : s.remainder x = x := by
      rcases hx with ⟨a, rfl⟩
      exact s.idempotent a
    have hy' : s.remainder y = y := by
      rcases hy with ⟨a, rfl⟩
      exact s.idempotent a
    have hz := s.kills (x - y) hm
    simpa only [map_sub, hx', hy', sub_eq_zero] using hz
  · rintro ⟨x, hx⟩
    rcases hx with ⟨h, rfl⟩
    refine ⟨⟨s.remainder h, ⟨h, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change I.mkQ (s.remainder h).val = I.mkQ h.val
    apply (Submodule.Quotient.eq I).mpr
    simpa only [Submodule.coe_sub, neg_sub] using I.neg_mem (s.sub_remainder_mem h)

theorem quotientEquiv_apply (s : RemainderSplitting g d q)
    (h : LinearMap.range s.remainder) :
    (s.quotientEquiv h).val = (Ideal.span (Set.range g)).mkQ h.val.val := by
  rfl
end RemainderSplitting

def homogeneousGeneratorMap {R : Type*} [CommRing R] {N : ℕ}
    (g : Fin N → MvPolynomial (Fin N) R) (e : Fin N → ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : ℤ) :
    ((i : Fin N) → coefficientSpace R (Fin N) (q - (e i : ℤ))) →ₗ[R]
      coefficientSpace R (Fin N) q where
  toFun a := ⟨∑ i, (a i).val * g i, by
    apply (coefficientSpace R (Fin N) q).sum_mem
    intro i hi
    change ((a i).val * g i).IsWeightedHomogeneous (1 : Fin N → ℤ) q
    simpa only [sub_add_cancel] using
      (a i).property.mul (homogeneous_int_of_nat (hg i))⟩
  map_add' a b := by
    apply Subtype.ext
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply Subtype.ext
    simp [Finset.smul_sum]

theorem homogeneousGeneratorMap_surjects_ideal {R : Type*} [CommRing R] {N : ℕ}
    (g : Fin N → MvPolynomial (Fin N) R) (e : Fin N → ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (e i)) (q : ℤ)
    (h : coefficientSpace R (Fin N) q) (hh : h.val ∈ Ideal.span (Set.range g)) :
    ∃ a, homogeneousGeneratorMap g e hg q a = h := by
  by_cases hq : 0 ≤ q
  · have hcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    have hhom : h.val.IsHomogeneous q.toNat := homogeneous_nat_of_int (by
      have hh' : h.val.IsWeightedHomogeneous (1 : Fin N → ℤ) q := h.property
      simpa only [hcast] using hh')
    obtain ⟨a, ha, he⟩ := homogeneous_ideal_decomposition_mixed g e hg h.val q.toNat hhom hh
    refine ⟨fun i => ⟨a i, ?_⟩, ?_⟩
    · change (a i).IsWeightedHomogeneous (1 : Fin N → ℤ) (q - (e i : ℤ))
      simpa only [hcast] using ha i
    · exact Subtype.ext he
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact (Subtype.ext
      (coefficientsHomogeneous_eq_zero_of_neg 0 q
        (lt_of_not_ge hq) h.val h.property)).symm

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [hchar : CharP k p] [hperfect : PerfectRing k p]
local notation "W" => WittVector p k
include hchar hperfect

abbrev residueIdeal (g : Fin N → MvPolynomial (Fin N) W) :=
  Ideal.span (Set.range fun i => map (WittVector.constantCoeff : W →+* k) (g i))

/-- The chosen residue monomials remain a basis over the Witt ring. -/
theorem liftedQuotientMonomial_basis (g : Fin N → MvPolynomial (Fin N) W)
    (d : ℕ) (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ residueIdeal g) (q : ℤ) :
    LinearIndependent W (liftedResidueClass (WittVector.constantCoeff : W →+* k) g q) ∧
      Submodule.span W
        (Set.range (liftedResidueClass (WittVector.constantCoeff : W →+* k) g q)) = ⊤ := by
  classical
  let F := FractionRing W
  let : Finite (residueMonomialIndex (WittVector.constantCoeff : W →+* k) g q) :=
    Module.Finite.finite_basis (quotientMonomialBasis k (Fin N) (residueIdeal g) q)
  have hs : Submodule.span W
      (Set.range (liftedResidueClass (WittVector.constantCoeff : W →+* k) g q)) = ⊤ :=
    liftedResidueClass_span (WittVector.constantCoeff : W →+* k)
      (WittVector.coeff_surjective 0) (p : W)
      witt_constantCoeff_eq_zero_iff_dvd witt_p_mem_jacobson g d hg q
  have hpowersF : ∀ i : Fin N, ∃ e : ℕ,
      (X i : MvPolynomial (Fin N) F) ^ e ∈
        Ideal.span (Set.range fun j => map (algebraMap W F) (g j)) := by
    intro i
    refine ⟨N * (d - 1) + 1, ?_⟩
    have hmem : (X i : MvPolynomial (Fin N) W) ^ (N * (d - 1) + 1) ∈
        Ideal.span (Set.range g) :=
      homogeneous_mem_ideal_above_residue (WittVector.constantCoeff : W →+* k)
        (WittVector.coeff_surjective 0) (p : W)
        witt_constantCoeff_eq_zero_iff_dvd witt_p_mem_jacobson g d hg hpowers
        _ _ (isHomogeneous_X_pow i _) (Nat.lt_succ_self _)
    simpa only [Ideal.map_span, ← Set.range_comp', map_pow, MvPolynomial.map_X] using
      Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap W F)) hmem
  have hdim : Nat.card (residueMonomialIndex (WittVector.constantCoeff : W →+* k) g q) =
      Module.finrank F (quotientPiece
        (Ideal.span (Set.range fun j => map (algebraMap W F) (g j))) q) := by
    change Nat.card (quotientMonomialBasisIndex k (Fin N) (residueIdeal g) q) = _
    rw [card_quotientMonomialBasisIndex]
    by_cases hq : q < 0
    · rw [quotientPiece_eq_bot_of_negative k (Fin N) (residueIdeal g) hq,
        quotientPiece_eq_bot_of_negative F (Fin N) _ hq]
      simp
    · lift q to ℕ using le_of_not_gt hq
      apply Int.ofNat.inj
      exact (hilbertFunction_eq_coeff_hilbertPolynomial
        (fun i => map (WittVector.constantCoeff : W →+* k) (g i)) hpowers d
        (fun i => (hg i).map _) q).trans
          (hilbertFunction_eq_coeff_hilbertPolynomial
            (fun i => map (algebraMap W F) (g i)) hpowersF d
            (fun i => (hg i).map _) q).symm
  refine ⟨?_, hs⟩
  exact quotientMonomial_linearIndependent_of_field_dimension (K := F)
    (IsFractionRing.injective W F) g q
    (fun a : residueMonomialIndex (WittVector.constantCoeff : W →+* k) g q => a.val)
    hs hdim

/-- Integral splittings use those same coefficient-one monomials as remainders. -/
theorem remainderSplitting_nonempty (g : Fin N → MvPolynomial (Fin N) W)
    (d : ℕ) (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ residueIdeal g) (q : ℤ) :
    ∃ s : RemainderSplitting g d q,
      LinearMap.range s.remainder = Submodule.span W
        (Set.range fun a : residueMonomialIndex (WittVector.constantCoeff : W →+* k) g q =>
          homogeneousMonomial W (Fin N) q a.val) := by
  classical
  let I := Ideal.span (Set.range g)
  let H := coefficientSpace W (Fin N) q
  let Q := quotientPiece I q
  let A := Fin N → coefficientSpace W (Fin N) (q - (d : ℤ))
  let B := residueMonomialIndex (WittVector.constantCoeff : W →+* k) g q
  let : Finite B := Module.Finite.finite_basis
    (quotientMonomialBasis k (Fin N) (residueIdeal g) q)
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨hli, hspan⟩ := liftedQuotientMonomial_basis g d hd hg hpowers q
  let b : Basis B W Q := Basis.mk hli (by rw [hspan])
  let v : B → H := fun a => homogeneousMonomial W (Fin N) q a.val
  let L : Q →ₗ[W] H := b.constr W v
  let P : H →ₗ[W] Q := (quotientProjection I q).rangeRestrict
  let D : A →ₗ[W] H := homogeneousGeneratorMap g (fun _ => d) hg q
  have hPL : P.comp L = LinearMap.id := by
    apply b.ext
    intro a
    change P (L (b a)) = b a
    rw [show L (b a) = v a from b.constr_basis W v a]
    rw [show b a = liftedResidueClass (WittVector.constantCoeff : W →+* k) g q a
      from Basis.mk_apply hli (by rw [hspan]) a]
    rfl
  have hPzero (h : H) : P h = 0 ↔ h.val ∈ I := by
    constructor
    · intro he
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact congrArg Subtype.val he
    · intro hh
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero _).mpr hh
  have hPD (a : A) : P (D a) = 0 := by
    apply (hPzero _).mpr
    change (∑ i, (a i).val * g i) ∈ I
    apply I.sum_mem
    intro i hi
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  let F : Q × A →ₗ[W] H := L.coprod D
  have hF : Function.Surjective F := by
    intro h
    have hz : P (h - L (P h)) = 0 := by
      rw [map_sub]
      have he := LinearMap.congr_fun hPL (P h)
      change P (L (P h)) = P h at he
      rw [he, sub_self]
    obtain ⟨a, ha⟩ := homogeneousGeneratorMap_surjects_ideal g (fun _ => d) hg q
      (h - L (P h)) ((hPzero _).mp hz)
    refine ⟨(P h, a), ?_⟩
    change L (P h) + D a = h
    change D a = h - L (P h) at ha
    rw [ha]
    abel
  obtain ⟨T, hT⟩ := F.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hF)
  have hTf (h : H) : (T h).1 = P h := by
    have he := congrArg P (LinearMap.congr_fun hT h)
    change P (L (T h).1 + D (T h).2) = P h at he
    rw [map_add, hPD, add_zero] at he
    have hx := LinearMap.congr_fun hPL (T h).1
    change P (L (T h).1) = (T h).1 at hx
    rwa [hx] at he
  let C : H →ₗ[W] A := (LinearMap.snd W Q A).comp T
  let s : RemainderSplitting g d q :=
    { remainder := L.comp P
      coeff := fun i => (LinearMap.proj i).comp C
      equation := by
        intro h
        have he := congrArg Subtype.val (LinearMap.congr_fun hT h)
        change (L (T h).1).val + ∑ i, ((T h).2 i).val * g i = h.val at he
        change (L (P h)).val + ∑ i, ((T h).2 i).val * g i = h.val
        rwa [hTf] at he
      kills := by
        intro h hh
        change L (P h) = 0
        rw [(hPzero h).mpr hh, map_zero] }
  refine ⟨s, ?_⟩
  change LinearMap.range (L.comp P) = Submodule.span W (Set.range v)
  rw [LinearMap.range_comp_of_range_eq_top L
    (LinearMap.range_rangeRestrict (quotientProjection I q))]
  exact b.constr_range W

theorem witt_stride_quotient_free_finrank {n d : ℕ}
    (g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) W)
    (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ residueIdeal g) (r : ℕ) (hr : r < d) :
    Module.Free W ((l : Fin (n + 1)) →
      quotientPiece (Ideal.span (Set.range g)) ((d * l.val + r : ℕ) : ℤ)) ∧
    Module.finrank W ((l : Fin (n + 1)) →
      quotientPiece (Ideal.span (Set.range g)) ((d * l.val + r : ℕ) : ℤ)) = d ^ n := by
  classical
  let b (q : ℤ) : Basis
      (residueMonomialIndex (WittVector.constantCoeff : W →+* k) g q) W
      (quotientPiece (Ideal.span (Set.range g)) q) :=
    Basis.mk (liftedQuotientMonomial_basis g d hd hg hpowers q).1
      (by rw [(liftedQuotientMonomial_basis g d hd hg hpowers q).2])
  let (l : Fin (n + 1)) : Module.Free W
      (quotientPiece (Ideal.span (Set.range g)) ((d * l.val + r : ℕ) : ℤ)) :=
    Module.Free.of_basis (b _)
  refine ⟨inferInstance, ?_⟩
  calc
    Module.finrank W ((l : Fin (n + 1)) →
        quotientPiece (Ideal.span (Set.range g)) ((d * l.val + r : ℕ) : ℤ)) =
        ∑ l : Fin (n + 1), Module.finrank W
          (quotientPiece (Ideal.span (Set.range g)) ((d * l.val + r : ℕ) : ℤ)) :=
      Module.finrank_pi_fintype W
    _ = ∑ l : Fin (n + 1), Module.finrank k
        (quotientPiece (residueIdeal g) ((d * l.val + r : ℕ) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Module.finrank_eq_nat_card_basis (b _)]
      exact card_quotientMonomialBasisIndex k (Fin (n + 1)) (residueIdeal g) _
    _ = Module.finrank k ((l : Fin (n + 1)) →
        quotientPiece (residueIdeal g) ((d * l.val + r : ℕ) : ℤ)) :=
      (Module.finrank_pi_fintype k).symm
    _ = d ^ n :=
      finrank_stride_quotientPieces
        (fun i => map (WittVector.constantCoeff : W →+* k) (g i)) hpowers
        (fun i => (hg i).map _) hd r hr

theorem remainder_eq_zero_above (g : Fin N → MvPolynomial (Fin N) W)
    (d : ℕ) (hd : 0 < d) (hg : ∀ i, (g i).IsHomogeneous d)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ residueIdeal g) (q : ℤ)
    (hq : (N * (d - 1) : ℕ) < q) (s : RemainderSplitting g d q) :
    s.remainder = 0 := by
  have hq0 : 0 ≤ q := by omega
  lift q to ℕ using hq0
  apply LinearMap.ext
  intro h
  change s.remainder h = 0
  apply s.kills h
  exact homogeneous_mem_ideal_above_residue (WittVector.constantCoeff : W →+* k)
    (WittVector.coeff_surjective 0) (p : W)
    witt_constantCoeff_eq_zero_iff_dvd witt_p_mem_jacobson g d hg hpowers
    h.val q (homogeneous_nat_of_int h.property) (by exact_mod_cast hq)

end Projective.Koszul
