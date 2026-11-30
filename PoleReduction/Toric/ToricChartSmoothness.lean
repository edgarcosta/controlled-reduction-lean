import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Smooth.Basic

/-! # The relative Jacobian criterion on a principal open

A square-zero Newton correction in a non-boundary coordinate lifts maps
from a hypersurface whose chosen partial derivative is a unit.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u
namespace Projective.ToricChart
variable {R : Type u} [CommRing R] {σ : Type u}

/-! ## Smoothness over the boundary coordinates -/

/-- The polynomial ring in the boundary coordinates `J` acting on the principal
open `R[y][1/g]`, through the inclusion of variables. -/
@[instance_reducible]
def boundaryAlgebra (J : Finset σ) (g : MvPolynomial σ R) :
    Algebra (MvPolynomial J R) (Localization.Away g) :=
  ((algebraMap (MvPolynomial σ R) (Localization.Away g)).comp
    (rename (Subtype.val : J → σ)).toRingHom).toAlgebra

/-- The boundary-variable action agrees with the coefficient-ring action. -/
theorem boundaryAlgebra_isScalarTower (J : Finset σ) (g : MvPolynomial σ R) :
    letI := boundaryAlgebra J g
    IsScalarTower R (MvPolynomial J R) (Localization.Away g) := by
  let := boundaryAlgebra J g
  refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
  rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R (MvPolynomial σ R)
    (Localization.Away g)]
  simp [MvPolynomial.algebraMap_eq]

/-- A boundary variable acts by the corresponding chart coordinate. -/
theorem boundaryAlgebra_X (J : Finset σ) (g : MvPolynomial σ R) (i : J) :
    letI := boundaryAlgebra J g
    algebraMap (MvPolynomial J R) (Localization.Away g) (X i) =
      algebraMap (MvPolynomial σ R) (Localization.Away g) (X i.val) := by
  let := boundaryAlgebra J g
  rw [RingHom.algebraMap_toAlgebra]
  simp

/-- A square-zero change of one coordinate has exactly its first-order Taylor term. -/
private theorem aeval_update_of_sq_zero [DecidableEq σ] {C : Type*} [CommRing C]
    (r : R →+* C) (x : σ → C) (k : σ) (δ : C) (hδ : δ ^ 2 = 0) (p : MvPolynomial σ R) :
    eval₂Hom r (fun i => x i + if i = k then δ else 0) p =
      eval₂Hom r x p + δ * eval₂Hom r x (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X', hp, pderiv_mul, map_add]
    by_cases hi : i = k
    · subst i
      simp only [ite_true, pderiv_X_self, map_one, mul_one]
      linear_combination eval₂Hom r x (pderiv k p) * hδ
    · simp only [hi, ite_false, add_zero, pderiv_X_of_ne hi, map_zero,
        mul_zero, add_zero]
      ring

/-- Jacobian criterion: if a partial derivative of `s` in a direction `k`
outside the boundary coordinates `J` is a unit on `R[y][1/g]`, then
`R[y][1/g]/(s)` is formally smooth over the polynomial ring in the boundary
coordinates. -/
theorem formallySmooth_quotient_of_isUnit_pderiv [Finite σ] (J : Finset σ)
    (g s : MvPolynomial σ R) (k : σ) (hk : k ∉ J)
    (hunit : IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away g) (pderiv k s))) :
    letI := boundaryAlgebra J g
    Algebra.FormallySmooth (MvPolynomial J R)
      (Localization.Away g ⧸
        Ideal.span {algebraMap (MvPolynomial σ R) (Localization.Away g) s}) := by
  classical
  let B := MvPolynomial J R
  let P := Localization.Away g
  let := boundaryAlgebra J g
  let t := algebraMap (MvPolynomial σ R) P s
  let K : Ideal P := Ideal.span {t}
  let S := P ⧸ K
  apply Algebra.FormallySmooth.of_comp_surjective
  intro C _ _ I hI ψ
  let r : R →+* C := (algebraMap B C).comp MvPolynomial.C
  let ρ : MvPolynomial σ R →+* C ⧸ I :=
    (ψ.toRingHom.comp (algebraMap P S)).comp (algebraMap (MvPolynomial σ R) P)
  have hρC (a : R) : ρ (MvPolynomial.C a) = algebraMap B (C ⧸ I) (MvPolynomial.C a) := by
    have he : algebraMap (MvPolynomial σ R) P (MvPolynomial.C a) =
        algebraMap B P (MvPolynomial.C a) := by
      change _ = (algebraMap (MvPolynomial σ R) P) (rename Subtype.val (MvPolynomial.C a))
      simp
    change ψ (algebraMap P S (algebraMap (MvPolynomial σ R) P (MvPolynomial.C a))) = _
    rw [he, ← IsScalarTower.algebraMap_apply B P S, ψ.commutes]
  have hρX (i : J) : ρ (X i.val) = algebraMap B (C ⧸ I) (X i) := by
    change ψ (algebraMap P S (algebraMap (MvPolynomial σ R) P (X i.val))) = _
    rw [← boundaryAlgebra_X J g i, ← IsScalarTower.algebraMap_apply B P S, ψ.commutes]
  choose c hc using fun i : σ => Ideal.Quotient.mk_surjective (ρ (X i))
  let x : σ → C := fun i => if hi : i ∈ J then algebraMap B C (X ⟨i, hi⟩) else c i
  have hx (i : σ) : Ideal.Quotient.mk I (x i) = ρ (X i) := by
    dsimp [x]
    split_ifs with hi
    · rw [Ideal.Quotient.mk_algebraMap, hρX ⟨i, hi⟩]
    · exact hc i
  let θ := eval₂Hom r x
  have hθ : (Ideal.Quotient.mk I).comp θ = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, θ, eval₂Hom_C]
      rw [hρC]
      exact Ideal.Quotient.mk_algebraMap B I (MvPolynomial.C a)
    · intro i
      simpa only [RingHom.comp_apply, θ, eval₂Hom_X'] using hx i
  have hθg : IsUnit (θ g) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp
    rw [← RingHom.comp_apply, hθ]
    exact (IsLocalization.Away.algebraMap_isUnit g).map
      (ψ.toRingHom.comp (algebraMap P S))
  let ℓ₀ : P →+* C := IsLocalization.Away.lift g hθg
  have hd : IsUnit (θ (pderiv k s)) := by
    simpa only [ℓ₀, IsLocalization.Away.lift_eq] using hunit.map ℓ₀
  have hsS : algebraMap P S t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hε : θ s ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← RingHom.comp_apply, hθ]
    change ψ (algebraMap P S t) = 0
    rw [hsS, map_zero]
  let δ : C := -(θ s * ↑(hd.unit⁻¹))
  have hδI : δ ∈ I := I.neg_mem (I.mul_mem_right _ hε)
  have hδ : δ ^ 2 = 0 := hI.le (Ideal.pow_mem_pow hδI 2)
  let x' : σ → C := fun i => x i + if i = k then δ else 0
  let θ' := eval₂Hom r x'
  have hx' (i : σ) : Ideal.Quotient.mk I (x' i) = ρ (X i) := by
    dsimp [x']
    rw [map_add]
    by_cases hi : i = k
    · simp only [hi, ite_true, Ideal.Quotient.eq_zero_iff_mem.mpr hδI, add_zero, hx]
    · simp only [hi, ite_false, map_zero, add_zero, hx]
  have hθ' : (Ideal.Quotient.mk I).comp θ' = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, θ', eval₂Hom_C]
      rw [hρC]
      exact Ideal.Quotient.mk_algebraMap B I (MvPolynomial.C a)
    · intro i
      simpa only [RingHom.comp_apply, θ', eval₂Hom_X'] using hx' i
  have hθ'g : IsUnit (θ' g) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp
    rw [← RingHom.comp_apply, hθ']
    exact (IsLocalization.Away.algebraMap_isUnit g).map
      (ψ.toRingHom.comp (algebraMap P S))
  have hθ's : θ' s = 0 := by
    change eval₂Hom r (fun i => x i + if i = k then δ else 0) s = 0
    rw [aeval_update_of_sq_zero r x k δ hδ]
    change θ s + -(θ s * ↑(hd.unit⁻¹)) * θ (pderiv k s) = 0
    calc
      _ = θ s - θ s * (↑(hd.unit⁻¹) * θ (pderiv k s)) := by ring
      _ = 0 := by rw [IsUnit.val_inv_mul, mul_one, sub_self]
  let ℓ : P →+* C := IsLocalization.Away.lift g hθ'g
  have hℓB : ℓ.comp (algebraMap B P) = algebraMap B C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ℓ ((algebraMap (MvPolynomial σ R) P)
        (rename Subtype.val (MvPolynomial.C a))) = _
      simp only [rename_C, ℓ, IsLocalization.Away.lift_eq, θ', eval₂Hom_C]
      rfl
    · intro i
      change ℓ (algebraMap B P (X i)) = _
      rw [boundaryAlgebra_X J g i]
      change ℓ (algebraMap (MvPolynomial σ R) P (X i.val)) = _
      rw [IsLocalization.Away.lift_eq]
      simp only [θ', eval₂Hom_X']
      have hik : i.val ≠ k := fun he => hk (he ▸ i.property)
      simp only [x', hik, ite_false, add_zero, x, dite_eq_left i.property]
  let ℓa : P →ₐ[B] C := { ℓ with commutes' := RingHom.congr_fun hℓB }
  have hK : ∀ a ∈ K, ℓa a = 0 := by
    change K ≤ RingHom.ker ℓa.toRingHom
    dsimp only [K]
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ℓ (algebraMap (MvPolynomial σ R) P s) = 0
    simpa only [ℓ, IsLocalization.Away.lift_eq] using hθ's
  refine ⟨Ideal.Quotient.liftₐ K ℓa hK, ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  apply RingHom.ext
  intro p
  change Ideal.Quotient.mk I (ℓ (algebraMap (MvPolynomial σ R) P p)) = ρ p
  dsimp only [ℓ]
  rw [IsLocalization.Away.lift_eq]
  exact RingHom.congr_fun hθ' p

end Projective.ToricChart
