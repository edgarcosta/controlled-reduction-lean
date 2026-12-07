import PoleReduction.Algorithm.CoefficientInput
import PoleReduction.DifferentialForms.HypersurfaceJacobian
import PoleReduction.DifferentialForms.ChartSupport
import PoleReduction.DifferentialForms.JacobianIdeal
import PoleReduction.DifferentialForms.WittJacobianReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-!
# Projective polynomial input and its integral lift

Smoothness of the special fiber gives coordinate powers in its Jacobian ideal.
Nakayama lifts homogeneous Jacobian decompositions to the Witt ring. On each
chart, Euler's identity turns these into a Jacobian relation for 1, proving
smoothness of the specified coefficient lift and all its scalar extensions.
-/

namespace Projective.Hypersurface

open MvPolynomial

/-- A relation expressing 1 in the equation and its partial derivatives splits
its square-zero thickening over the coefficient ring. -/
theorem formallySmooth_of_jacobian_relation {R : Type*} [CommRing R]
    {s : Type*} [Fintype s] (g a : MvPolynomial s R) (c : s -> MvPolynomial s R)
    (hrel : 1 = a * g + ∑ i, c i * pderiv i g) :
    Algebra.FormallySmooth R (MvPolynomial s R ⧸ Ideal.span {g}) := by
  classical
  let I := Ideal.span ({g} : Set (MvPolynomial s R))
  let q := Ideal.Quotient.mkₐ R I
  have hker : RingHom.ker q.toRingHom = I := Ideal.Quotient.mkₐ_ker R I
  let t := (Ideal.Quotient.mkₐ R (RingHom.ker q.toRingHom ^ 2)).comp
    (aeval fun i => X i + g * (-c i))
  have ht : t g = 0 := by
    obtain ⟨h, hh⟩ := exists_taylor_one g (fun i => -c i) g
    change Ideal.Quotient.mk _ _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hker, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton']
    refine ⟨a + h, ?_⟩
    change (a + h) * g ^ 2 = (aeval fun i => X i + g * (-c i)) g
    rw [hh]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination -g * hrel
  let l := Ideal.Quotient.liftₐ I t (by
    change I ≤ RingHom.ker t.toRingHom
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ht)
  apply (Algebra.FormallySmooth.iff_split_surjection q
    (Ideal.Quotient.mkₐ_surjective R I)).mpr
  refine ⟨l, ?_⟩
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  change q.kerSquareLift (t (X i)) = q (X i)
  simp only [t, AlgHom.comp_apply, aeval_X]
  change q (X i + g * (-c i)) = q (X i)
  have hq : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simp [hq]

end Projective.Hypersurface

namespace Projective.VerifiedAlgorithm

set_option maxSynthPendingDepth 8

open MvPolynomial AlgebraicGeometry CategoryTheory
open Projective.Hypersurface
open scoped BigOperators

universe u v

/-- A homogeneous equation over the supplied finite field, with the projective
algorithm's degree, characteristic, and special-fiber smoothness hypotheses. -/
structure ProjectiveInput (C : CoefficientInput.{u}) where
  N : Nat
  d : Nat
  dimension_pos : 1 ≤ N
  degree_ge_two : 2 ≤ d
  characteristic_gt : max 2 N < C.p
  degree_prime_to_p : ¬C.p ∣ d
  equation : MvPolynomial (Fin (N + 1)) C.k
  homogeneous : equation.IsHomogeneous d
  nonzero : equation ≠ 0
  smooth : Smooth (divisorToBase C.k N equation homogeneous)

/-- Apply the specified Teichmuller lift to each coefficient of the equation. -/
noncomputable def projectiveLift {C : CoefficientInput} (I : ProjectiveInput C) :
    MvPolynomial (Fin (I.N + 1)) (WittVector C.p C.k) :=
  AddMonoidAlgebra.ofCoeff (coefficientLift C I.equation.coeff)

theorem projectiveLift_residue {C : CoefficientInput} (I : ProjectiveInput C) :
    map WittVector.constantCoeff (projectiveLift I) = I.equation := by
  ext m
  exact (coefficientLift_residue C I.equation.coeff).1 m

theorem projectiveLift_support {C : CoefficientInput} (I : ProjectiveInput C) :
    (projectiveLift I).support = I.equation.support :=
  (coefficientLift_residue C I.equation.coeff).2

theorem projectiveLift_homogeneous {C : CoefficientInput} (I : ProjectiveInput C) :
    projectiveLift I ≠ 0 ∧ (projectiveLift I).IsHomogeneous I.d := by
  constructor
  · intro h
    apply I.nonzero
    rw [← projectiveLift_residue I, h, map_zero]
  · intro m hm
    apply I.homogeneous
    exact mem_support_iff.mp (projectiveLift_support I ▸ mem_support_iff.mpr hm)

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_of_coordinate_powers {R : Type u} [CommRing R]
    {N d : Nat} (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous d)
    (hpowers : ∀ i, ∃ e : Nat, X i ^ e ∈ jacobianIdeal R N f) :
    Smooth (divisorToBase R N f hf) := by
  classical
  apply (IsZariskiLocalAtSource.iff_of_openCover
    (P := @AlgebraicGeometry.Smooth) (f := divisorToBase R N f hf)
    (divisorAffineOpenCover R N f hf).openCover).mpr
  intro i
  change Fin (N + 1) at i
  change Smooth (divisorChartMap R N f hf i ≫ divisorToBase R N f hf)
  rw [divisorChartMap_toBase]
  let D := dehomogenize R N i
  let g := D f
  let J := Ideal.span (insert g (Set.range (fun j => pderiv j g)))
  let q := Ideal.Quotient.mk J
  have hg : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert g _))
  have hp (j : {j : Fin (N + 1) // j ≠ i}) : q (D (pderiv j.1 f)) = 0 := by
    rw [dehomogenize_pderiv]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
  have hall (j : Fin (N + 1)) : q (D (pderiv j f)) = 0 := by
    by_cases hj : j = i
    · subst j
      have he := congrArg (q.comp D) hf.sum_X_mul_pderiv
      simp only [RingHom.comp_apply, map_sum, map_mul, map_nsmul] at he
      change (∑ j, q (D (X j)) * q (D (pderiv j f))) = d • q g at he
      have hsum : (∑ j, q (D (X j)) * q (D (pderiv j f))) =
          q (D (X i)) * q (D (pderiv i f)) :=
        Finset.sum_eq_single i (fun j _ hj => by rw [hp ⟨j, hj⟩, mul_zero]) (by simp)
      simpa only [hsum, D, dehomogenize_self, map_one, one_mul, hg, nsmul_zero] using he
    · exact hp ⟨j, hj⟩
  have hone : (1 : SliceRing R N i) ∈ J := by
    obtain ⟨e, he⟩ := hpowers i
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
    have h := congrArg (q.comp D) ha
    simp only [RingHom.comp_apply, map_sum, map_mul, map_pow, hall, mul_zero,
      Finset.sum_const_zero, D, dehomogenize_self, map_one, one_pow] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_insert.mp hone
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  have hs : Algebra.FormallySmooth R (SliceDivisorRing R N f i) := by
    apply formallySmooth_of_jacobian_relation g a c
    simpa only [hc] using hab
  let := hs
  let : Algebra.FinitePresentation R (SliceDivisorRing R N f i) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  let : Algebra.Smooth R (SliceDivisorRing R N f i) := {}
  let := Algebra.Smooth.of_equiv (divisorChartAlgEquivSlice R N f hf i).symm
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

private theorem projectiveLift_coordinate_powers {C : CoefficientInput}
    (I : ProjectiveInput C) (i : Fin (I.N + 1)) :
    ∃ e : Nat, X i ^ e ∈ jacobianIdeal (WittVector C.p C.k) I.N (projectiveLift I) := by
  let := I.smooth
  have hpowers (j : Fin (I.N + 1)) : ∃ e : Nat,
      X j ^ e ∈ jacobianIdeal C.k I.N (map WittVector.constantCoeff (projectiveLift I)) := by
    obtain ⟨e, _, he⟩ := coordinate_powers_mem_jacobian_of_smooth C.k I.N
      I.equation I.homogeneous I.nonzero (L := AlgebraicClosure C.k) (RingHom.id C.k)
      ((CharP.cast_eq_zero_iff (AlgebraicClosure C.k) C.p I.d).not.mpr I.degree_prime_to_p) j
    exact ⟨e, by simpa only [projectiveLift_residue, map_id] using he⟩
  let m := (I.N + 1) * (I.d - 2) + 1
  obtain ⟨a, _, ha⟩ := Koszul.witt_homogeneous_jacobian_decomposition
    (projectiveLift I) (projectiveLift_homogeneous I).2 hpowers (X i ^ m) m
    (isHomogeneous_X_pow i m) (Nat.lt_succ_self _)
  refine ⟨m, ?_⟩
  rw [jacobianIdeal, Ideal.mem_span_range_iff_exists_fun]
  exact ⟨a, ha⟩

theorem projectiveLift_smooth {C : CoefficientInput} (I : ProjectiveInput C) :
    Smooth (divisorToBase (WittVector C.p C.k) I.N (projectiveLift I)
      (projectiveLift_homogeneous I).2) :=
  smooth_of_coordinate_powers _ _ (projectiveLift_coordinate_powers I)

/-- The same integral Jacobian identities prove smoothness over any receiving
coefficient algebra, including the fraction field of the Witt ring. -/
theorem projectiveLift_baseChange_smooth {C : CoefficientInput} (I : ProjectiveInput C)
    (S : Type v) [CommRing S] [Algebra (WittVector C.p C.k) S] :
    Smooth (divisorToBase S I.N (map (algebraMap (WittVector C.p C.k) S) (projectiveLift I))
      ((projectiveLift_homogeneous I).2.map (algebraMap (WittVector C.p C.k) S))) := by
  apply smooth_of_coordinate_powers
  intro i
  obtain ⟨e, he⟩ := projectiveLift_coordinate_powers I i
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  refine ⟨e, Ideal.mem_span_range_iff_exists_fun.mpr
    ⟨fun j => map (algebraMap (WittVector C.p C.k) S) (a j), ?_⟩⟩
  simpa only [map_sum, map_mul, map_pow, map_X, pderiv_map] using
    congrArg (map (algebraMap (WittVector C.p C.k) S)) ha

end Projective.VerifiedAlgorithm
