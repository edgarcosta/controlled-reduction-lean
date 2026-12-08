import PoleReduction.Toric.ToricCechVanishing
import PoleReduction.Toric.ToricSupport
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import PoleReduction.DifferentialForms.FiniteOrderedCech
import PoleReduction.Projective.FiniteOrderedCechStarContraction
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.NhdsWithin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic

/-!
# Rational weight cones and Newton support

Clearing denominators extends lattice completeness to rational weight cones.
Strict separation and rational density identify the universal pairing inequalities
with the real convex hull, yielding the Newton support description of model Cech cocycles.
-/

noncomputable section
open scoped BigOperators

namespace Projective.ToricVanishing

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : Type*}

/-- Dual-basis functional of a smooth cone, over the rationals. -/
def dualFunctional (b : ι → Module.Basis σ ℤ (σ → ℤ)) (c : ι) (i : σ) :
    (σ → ℚ) →ₗ[ℚ] ℚ where
  toFun w := ∑ k, ((b c).repr (Pi.single k 1) i : ℚ) * w k
  map_add' w w' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq σ] in
private theorem tw_exists_integral_multiple (w : σ → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : σ → ℤ, ∀ k, (z k : ℚ) = (n : ℚ) * w k := by
  let n : ℕ := ∏ k, (w k).den
  have hn : 0 < n := Finset.prod_pos fun k _ => (w k).den_pos
  have hz : ∀ k, ∃ z : ℤ, (z : ℚ) = (n : ℚ) * w k := by
    intro k
    have hd : (w k).den ∣ n :=
      Finset.dvd_prod_of_mem (fun k => (w k).den) (Finset.mem_univ k)
    obtain ⟨a, ha⟩ := hd
    refine ⟨(a : ℤ) * (w k).num, ?_⟩
    calc
      (((a : ℤ) * (w k).num : ℤ) : ℚ) = (a : ℚ) * (w k).num := by norm_cast
      _ = (a : ℚ) * (w k * (w k).den) := by rw [Rat.mul_den_eq_num]
      _ = (n : ℚ) * w k := by rw [ha, Nat.cast_mul]; ring
  choose z hz using hz
  exact ⟨n, hn, z, hz⟩

private theorem tw_dualFunctional_intCast
    (b : ι → Module.Basis σ ℤ (σ → ℤ)) (c : ι) (i : σ) (z : σ → ℤ) :
    dualFunctional b c i (fun k => (z k : ℚ)) = ((b c).repr z i : ℚ) := by
  have hz : (∑ k, z k • Pi.single k (1 : ℤ)) = z := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hcoord := congrArg (fun z : σ → ℤ => (b c).repr z i) hz
  simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul] at hcoord
  change (∑ k, ((b c).repr (Pi.single k 1) i : ℚ) * (z k : ℚ)) = _
  rw [← hcoord]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem complete_of_lattice (b : ι → Module.Basis σ ℤ (σ → ℤ))
    (h : ∀ w : σ → ℤ, ∃ c, ∀ i, 0 ≤ (b c).repr w i) :
    ∀ w : σ → ℚ, ∃ c, w ∈ ConvexNerve.polyhedralCone (dualFunctional b) c := by
  intro w
  obtain ⟨n, hn, z, hz⟩ := tw_exists_integral_multiple w
  obtain ⟨c, hc⟩ := h z
  refine ⟨c, ?_⟩
  intro i
  have hz' : (fun k => (z k : ℚ)) = (n : ℚ) • w := by
    ext k
    exact hz k
  have hcoord : (n : ℚ) * dualFunctional b c i w = ((b c).repr z i : ℚ) := by
    rw [← tw_dualFunctional_intCast b c i z, hz']
    simp
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  apply nonneg_of_mul_nonneg_right (a := (n : ℚ)) _ hnq
  rw [hcoord]
  exact_mod_cast hc i

private def realWeightFunctional (w : σ → ℝ) : (σ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * w i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq σ] in
private theorem realWeightFunctional_cast (w : σ → ℚ) (v : σ → ℤ) :
    realWeightFunctional (fun i => (w i : ℝ)) (Toric.exponentPoint v) =
      ((pairing v w : ℚ) : ℝ) := by
  simp [realWeightFunctional, Toric.exponentPoint, pairing]

private theorem strongDual_eq_realWeightFunctional (l : StrongDual ℝ (σ → ℝ))
    (x : σ → ℝ) :
    l x = realWeightFunctional (fun i => l (Pi.single i 1)) x := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    l x = l (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg l hx
    _ = ∑ i, x i * l (Pi.single i 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = realWeightFunctional (fun i => l (Pi.single i 1)) x := rfl

private theorem exists_rational_strict_separator (Q : Finset (σ → ℤ)) (u : σ → ℤ)
    (hu : Toric.exponentPoint u ∉
      convexHull ℝ (Toric.exponentPoint '' (Q : Set (σ → ℤ)))) :
    ∃ w : σ → ℚ, ∀ v ∈ Q, pairing u w < pairing v w := by
  obtain ⟨l, a, hla, hal⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Toric.exponentPoint '' (Q : Set (σ → ℤ))))
    (((Q.finite_toSet).image Toric.exponentPoint).isClosed_convexHull ℝ) hu
  let w₀ : σ → ℝ := fun i => l (Pi.single i 1)
  let U : Set (σ → ℝ) := ⋂ v ∈ Q,
    {w | realWeightFunctional w (Toric.exponentPoint u) <
      realWeightFunctional w (Toric.exponentPoint v)}
  have hc (v : σ → ℤ) :
      Continuous (fun w : σ → ℝ => realWeightFunctional w (Toric.exponentPoint v)) := by
    change Continuous (fun w : σ → ℝ => ∑ i, (v i : ℝ) * w i)
    fun_prop
  have hopen : IsOpen U := by
    dsimp only [U]
    exact isOpen_biInter_finset fun v _ => isOpen_lt (hc u) (hc v)
  have hmem : w₀ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro v hv
    change realWeightFunctional (fun i => l (Pi.single i 1)) (Toric.exponentPoint u) <
      realWeightFunctional (fun i => l (Pi.single i 1)) (Toric.exponentPoint v)
    rw [← strongDual_eq_realWeightFunctional, ← strongDual_eq_realWeightFunctional]
    exact hla.trans (hal _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩))
  have hdense : DenseRange (fun w : σ → ℚ => fun i => (w i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w, hw⟩ := hdense.exists_mem_open hopen ⟨w₀, hmem⟩
  refine ⟨w, ?_⟩
  intro v hv
  have hlt := Set.mem_iInter.mp (Set.mem_iInter.mp hw v) hv
  change realWeightFunctional (fun i => (w i : ℝ)) (Toric.exponentPoint u) <
    realWeightFunctional (fun i => (w i : ℝ)) (Toric.exponentPoint v) at hlt
  rw [realWeightFunctional_cast, realWeightFunctional_cast] at hlt
  exact_mod_cast hlt

theorem forall_exists_le_iff_mem_convexHull (Q : Finset (σ → ℤ)) (u : σ → ℤ) :
    (∀ w : σ → ℚ, ∃ v ∈ Q, pairing v w ≤ pairing u w) ↔
      Toric.exponentPoint u ∈ convexHull ℝ (Toric.exponentPoint '' (Q : Set (σ → ℤ))) := by
  classical
  by_cases hQ : Q = ∅
  · simp [hQ]
  constructor
  · intro h
    by_contra hu
    obtain ⟨w, hw⟩ := exists_rational_strict_separator Q u hu
    obtain ⟨v, hv, hle⟩ := h w
    exact (not_lt_of_ge hle) (hw v hv)
  · intro hu w
    by_contra h
    have hlt (v : σ → ℤ) (hv : v ∈ Q) : pairing u w < pairing v w := by
      exact lt_of_not_ge (fun hle => h ⟨v, hv, hle⟩)
    let L := realWeightFunctional (fun i => (w i : ℝ))
    have hsub : Toric.exponentPoint '' (Q : Set (σ → ℤ)) ⊆
        {x | L (Toric.exponentPoint u) < L x} := by
      rintro _ ⟨v, hv, rfl⟩
      change realWeightFunctional (fun i => (w i : ℝ)) (Toric.exponentPoint u) <
        realWeightFunctional (fun i => (w i : ℝ)) (Toric.exponentPoint v)
      rw [realWeightFunctional_cast, realWeightFunctional_cast]
      exact_mod_cast hlt v hv
    have hself : L (Toric.exponentPoint u) < L (Toric.exponentPoint u) :=
      convexHull_min hsub (convex_halfSpace_gt L.isLinear _) hu
    exact (lt_irrefl _) hself

end Projective.ToricVanishing


namespace Projective.ToricVanishing
open ConvexNerve FiniteOrderedCech
variable {σ : Type*} [Fintype σ] {ι : Type*}
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
theorem mem_allowed_iff_of_minimizer (C : ι → Set (σ → 𝕜)) (Q : Finset (σ → ℤ))
    {s : Finset ι} {j : ι} (hj : j ∈ s) {vj : σ → ℤ} (hvQ : vj ∈ Q)
    (hmin : ∀ w ∈ C j, ∀ v ∈ Q, pairing vj w ≤ pairing v w) (u : σ → ℤ) :
    u ∈ allowed C Q s ↔ ∀ w ∈ ⋂ j ∈ s, C j, pairing vj w ≤ pairing u w := by
  constructor
  · intro hu w hw
    obtain ⟨v, hv, hvu⟩ := hu w hw
    have hwj : w ∈ C j := Set.mem_iInter.mp (Set.mem_iInter.mp hw j) hj
    exact (hmin w hwj v hv).trans hvu
  · intro hu w hw
    exact ⟨vj, hvQ, hu w hw⟩

end Projective.ToricVanishing


namespace Projective.ToricVanishing

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : Type*}

private theorem tw_sum_dualFunctional
    (b : ι → Module.Basis σ ℤ (σ → ℤ)) (c : ι) (w : σ → ℚ) :
    (∑ i, dualFunctional b c i w • (fun k => (b c i k : ℚ))) = w := by
  obtain ⟨n, hn, z, hz⟩ := tw_exists_integral_multiple w
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hz' : (fun k => (z k : ℚ)) = (n : ℚ) • w := by
    ext k
    exact hz k
  have hcoord (i : σ) : ((b c).repr z i : ℚ) = (n : ℚ) * dualFunctional b c i w := by
    rw [← tw_dualFunctional_intCast b c i z, hz']
    simp
  have hrepr (k : σ) :
      (∑ i, ((b c).repr z i : ℚ) * (b c i k : ℚ)) = (z k : ℚ) := by
    have h := congrFun ((b c).sum_repr z) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact_mod_cast h
  ext k
  apply mul_left_cancel₀ hnq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc
    (∑ i, (n : ℚ) * (dualFunctional b c i w * (b c i k : ℚ))) =
        ∑ i, ((b c).repr z i : ℚ) * (b c i k : ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord]
      ring
    _ = (z k : ℚ) := hrepr k
    _ = (n : ℚ) * w k := hz k

omit [DecidableEq σ] in
private theorem tw_pairing_sub (u v : σ → ℤ) (w : σ → ℚ) :
    pairing (u - v) w = pairing u w - pairing v w := by
  simp [pairing, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq σ] in
private theorem tw_pairing_intCast (u z : σ → ℤ) :
    pairing u (fun k => (z k : ℚ)) = (dotProduct u z : ℤ) := by
  simp [pairing, dotProduct]

private theorem tw_pairing_nonneg_of_rays
    (b : ι → Module.Basis σ ℤ (σ → ℤ)) (c : ι) (v : σ → ℤ)
    (hv : ∀ i, 0 ≤ dotProduct v (b c i))
    (w : σ → ℚ) (hw : ∀ i, 0 ≤ dualFunctional b c i w) :
    0 ≤ pairing v w := by
  have hsum : pairing v w = ∑ i, dualFunctional b c i w * (dotProduct v (b c i) : ℤ) := by
    conv_lhs => rw [← tw_sum_dualFunctional b c w]
    simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by exact_mod_cast hv i)

theorem mem_allowed_singleton_iff (b : ι → Module.Basis σ ℤ (σ → ℤ)) (Q : Finset (σ → ℤ))
    (c : ι) {vc : σ → ℤ} (hvQ : vc ∈ Q)
    (hmin : ∀ v ∈ Q, ∀ i, 0 ≤ dotProduct (v - vc) (b c i)) (u : σ → ℤ) :
    u ∈ allowed (ConvexNerve.polyhedralCone (dualFunctional b)) Q {c} ↔
      ∀ i, 0 ≤ dotProduct (u - vc) (b c i) := by
  constructor
  · intro hu i
    have hcone : (fun k => (b c i k : ℚ)) ∈
        ConvexNerve.polyhedralCone (dualFunctional b) c := by
      intro j
      rw [tw_dualFunctional_intCast, (b c).repr_self_apply]
      split_ifs <;> norm_num
    obtain ⟨v, hv, hle⟩ := hu (fun k => (b c i k : ℚ)) (by simpa using hcone)
    have hvc : pairing vc (fun k => (b c i k : ℚ)) ≤
        pairing v (fun k => (b c i k : ℚ)) := by
      apply sub_nonneg.mp
      rw [← tw_pairing_sub, tw_pairing_intCast]
      exact_mod_cast hmin v hv i
    have huvc := sub_nonneg.mpr (hvc.trans hle)
    rw [← tw_pairing_sub, tw_pairing_intCast] at huvc
    exact_mod_cast huvc
  · intro hu w hw
    refine ⟨vc, hvQ, ?_⟩
    apply sub_nonneg.mp
    rw [← tw_pairing_sub]
    apply tw_pairing_nonneg_of_rays b c (u - vc) hu w
    simpa [ConvexNerve.polyhedralCone] using hw

end Projective.ToricVanishing

namespace Projective.ToricVanishing

open ConvexNerve FiniteOrderedCech
open scoped Pointwise
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The finite generators of the dilated polytope, including the zero dilation. -/
def dilateWeights (m : ℕ) (Q : Finset (σ → ℤ)) : Finset (σ → ℤ) :=
  Q.image (fun u i => (m : ℤ) * u i)

theorem convexHull_dilateWeights (m : ℕ) (Q : Finset (σ → ℤ)) :
    convexHull ℝ (Toric.exponentPoint '' (dilateWeights m Q : Set (σ → ℤ))) =
      (m : ℝ) • convexHull ℝ (Toric.exponentPoint '' (Q : Set (σ → ℤ))) := by
  have hscale (v : σ → ℤ) :
      Toric.exponentPoint (fun i => (m : ℤ) * v i) =
        (m : ℝ) • Toric.exponentPoint v := by
    funext i
    simp [Toric.exponentPoint]
  rw [← convexHull_smul]
  congr 1
  ext x
  change (∃ u, u ∈ dilateWeights m Q ∧ Toric.exponentPoint u = x) ↔
    ∃ y, y ∈ Toric.exponentPoint '' (Q : Set (σ → ℤ)) ∧ (m : ℝ) • y = x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨Toric.exponentPoint v, ⟨v, hv, rfl⟩, (hscale v).symm⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨(fun i => (m : ℤ) * v i), Finset.mem_image.mpr ⟨v, hv, rfl⟩, hscale v⟩

/-- Global sections in the model have exactly the Newton support used by the toric theorem. -/
theorem zero_cocycle_newton_support (R : Type*) [CommRing R]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : ι → Module.Basis σ ℤ (σ → ℤ))
    (hcomplete : ∀ w : σ → ℤ, ∃ c, ∀ i, 0 ≤ (b c).repr w i)
    (f : AddMonoidAlgebra R (σ → ℤ)) (m : ℕ)
    (x : CommonCochains (ι := ι) ((σ → ℤ) →₀ R) 0)
    (hx : commonDelta R ((σ → ℤ) →₀ R) 0 x = 0)
    (hxQ : ∀ I, x I ∈ Finsupp.supported R R
      (allowed (polyhedralCone (dualFunctional b)) (dilateWeights m f.coeff.support) I.val.val)) :
    ∃ g : AddMonoidAlgebra R (σ → ℤ),
      Toric.SupportedIn (Toric.newtonPolytope f) m g ∧ ∀ I, x I = g.coeff := by
  obtain ⟨g, hg, hxg⟩ :=
    zero_cocycle R R (dualFunctional b) (complete_of_lattice b hcomplete)
      (dilateWeights m f.coeff.support) x hx hxQ
  refine ⟨AddMonoidAlgebra.ofCoeff g, ?_, ?_⟩
  · intro u hu
    have hu' : ∀ w : σ → ℚ, ∃ v ∈ dilateWeights m f.coeff.support,
        pairing v w ≤ pairing u w := (Finsupp.mem_supported R g).mp hg hu
    have hmem :=
      (forall_exists_le_iff_mem_convexHull (dilateWeights m f.coeff.support) u).mp hu'
    simpa only [convexHull_dilateWeights, Toric.newtonPolytope] using hmem
  · exact hxg

/-- A numerator with bounded Newton support gives a constant model cocycle. -/
theorem newton_support_constant_cocycle (R : Type*) [CommRing R]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : ι → Module.Basis σ ℤ (σ → ℤ))
    (f g : AddMonoidAlgebra R (σ → ℤ)) (m : ℕ)
    (hg : Toric.SupportedIn (Toric.newtonPolytope f) m g) :
    commonDelta R ((σ → ℤ) →₀ R) 0 (fun _ : Index ι 0 => g.coeff) = 0 ∧
      ∀ I : Index ι 0, g.coeff ∈ Finsupp.supported R R
        (allowed (polyhedralCone (dualFunctional b))
          (dilateWeights m f.coeff.support) I.val.val) := by
  apply constant_cocycle R R (polyhedralCone (dualFunctional b))
    (dilateWeights m f.coeff.support) g.coeff
  apply (Finsupp.mem_supported R g.coeff).2
  intro u hu
  apply (forall_exists_le_iff_mem_convexHull (dilateWeights m f.coeff.support) u).mpr
  rw [convexHull_dilateWeights]
  exact hg u hu

end Projective.ToricVanishing
