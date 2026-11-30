import PoleReduction.Toric.ConvexNerve
import PoleReduction.Projective.FiniteOrderedCechZeroCompatibility
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Integral toric Cech vanishing

For a complete finite polyhedral cone cover, supported Laurent cochains with arbitrary
module coefficients are exact in positive degrees.
Primitives are assembled weightwise over the finite union of the input supports.
Degree-zero cocycles are constant with globally allowed support.
-/

noncomputable section
open scoped BigOperators

namespace Projective.ToricVanishing

open AugmentedCech ConvexNerve FiniteOrderedCech

variable {σ : Type*} [Fintype σ] {ι : Type*} [LinearOrder ι] [Fintype ι]
  {κ : Type*} [Fintype κ]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [Module R W]

/-- Pairing of a character with a cocharacter. -/
def pairing (u : σ → ℤ) (w : σ → 𝕜) : 𝕜 := ∑ i, (u i : 𝕜) * w i

/-- Weights of `L_Q` on the intersection of the cones in `s`. -/
def allowed (C : ι → Set (σ → 𝕜)) (Q : Finset (σ → ℤ)) (s : Finset ι) : Set (σ → ℤ) :=
  {u | ∀ w ∈ ⋂ j ∈ s, C j, ∃ v ∈ Q, pairing v w ≤ pairing u w}

/-- The absent-weight family is a nerve. -/
theorem mem_nerve_iff (C : ι → Set (σ → 𝕜)) (Q : Finset (σ → ℤ)) (u : σ → ℤ)
    (s : Finset ι) :
    s ∈ nerve C {w | ∀ v ∈ Q, pairing u w < pairing v w} ↔ u ∉ allowed C Q s := by
  classical
  change
    (∃ w, (∀ v ∈ Q, pairing u w < pairing v w) ∧
      w ∈ ⋂ j ∈ s, C j) ↔
      ¬ ∀ w ∈ ⋂ j ∈ s, C j, ∃ v ∈ Q, pairing v w ≤ pairing u w
  constructor
  · rintro ⟨w, hw, hwC⟩ ha
    obtain ⟨v, hv, hle⟩ := ha w hwC
    exact (not_le_of_gt (hw v hv)) hle
  · intro h
    by_contra hn
    apply h
    intro w hwC
    by_contra hv
    apply hn
    refine ⟨w, ?_, hwC⟩
    intro v hvQ
    exact lt_of_not_ge fun hle => hv ⟨v, hvQ, hle⟩

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem pairing_combo (u : σ → ℤ) (a b : 𝕜) (w z : σ → 𝕜) :
    pairing u (a • w + b • z) = a * pairing u w + b * pairing u z := by
  simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_left_comm (u i : 𝕜) a (w i)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_left_comm (u i : 𝕜) b (z i)

private theorem convex_badLocus (Q : Finset (σ → ℤ)) (u : σ → ℤ) :
    Convex 𝕜 {w : σ → 𝕜 | ∀ v ∈ Q, pairing u w < pairing v w} := by
  apply convex_iff_forall_pos.mpr
  intro w hw z hz a b ha hb hab v hv
  change pairing u (a • w + b • z) < pairing v (a • w + b • z)
  rw [pairing_combo u a b w z, pairing_combo v a b w z]
  exact add_lt_add (mul_lt_mul_of_pos_left (hw v hv) ha)
    (mul_lt_mul_of_pos_left (hz v hv) hb)

omit [Fintype σ] [Fintype ι] in
private theorem commonDelta_coefficient (a : ℕ)
    (x : CommonCochains (ι := ι) ((σ → ℤ) →₀ W) a) (u : σ → ℤ) :
    commonDelta R W a (fun I => (x I) u) =
      fun I => (commonDelta R ((σ → ℤ) →₀ W) a x I) u := by
  classical
  funext I
  simp only [commonDelta, FiniteOrderedCech.delta_apply, LinearMap.id_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply]

theorem exists_primitive (ℓ : ι → κ → (σ → 𝕜) →ₗ[𝕜] 𝕜)
    (hcomplete : ∀ w, ∃ j, w ∈ polyhedralCone ℓ j)
    (Q : Finset (σ → ℤ)) (a : ℕ) (x : CommonCochains (ι := ι) ((σ → ℤ) →₀ W) (a + 1))
    (hx : commonDelta R ((σ → ℤ) →₀ W) (a + 1) x = 0)
    (hxQ : ∀ I, x I ∈ Finsupp.supported W R (allowed (polyhedralCone ℓ) Q I.val.val)) :
    ∃ y : CommonCochains (ι := ι) ((σ → ℤ) →₀ W) a,
      commonDelta R ((σ → ℤ) →₀ W) a y = x ∧
        ∀ I, y I ∈ Finsupp.supported W R (allowed (polyhedralCone ℓ) Q I.val.val) := by
  classical
  have hweight : ∀ u : σ → ℤ,
      ∃ p : CommonCochains (ι := ι) W a,
        commonDelta R W a p = (fun I => (x I) u) ∧
          ∀ I : Index ι a,
            u ∉ allowed (polyhedralCone ℓ) Q I.val.val → p I = 0 := by
    intro u
    let F : Set (Finset ι) :=
      nerve (polyhedralCone ℓ) {w | ∀ v ∈ Q, pairing u w < pairing v w}
    have hF : IsLowerSet F :=
      isLowerSet_nerve (polyhedralCone ℓ) _
    have hcover : {w : σ → 𝕜 | ∀ v ∈ Q, pairing u w < pairing v w} ⊆
        ⋃ j, polyhedralCone ℓ j := by
      intro w hw
      obtain ⟨j, hj⟩ := hcomplete w
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hFc : AugmentedCech.Acyclic R W F :=
      acyclic_nerve R W ℓ (convex_badLocus Q u) hcover
    have hxcoeff : commonDelta R W (a + 1) (fun I => (x I) u) = 0 := by
      refine (commonDelta_coefficient R W (a + 1) x u).trans ?_
      funext I
      simp only [hx, Pi.zero_apply, Finsupp.zero_apply]
    have hxF : ∀ I : Index ι (a + 1), I.val.val ∈ F → (x I) u = 0 := by
      intro I hI
      apply (Finsupp.mem_supported' R (x I)).mp (hxQ I) u
      exact (mem_nerve_iff (polyhedralCone ℓ) Q u I.val.val).mp hI
    obtain ⟨p, hp, hpF⟩ :=
      exists_primitive_of_acyclic_graded R W hF hFc a (fun I => (x I) u)
        hxcoeff hxF
    refine ⟨p, hp, ?_⟩
    intro I hu
    exact hpF I ((mem_nerve_iff (polyhedralCone ℓ) Q u I.val.val).mpr hu)
  choose p hp hpQ using hweight
  let : Fintype (Index ι (a + 1)) := Fintype.ofFinite _
  let S : Finset (σ → ℤ) :=
    Finset.univ.biUnion (fun I : Index ι (a + 1) => (x I).support)
  have hx_out (I : Index ι (a + 1)) (u : σ → ℤ) (hu : u ∉ S) :
      (x I) u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hu (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ _, hmem⟩)
  let y : CommonCochains (ι := ι) ((σ → ℤ) →₀ W) a :=
    fun I => ∑ u ∈ S, Finsupp.single u (p u I)
  have hycoeff (I : Index ι a) (u : σ → ℤ) :
      (y I) u = if u ∈ S then p u I else 0 := by
    simp only [y, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
  refine ⟨y, ?_, ?_⟩
  · funext I
    apply Finsupp.ext
    intro u
    rw [← congrFun (commonDelta_coefficient R W a y u) I]
    by_cases hu : u ∈ S
    · have hfun : (fun J : Index ι a => (y J) u) = p u := by
        funext J
        simp [hycoeff, hu]
      rw [hfun, hp u]
    · have hfun : (fun J : Index ι a => (y J) u) = 0 := by
        funext J
        simp [hycoeff, hu]
      rw [hfun, map_zero]
      exact (hx_out I u hu).symm
  · intro I
    apply (Finsupp.mem_supported' R (y I)).2
    intro u hu
    rw [hycoeff I u]
    split_ifs with h
    · exact hpQ u I hu
    · rfl

theorem zero_cocycle (ℓ : ι → κ → (σ → 𝕜) →ₗ[𝕜] 𝕜)
    (hcomplete : ∀ w, ∃ j, w ∈ polyhedralCone ℓ j)
    (Q : Finset (σ → ℤ)) (x : CommonCochains (ι := ι) ((σ → ℤ) →₀ W) 0)
    (hx : commonDelta R ((σ → ℤ) →₀ W) 0 x = 0)
    (hxQ : ∀ I, x I ∈ Finsupp.supported W R (allowed (polyhedralCone ℓ) Q I.val.val)) :
    ∃ g ∈ Finsupp.supported W R {u | ∀ w : σ → 𝕜, ∃ v ∈ Q, pairing v w ≤ pairing u w},
      ∀ I, x I = g := by
  classical
  obtain ⟨j₀, _⟩ := hcomplete (0 : σ → 𝕜)
  let I₀ : Index ι 0 := Index.singleton j₀
  let g : (σ → ℤ) →₀ W := x I₀
  have heq : ∀ I : Index ι 0, x I = g := by
    intro I
    exact embedded_zero_cocycle_values_eq R ((σ → ℤ) →₀ W)
      (fun _ : NonemptySet ι => (σ → ℤ) →₀ W)
      (fun _ => LinearMap.id) (fun _ => LinearMap.id)
      (by intros; rfl) x hx I I₀
  refine ⟨g, ?_, heq⟩
  apply (Finsupp.mem_supported R g).mpr
  intro u hu w
  obtain ⟨j, hj⟩ := hcomplete w
  have hgJ := hxQ (Index.singleton j)
  rw [heq (Index.singleton j)] at hgJ
  have huJ := (Finsupp.mem_supported R g).mp hgJ hu
  exact huJ w (by simpa [Index.singleton] using hj)

end Projective.ToricVanishing


namespace Projective.ToricVanishing

open ConvexNerve FiniteOrderedCech

variable {σ : Type*} [Fintype σ] {ι : Type*} [LinearOrder ι] [Fintype ι]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [Module R W]

theorem constant_cocycle (C : ι → Set (σ → 𝕜)) (Q : Finset (σ → ℤ)) (g : (σ → ℤ) →₀ W)
    (hg : g ∈ Finsupp.supported W R {u | ∀ w : σ → 𝕜, ∃ v ∈ Q, pairing v w ≤ pairing u w}) :
    commonDelta R ((σ → ℤ) →₀ W) 0 (fun _ : Index ι 0 => g) = 0 ∧
      ∀ I : Index ι 0, g ∈ Finsupp.supported W R (allowed C Q I.val.val) := by
  classical
  constructor
  · funext I
    rw [commonDelta, FiniteOrderedCech.delta_apply]
    change (∑ i : I.val.val, sign R I.val.val i.val • g) = 0
    rw [Finset.sum_coe_sort I.val.val (fun i : ι => sign R I.val.val i • g)]
    obtain ⟨i, j, hne, hI⟩ := Finset.card_eq_two.mp I.property
    rw [hI, Finset.sum_pair hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simp [sign, Finset.filter_insert, Finset.filter_singleton, hij, not_lt_of_ge hij.le]
    · simp [sign, Finset.filter_insert, Finset.filter_singleton, hji, not_lt_of_ge hji.le]
  · intro I
    apply (Finsupp.mem_supported R g).mpr
    intro u hu w _
    exact (Finsupp.mem_supported R g).mp hg hu w

end Projective.ToricVanishing
