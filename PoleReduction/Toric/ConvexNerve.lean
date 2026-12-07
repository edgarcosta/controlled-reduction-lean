import Mathlib.Tactic.Linarith
import PoleReduction.Toric.AugmentedCech
import Mathlib.Analysis.Convex.Basic

/-!
# Acyclic nerves of polyhedral cone covers

A finite family of polyhedral cones covering a convex set has an acyclic
augmented nerve with arbitrary module coefficients. Cutting the set by a
cone hyperplane reduces the number of functionals taking both strict signs.
Mayer-Vietoris glues the two half-spaces along their hyperplane section.
When no functional takes both signs, a finite convex combination supplies a
point whose containing cone contains the whole set, giving a cone point.
-/

noncomputable section

namespace Projective.ConvexNerve

universe u v w x y

variable {ι : Type v} [LinearOrder ι]
variable {𝕜 : Type x} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {E : Type y} [AddCommGroup E] [Module 𝕜 E]

/-- The nerve of the traces of `C` on `K`, including its empty face when `K` is nonempty. -/
def nerve (C : ι → Set E) (K : Set E) : Set (Finset ι) :=
  {s | (K ∩ ⋂ j ∈ s, C j).Nonempty}

omit [LinearOrder ι] [AddCommGroup E] in
/-- Every subset of a face of the nerve is a face. -/
theorem isLowerSet_nerve (C : ι → Set E) (K : Set E) : IsLowerSet (nerve C K) := by
  intro s t hts hs
  obtain ⟨p, hpK, hp⟩ := hs
  refine ⟨p, hpK, ?_⟩
  simp only [Set.mem_iInter] at hp ⊢
  exact fun j hj => hp j (hts hj)

/-- The cone cut out by the nonnegative half-spaces of the given linear functionals. -/
def polyhedralCone {κ : Type*} (ℓ : ι → κ → E →ₗ[𝕜] 𝕜) (j : ι) : Set E :=
  {w | ∀ k, 0 ≤ ℓ j k w}

/-- A convex trace meeting both closed half-spaces meets their common hyperplane. -/
private theorem exists_zero_of_le_of_ge (f : E →ₗ[𝕜] 𝕜) {S : Set E}
    (hS : Convex 𝕜 S) {a b : E} (ha : a ∈ S) (hb : b ∈ S)
    (hfa : f a ≤ 0) (hfb : 0 ≤ f b) : ∃ z ∈ S, f z = 0 :=
  (hS.linear_image f).ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨hfa, hfb⟩

omit [LinearOrder ι] [IsStrictOrderedRing 𝕜] in
/-- A hyperplane cut expresses the nerve as the union of the two half-space nerves. -/
private theorem nerve_cut_union (C : ι → Set E) (K : Set E) (f : E →ₗ[𝕜] 𝕜) :
    nerve C K = nerve C (K ∩ {z | 0 ≤ f z}) ∪ nerve C (K ∩ {z | f z ≤ 0}) := by
  ext s
  constructor
  · rintro ⟨z, hzK, hzC⟩
    rcases le_total 0 (f z) with hz | hz
    · exact Or.inl ⟨z, ⟨hzK, hz⟩, hzC⟩
    · exact Or.inr ⟨z, ⟨hzK, hz⟩, hzC⟩
  · rintro (⟨z, ⟨hzK, _⟩, hzC⟩ | ⟨z, ⟨hzK, _⟩, hzC⟩) <;>
      exact ⟨z, hzK, hzC⟩

omit [LinearOrder ι] in
/-- For convex cover members, the two half-space nerves meet in the hyperplane nerve. -/
private theorem nerve_cut_inter (C : ι → Set E) (hC : ∀ j, Convex 𝕜 (C j))
    {K : Set E} (hK : Convex 𝕜 K) (f : E →ₗ[𝕜] 𝕜) :
    nerve C (K ∩ {z | 0 ≤ f z}) ∩ nerve C (K ∩ {z | f z ≤ 0}) =
      nerve C (K ∩ {z | f z = 0}) := by
  ext s
  constructor
  · rintro ⟨⟨a, ⟨haK, ha⟩, haC⟩, ⟨b, ⟨hbK, hb⟩, hbC⟩⟩
    have htrace : Convex 𝕜 (K ∩ ⋂ j ∈ s, C j) :=
      hK.inter (convex_iInter fun j => convex_iInter fun _ => hC j)
    obtain ⟨z, ⟨hzK, hzC⟩, hz⟩ :=
      exists_zero_of_le_of_ge f htrace ⟨hbK, hbC⟩ ⟨haK, haC⟩ hb ha
    exact ⟨z, ⟨hzK, hz⟩, hzC⟩
  · rintro ⟨z, ⟨hzK, hz⟩, hzC⟩
    exact ⟨⟨z, ⟨hzK, hz.ge⟩, hzC⟩, ⟨z, ⟨hzK, hz.le⟩, hzC⟩⟩

/-- Finitely many nonpositive functionals with negative witnesses share a negative witness. -/
private theorem exists_common_negative {α : Type*} (f : α → E →ₗ[𝕜] 𝕜)
    (s : Finset α) {K : Set E} (hK : Convex 𝕜 K) (hne : K.Nonempty)
    (hle : ∀ i ∈ s, ∀ z ∈ K, f i z ≤ 0)
    (hlt : ∀ i ∈ s, ∃ z ∈ K, f i z < 0) : ∃ z ∈ K, ∀ i ∈ s, f i z < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, haK, ha⟩ := ih (fun j hj => hle j (Finset.mem_insert_of_mem hj))
      (fun j hj => hlt j (Finset.mem_insert_of_mem hj))
    obtain ⟨b, hbK, hb⟩ := hlt i (Finset.mem_insert_self _ _)
    refine ⟨(1 / 2 : 𝕜) • a + (1 / 2 : 𝕜) • b,
      hK haK hbK (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro j hj
    simp only [map_add, map_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have h := hle j (Finset.mem_insert_self _ _) a haK
      linarith
    · have h := hle j (Finset.mem_insert_of_mem hj) b hbK
      have h' := ha j hj
      linarith

omit [LinearOrder ι] in
/-- With no sign-changing functional, a nonempty convex set lies in one cone of its cover. -/
private theorem exists_containing_cone [Finite ι] {κ : Type*} [Finite κ]
    (ℓ : ι → κ → E →ₗ[𝕜] 𝕜) {K : Set E} (hK : Convex 𝕜 K) (hne : K.Nonempty)
    (hcover : K ⊆ ⋃ j, polyhedralCone ℓ j)
    (hnocut : ∀ p : ι × κ, ¬ ∃ a ∈ K, ∃ b ∈ K,
      ℓ p.1 p.2 a < 0 ∧ 0 < ℓ p.1 p.2 b) :
    ∃ j, K ⊆ polyhedralCone ℓ j := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let s := Finset.univ.filter (fun p : ι × κ => ∃ a ∈ K, ℓ p.1 p.2 a < 0)
  have hs : ∀ p ∈ s, ∃ a ∈ K, ℓ p.1 p.2 a < 0 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hle : ∀ p ∈ s, ∀ z ∈ K, ℓ p.1 p.2 z ≤ 0 := by
    intro p hp z hz
    obtain ⟨a, haK, ha⟩ := hs p hp
    exact le_of_not_gt (fun h => hnocut p ⟨a, haK, z, hz, ha, h⟩)
  obtain ⟨z, hzK, hz⟩ := exists_common_negative (fun p : ι × κ => ℓ p.1 p.2)
    s hK hne hle hs
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hzK)
  refine ⟨j, fun a ha k => ?_⟩
  by_contra h
  have hm : (j, k) ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨a, ha, lt_of_not_ge h⟩⟩
  exact (not_lt_of_ge (hj k)) (hz (j, k) hm)

/-- The finite set of cone functionals taking both strict signs on `K`. -/
private def cutting [Fintype ι] {κ : Type*} [Fintype κ]
    (ℓ : ι → κ → E →ₗ[𝕜] 𝕜) (K : Set E) : Finset (ι × κ) := by
  classical
  exact Finset.univ.filter (fun p => ∃ a ∈ K, ∃ b ∈ K,
    ℓ p.1 p.2 a < 0 ∧ 0 < ℓ p.1 p.2 b)

omit [LinearOrder ι] [IsStrictOrderedRing 𝕜] in
/-- Membership in the cutting set records two witnesses of opposite strict signs. -/
private theorem mem_cutting [Fintype ι] {κ : Type*} [Fintype κ]
    {ℓ : ι → κ → E →ₗ[𝕜] 𝕜} {K : Set E} {p : ι × κ} :
    p ∈ cutting ℓ K ↔ ∃ a ∈ K, ∃ b ∈ K,
      ℓ p.1 p.2 a < 0 ∧ 0 < ℓ p.1 p.2 b := by
  classical
  simp [cutting]

omit [LinearOrder ι] [IsStrictOrderedRing 𝕜] in
/-- Restricting the convex set cannot introduce a sign-changing functional. -/
private theorem cutting_mono [Fintype ι] {κ : Type*} [Fintype κ]
    (ℓ : ι → κ → E →ₗ[𝕜] 𝕜) {K L : Set E} (hLK : L ⊆ K) :
    cutting ℓ L ⊆ cutting ℓ K := by
  intro p hp
  obtain ⟨a, ha, b, hb, hneg, hpos⟩ := mem_cutting.mp hp
  exact mem_cutting.mpr ⟨a, hLK ha, b, hLK hb, hneg, hpos⟩

/-- A finite polyhedral cone cover of a convex set has an acyclic augmented nerve. -/
theorem acyclic_nerve (R : Type u) [CommRing R] (V : Type w) [AddCommGroup V] [Module R V]
    [Finite ι] {κ : Type*} [Finite κ] (ℓ : ι → κ → E →ₗ[𝕜] 𝕜)
    {K : Set E} (hK : Convex 𝕜 K) (hcover : K ⊆ ⋃ j, polyhedralCone ℓ j) :
    AugmentedCech.Acyclic R V (nerve (polyhedralCone ℓ) K) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hcones : ∀ j, Convex 𝕜 (polyhedralCone ℓ j) := by
    intro j
    simpa only [polyhedralCone, Set.ofPred_forall] using
      convex_iInter (fun k => convex_halfSpace_ge (ℓ j k).isLinear 0)
  suffices ∀ n, ∀ {L : Set E}, (cutting ℓ L).card = n → Convex 𝕜 L →
      L ⊆ ⋃ j, polyhedralCone ℓ j →
      AugmentedCech.Acyclic R V (nerve (polyhedralCone ℓ) L) from
    this _ rfl hK hcover
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hcard hL hcov
    by_cases hne : L.Nonempty
    · by_cases hc : (cutting ℓ L).Nonempty
      · obtain ⟨p, hp⟩ := hc
        let f := ℓ p.1 p.2
        have hsmall : ∀ S ⊆ L, p ∉ cutting ℓ S → (cutting ℓ S).card < n := by
          intro S hSL hnot
          have hsub : cutting ℓ S ⊆ (cutting ℓ L).erase p := by
            intro q hq
            refine Finset.mem_erase.mpr ⟨?_, cutting_mono ℓ hSL hq⟩
            intro hqp
            exact hnot (hqp ▸ hq)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hp, hcard] at hle
          have hpos : 0 < n := hcard ▸ Finset.card_pos.mpr ⟨p, hp⟩
          omega
        have hpplus : p ∉ cutting ℓ (L ∩ {z | 0 ≤ f z}) := by
          intro h
          obtain ⟨a, ha, b, hb, hneg, hpos⟩ := mem_cutting.mp h
          exact (not_lt_of_ge ha.2) hneg
        have hpminus : p ∉ cutting ℓ (L ∩ {z | f z ≤ 0}) := by
          intro h
          obtain ⟨a, ha, b, hb, hneg, hpos⟩ := mem_cutting.mp h
          exact (not_lt_of_ge hb.2) hpos
        have hpzero : p ∉ cutting ℓ (L ∩ {z | f z = 0}) := by
          intro h
          obtain ⟨a, ha, b, hb, hneg, hpos⟩ := mem_cutting.mp h
          exact (not_lt_of_ge ha.2.ge) hneg
        have hplus := ih _ (hsmall _ Set.inter_subset_left hpplus) rfl
          (hL.inter (convex_halfSpace_ge f.isLinear 0))
          (Set.Subset.trans Set.inter_subset_left hcov)
        have hminus := ih _ (hsmall _ Set.inter_subset_left hpminus) rfl
          (hL.inter (convex_halfSpace_le f.isLinear 0))
          (Set.Subset.trans Set.inter_subset_left hcov)
        have hzero := ih _ (hsmall _ Set.inter_subset_left hpzero) rfl
          (hL.inter (convex_hyperplane f.isLinear 0))
          (Set.Subset.trans Set.inter_subset_left hcov)
        rw [nerve_cut_union (polyhedralCone ℓ) L f]
        apply AugmentedCech.acyclic_union R V (isLowerSet_nerve _ _)
          (isLowerSet_nerve _ _) hplus hminus
        rw [nerve_cut_inter (polyhedralCone ℓ) hcones hL f]
        exact hzero
      · obtain ⟨j, hj⟩ := exists_containing_cone ℓ hL hne hcov (by
          intro p hp
          exact hc ⟨p, mem_cutting.mpr hp⟩)
        apply AugmentedCech.acyclic_of_insert_mem R V _ j
        rintro s ⟨z, hzL, hz⟩
        refine ⟨z, hzL, ?_⟩
        simp only [Set.mem_iInter] at hz ⊢
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj hzL
        · exact hz i hi
    · intro x hx
      refine ⟨0, ?_⟩
      rintro s ⟨z, hz, _⟩
      exact (hne ⟨z, hz⟩).elim

end Projective.ConvexNerve
