import Mathlib.Tactic.Abel
import PoleReduction.DifferentialForms.FiniteOrderedCech.StarContraction
import Mathlib.Order.UpperLower.Basic

/-!
# Augmented ordered cochains on families of finite sets

Augmented cochains include the empty face, so acyclicity expresses vanishing of
reduced cohomology. Signed insertion contracts a family with a cone point.
Mayer-Vietoris then glues acyclic complexes, and a correction by an extended
coboundary gives relative exactness. The comparison with the graded ordered
Cech complex supplies the form used by toric weight rows.
-/

noncomputable section
open scoped BigOperators

namespace Projective.AugmentedCech

open FiniteOrderedCech (sign Index CommonCochains commonDelta)

universe u v w

variable {ι : Type v} [LinearOrder ι]
variable (R : Type u) [CommRing R] (V : Type w) [AddCommGroup V] [Module R V]

/-- The augmented ordered coboundary: the value on a finite set `s` of charts is
the alternating sum, over the charts `i` in `s`, of the value on `s.erase i`,
with the sign of the position of `i` in `s`. On the empty set it is zero. -/
def delta : (Finset ι → V) →ₗ[R] (Finset ι → V) where
  toFun x s := ∑ i ∈ s, sign R s i • x (s.erase i)
  map_add' x y := by
    funext s
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

@[simp]
theorem delta_apply (x : Finset ι → V) (s : Finset ι) :
    delta R V x s = ∑ i ∈ s, sign R s i • x (s.erase i) := rfl

/-- The coboundary at `s` only reads the values on the codimension-one faces of `s`. -/
theorem delta_congr {x y : Finset ι → V} {s : Finset ι}
    (h : ∀ i ∈ s, x (s.erase i) = y (s.erase i)) :
    delta R V x s = delta R V y s := by
  simp only [delta_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- The augmented coboundary squares to zero: the two orders of deleting two
charts cancel by `Projective.FiniteOrderedCech.sign_pair_cancel`. -/
theorem delta_delta (x : Finset ι → V) : delta R V (delta R V x) = 0 := by
  classical
  funext s
  simp only [delta_apply, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_sigma']
  apply Finset.sum_involution (fun (p : (i : ι) × ι) _ => ⟨p.2, p.1⟩)
  · intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
    rw [Finset.erase_right_comm, ← add_smul,
      FiniteOrderedCech.sign_pair_cancel R s p.1 p.2 hi
        (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm, zero_smul]
  · intro p hp _ he
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
      (congrArg Sigma.fst he)
  · intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_of_mem_erase hj,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩⟩
  · intro p _
    rfl

/-- Reduced acyclicity of a family of finite sets with coefficients in `V`:
every function that is a cocycle at each member of `F` agrees on `F` with the
coboundary of some function. When `F` is closed under subsets and nonempty it
contains the empty set, and the conditions at the empty set and at the
singletons encode that `F` is nonempty and connected. The empty family is
acyclic. -/
def Acyclic (F : Set (Finset ι)) : Prop :=
  ∀ x : Finset ι → V, (∀ s ∈ F, delta R V x s = 0) →
    ∃ y : Finset ι → V, ∀ s ∈ F, delta R V y s = x s

/-- A family with a cone point `j` is acyclic: inserting `j` keeps every member
in the family. The primitive is the signed insertion: `y s = 0` when `j` is in
`s`, and otherwise `y s` is `x (insert j s)` times `sign R (insert j s) j`, as in
`Projective.FiniteOrderedCech.starPrimitive`, but the cocycle condition is only
available at the members `insert j s` of `F`. -/
theorem acyclic_of_insert_mem (F : Set (Finset ι)) (j : ι)
    (hj : ∀ s ∈ F, insert j s ∈ F) : Acyclic R V F := by
  classical
  intro x hx
  let y : Finset ι → V := fun s =>
    if j ∈ s then 0 else sign R (insert j s) j • x (insert j s)
  refine ⟨y, fun s hs => ?_⟩
  by_cases hjs : j ∈ s
  · rw [delta_apply, Finset.sum_eq_single j]
    · simp only [y, Finset.notMem_erase, ite_false, Finset.insert_erase hjs,
        smul_smul, FiniteOrderedCech.sign_mul_self, one_smul]
    · intro i _ hij
      simp only [y, ite_eq_left (Finset.mem_erase.mpr ⟨hij.symm, hjs⟩), smul_zero]
    · exact fun h => (h hjs).elim
  · have ht := hx (insert j s) (hj s hs)
    rw [delta_apply, Finset.sum_insert hjs, Finset.erase_insert hjs] at ht
    have he := congrArg (fun z : V => sign R (insert j s) j • z) ht
    simp only [smul_add, Finset.smul_sum, smul_smul,
      FiniteOrderedCech.sign_mul_self, one_smul, smul_zero] at he
    calc
      delta R V y s = -(∑ i ∈ s,
          (sign R (insert j s) j * sign R (insert j s) i) •
            x ((insert j s).erase i)) := by
        rw [delta_apply, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hij : j ≠ i := fun h => hjs (h ▸ hi)
        have hjface : j ∉ s.erase i := fun h => hjs (Finset.mem_of_mem_erase h)
        simp only [y, ite_eq_right hjface, smul_smul]
        rw [Finset.erase_insert_of_ne hij]
        have hc := eq_neg_of_add_eq_zero_left
          (FiniteOrderedCech.sign_insert_erase_cancel R s j i hjs hi)
        rw [hc, neg_smul]
      _ = x s := (eq_neg_of_add_eq_zero_left he).symm

/-- Extension by zero from a complex does not change the coboundary on it. -/
theorem delta_indicator_of_mem {C : Set (Finset ι)} (hC : IsLowerSet C)
    (w : Finset ι → V) {s : Finset ι} (hs : s ∈ C) :
    delta R V (C.indicator w) s = delta R V w s := by
  apply delta_congr
  intro i _
  rw [Set.indicator_of_mem (hC (Finset.erase_subset i s) hs)]

/-- Mayer-Vietoris for reduced acyclicity: the union of two acyclic complexes
whose intersection is acyclic is acyclic. -/
theorem acyclic_union {A B : Set (Finset ι)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hAc : Acyclic R V A) (hBc : Acyclic R V B) (hABc : Acyclic R V (A ∩ B)) :
    Acyclic R V (A ∪ B) := by
  classical
  intro x hx
  obtain ⟨α, hα⟩ := hAc x (fun s hs => hx s (Or.inl hs))
  obtain ⟨β, hβ⟩ := hBc x (fun s hs => hx s (Or.inr hs))
  obtain ⟨γ, hγ⟩ := hABc (α - β) (by
    intro s hs
    simp only [map_sub, Pi.sub_apply, hα s hs.1, hβ s hs.2, sub_self])
  let α' := α - delta R V ((A ∩ B).indicator γ)
  have hα' : ∀ s ∈ A, delta R V α' s = x s := by
    intro s hs
    simp only [α', map_sub, delta_delta, sub_zero]
    exact hα s hs
  have hagree : ∀ s ∈ A ∩ B, α' s = β s := by
    intro s hs
    simp only [α', Pi.sub_apply,
      delta_indicator_of_mem R V (hA.inter hB) γ hs, hγ s hs]
    abel
  refine ⟨fun s => if s ∈ A then α' s else β s, ?_⟩
  intro s hs
  by_cases hsa : s ∈ A
  · calc
      _ = delta R V α' s := delta_congr R V fun i _ =>
        ite_eq_left (hA (Finset.erase_subset i s) hsa)
      _ = x s := hα' s hsa
  · have hsb : s ∈ B := hs.resolve_left hsa
    calc
      _ = delta R V β s := by
        apply delta_congr
        intro i _
        split_ifs with hi
        · exact hagree _ ⟨hi, hB (Finset.erase_subset i s) hsb⟩
        · rfl
      _ = x s := hβ s hsb

/-- Relative exactness: a global cocycle without augmentation component that
vanishes on an acyclic complex `F` is the coboundary of a function vanishing
on `F`. These are the cochains of the pair `(S, F)` for the full simplex `S`. -/
theorem exists_primitive_of_acyclic {F : Set (Finset ι)} (hF : IsLowerSet F)
    (hFc : Acyclic R V F) (x : Finset ι → V) (hx : delta R V x = 0) (hx0 : x ∅ = 0)
    (hxF : ∀ s ∈ F, x s = 0) :
    ∃ y : Finset ι → V, delta R V y = x ∧ ∀ s ∈ F, y s = 0 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have hx' : x = 0 := by
      funext s
      rw [Finset.eq_empty_of_isEmpty s, hx0]
      rfl
    exact ⟨0, by simp [hx'], fun _ _ => rfl⟩
  | inr hι =>
    obtain ⟨j⟩ := hι
    obtain ⟨y₀, hy₀⟩ := acyclic_of_insert_mem R V Set.univ j
      (fun _ _ => Set.mem_univ _) x (fun s _ => congrFun hx s)
    have hy₀' : delta R V y₀ = x := funext fun s => hy₀ s (Set.mem_univ _)
    obtain ⟨w, hw⟩ := hFc y₀ (fun s hs => by rw [hy₀', hxF s hs])
    refine ⟨y₀ - delta R V (F.indicator w), ?_, ?_⟩
    · rw [map_sub, delta_delta, sub_zero, hy₀']
    · intro s hs
      simp only [Pi.sub_apply, delta_indicator_of_mem R V hF w hs, hw s hs, sub_self]

/-! ### Comparison with the graded ordered Cech complex -/

/-- The degree-`a` component of an augmented cochain, as an ordered cochain on
the increasing intersections of `a + 1` charts. -/
def restrict (a : ℕ) (x : Finset ι → V) : CommonCochains (ι := ι) V a :=
  fun I => x I.val.val

/-- A degree-`a` ordered cochain, extended by zero to every finite set that does
not have `a + 1` elements. -/
def extend (a : ℕ) (x : CommonCochains (ι := ι) V a) : Finset ι → V := fun s =>
  if h : s.card = a + 1 then x ⟨⟨s, Finset.card_pos.mp (by omega)⟩, h⟩ else 0

omit [LinearOrder ι] [AddCommGroup V] in
@[simp]
theorem restrict_apply (a : ℕ) (x : Finset ι → V) (I : Index ι a) :
    restrict V a x I = x I.val.val := rfl

omit [LinearOrder ι] in
theorem extend_of_card_ne (a : ℕ) (x : CommonCochains (ι := ι) V a) {s : Finset ι}
    (hs : s.card ≠ a + 1) : extend V a x s = 0 := by
  simp [extend, hs]

omit [LinearOrder ι] in
@[simp]
theorem restrict_extend (a : ℕ) (x : CommonCochains (ι := ι) V a) :
    restrict V a (extend V a x) = x := by
  funext I
  simp only [restrict_apply, extend, I.property, dite_true]

/-- Restriction to a degree intertwines the augmented and the graded coboundary. -/
theorem commonDelta_restrict (a : ℕ) (x : Finset ι → V) :
    commonDelta R V a (restrict V a x) = restrict V (a + 1) (delta R V x) := by
  funext I
  simp only [commonDelta, FiniteOrderedCech.delta_apply, LinearMap.id_apply, restrict_apply,
    delta_apply, Index.face_val]
  exact Finset.sum_coe_sort I.val.val (fun i => sign R I.val.val i • x (I.val.val.erase i))

/-- The augmented coboundary of a degree-`a` cochain lives in degree `a + 1`. -/
theorem delta_extend_of_card_ne (a : ℕ) (x : CommonCochains (ι := ι) V a)
    {s : Finset ι} (hs : s.card ≠ a + 2) : delta R V (extend V a x) s = 0 := by
  rw [delta_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [extend_of_card_ne V a x, smul_zero]
  rw [Finset.card_erase_of_mem hi]
  omega

/-- Relative exactness in the graded ordered Cech complex: a positive-degree
cocycle of `Projective.FiniteOrderedCech.commonDelta` vanishing on every
intersection in an acyclic complex `F` is the coboundary of a cochain vanishing
on every intersection in `F`. For the toric weight row of weight `u`, `F` is the
family of intersections of maximal cones on which the weight `u` is absent. -/
theorem exists_primitive_of_acyclic_graded {F : Set (Finset ι)} (hF : IsLowerSet F)
    (hFc : Acyclic R V F) (a : ℕ) (x : CommonCochains (ι := ι) V (a + 1))
    (hx : commonDelta R V (a + 1) x = 0)
    (hxF : ∀ I : Index ι (a + 1), I.val.val ∈ F → x I = 0) :
    ∃ y : CommonCochains (ι := ι) V a,
      commonDelta R V a y = x ∧ ∀ I : Index ι a, I.val.val ∈ F → y I = 0 := by
  classical
  set xh := extend V (a + 1) x with hxh
  have hdx : delta R V xh = 0 := by
    funext s
    by_cases hs : s.card = a + 1 + 2
    · have h := congrFun (commonDelta_restrict R V (a + 1) xh)
        ⟨⟨s, Finset.card_pos.mp (by omega)⟩, hs⟩
      rw [hxh, restrict_extend, hx] at h
      simpa [restrict_apply] using h.symm
    · exact delta_extend_of_card_ne R V (a + 1) x hs
  have hx0 : xh ∅ = 0 := extend_of_card_ne V (a + 1) x (by simp)
  have hxF' : ∀ s ∈ F, xh s = 0 := by
    intro s hs
    by_cases hc : s.card = a + 1 + 1
    · simp only [hxh, extend, hc, dite_true]
      exact hxF _ hs
    · exact extend_of_card_ne V (a + 1) x hc
  obtain ⟨yh, hyh, hyF⟩ := exists_primitive_of_acyclic R V hF hFc xh hdx hx0 hxF'
  refine ⟨restrict V a yh, ?_, fun I hI => hyF _ hI⟩
  rw [commonDelta_restrict, hyh, hxh, restrict_extend]

end Projective.AugmentedCech
