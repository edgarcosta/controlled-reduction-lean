import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Alternating restriction on finite ordered intersections

The coefficient modules vary with the nonempty finite intersection. The only
compatibility used in the square-zero proof is composition of restriction.
The geometric specialization supplies this identity on the actual rings.
-/

noncomputable section
open scoped BigOperators

namespace Projective.FiniteOrderedCech

universe u v w w'

variable {ι : Type v} [LinearOrder ι]

abbrev NonemptySet (ι : Type v) := { s : Finset ι // s.Nonempty }

/-- Increasing intersections of `a + 1` charts. -/
abbrev Index (ι : Type v) (a : Nat) :=
  { s : NonemptySet ι // s.val.card = a + 1 }

namespace Index

def singleton (i : ι) : Index ι 0 := ⟨⟨{i}, by simp⟩, by simp⟩

omit [LinearOrder ι] in
theorem eq_singleton_of_mem (I : Index ι 0) (i : ι) (hi : i ∈ I.val.val) :
    I = singleton i := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp I.property
  have hij : i = j := by simpa only [hj, Finset.mem_singleton] using hi
  apply Subtype.ext
  apply Subtype.ext
  simpa only [singleton, hij] using hj

def pair (i j : ι) (hij : i < j) : Index ι 1 :=
  ⟨⟨{i, j}, by simp⟩, by simp [hij.ne]⟩

theorem exists_pair (I : Index ι 1) : ∃ i j, ∃ hij : i < j, I = pair i j hij := by
  obtain ⟨i, j, hij, hI⟩ := Finset.card_eq_two.mp I.property
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨i, j, hlt, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hI
  · refine ⟨j, i, hgt, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa only [pair, Finset.pair_comm] using hI

theorem singleton_subset_pair_left (i j : ι) (hij : i < j) :
    (singleton i).val.val ⊆ (pair i j hij).val.val := by
  simp [singleton, pair]

theorem singleton_subset_pair_right (i j : ι) (hij : i < j) :
    (singleton j).val.val ⊆ (pair i j hij).val.val := by
  simp [singleton, pair]

/-- Delete one chart, retaining the inherited order. -/
def face {a : Nat} (I : Index ι (a + 1)) (i : I.val.val) : Index ι a := by
  have hc : (I.val.val.erase i.val).card = a + 1 := by
    rw [Finset.card_erase_of_mem i.property, I.property]
    omega
  exact ⟨⟨I.val.val.erase i.val, Finset.card_pos.mp (by omega)⟩, hc⟩

@[simp]
theorem face_val {a : Nat} (I : Index ι (a + 1)) (i : I.val.val) :
    (I.face i).val.val = I.val.val.erase i.val := rfl

theorem face_subset {a : Nat} (I : Index ι (a + 1)) (i : I.val.val) :
    (I.face i).val.val ⊆ I.val.val := Finset.erase_subset _ _

/-- The two ordered deletions used by the square of the differential. -/
abbrev DoubleFace {a : Nat} (I : Index ι (a + 2)) :=
  (i : I.val.val) × (I.face i).val.val

def swap {a : Nat} (I : Index ι (a + 2)) (x : I.DoubleFace) : I.DoubleFace :=
  ⟨⟨x.2.val, Finset.mem_of_mem_erase x.2.property⟩,
    ⟨x.1.val, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp x.2.property).1.symm, x.1.property⟩⟩⟩

@[simp]
theorem swap_swap {a : Nat} (I : Index ι (a + 2)) (x : I.DoubleFace) :
    I.swap (I.swap x) = x := by
  cases x
  rfl

theorem swap_ne {a : Nat} (I : Index ι (a + 2)) (x : I.DoubleFace) :
    I.swap x ≠ x := by
  intro h
  exact (Finset.mem_erase.mp x.2.property).1
    (congrArg (fun z : I.DoubleFace => z.1.val) h)

def doubleFace {a : Nat} (I : Index ι (a + 2)) (x : I.DoubleFace) : Index ι a :=
  (I.face x.1).face x.2

theorem doubleFace_subset {a : Nat} (I : Index ι (a + 2)) (x : I.DoubleFace) :
    (I.doubleFace x).val.val ⊆ I.val.val :=
  ((I.face x.1).face_subset x.2).trans (I.face_subset x.1)

@[simp]
theorem doubleFace_swap {a : Nat} (I : Index ι (a + 2)) (x : I.DoubleFace) :
    I.doubleFace (I.swap x) = I.doubleFace x := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.erase_right_comm

end Index

variable (K : Type u) [CommRing K]

/-- The sign is the position of the deleted chart in increasing order. -/
def sign (s : Finset ι) (i : ι) : K :=
  (-1 : K) ^ (s.filter (fun j => j < i)).card

theorem sign_erase_of_le (s : Finset ι) (i j : ι) (hji : j ≤ i) :
    sign K (s.erase i) j = sign K s j := by
  unfold sign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp only [Finset.mem_filter, not_and]
  intro _
  exact not_lt_of_ge hji

theorem sign_erase_of_lt (s : Finset ι) (i j : ι) (hi : i ∈ s) (hij : i < j) :
    sign K s j = -sign K (s.erase i) j := by
  have hc := Finset.card_erase_add_one
    (s := s.filter (fun x => x < j)) (a := i) (Finset.mem_filter.mpr ⟨hi, hij⟩)
  unfold sign
  rw [Finset.filter_erase, ← hc, pow_succ]
  simp

theorem sign_pair_cancel (s : Finset ι) (i j : ι)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    sign K s i * sign K (s.erase i) j +
      sign K s j * sign K (s.erase j) i = 0 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [sign_erase_of_le K s j i hij.le,
      sign_erase_of_lt K s i j hi hij]
    ring
  · rw [sign_erase_of_le K s i j hji.le,
      sign_erase_of_lt K s j i hj hji]
    ring

variable (M : NonemptySet ι → Type w)
  [∀ I, AddCommGroup (M I)] [∀ I, Module K (M I)]

/-- Actual sections on intersections of prescribed Cech degree. -/
abbrev Cochains (a : Nat) := (I : Index ι a) → M I.val

variable (res : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → M I →ₗ[K] M J)

/-- Alternating sum of restrictions from all codimension-one faces. -/
def delta (a : Nat) : Cochains M a →ₗ[K] Cochains M (a + 1) where
  toFun u I := ∑ i : I.val.val,
    sign K I.val.val i.val • res (I.face_subset i) (u (I.face i))
  map_add' u v := by
    funext I
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext I
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

@[simp]
theorem delta_apply (a : Nat) (u : Cochains M a) (I : Index ι (a + 1)) :
    delta K M res a u I = ∑ i : I.val.val,
      sign K I.val.val i.val • res (I.face_subset i) (u (I.face i)) := rfl

omit [LinearOrder ι] in
private theorem restrict_value_congr {a : Nat} (u : Cochains M a)
    (I : NonemptySet ι) (J₁ J₂ : Index ι a)
    (h₁ : J₁.val.val ⊆ I.val) (h₂ : J₂.val.val ⊆ I.val) (he : J₁ = J₂) :
    res h₁ (u J₁) = res h₂ (u J₂) := by
  subst J₂
  rfl

/-- The first alternating difference is right restriction minus left restriction. -/
theorem delta_zero_pair (u : Cochains M 0) (i j : ι) (hij : i < j) :
    delta K M res 0 u (Index.pair i j hij) =
      res (Index.singleton_subset_pair_right i j hij) (u (Index.singleton j)) -
        res (Index.singleton_subset_pair_left i j hij) (u (Index.singleton i)) := by
  let I := Index.pair i j hij
  let il : I.val.val := ⟨i, by simp [I, Index.pair]⟩
  let jl : I.val.val := ⟨j, by simp [I, Index.pair]⟩
  have hne : il ≠ jl := fun h => hij.ne (congrArg Subtype.val h)
  have hu : (Finset.univ : Finset I.val.val) = {il, jl} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hz : z.val = i ∨ z.val = j := by simpa [I, Index.pair] using z.property
    rcases hz with hz | hz
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr (Subtype.ext hz)
  have hfi : I.face il = Index.singleton j := by
    apply Subtype.ext
    apply Subtype.ext
    simp [I, il, Index.pair, Index.face, Index.singleton, hij.ne]
  have hfj : I.face jl = Index.singleton i := by
    apply Subtype.ext
    apply Subtype.ext
    simp [I, jl, Index.pair, Index.face, Index.singleton,
      Finset.erase_insert_of_ne hij.ne]
  have hsi : sign K I.val.val il.val = 1 := by
    simp [sign, I, Index.pair, il, Finset.filter_insert, Finset.filter_singleton,
      not_lt_of_ge hij.le]
  have hsj : sign K I.val.val jl.val = -1 := by
    simp [sign, I, Index.pair, jl, Finset.filter_insert, Finset.filter_singleton, hij]
  change (∑ x : I.val.val, sign K I.val.val x.val • res (I.face_subset x) (u (I.face x))) = _
  rw [hu, Finset.sum_pair hne, hsi, hsj, one_smul, neg_one_smul]
  rw [restrict_value_congr K M res u I.val _ _ _
      (Index.singleton_subset_pair_right i j hij) hfi,
    restrict_value_congr K M res u I.val _ _ _
      (Index.singleton_subset_pair_left i j hij) hfj]
  exact (sub_eq_add_neg _ _).symm

variable (hcomp : ∀ {I J L : NonemptySet ι}
  (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val),
  (res hJL).comp (res hIJ) = res (hIJ.trans hJL))

include hcomp in
omit [LinearOrder ι] in
theorem restrict_comp_apply {I J L : NonemptySet ι}
    (hIJ : I.val ⊆ J.val) (hJL : J.val ⊆ L.val) (x : M I) :
    res hJL (res hIJ x) = res (hIJ.trans hJL) x :=
  congrArg (fun f => f x) (hcomp hIJ hJL)

private def pairTerm {a : Nat} (u : Cochains M a) (I : Index ι (a + 2))
    (x : I.DoubleFace) : M I.val :=
  (sign K I.val.val x.1.val * sign K (I.face x.1).val.val x.2.val) •
    res (I.doubleFace_subset x) (u (I.doubleFace x))

private theorem pairTerm_add_swap {a : Nat} (u : Cochains M a)
    (I : Index ι (a + 2)) (x : I.DoubleFace) :
    pairTerm K M res u I x + pairTerm K M res u I (I.swap x) = 0 := by
  have hval : res (I.doubleFace_subset (I.swap x)) (u (I.doubleFace (I.swap x))) =
      res (I.doubleFace_subset x) (u (I.doubleFace x)) := by
    exact restrict_value_congr K M res u I.val _ _ _ _ (I.doubleFace_swap x)
  unfold pairTerm
  rw [hval, ← add_smul]
  have hs := sign_pair_cancel K I.val.val x.1.val x.2.val x.1.property
    (Finset.mem_of_mem_erase x.2.property) (Finset.mem_erase.mp x.2.property).1.symm
  change (sign K I.val.val x.1.val * sign K (I.val.val.erase x.1.val) x.2.val +
    sign K I.val.val x.2.val * sign K (I.val.val.erase x.2.val) x.1.val) • _ = 0
  rw [hs, zero_smul]

include hcomp in
/-- The two deletion orders cancel, using restriction composition alone. -/
theorem delta_comp (a : Nat) :
    (delta K M res (a + 1)).comp (delta K M res a) = 0 := by
  ext u I
  simp only [LinearMap.comp_apply, delta_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.zero_apply, Pi.zero_apply,
    restrict_comp_apply K M res hcomp]
  change (∑ i : I.val.val, ∑ j : (I.face i).val.val,
    pairTerm K M res u I ⟨i, j⟩) = 0
  rw [← Fintype.sum_sigma]
  exact Finset.sum_ninvolution I.swap (pairTerm_add_swap K M res u I)
    (fun x _ => I.swap_ne x) (fun _ => Finset.mem_univ _) I.swap_swap

section Naturality

variable (N : NonemptySet ι → Type w')
  [∀ I, AddCommGroup (N I)] [∀ I, Module K (N I)]
  (resN : ∀ {I J : NonemptySet ι}, I.val ⊆ J.val → N I →ₗ[K] N J)
  (v : ∀ I, M I →ₗ[K] N I)

/-- Apply a coefficient-module map independently on each intersection. -/
def map (a : Nat) : Cochains M a →ₗ[K] Cochains N a where
  toFun u I := v I.val (u I)
  map_add' _ _ := by ext I; exact map_add _ _ _
  map_smul' _ _ := by ext I; exact map_smul _ _ _

omit [LinearOrder ι] in
@[simp]
theorem map_apply (a : Nat) (u : Cochains M a) (I : Index ι a) :
    map K M N v a u I = v I.val (u I) := rfl

/-- A map commuting with actual restrictions commutes with their alternating sum. -/
theorem delta_map (hcomm : ∀ {I J : NonemptySet ι}
    (hIJ : I.val ⊆ J.val) (x : M I), resN hIJ (v I x) = v J (res hIJ x))
    (a : Nat) :
    (delta K N resN a).comp (map K M N v a) =
      (map K M N v (a + 1)).comp (delta K M res a) := by
  ext u I
  simp only [LinearMap.comp_apply, delta_apply, map_apply,
    map_sum, map_smul, hcomm]

end Naturality
end Projective.FiniteOrderedCech
