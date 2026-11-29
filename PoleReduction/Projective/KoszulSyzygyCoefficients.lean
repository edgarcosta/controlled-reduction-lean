import PoleReduction.DifferentialForms.KoszulGrading
import PoleReduction.DifferentialForms.KoszulAugmentation

/-! # Explicit coefficients of degree-one Koszul syzygies

The existing Koszul complex is a recursive exterior module. This file recovers
the usual vector of coefficients in exterior degree one and the alternating
matrix in degree two. Exactness then gives actual polynomial syzygy identities,
rather than only an abstract vanishing homology group.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace Projective.Koszul

universe u v
variable {R : Type u} [CommRing R]

/-- The coefficients of the single exterior generators. -/
def oneCoefficients (M : ModuleCat.{v} R) :
    (n : ℕ) → term M n → (Fin n → M)
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.cons (projectZero M n z.2) (oneCoefficients M n z.1)

/-- Include an actual coefficient vector in exterior degree one. -/
def includeOne (M : ModuleCat.{v} R) :
    (n : ℕ) → (Fin n → M) → term M n
  | 0, _ => 0
  | n + 1, a => (includeOne M n (fun i => a i.succ), includeZero M n (a 0))

theorem includeOne_mem (M : ModuleCat.{v} R) (n : ℕ) (a : Fin n → M) :
    includeOne M n a ∈ degree M n 1 := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih => exact ⟨ih _, includeZero_mem M n _⟩

@[simp]
theorem oneCoefficients_includeOne (M : ModuleCat.{v} R) (n : ℕ) (a : Fin n → M) :
    oneCoefficients M n (includeOne M n a) = a := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact projectZero_includeZero M n (a 0)
    · exact congrFun (ih (fun j => a j.succ)) i

theorem includeOne_oneCoefficients (M : ModuleCat.{v} R) (n : ℕ)
    (z : term M n) (hz : z ∈ degree M n 1) :
    includeOne M n (oneCoefficients M n z) = z := by
  induction n with
  | zero =>
    exact (eq_zero_of_degree_gt M 0 1 z hz (by decide)).symm
  | succ n ih =>
    exact Prod.ext (ih z.1 hz.1) (includeZero_projectZero M n z.2 hz.2)

@[simp]
theorem oneCoefficients_zero (M : ModuleCat.{v} R) (n : ℕ) :
    oneCoefficients M n 0 = 0 := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact map_zero (projectZero M n)
    · exact congrFun ih i

theorem oneCoefficients_add (M : ModuleCat.{v} R) (n : ℕ) (z z' : term M n) :
    oneCoefficients M n (z + z') = oneCoefficients M n z + oneCoefficients M n z' := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact map_add (projectZero M n) z.2 z'.2
    · exact congrFun (ih z.1 z'.1) i

theorem oneCoefficients_smul (M : ModuleCat.{v} R) (n : ℕ) (a : R) (z : term M n) :
    oneCoefficients M n (a • z) = a • oneCoefficients M n z := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact map_smul (projectZero M n) a z.2
    · exact congrFun (ih z.1) i

/-- In degree one the recursive Koszul differential is the usual dot product. -/
theorem differential_includeOne (M : ModuleCat.{v} R) (xs : List R)
    (a : Fin xs.length → M) :
    differential M xs (includeOne M xs.length a) =
      includeZero M xs.length (∑ i, xs.get i • a i) := by
  induction xs with
  | nil =>
    simp only [differential, LinearMap.zero_apply]
    rfl
  | cons x xs ih =>
    simp only [List.length_cons] at a ⊢
    rw [Fin.sum_univ_succ]
    change (differential M xs (includeOne M xs.length (fun i => a i.succ)) +
        x • includeZero M xs.length (a 0),
        -differential M xs (includeZero M xs.length (a 0))) = _
    rw [ih, differential_includeZero, neg_zero]
    apply Prod.ext
    · change _ = includeZero M xs.length
        (x • a 0 + ∑ i, xs.get i • a i.succ)
      rw [map_add, map_smul]
      exact add_comm _ _
    · rfl

theorem projectZero_differential_one (M : ModuleCat.{v} R) (xs : List R)
    (z : term M xs.length) (hz : z ∈ degree M xs.length 1) :
    projectZero M xs.length (differential M xs z) =
      ∑ i, xs.get i • oneCoefficients M xs.length z i := by
  rw [← includeOne_oneCoefficients M xs.length z hz, differential_includeOne,
    projectZero_includeZero, oneCoefficients_includeOne]

/-- The alternating coefficient matrix represented by an exterior degree-two element.
The sign is chosen so that its row product with the generators gives the boundary. -/
def twoCoefficients (M : ModuleCat.{v} R) :
    (n : ℕ) → term M n → (Fin n → Fin n → M)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, z => Fin.cons
      (Fin.cons 0 (fun j => -oneCoefficients M n z.2 j))
      (fun i => Fin.cons (oneCoefficients M n z.2 i) (twoCoefficients M n z.1 i))

theorem twoCoefficients_diagonal (M : ModuleCat.{v} R) (n : ℕ)
    (z : term M n) (i : Fin n) : twoCoefficients M n z i i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases rfl (fun i => ?_) i
    exact ih z.1 i

theorem twoCoefficients_skew (M : ModuleCat.{v} R) (n : ℕ)
    (z : term M n) (i j : Fin n) :
    twoCoefficients M n z i j = -twoCoefficients M n z j i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j
    · exact neg_zero.symm
    · rfl
    · exact (neg_neg _).symm
    · exact ih z.1 i j

/-- The degree-two differential is the actual skew-matrix multiplication. -/
theorem oneCoefficients_differential_two (M : ModuleCat.{v} R) (xs : List R)
    (z : term M xs.length) (hz : z ∈ degree M xs.length 2) (i : Fin xs.length) :
    oneCoefficients M xs.length (differential M xs z) i =
      ∑ j, xs.get j • twoCoefficients M xs.length z i j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    simp only [List.length_cons] at z hz i ⊢
    refine Fin.cases ?_ (fun i => ?_) i
    · change projectZero M xs.length (-differential M xs z.2) = _
      rw [map_neg, projectZero_differential_one M xs z.2 hz.2, Fin.sum_univ_succ]
      simp only [twoCoefficients, Fin.cons_zero, Fin.cons_succ, 
        List.get_cons_zero, smul_zero, zero_add, smul_neg, Finset.sum_neg_distrib]
      rfl
    · change oneCoefficients M xs.length (differential M xs z.1 + x • z.2) i = _
      rw [oneCoefficients_add, oneCoefficients_smul, Fin.sum_univ_succ]
      change oneCoefficients M xs.length (differential M xs z.1) i +
        x • oneCoefficients M xs.length z.2 i =
          x • oneCoefficients M xs.length z.2 i +
            ∑ j, xs.get j • twoCoefficients M xs.length z.1 i j
      rw [ih z.1 hz.1 i, add_comm]

/-- Exactness in degree one gives explicit alternating coefficients for every syzygy. -/
theorem exists_skew_of_regular_in_ideal (xs us : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (hlen : us.length = xs.length)
    (a : Fin xs.length → R) (ha : ∑ i, xs.get i * a i = 0) :
    ∃ B : Fin xs.length → Fin xs.length → R,
      (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      ∀ i, a i = ∑ j, B i j * xs.get j := by
  let M := ModuleCat.of R R
  let z := includeOne M xs.length a
  have hz : z ∈ degree M xs.length 1 := includeOne_mem M xs.length a
  have hcycle : differential M xs z = 0 := by
    rw [differential_includeOne]
    simp only [smul_eq_mul, ha, map_zero]
  obtain ⟨y, hy, hdy⟩ := exact_positive_of_regular_in_ideal M xs us hreg hmem hlen
    1 (by decide) z hz hcycle
  refine ⟨twoCoefficients M xs.length y, twoCoefficients_diagonal M xs.length y,
    twoCoefficients_skew M xs.length y, fun i => ?_⟩
  calc
    a i = oneCoefficients M xs.length z i :=
      (congrFun (oneCoefficients_includeOne M xs.length a) i).symm
    _ = oneCoefficients M xs.length (differential M xs y) i := by rw [hdy]
    _ = ∑ j, xs.get j • twoCoefficients M xs.length y i j :=
      oneCoefficients_differential_two M xs y hy i
    _ = ∑ j, twoCoefficients M xs.length y i j * xs.get j := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- The coordinate-power criterion supplies the concrete skew-syzygy statement.
There is no separate regular-sequence or syzygy-generation hypothesis. -/
theorem exists_skew_of_coordinate_powers {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (a : Fin n → MvPolynomial (Fin n) R) (ha : ∑ i, a i * g i = 0) :
    ∃ B : Fin n → Fin n → MvPolynomial (Fin n) R,
      (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      ∀ i, a i = ∑ j, B i j * g j := by
  classical
  choose e he using hpowers
  let xs := List.ofFn g
  let ec : Fin n ≃ Fin xs.length := finCongr List.length_ofFn.symm
  let a' : Fin xs.length → MvPolynomial (Fin n) R := fun i => a (ec.symm i)
  have hget (i : Fin n) : xs.get (ec i) = g i := by
    simp [xs, ec]
  have ha' : ∑ i, xs.get i * a' i = 0 := by
    rw [← ec.sum_comp]
    simpa only [a', Equiv.symm_apply_apply, hget, mul_comm] using ha
  obtain ⟨B, hdiag, hskew, hB⟩ := exists_skew_of_regular_in_ideal xs
    ((List.finRange n).map fun i => X i ^ e i)
    (coordinate_powers_isWeaklyRegular _ (List.nodup_finRange n) e)
    (fun u hu => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      simpa only [xs, ofList_ofFn_eq_span_range] using he i)
    (by simp [xs]) a' ha'
  refine ⟨fun i j => B (ec i) (ec j), fun i => hdiag (ec i),
    fun i j => hskew (ec i) (ec j), fun i => ?_⟩
  have hi := hB (ec i)
  rw [← ec.sum_comp] at hi
  simpa only [a', Equiv.symm_apply_apply, hget] using hi

/-- Homogeneous syzygies have skew coefficients in the exact difference degree,
including the negative-degree zero cases. -/
theorem exists_homogeneous_skew_of_coordinate_powers {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R)
    (hpowers : ∀ i, ∃ e : ℕ, X i ^ e ∈ Ideal.span (Set.range g))
    (d q : ℤ) (hg : ∀ i, (g i).IsWeightedHomogeneous (1 : Fin n → ℤ) d)
    (a : Fin n → MvPolynomial (Fin n) R)
    (hhom : ∀ i, (a i).IsWeightedHomogeneous (1 : Fin n → ℤ) q)
    (ha : ∑ i, a i * g i = 0) :
    ∃ B : Fin n → Fin n → MvPolynomial (Fin n) R,
      (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      (∀ i j, (B i j).IsWeightedHomogeneous (1 : Fin n → ℤ) (q - d)) ∧
      ∀ i, a i = ∑ j, B i j * g j := by
  classical
  obtain ⟨B, hdiag, hskew, hB⟩ := exists_skew_of_coordinate_powers g hpowers a ha
  refine ⟨fun i j => weightedHomogeneousComponent (1 : Fin n → ℤ) (q - d) (B i j),
    fun i => ?_, fun i j => ?_, fun i j =>
      weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun i => ?_⟩
  · simp only [hdiag, map_zero]
  · simp only [hskew i j, map_neg]
  · calc
      a i = weightedHomogeneousComponent (1 : Fin n → ℤ) q (a i) :=
        (hhom i).weightedHomogeneousComponent_same.symm
      _ = ∑ j, weightedHomogeneousComponent (1 : Fin n → ℤ) q (B i j * g j) := by
        rw [hB, map_sum]
      _ = ∑ j, weightedHomogeneousComponent (1 : Fin n → ℤ) (q - d) (B i j) * g j := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [sub_add_cancel, mul_comm] using weighted_component_mul (hg j) (B i j) (q - d)

end Projective.Koszul
