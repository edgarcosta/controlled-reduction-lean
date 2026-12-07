import PoleReduction.Algorithm.LaurentEnumeration

/-!
# Ordered normal polytope monomial decompositions

Above pole N, the search removes the first degree-one exponent whose remainder
lies in the preceding dilation. Normality proves that this finite search succeeds.
The remaining exponent has pole min(t, N), so degree one retains its own path.
-/

namespace Projective.VerifiedAlgorithm

open Projective.Toric
open scoped BigOperators Pointwise

variable {C : CoefficientInput} (I : ToricInput C)

/-- The search lengths are bounded by the supplied scaled integer boxes. -/
theorem laurentMonomials_search_bound (m : Nat) :
    (laurentMonomials I m).length <=
      ∏ i, (((m : Int) * I.upper i + 1 - (m : Int) * I.lower i).toNat) := by
  calc
    _ = ((laurentBox I m).filter (laurentInequalities I m)).card :=
      Finset.length_sort _
    _ <= (laurentBox I m).card := Finset.card_filter_le _ _
    _ = _ := by simp [laurentBox, Fintype.card_piFinset, Int.card_Icc]

/-- Adding enumerated exponents adds their Newton dilation bounds. -/
theorem laurentMonomials_add {a b : Nat} {u v : Fin I.N -> Int}
    (hu : u ∈ laurentMonomials I a) (hv : v ∈ laurentMonomials I b) :
    u + v ∈ laurentMonomials I (a + b) := by
  rw [laurentMonomials_complete] at hu hv ⊢
  have he : exponentPoint (u + v) = exponentPoint u + exponentPoint v := by
    funext i
    simp [exponentPoint]
  have hDelta : Convex Real (newtonPolytope I.equation) := convex_convexHull Real _
  rw [he, Nat.cast_add, hDelta.add_smul
    (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  exact Set.add_mem_add hu hv

/-- A sum of degree-one exponents belongs to the dilation given by its length. -/
theorem laurentMonomials_sum (L : List (Fin I.N -> Int))
    (hL : ∀ v ∈ L, v ∈ laurentMonomials I 1) :
    L.sum ∈ laurentMonomials I L.length := by
  induction L with
  | nil => simp [laurentMonomials_zero]
  | cons v L ih =>
      simpa only [List.sum_cons, List.length_cons, Nat.add_comm 1] using
        laurentMonomials_add I (hL v (by simp))
          (ih (fun w hw => hL w (by simp [hw])))

/-- Normality supplies a degree-one factor, even when the remainder is zero. -/
theorem normalMonomialPeel_exists (t : Nat) (u : Fin I.N -> Int)
    (hu : u ∈ laurentMonomials I (t + 1)) :
    ∃ v ∈ laurentMonomials I 1, u - v ∈ laurentMonomials I t := by
  obtain ⟨terms, hterms, hsum⟩ := I.normal (t + 1) (by omega) u
    ((laurentMonomials_complete I _ _).mp hu)
  have hunit (j) : terms j ∈ laurentMonomials I 1 := by
    rw [laurentMonomials_complete]
    simpa using hterms j
  refine ⟨terms 0, hunit 0, ?_⟩
  have htail := laurentMonomials_sum I (List.ofFn fun j : Fin t => terms j.succ) (by
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hunit j.succ)
  simp only [List.length_ofFn, List.sum_ofFn] at htail
  rw [Fin.sum_univ_succ] at hsum
  have he : u - terms 0 = ∑ j : Fin t, terms j.succ := by
    rw [<- hsum]
    abel
  rwa [he]

/-- The first degree-one factor passing the bounded remainder test. -/
def normalMonomialPeel (t : Nat) (u : Fin I.N -> Int) : Option (Fin I.N -> Int) :=
  (laurentMonomials I 1).find? fun v => decide (u - v ∈ laurentMonomials I t)

/-- The selected factor is the first admissible entry of the ordered list. -/
theorem normalMonomialPeel_spec (t : Nat) (u : Fin I.N -> Int)
    (hu : u ∈ laurentMonomials I (t + 1)) :
    ∃ v, normalMonomialPeel I t u = some v ∧
      v ∈ laurentMonomials I 1 ∧ u - v ∈ laurentMonomials I t ∧
      ∃ before after, laurentMonomials I 1 = before ++ v :: after ∧
        ∀ w ∈ before, u - w ∉ laurentMonomials I t := by
  obtain ⟨v, hv, hrem⟩ := normalMonomialPeel_exists I t u hu
  have hs : (normalMonomialPeel I t u).isSome :=
    List.find?_isSome.mpr ⟨v, hv, by simpa using hrem⟩
  obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp hs
  have hf := he
  unfold normalMonomialPeel at hf
  obtain ⟨hpass, before, after, horder, hfirst⟩ := List.find?_eq_some_iff_append.mp hf
  exact ⟨v, he, List.mem_of_find?_eq_some hf, by simpa using hpass,
    before, after, horder, by simpa using hfirst⟩

/-- Remove ordered degree-one factors until the pole is at most N.
Every candidate and every remainder test uses the enumerated integer boxes. -/
def normalMonomialDecomposition :
    (t : Nat) -> (Fin I.N -> Int) -> Option ((Fin I.N -> Int) × List (Fin I.N -> Int))
  | 0, u => if u ∈ laurentMonomials I 0 then some (u, []) else none
  | t + 1, u =>
      if t + 1 <= I.N then
        if u ∈ laurentMonomials I (t + 1) then some (u, []) else none
      else do
        let v <- normalMonomialPeel I t u
        let (a, L) <- normalMonomialDecomposition t (u - v)
        pure (a, v :: L)

/-- The bounded search succeeds, preserves the exponent, and takes t-N peels. -/
theorem normalMonomialDecomposition_spec (t : Nat) (u : Fin I.N -> Int)
    (hu : u ∈ laurentMonomials I t) :
    ∃ a L, normalMonomialDecomposition I t u = some (a, L) ∧
      a ∈ laurentMonomials I (min t I.N) ∧
      (∀ v ∈ L, v ∈ laurentMonomials I 1) ∧
      L.length = t - I.N ∧ a + L.sum = u := by
  induction t generalizing u with
  | zero =>
      exact ⟨u, [], by simp [normalMonomialDecomposition, hu],
        by simpa using hu, by simp, by simp, by simp⟩
  | succ t ih =>
      by_cases ht : t + 1 <= I.N
      · exact ⟨u, [], by simp [normalMonomialDecomposition, ht, hu],
          by simpa [Nat.min_eq_left ht] using hu, by simp,
          by simp [Nat.sub_eq_zero_of_le ht], by simp⟩
      · obtain ⟨v, hv, hvunit, hrem, _⟩ := normalMonomialPeel_spec I t u hu
        obtain ⟨a, L, hdec, ha, hL, hlen, hsum⟩ := ih (u - v) hrem
        have ht' : I.N <= t := by omega
        refine ⟨a, v :: L, ?_, ?_, ?_, ?_, ?_⟩
        · simp [normalMonomialDecomposition, ht, hv, hdec]
        · simpa [Nat.min_eq_right ht', Nat.min_eq_right (by omega : I.N <= t + 1)]
            using ha
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hvunit
          · exact hL w hw
        · simp only [List.length_cons, hlen]
          omega
        · simp only [List.sum_cons]
          calc
            a + (v + L.sum) = (a + L.sum) + v := by abel
            _ = u := by rw [hsum]; abel

/-- A translated support window fits the fixed degree-N+1 splitting window. -/
theorem normalMonomialDecomposition_fits {v : Fin I.N -> Int}
    (hv : v ∈ laurentMonomials I 1) :
    ∀ w ∈ (laurentMonomials I I.N).toFinset,
      w + v ∈ (laurentMonomials I (I.N + 1)).toFinset := by
  simpa only [List.mem_toFinset] using
    (fun w hw => laurentMonomials_add I hw hv)

/-- The remaining monomial factors translate any core into the stated dilation. -/
theorem normalMonomialDecomposition_translate (m : Nat) (L : List (Fin I.N -> Int))
    (hL : ∀ v ∈ L, v ∈ laurentMonomials I 1) :
    ∀ w ∈ laurentMonomials I m, w + L.sum ∈ laurentMonomials I (m + L.length) :=
  fun _ hw => laurentMonomials_add I hw (laurentMonomials_sum I L hL)

/-- Above N, consuming the next factor lowers the pole and the remaining step count. -/
theorem normalMonomialDecomposition_progress (t : Nat) (ht : I.N < t)
    (u : Fin I.N -> Int) (hu : u ∈ laurentMonomials I t) :
    ∃ a v L, normalMonomialDecomposition I t u = some (a, v :: L) ∧
      a ∈ laurentMonomials I I.N ∧ v ∈ laurentMonomials I 1 ∧
      (∀ w ∈ L, w ∈ laurentMonomials I 1) ∧
      a + (v + L.sum) = u ∧ I.N + L.length = t - 1 ∧
      (t - 1) - I.N < t - I.N := by
  obtain ⟨a, L, he, ha, hL, hlen, hsum⟩ := normalMonomialDecomposition_spec I t u hu
  cases L with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons v L =>
      refine ⟨a, v, L, he, ?_, hL v (by simp), ?_, ?_, ?_, by omega⟩
      · simpa [Nat.min_eq_right ht.le] using ha
      · exact fun w hw => hL w (by simp [hw])
      · simpa only [List.sum_cons] using hsum
      · simp only [List.length_cons] at hlen
        omega

/-- The same support bounds hold in the actual real Newton dilations. -/
theorem normalMonomialDecomposition_dilations (t : Nat) (u : Fin I.N -> Int)
    (hu : exponentPoint u ∈ (t : Real) • newtonPolytope I.equation) :
    ∃ a L, normalMonomialDecomposition I t u = some (a, L) ∧
      exponentPoint a ∈ ((min t I.N : Nat) : Real) • newtonPolytope I.equation ∧
      (∀ v ∈ L, exponentPoint v ∈ newtonPolytope I.equation) ∧
      L.length = t - I.N ∧ a + L.sum = u := by
  obtain ⟨a, L, he, ha, hL, hlen, hsum⟩ := normalMonomialDecomposition_spec I t u
    ((laurentMonomials_complete I t u).mpr hu)
  refine ⟨a, L, he, (laurentMonomials_complete I _ _).mp ha, ?_, hlen, hsum⟩
  intro v hv
  simpa using (laurentMonomials_complete I 1 v).mp (hL v hv)

/-- Low poles retain their original numerator; degree one uses no high-pole split. -/
theorem normalMonomialDecomposition_lowPole (t : Nat) (ht : t <= I.N)
    (u : Fin I.N -> Int) (hu : u ∈ laurentMonomials I t) :
    normalMonomialDecomposition I t u = some (u, []) := by
  cases t with
  | zero => simp [normalMonomialDecomposition, hu]
  | succ t => simp [normalMonomialDecomposition, ht, hu]

theorem normalMonomialDecomposition_degree_one (u : Fin I.N -> Int)
    (hu : u ∈ laurentMonomials I 1) :
    normalMonomialDecomposition I 1 u = some (u, []) :=
  normalMonomialDecomposition_lowPole I 1 I.dimension_pos u hu

end Projective.VerifiedAlgorithm
