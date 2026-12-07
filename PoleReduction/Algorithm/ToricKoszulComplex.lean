import PoleReduction.Algorithm.ToricKoszulMatrices
import PoleReduction.DifferentialForms.FiniteOrderedCech

/-!
# The supported toric Koszul complex

Closed Newton windows preserve multiplication by the equation and its logarithmic
derivatives. Signed face deletion therefore makes consecutive supported matrices
compose to zero over any commutative coefficient ring.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

open scoped BigOperators
open Projective.Toric Projective.ToricChart

namespace Projective.VerifiedAlgorithm

private abbrev KoszulFace (n q : Nat) := {s : Finset (Fin n) // s.card = q}

private def faceMatrix {R : Type} [CommRing R] {n : Nat}
    (F : Fin n -> R) (q : Nat) : Matrix (KoszulFace n q) (KoszulFace n (q + 1)) R :=
  fun row col => ∑ i ∈ col.val, if col.val.erase i = row.val then
    FiniteOrderedCech.sign R col.val i * F i else 0

private theorem faceMatrix_mul {R : Type} [CommRing R] {n : Nat}
    (F : Fin n -> R) (q : Nat) : faceMatrix F q * faceMatrix F (q + 1) = 0 := by
  classical
  ext row col
  change (∑ j, faceMatrix F q row j * faceMatrix F (q + 1) j col) = (0 : R)
  simp only [faceMatrix, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have hface (i) (hi : i ∈ col.val) : (col.val.erase i).card = q + 1 := by
    rw [Finset.card_erase_of_mem hi, col.property]
    omega
  have hsum (i) (hi : i ∈ col.val) :
      (∑ j : KoszulFace n (q + 1),
        if col.val.erase i = j.val then
          (∑ a ∈ j.val, if j.val.erase a = row.val then
            FiniteOrderedCech.sign R j.val a * F a else 0) *
              (FiniteOrderedCech.sign R col.val i * F i) else 0) =
      (∑ a ∈ col.val.erase i, if (col.val.erase i).erase a = row.val then
        FiniteOrderedCech.sign R (col.val.erase i) a * F a else 0) *
          (FiniteOrderedCech.sign R col.val i * F i) := by
    rw [Finset.sum_eq_single (⟨col.val.erase i, hface i hi⟩ : KoszulFace n (q + 1))]
    · simp
    · intro j _ hj
      have hne : col.val.erase i ≠ j.val := fun h => hj (Subtype.ext h.symm)
      simp [hne]
    · simp
  have he := Finset.sum_congr (s₁ := col.val) rfl hsum
  rw [he]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_sigma']
  apply Finset.sum_involution (fun (p : (i : Fin n) × Fin n) _ => ⟨p.2, p.1⟩)
  · intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
    rw [Finset.erase_right_comm]
    split_ifs with h
    · have hs := FiniteOrderedCech.sign_pair_cancel R col.val p.1 p.2 hi
        (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
      linear_combination F p.1 * F p.2 * hs
    · simp
  · intro p hp _ he
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_of_mem_erase hj,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩⟩
  · intro p _
    rfl

variable {C : CoefficientInput} (I : ToricInput C)
variable {R : Type} [CommRing R]

private def windowMatrix {a b : Type} (m l : Nat)
    (M : Matrix a b (AddMonoidAlgebra R (Fin I.N -> Int))) :
    Matrix (a × Fin (laurentMonomials I m).length)
      (b × Fin (laurentMonomials I l).length) R :=
  fun row col =>
    (AddMonoidAlgebra.single ((laurentMonomials I l).get col.2) 1 * M row.1 col.1).coeff
      ((laurentMonomials I m).get row.2)

private theorem window_convolution (m : Nat)
    (g h : AddMonoidAlgebra R (Fin I.N -> Int))
    (hg : SupportedIn (newtonPolytope I.equation) m g) (u : Fin I.N -> Int) :
    (∑ j : Fin (laurentMonomials I m).length,
      (AddMonoidAlgebra.single ((laurentMonomials I m).get j) 1 * h).coeff u *
        g.coeff ((laurentMonomials I m).get j)) = (g * h).coeff u := by
  let gs : supportedNumeratorSpace I R m := ⟨g, hg⟩
  have he := congrArg (fun z : supportedNumeratorSpace I R m => (z.val * h).coeff u)
    ((supportedCoordinates I R m).apply_symm_apply gs)
  change ((∑ j, AddMonoidAlgebra.single ((laurentMonomials I m).get j)
    (g.coeff ((laurentMonomials I m).get j))) * h).coeff u = (g * h).coeff u at he
  rw [Finset.sum_mul] at he
  simpa [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mul_comm] using he

private theorem windowMatrix_mul {a b c : Type} [Fintype b]
    (m l t : Nat) (M : Matrix a b (AddMonoidAlgebra R (Fin I.N -> Int)))
    (N : Matrix b c (AddMonoidAlgebra R (Fin I.N -> Int)))
    (hN : ∀ j (v : c × Fin (laurentMonomials I t).length), SupportedIn (newtonPolytope I.equation) l
      (AddMonoidAlgebra.single ((laurentMonomials I t).get v.2) 1 * N j v.1)) :
    windowMatrix I m l M * windowMatrix I l t N = windowMatrix I m t (M * N) := by
  classical
  ext row col
  simp only [Matrix.mul_apply, windowMatrix, Fintype.sum_prod_type]
  simp_rw [window_convolution I l _ _ (hN _ col)]
  simp only [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, mul_comm (N j col.1) (M row.1 j)]

private theorem sign_mul (s : Finset (Fin (I.N + 1))) (i : Fin (I.N + 1))
    (g : AddMonoidAlgebra R (Fin I.N -> Int)) :
    FiniteOrderedCech.sign (AddMonoidAlgebra R (Fin I.N -> Int)) s i * g =
      FiniteOrderedCech.sign R s i • g := by
  have he : algebraMap R (AddMonoidAlgebra R (Fin I.N -> Int))
      (FiniteOrderedCech.sign R s i) =
        FiniteOrderedCech.sign (AddMonoidAlgebra R (Fin I.N -> Int)) s i := by
    simp only [FiniteOrderedCech.sign, map_pow, map_neg, map_one]
  rw [Algebra.smul_def, he]

private theorem generator_supported (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k : Nat) (i) :
    SupportedIn (newtonPolytope I.equation) 1 (laurentGenerator I f k i) := by
  cases i with
  | none => exact hf
  | some i =>
    by_cases hk : k = 1
    · simp only [laurentGenerator, hk, ite_true]
      exact (supportedNumeratorSpace I R 1).zero_mem
    · simp only [laurentGenerator, hk, ite_false]
      intro u hu
      apply hf u
      rw [Finsupp.mem_support_iff] at hu ⊢
      contrapose! hu
      simp [logDeriv, CHKToricRow.weighted, hu]

private theorem faceMatrix_supported (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k q : Nat)
    (row : KoszulFace (I.N + 1) q) (col : KoszulFace (I.N + 1) (q + 1)) :
    SupportedIn (newtonPolytope I.equation) 1
      (faceMatrix (fun i => laurentGenerator I f k (finSuccEquiv I.N i)) q row col) := by
  change _ ∈ supportedNumeratorSpace I R 1
  apply Submodule.sum_mem
  intro i _
  split_ifs
  · rw [sign_mul I]
    exact Submodule.smul_mem _ _ (generator_supported I f hf k _)
  · exact Submodule.zero_mem _

private theorem monomial_supported (m : Nat) (v : Fin (laurentMonomials I m).length) :
    SupportedIn (newtonPolytope I.equation) m
      (AddMonoidAlgebra.single ((laurentMonomials I m).get v) (1 : R)) := by
  intro u hu
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  exact (laurentMonomials_complete I m _).mp (List.get_mem _ v)

private theorem window_face_apply (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (k q m l : Nat)
    (row : KoszulFace (I.N + 1) q × Fin (laurentMonomials I m).length)
    (col : KoszulFace (I.N + 1) (q + 1) × Fin (laurentMonomials I l).length) :
    windowMatrix I m l
      (faceMatrix (fun i => laurentGenerator I f k (finSuccEquiv I.N i)) q) row col =
      ∑ i ∈ col.1.val, if col.1.val.erase i = row.1.val then
        FiniteOrderedCech.sign R col.1.val i *
          (AddMonoidAlgebra.single ((laurentMonomials I l).get col.2) 1 *
            laurentGenerator I f k (finSuccEquiv I.N i)).coeff
              ((laurentMonomials I m).get row.2) else 0 := by
  classical
  simp only [windowMatrix, faceMatrix, Finset.mul_sum, mul_ite, mul_zero,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [mul_left_comm, sign_mul I]
    rfl
  · rfl

private def faceCoordinates (k : Nat) : (q : Nat) -> ToricKoszulIndex I k q ->
    KoszulFace (I.N + 1) q × Fin (laurentMonomials I (k - q)).length
  | 0, x => (⟨∅, rfl⟩, x)
  | 1, x =>
      let r := (toricGeneratorColumnIndex I k).symm x
      (⟨{(finSuccEquiv I.N).symm r.1}, by simp⟩, r.2)
  | _ + 2, x => (⟨x.1.val, x.1.property.1⟩, x.2)

private theorem faceCoordinates_bijective (k q : Nat) (hq : q <= k) :
    Function.Bijective (faceCoordinates I k q) := by
  classical
  match q with
  | 0 =>
    constructor
    · intro a b h
      exact congrArg Prod.snd h
    · rintro ⟨s, j⟩
      refine ⟨j, Prod.ext (Subtype.ext ?_) rfl⟩
      exact (Finset.card_eq_zero.mp s.property).symm
  | 1 =>
    constructor
    · intro a b h
      apply (toricGeneratorColumnIndex I k).symm.injective
      have h1 := congrArg (fun x => x.1.val) h
      have h2 := congrArg Prod.snd h
      dsimp only [faceCoordinates] at h1 h2
      exact Prod.ext ((finSuccEquiv I.N).symm.injective
        (Finset.singleton_injective h1)) h2
    · rintro ⟨s, j⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
      refine ⟨toricGeneratorColumnIndex I k (finSuccEquiv I.N i, j), ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simpa only [faceCoordinates, Equiv.symm_apply_apply] using hi.symm
      · simp only [faceCoordinates, Equiv.symm_apply_apply]
  | q + 2 =>
    constructor
    · intro a b h
      have h1 := congrArg (fun x => x.1.val) h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) h2
    · rintro ⟨s, j⟩
      exact ⟨(⟨s.val, s.property, hq⟩, j), rfl⟩

private theorem differential_coordinates (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (k q : Nat)
    (row : ToricKoszulIndex I k q) (col : ToricKoszulIndex I k (q + 1)) :
    toricKoszulDifferential I f k q row col =
      windowMatrix I (k - q) (k - (q + 1))
        (faceMatrix (fun i => laurentGenerator I f k (finSuccEquiv I.N i)) q)
        (faceCoordinates I k q row) (faceCoordinates I k (q + 1) col) := by
  classical
  rw [window_face_apply]
  match q with
  | 0 =>
    simp [toricKoszulDifferential, toricRelationMatrix, Matrix.submatrix_apply,
      laurentGeneratorMatrix, faceCoordinates, FiniteOrderedCech.sign, Finset.filter_singleton]
  | 1 => rfl
  | q + 2 => rfl

/-- Consecutive supported Koszul maps compose to zero over every commutative ring.
The closed Newton windows retain multiplication, so the two deletion orders cancel. -/
theorem toricKoszulDifferential_mul (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f) (k q : Nat) :
    toricKoszulDifferential I f k q * toricKoszulDifferential I f k (q + 1) = 0 := by
  classical
  by_cases hq : q + 2 <= k
  · let F := fun i => laurentGenerator I f k (finSuccEquiv I.N i)
    have hs :
        windowMatrix I (k - q) (k - (q + 1)) (faceMatrix F q) *
          windowMatrix I (k - (q + 1)) (k - (q + 2)) (faceMatrix F (q + 1)) = 0 := by
      rw [windowMatrix_mul I]
      · rw [faceMatrix_mul]
        ext row col
        simp [windowMatrix]
      · intro j v
        have hm : k - (q + 2) + 1 = k - (q + 1) := by omega
        simpa only [hm, F] using supportedIn_mul (Delta := newtonPolytope I.equation)
          (convex_convexHull Real _)
          (monomial_supported I (k - (q + 2)) v.2)
          (faceMatrix_supported I f hf k (q + 1) j v.1)
    ext row col
    change (∑ j, toricKoszulDifferential I f k q row j *
      toricKoszulDifferential I f k (q + 1) j col) = (0 : R)
    simp_rw [differential_coordinates I f]
    rw [Fintype.sum_bijective (faceCoordinates I k (q + 1))
      (faceCoordinates_bijective I k (q + 1) (by omega))
      _ (fun j => windowMatrix I (k - q) (k - (q + 1)) (faceMatrix F q)
        (faceCoordinates I k q row) j *
          windowMatrix I (k - (q + 1)) (k - (q + 2)) (faceMatrix F (q + 1))
            j (faceCoordinates I k (q + 2) col)) (fun _ => rfl)]
    exact congrFun (congrFun hs (faceCoordinates I k q row)) (faceCoordinates I k (q + 2) col)
  · have hempty : IsEmpty (ToricKoszulIndex I k (q + 2)) :=
      ⟨fun col => hq col.1.property.2⟩
    ext row col
    exact isEmptyElim col

theorem toricKoszulDifferential_mul_toricLift (k q : Nat) :
    toricKoszulDifferential I (toricLift I) k q *
      toricKoszulDifferential I (toricLift I) k (q + 1) = 0 := by
  apply toricKoszulDifferential_mul
  rw [← (toricLift_newton I).1]
  exact supportedIn_newtonPolytope _

end Projective.VerifiedAlgorithm
