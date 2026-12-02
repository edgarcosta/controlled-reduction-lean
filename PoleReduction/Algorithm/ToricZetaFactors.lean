import PoleReduction.Algorithm.ToricOutputContract
import PoleReduction.Algorithm.ToricFanCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The inherited compact toric zeta factor

The supplied smooth fan is the normal fan of the input Newton polytope.
Enumerating its faces gives the fan polynomial and the ambient Betti numbers.
The cited fan cohomology comparison identifies these ranks and the scalar
Frobenius actions on the ambient complex in the compact output contract.
Restriction and twisted Gysin then give the inherited factor of the hypersurface.
-/

noncomputable section

namespace Projective.VerifiedAlgorithm

open Projective.ToricChart
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

local notation "K" => FractionRing (WittVector C.p C.k)

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

/-- Integer rays and certificates pass the finite fan checks. -/
structure ToricZetaFan where
  data : ToricFanData I.N
  checked : toricFanCheck I data = true
  certificate : ToricFanCertificate I data
  certificate_checked : toricFanCertificateCheck I data certificate = true

theorem ToricZetaFan.validity (F : ToricZetaFan I) : ToricFanValidity I F.data F.checked :=
  toricFanCertificateCheck_sound I F.data F.certificate F.checked F.certificate_checked

noncomputable def ToricZetaFan.fan (F : ToricZetaFan I) : SmoothFan I.equation where
  Cone := Fin F.data.cones
  basis := F.data.basis I F.checked
  vertex := F.data.vertex
  vertex_mem := toricFanCheck_vertex_mem I F.data F.checked
  vertex_le := toricFanCheck_vertex_le I F.data F.checked
  inter := F.validity.inter
  complete := F.validity.complete

theorem ToricZetaFan.normal_cones (F : ToricZetaFan I) (c : F.fan.Cone)
    (w : Fin I.N -> Int) :
    (forall i, 0 <= (F.fan.basis c).repr w i) ↔
      forall v, v ∈ I.equation.coeff.support -> 0 <= dotProduct (v - F.fan.vertex c) w :=
  F.validity.normal_cones c w

/-- A face is represented by its primitive rays; repeated faces are counted once. -/
def toricFanFaces (F : ToricZetaFan I) : Finset (Finset (Fin I.N -> Int)) :=
  Finset.univ.biUnion fun c =>
    (Finset.univ : Finset (Fin I.N)).powerset.image fun s => s.image (F.fan.basis c)

/-- For a complete smooth fan, the coefficient in degree j is b_(2j). -/
def toricFanHPolynomial (F : ToricZetaFan I) : Polynomial Int :=
  (toricFanFaces I F).sum fun s => (Polynomial.X - 1) ^ (I.N - s.card)

/-- These integers are nonnegative under the cited fan cohomology comparison. -/
def toricFanBetti (F : ToricZetaFan I) (j : Nat) : Nat :=
  ((toricFanHPolynomial I F).coeff j).toNat

/-- Above the middle degree, Gysin uses ambient degree 2j+2. -/
def toricInheritedRank (F : ToricZetaFan I) (j : Nat) : Nat :=
  if 2 * j <= I.N - 1 then toricFanBetti I F j else toricFanBetti I F (j + 1)

/-- Supplied rigid cohomology identities for the smooth split normal fan.
The complex ranks and odd vanishing are Cox-Little-Schenck,
Theorems 12.3.11-12.3.12, pp. 588-590, transferred by the smooth proper comparison.
Brosnan Theorem 3.5 and Petrequin Proposition 7.13 give the scalar Frobenius action. -/
structure ToricFanCohomology (T : ToricOutputContract I) (F : ToricZetaFan I) : Prop where
  rank_eq : forall j, j <= I.N ->
    (Module.finrank K (T.comparison.ambient.homology (2 * j)) : Int) =
      (toricFanHPolynomial I F).coeff j
  frobenius_even : forall j, j <= I.N ->
    T.comparison.ambientFrobenius (2 * j) = (C.p ^ C.a : K) ^ j • LinearMap.id
  odd_vanish : forall d, Odd d -> Subsingleton (T.comparison.ambient.homology d)

theorem toricInheritedRank_spec (T : ToricOutputContract I) (F : ToricZetaFan I)
    (h : ToricFanCohomology I T F) (j : Nat) (hj : j < I.N) :
    toricInheritedRank I F j =
      if 2 * j <= I.N - 1 then
        Module.finrank K (T.comparison.ambient.homology (2 * j))
      else Module.finrank K (T.comparison.ambient.homology (2 * j + 2)) := by
  have hb (k : Nat) (hk : k <= I.N) : toricFanBetti I F k =
      Module.finrank K (T.comparison.ambient.homology (2 * k)) := by
    rw [toricFanBetti, <- h.rank_eq k hk, Int.toNat_natCast]
  unfold toricInheritedRank
  split_ifs
  · exact hb j (by omega)
  · have hh := hb (j + 1) (by omega)
    convert hh using 1

/-- The finite product uses r_j=b_(2j) through the middle and b_(2j+2) above it. -/
def toricRemainingFactors (F : ToricZetaFan I) : RatFunc K :=
  ∏ j ∈ Finset.range I.N,
    (algebraMap (Polynomial K) (RatFunc K)
      (1 - Polynomial.C ((C.p ^ C.a : K) ^ j) * Polynomial.X))⁻¹ ^
        toricInheritedRank I F j

private theorem reciprocal_scalar {L V : Type} [Field L] [AddCommGroup V]
    [Module L V] [Module.Finite L V] (a : L) :
    toricReciprocalDeterminant (a • (LinearMap.id : Module.End L V)) =
      (1 - Polynomial.C a * Polynomial.X) ^ Module.finrank L V := by
  classical
  rw [toricReciprocalDeterminant_toMatrix (Module.finBasis L V)]
  simp only [map_smul, LinearMap.toMatrix_id, Matrix.charpolyRev]
  have hm : ((1 : Matrix (Fin (Module.finrank L V))
      (Fin (Module.finrank L V)) (Polynomial L)) -
      (Polynomial.X : Polynomial L) • (a • (1 : Matrix (Fin (Module.finrank L V))
      (Fin (Module.finrank L V)) L)).map (Polynomial.C : L -> Polynomial L)) =
      Matrix.diagonal (fun _ => (1 - Polynomial.C a * Polynomial.X : Polynomial L)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, smul_eq_mul,
        mul_zero, map_zero, sub_zero]
  rw [hm, Matrix.det_diagonal]
  simp

private theorem reciprocal_subsingleton {L V : Type} [Field L] [AddCommGroup V]
    [Module L V] [Module.Finite L V] [Subsingleton V] (f : Module.End L V) :
    toricReciprocalDeterminant f = 1 := by
  rw [Subsingleton.elim f (0 : Module.End L V)]
  simp only [toricReciprocalDeterminant, LinearMap.charpoly_zero,
    Module.finrank_zero_of_subsingleton, pow_zero]
  exact Polynomial.reverse_C 1

private theorem prod_even_degrees {M : Type} [CommMonoid M] (f : Nat -> M) :
    (∏ d ∈ Finset.range (2 * (I.N - 1) + 1), if Even d then f (d / 2) else 1) =
      ∏ j ∈ Finset.range I.N, f j := by
  classical
  rw [<- Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun j _ => 2 * j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at *
    exact ⟨by have := I.dimension_pos; omega, even_two_mul j⟩
  · intro a ha b hb hab
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    have hdlt := hd.1
    have hN := I.dimension_pos
    have := hd.2.two_dvd
    refine ⟨d / 2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Nat.mul_div_cancel' this
  · intro j hj
    simp

/-- The computed product is the inherited determinant contribution in the
compact contract. The q^(-1) Gysin twist changes q^(j+1) to q^j above the middle. -/
theorem toricRemainingFactors_spec (T : ToricOutputContract I) (F : ToricZetaFan I)
    (h : ToricFanCohomology I T F) :
    toricRemainingFactors I F =
      toricCompactInheritedFactor I T.comparison.ambient T.comparison.ambientFrobenius := by
  classical
  let f : Nat -> RatFunc K := fun j =>
    (algebraMap (Polynomial K) (RatFunc K)
      (1 - Polynomial.C ((C.p ^ C.a : K) ^ j) * Polynomial.X))⁻¹ ^
        toricInheritedRank I F j
  change (∏ j ∈ Finset.range I.N, f j) = _
  rw [<- prod_even_degrees I f]
  have hs : Finset.range (2 * (I.N - 1) + 1) =
      Finset.range I.N ∪ Finset.Icc I.N (2 * (I.N - 1)) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    have := I.dimension_pos
    omega
  have hdis : Disjoint (Finset.range I.N) (Finset.Icc I.N (2 * (I.N - 1))) := by
    simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hs, Finset.prod_union hdis]
  unfold toricCompactInheritedFactor
  congr 1
  · apply Finset.prod_congr rfl
    intro d hd
    have hdlt := Finset.mem_range.mp hd
    by_cases heven : Even d
    · have he : 2 * (d / 2) = d := Nat.mul_div_cancel' heven.two_dvd
      have hFA := h.frobenius_even (d / 2) (by omega)
      rw [he] at hFA
      rw [ite_eq_left heven, ite_eq_left heven, hFA, reciprocal_scalar, map_pow, <- inv_pow]
      dsimp only [f]
      congr 1
      rw [toricInheritedRank, ite_eq_left (by omega), toricFanBetti,
        <- h.rank_eq (d / 2) (by omega), Int.toNat_natCast]
      exact congrArg (fun k => Module.finrank K (T.comparison.ambient.homology k)) he
    · let := h.odd_vanish d (Nat.not_even_iff_odd.mp heven)
      simp [heven, reciprocal_subsingleton]
  · apply Finset.prod_congr rfl
    intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    by_cases heven : Even d
    · have he : 2 * (d / 2) = d := Nat.mul_div_cancel' heven.two_dvd
      have hFA := h.frobenius_even (d / 2 + 1) (by have := I.dimension_pos; omega)
      have he' : 2 * (d / 2 + 1) = d + 2 := by omega
      rw [he'] at hFA
      have hq : (C.p ^ C.a : K) ≠ 0 := by
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime C.p).ne_zero)
      have hscalar : (C.p ^ C.a : K)⁻¹ * (C.p ^ C.a : K) ^ (d / 2 + 1) =
          (C.p ^ C.a : K) ^ (d / 2) := by
        rw [pow_succ]
        field_simp
      rw [ite_eq_left heven, ite_eq_left heven, hFA, smul_smul, hscalar,
        reciprocal_scalar, map_pow, <- inv_pow]
      dsimp only [f]
      congr 1
      rw [toricInheritedRank, ite_eq_right (by have := I.dimension_pos; omega), toricFanBetti,
        <- h.rank_eq (d / 2 + 1) (by have := I.dimension_pos; omega), Int.toNat_natCast]
      exact congrArg (fun k => Module.finrank K (T.comparison.ambient.homology k)) he'
    · have hodd : Odd (d + 2) := by
        exact (Nat.not_even_iff_odd.mp heven).add_even (by decide)
      let := h.odd_vanish (d + 2) hodd
      simp [heven, reciprocal_subsingleton]

end Projective.VerifiedAlgorithm
