import PoleReduction.Algorithm.FiniteDeterminant
import PoleReduction.Projective.FrobeniusSummaryWitt

/-!
# Integer residues in finite Witt rings

Search the integers from zero to `p^nu - 1`, returning zero if none matches.
An integral target supplies a match; descent of Witt divisibility makes it unique.
Polynomial coefficients are reduced to their requested precision before decoding.
-/

namespace Projective.VerifiedAlgorithm

/-- Return the first matching integer in `0, ..., p^nu - 1`, or zero if none matches. -/
noncomputable def decodeIntegerResidue (C : CoefficientInput) {nu : Nat}
    (x : A C nu) : Nat :=
  let : DecidableEq (A C nu) := (aEnumeration C nu).symm.decidableEq
  ((List.range (C.p ^ nu)).find? (fun z : Nat => decide ((z : A C nu) = x))).getD 0

private theorem intCast_eq_iff_dvd (C : CoefficientInput) (nu : Nat) (c d : Int) :
    (c : A C nu) = (d : A C nu) ↔ (C.p : Int) ^ nu ∣ c - d := by
  constructor
  · intro h
    have ht : WittVector.truncate nu (c : WittVector C.p C.k) =
        WittVector.truncate nu (d : WittVector C.p C.k) := by
      simpa only [map_intCast] using h
    have hd := (truncate_eq_iff_dvd C nu _ _).mp ht
    apply DifferentialForms.witt_int_pow_dvd_of_cast_dvd (K := C.k)
    simpa only [Int.cast_sub] using hd
  · intro h
    have hd := Int.cast_dvd_cast (α := WittVector C.p C.k) _ _ h
    have ht := (truncate_eq_iff_dvd C nu (c : WittVector C.p C.k) d).mpr
      (by simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_sub] using hd)
    simpa only [map_intCast] using ht

private theorem integerResidue_exists (C : CoefficientInput) (nu : Nat) (c : Int) :
    ∃ z : Nat, z < C.p ^ nu ∧ (z : A C nu) = (c : A C nu) := by
  have hp : 0 < (C.p : Int) ^ nu := pow_pos (by exact_mod_cast (Fact.out : C.p.Prime).pos) _
  have hn := Int.emod_nonneg c (ne_of_gt hp)
  refine ⟨(c % (C.p : Int) ^ nu).toNat, ?_, ?_⟩
  · have hb := Int.emod_lt_of_pos c hp
    have hc := Int.toNat_of_nonneg hn
    exact_mod_cast (show ((c % (C.p : Int) ^ nu).toNat : Int) < (C.p : Int) ^ nu by omega)
  · rw [← Int.cast_natCast]
    apply (intCast_eq_iff_dvd C nu _ c).mpr
    rw [Int.toNat_of_nonneg hn]
    exact (Int.mod_modEq c ((C.p : Int) ^ nu)).symm.dvd

/-- The ordered search finds a match whenever the residue is an integer image. -/
theorem decodeIntegerResidue_search (C : CoefficientInput) {nu : Nat}
    (x : A C nu) (c : Int) (hc : x = (c : A C nu)) :
    let : DecidableEq (A C nu) := (aEnumeration C nu).symm.decidableEq
    (List.range (C.p ^ nu)).find? (fun z : Nat => decide ((z : A C nu) = x)) =
      some (decodeIntegerResidue C x) := by
  let : DecidableEq (A C nu) := (aEnumeration C nu).symm.decidableEq
  obtain ⟨r, hr, hrc⟩ := integerResidue_exists C nu c
  have hs : ((List.range (C.p ^ nu)).find?
      (fun z : Nat => decide ((z : A C nu) = x))).isSome = true := by
    apply List.find?_isSome.mpr
    exact ⟨r, List.mem_range.mpr hr, by simp only [hc, hrc, decide_true]⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  simp [decodeIntegerResidue, hz]

/-- An integral target gives a matching residue, the required integer congruence,
and the unique match in the search interval. -/
theorem decodeIntegerResidue_spec (C : CoefficientInput) {nu : Nat}
    (x : A C nu) (c : Int) (hc : x = (c : A C nu)) :
    decodeIntegerResidue C x < C.p ^ nu ∧
      (decodeIntegerResidue C x : A C nu) = x ∧
      (C.p : Int) ^ nu ∣ (decodeIntegerResidue C x : Int) - c ∧
      ∀ z : Nat, z < C.p ^ nu → (z : A C nu) = x → z = decodeIntegerResidue C x := by
  let : DecidableEq (A C nu) := (aEnumeration C nu).symm.decidableEq
  have hz := decodeIntegerResidue_search C x c hc
  have hbound := List.mem_range.mp (List.mem_of_find?_eq_some hz)
  have hcast : (decodeIntegerResidue C x : A C nu) = x := by
    simpa using List.find?_some hz
  refine ⟨hbound, hcast, ?_, ?_⟩
  · apply (intCast_eq_iff_dvd C nu (decodeIntegerResidue C x) c).mp
    simpa only [Int.cast_natCast] using hcast.trans hc
  · intro t ht htx
    have hd := (intCast_eq_iff_dvd C nu (decodeIntegerResidue C x) t).mp
      (by simpa only [Int.cast_natCast] using hcast.trans htx.symm)
    have hm := (Int.modEq_iff_dvd.mpr hd).eq
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg t) (by exact_mod_cast ht),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hbound)] at hm
    exact_mod_cast hm

/-- The decoded value is the nonnegative integer remainder of an integral target. -/
theorem decodeIntegerResidue_eq_emod (C : CoefficientInput) {nu : Nat}
    (x : A C nu) (c : Int) (hc : x = (c : A C nu)) :
    (decodeIntegerResidue C x : Int) = c % (C.p : Int) ^ nu := by
  obtain ⟨hb, _, hd, _⟩ := decodeIntegerResidue_spec C x c hc
  have hm := (Int.modEq_iff_dvd.mpr hd).eq
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hb)] at hm
  exact hm.symm

/-- A residue outside the integer image takes the explicit default. -/
theorem decodeIntegerResidue_default (C : CoefficientInput) {nu : Nat}
    (x : A C nu) (hx : ∀ z : Nat, z < C.p ^ nu → (z : A C nu) ≠ x) :
    decodeIntegerResidue C x = 0 := by
  let : DecidableEq (A C nu) := (aEnumeration C nu).symm.decidableEq
  have hs : (List.range (C.p ^ nu)).find? (fun z : Nat => decide ((z : A C nu) = x)) = none := by
    apply List.find?_eq_none.mpr
    intro z hz
    simpa only [decide_eq_true_eq] using hx z (List.mem_range.mp hz)
  simp [decodeIntegerResidue, hs]

@[simp] theorem decodeIntegerResidue_zero_precision (C : CoefficientInput) (x : A C 0) :
    decodeIntegerResidue C x = 0 := by
  have h := (decodeIntegerResidue_spec C x 0 (by simpa using zero_precision C x)).1
  simpa using h

/-- Coefficient congruence and actual integrality determine the integer residue
at the coefficient's precision, after reducing the stored polynomial. -/
theorem decodeIntegerResidue_coeff (C : CoefficientInput) {nu M : Nat} (hnu : nu ≤ M)
    (P : Polynomial (A C M)) (Q : Polynomial (WittVector C.p C.k)) (i : Nat) (c : Int)
    (hcongr : WittVector.truncate nu (Q.coeff i) =
      TruncatedWittVector.truncate hnu (P.coeff i))
    (hint : Q.coeff i = (c : WittVector C.p C.k)) :
    (decodeIntegerResidue C ((P.map (TruncatedWittVector.truncate hnu)).coeff i) : Int) =
      c % (C.p : Int) ^ nu := by
  apply decodeIntegerResidue_eq_emod
  rw [Polynomial.coeff_map, ← hcongr, hint, map_intCast]

end Projective.VerifiedAlgorithm

namespace Section9.Sign

open Projective.VerifiedAlgorithm Projective.FrobeniusPrecision

/-- Witt vectors over the input field. -/
abbrev W (C : CoefficientInput) := WittVector C.p C.k

/-- The product of the Frobenius conjugates over the input field. -/
noncomputable def frobeniusNorm (C : CoefficientInput) (x : W C) : W C :=
  (Finset.range C.a).prod fun t =>
    (fun z : W C => WittVector.frobenius z)^[t] x

private theorem det_frobeniusProduct {R : Type*} [CommRing R] {b : Nat}
    (sigma : R →+* R) (F : Matrix (Fin b) (Fin b) R) (a : Nat) :
    (frobeniusProduct sigma F a).det =
      (Finset.range a).prod fun t => sigma^[t] F.det := by
  induction a with
  | zero => simp [frobeniusProduct]
  | succ a ih =>
    rw [frobeniusProduct, Matrix.det_mul, ← RingHom.map_det, ih, map_prod,
      Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, mul_comm]

private theorem normalize_columns {R : Type*} [CommRing R] {b r : Nat}
    (p : R) (h : Fin b → Nat) (U G : Matrix (Fin b) (Fin b) R)
    (hG : ColumnCongruent p (fun j => h j + r)
      (U * Matrix.diagonal (fun j => p ^ h j)) G) :
    ∃ V : Matrix (Fin b) (Fin b) R, G = V * Matrix.diagonal (fun j => p ^ h j) ∧
      ColumnCongruent p (fun _ => r) U V := by
  choose E hE using hG
  let V : Matrix (Fin b) (Fin b) R := fun i j => U i j - p ^ r * E i j
  refine ⟨V, ?_, ?_⟩
  · ext i j
    have he := hE i j
    rw [Matrix.mul_diagonal, pow_add] at he
    rw [Matrix.mul_diagonal]
    dsimp [V]
    linear_combination -he
  · intro i j
    exact ⟨E i j, by simp [V]⟩

private theorem truncate_norm_det (C : CoefficientInput) {b r : Nat}
    {U V : Matrix (Fin b) (Fin b) (W C)}
    (hUV : ColumnCongruent (C.p : W C) (fun _ => r) U V) :
    WittVector.truncate r (frobeniusNorm C U.det) =
      WittVector.truncate r (frobeniusNorm C V.det) := by
  have hm : U.map (WittVector.truncate r) = V.map (WittVector.truncate r) := by
    apply Matrix.ext
    intro i j
    exact (truncate_eq_iff_dvd C r _ _).2 (hUV i j)
  unfold frobeniusNorm
  rw [← det_frobeniusProduct WittVector.frobenius U,
    ← det_frobeniusProduct WittVector.frobenius V, RingHom.map_det, RingHom.map_det]
  change ((frobeniusProduct WittVector.frobenius U C.a).map (WittVector.truncate r)).det =
    ((frobeniusProduct WittVector.frobenius V C.a).map (WittVector.truncate r)).det
  rw [finiteFrobeniusProduct_map, finiteFrobeniusProduct_map, hm]

/-- For the integral column factorization and signed leading coefficient of the reciprocal
characteristic polynomial in Section 9, the Hodge weight sum gives the norm of the normalized
determinant as `(-1)^b * eps`.
One digit per normalized column at odd primes and two at 2 suffice to recover `eps`. -/
theorem determinant_norm_and_sign (C : CoefficientInput) {b weight : Nat}
    (h : Fin b -> Nat) (hHodge : 2 * Finset.univ.sum h = b * weight)
    (F U : Matrix (Fin b) (Fin b) (W C))
    (hF : F = U * Matrix.diagonal (fun j => (C.p : W C) ^ h j))
    (Q : Polynomial Int) (eps : Int) (heps : eps = 1 \/ eps = -1)
    (hQ : Q.map (Int.castRingHom (W C)) = (frobeniusProduct WittVector.frobenius F C.a).charpolyRev)
    (hlead : Q.coeff b = eps * ((C.p : Int) ^ C.a) ^ (b * weight / 2)) :
    let D := Matrix.diagonal (fun j => (C.p : W C) ^ h j)
    let r := if C.p = 2 then 2 else 1
    (frobeniusProduct WittVector.frobenius F C.a).det =
        ((C.p : W C) ^ C.a) ^ (Finset.univ.sum h) * frobeniusNorm C U.det /\
      frobeniusNorm C U.det = (-1 : W C) ^ b * (eps : W C) /\
      forall G : Matrix (Fin b) (Fin b) (W C),
        ColumnCongruent (C.p : W C) (fun j => h j + r) F G ->
        exists V : Matrix (Fin b) (Fin b) (W C), G = V * D /\
          ColumnCongruent (C.p : W C) (fun _ => r) U V /\
          forall e : Int, (e = 1 \/ e = -1) ->
            (Dvd.dvd ((C.p : W C) ^ r) (frobeniusNorm C V.det - (-1 : W C) ^ b * (e : W C))
              <-> e = eps) := by
  intro D r
  let P := frobeniusProduct WittVector.frobenius F C.a
  have hdet : P.det = ((C.p : W C) ^ C.a) ^ (Finset.univ.sum h) *
      frobeniusNorm C U.det := by
    dsimp [P]
    rw [det_frobeniusProduct, hF, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_pow_eq_pow_sum]
    simp only [← RingHom.coe_pow, map_mul, map_pow, map_natCast, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, frobeniusNorm]
    rw [← pow_mul, Nat.mul_comm, pow_mul, mul_comm]
  have hcoeff : (Q.coeff b : W C) = P.charpoly.coeff 0 := by
    have hc := congrArg (fun T : Polynomial (W C) => T.coeff b) hQ
    simpa [P, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse] using hc
  have hsign : frobeniusNorm C U.det = (-1 : W C) ^ b * (eps : W C) := by
    have hp := pow_ne_zero (Finset.univ.sum h) (pow_ne_zero C.a (WittVector.p_nonzero C.p C.k))
    apply mul_left_cancel₀ hp
    rw [← hdet, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← hcoeff, hlead,
      show b * weight / 2 = Finset.univ.sum h by omega]
    push_cast
    ring
  refine ⟨hdet, hsign, ?_⟩
  intro G hFG
  obtain ⟨V, hV, hUV⟩ := normalize_columns (C.p : W C) h U G (hF ▸ hFG)
  refine ⟨V, hV, hUV, ?_⟩
  intro e he
  rw [← truncate_eq_iff_dvd, ← truncate_norm_det C hUV, hsign, map_mul, map_mul,
    map_pow, map_neg, map_one, map_intCast, map_intCast,
    (isUnit_neg_one.pow b).mul_right_inj, intCast_eq_iff_dvd]
  constructor
  · intro hd
    apply Eq.symm
    apply int_eq_of_dvd_sub_of_abs_le (B := 1) _ _ _ hd
    · rcases heps with rfl | rfl <;> decide
    · rcases he with rfl | rfl <;> decide
    · dsimp [r]
      split_ifs with hp
      · norm_num [hp]
      · have := C.prime.out.two_le
        simp only [pow_one]
        omega
  · rintro rfl
    simp

end Section9.Sign
