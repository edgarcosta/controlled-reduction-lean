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
