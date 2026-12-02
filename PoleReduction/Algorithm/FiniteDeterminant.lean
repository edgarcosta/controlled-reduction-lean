import PoleReduction.Algorithm.FiniteFrobeniusProduct

/-!
# Reciprocal characteristic polynomials at finite precision

The output is `det (1 - X * P)` for the defined finite twisted product `P`.
Exact reduction commutes with this determinant. Weighted congruences to an
integral Frobenius matrix then give the requested coefficient residues.
-/

namespace Projective.VerifiedAlgorithm

open FrobeniusPrecision

variable (C : CoefficientInput) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Apply mathlib's reciprocal characteristic polynomial to the finite twisted product. -/
noncomputable def finiteCharpolyRev (j : Nat) (B : Matrix ι ι (A C j))
    (a : Nat) : Polynomial (A C j) :=
  (finiteFrobeniusProduct C j B a).charpolyRev

/-- Exact reduction of a matrix requires no geometric congruence hypothesis. -/
theorem finiteCharpolyRev_map (j : Nat) (B : Matrix ι ι (WittVector C.p C.k))
    (a : Nat) :
    finiteCharpolyRev C j (B.map (WittVector.truncate j)) a =
      (frobeniusProduct WittVector.frobenius B a).charpolyRev.map
        (WittVector.truncate j) := by
  rw [finiteCharpolyRev, ← finiteFrobeniusProduct_map, charpolyRev_map]

/-- The quotient-ring interpretation agrees with truncation of the exact polynomial. -/
theorem finiteCharpolyRev_quotient (j : Nat) (B : Matrix ι ι (WittVector C.p C.k))
    (a : Nat) :
    finiteCharpolyRev C j (B.map (WittVector.truncate j)) a =
      ((frobeniusProduct WittVector.frobenius B a).charpolyRev.map
        (Ideal.Quotient.mk (Ideal.span {(C.p : WittVector C.p C.k) ^ j}))).map
          (quotientEquiv C j).toRingHom := by
  rw [finiteCharpolyRev_map, Polynomial.map_map]
  rfl

/-- Reducing storage precision reduces every coefficient of the output polynomial. -/
theorem finiteCharpolyRev_transition {j M : Nat} (h : j ≤ M)
    (B : Matrix ι ι (A C M)) (a : Nat) :
    finiteCharpolyRev C j (B.map (TruncatedWittVector.truncate h)) a =
      (finiteCharpolyRev C M B a).map (TruncatedWittVector.truncate h) := by
  have hlift : (B.map (representative C)).map (WittVector.truncate M) = B := by
    apply Matrix.ext
    intro i k
    exact representative_spec C _
  have hlow : (B.map (representative C)).map (WittVector.truncate j) =
      B.map (TruncatedWittVector.truncate h) := by
    apply Matrix.ext
    intro i k
    rw [Matrix.map_apply, Matrix.map_apply,
      ← TruncatedWittVector.truncate_wittVector_truncate h, representative_spec]
    rfl
  calc
    _ = (frobeniusProduct WittVector.frobenius (B.map (representative C)) a).charpolyRev.map
        (WittVector.truncate j) := by rw [← hlow, finiteCharpolyRev_map]
    _ = ((frobeniusProduct WittVector.frobenius (B.map (representative C)) a).charpolyRev.map
        (WittVector.truncate M)).map (TruncatedWittVector.truncate h) := by
      rw [Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro x
      exact (TruncatedWittVector.truncate_wittVector_truncate h x).symm
    _ = _ := by rw [← finiteCharpolyRev_map, hlift]

theorem finiteCharpolyRev_natDegree_le (j : Nat) (B : Matrix ι ι (A C j)) (a : Nat) :
    (finiteCharpolyRev C j B a).natDegree ≤ Fintype.card ι := by
  classical
  nontriviality A C j
  rw [finiteCharpolyRev, ← Matrix.reverse_charpoly]
  exact ((finiteFrobeniusProduct C j B a).charpoly.reverse_natDegree_le).trans
    (le_of_eq (Matrix.charpoly_natDegree_eq_dim _))

@[simp] theorem finiteCharpolyRev_coeff_zero (j : Nat) (B : Matrix ι ι (A C j))
    (a : Nat) : (finiteCharpolyRev C j B a).coeff 0 = 1 := by
  rw [finiteCharpolyRev, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

@[simp] theorem finiteCharpolyRev_isEmpty [IsEmpty ι] (j : Nat)
    (B : Matrix ι ι (A C j)) (a : Nat) : finiteCharpolyRev C j B a = 1 := by
  simp [finiteCharpolyRev, Matrix.charpolyRev]

/-- Weighted input congruences determine every requested coefficient at its supplied modulus.
The output also has degree at most the matrix rank and constant coefficient one. -/
theorem finiteCharpolyRev_precision (j : Nat) {w r : ι → Nat} {kappa : Nat}
    {F : Matrix ι ι (WittVector C.p C.k)} (B : Matrix ι ι (A C j))
    (hkappa : ∀ l, kappa ≤ w l + r l)
    (hF : ColumnDivisible (C.p : WittVector C.p C.k) w F)
    (hFB : ColumnCongruent (C.p : WittVector C.p C.k) (fun l => w l + r l)
      F (B.map (representative C))) {a : Nat} (ha : 1 ≤ a)
    (degrees : Finset Nat) (m : Nat → Nat)
    (hstorage : ∀ k ∈ degrees, m k ≤ j)
    (hprecision : ∀ k ∈ degrees,
      ∀ s ∈ (Finset.univ : Finset ι).powersetCard k, ∀ l : s,
        m k ≤ (∑ t : s, w t.val) + (if a = 1 then r l.val else min (r l.val) kappa)) :
    (∀ k, ∀ hk : k ∈ degrees,
      WittVector.truncate (m k)
          ((frobeniusProduct WittVector.frobenius F a).charpolyRev.coeff k) =
        TruncatedWittVector.truncate (hstorage k hk)
          ((finiteCharpolyRev C j B a).coeff k)) ∧
    (finiteCharpolyRev C j B a).natDegree ≤ Fintype.card ι ∧
      (finiteCharpolyRev C j B a).coeff 0 = 1 := by
  classical
  refine ⟨?_, finiteCharpolyRev_natDegree_le C j B a, finiteCharpolyRev_coeff_zero C j B a⟩
  intro k hk
  have hcongr : (C.p : WittVector C.p C.k) ^ m k ∣
      (frobeniusProduct WittVector.frobenius F a).charpolyRev.coeff k -
        (frobeniusProduct WittVector.frobenius
          (B.map (representative C)) a).charpolyRev.coeff k := by
    by_cases ha1 : a = 1
    · subst a
      simp only [frobeniusProduct_one]
      apply charpolyRev_coeff_congr_weighted hF (fun l => Nat.le_add_right (w l) (r l)) hFB
      intro s hs l
      have h := hprecision k hk s hs l
      simp only [ite_true] at h
      omega
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
      have h := frobeniusProduct_charpolyRev_coeff_congr_relative
        WittVector.frobenius (map_natCast _ C.p) hkappa hF hFB
        (s := m k) (k := k)
        (fun s hs l => by
          simpa only [ite_eq_right (show 2 + b ≠ 1 by omega)] using hprecision k hk s hs l) b
      simpa only [Nat.add_comm 2 b] using h
  have hlift : (B.map (representative C)).map (WittVector.truncate j) = B := by
    apply Matrix.ext
    intro i l
    exact representative_spec C _
  have hmap := congrArg (fun P => P.coeff k)
    (finiteCharpolyRev_map C j (B.map (representative C)) a)
  rw [hlift, Polynomial.coeff_map] at hmap
  rw [(truncate_eq_iff_dvd C (m k) _ _).mpr hcongr, hmap,
    TruncatedWittVector.truncate_wittVector_truncate]

end Projective.VerifiedAlgorithm
