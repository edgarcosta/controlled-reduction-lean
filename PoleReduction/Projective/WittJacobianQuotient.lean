import PoleReduction.Projective.WittJacobianBasis

/-! # The full integral Jacobian quotient

Integral high-degree vanishing and independence of homogeneous pieces assemble
the actual monomial bases into a basis of the whole Jacobian quotient. Its rank
is the complete-intersection count (D-1)^(n+1). This is a polynomial quotient
statement, not an assertion about de Rham class independence.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Module
open scoped BigOperators

namespace Projective.Koszul

attribute [local instance 2000] Submodule.module

variable {R σ ι : Type*} [CommRing R]

/-- A homogeneous cutoff makes the sum of the surviving quotient pieces
surjective over any coefficient ring. -/
theorem sumQuotientPieces_surjective_of_cutoff
    (g : ι → MvPolynomial σ R) (B : ℕ)
    (hcut : ∀ (h : MvPolynomial σ R) (m : ℕ), h.IsHomogeneous m →
      B < m → h ∈ Ideal.span (Set.range g)) :
    Function.Surjective (sumQuotientPieces (Ideal.span (Set.range g)) B) := by
  classical
  let I := Ideal.span (Set.range g)
  let L := sumQuotientPieces I B
  intro z
  change z ∈ LinearMap.range L
  refine Submodule.Quotient.induction_on I z ?_
  intro h
  change I.mkQ h ∈ LinearMap.range L
  induction h using MvPolynomial.induction_on' with
  | add h l hh hl => simpa only [map_add] using (LinearMap.range L).add_mem hh hl
  | monomial u a =>
    by_cases hu : u.degree ≤ B
    · let q : Fin (B + 1) := ⟨u.degree, by omega⟩
      let y : quotientPiece I (q.val : ℤ) :=
        ⟨I.mkQ (monomial u a),
          ⟨⟨monomial u a, homogeneous_int_of_nat (isHomogeneous_monomial a rfl)⟩, rfl⟩⟩
      let x : (j : Fin (B + 1)) → quotientPiece I (j.val : ℤ) := Pi.single q y
      refine ⟨x, ?_⟩
      change (∑ j, (x j).val) = I.mkQ (monomial u a)
      rw [Finset.sum_eq_single q]
      · simp [x, y]
      · intro j _ hj
        simp [x, Pi.single_eq_of_ne hj]
      · simp
    · have hm := hcut (monomial u a) u.degree
        (isHomogeneous_monomial a rfl) (by omega)
      have hz : I.mkQ (monomial u a) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hm
      rw [hz]
      exact (LinearMap.range L).zero_mem

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {n D : ℕ}

/-- Smoothness and the prime-to-p degree imply actual integral vanishing above
the homogeneous complete-intersection cutoff. -/
theorem wittJacobian_homogeneous_mem_above_of_smooth
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) (h : MvPolynomial (Fin (n + 1)) (WittVector p k)) (m : ℕ)
    (hh : h.IsHomogeneous m) (hm : (n + 1) * (D - 2) < m) :
    h ∈ Ideal.span (Set.range fun j => pderiv j f) := by
  apply homogeneous_mem_ideal_above_residue WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p) (p : WittVector p k)
    witt_constantCoeff_eq_zero_iff_dvd witt_p_mem_jacobson
    (fun j => pderiv j f) (D - 1) (fun _ => hf.pderiv) _ h m hh
    (by simpa only [Nat.sub_sub, Nat.reduceAdd] using hm)
  intro i
  obtain ⟨e, _, he⟩ := Hypersurface.witt_coordinate_powers_of_smooth f hf h0 hD i
  exact ⟨e, by simpa only [Hypersurface.jacobianIdeal, pderiv_map] using he⟩

/-- The full integral quotient is the finite direct product of its surviving
homogeneous pieces, via the actual sum of quotient classes. -/
def wittJacobianGradedEquiv
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) :
    ((q : Fin ((n + 1) * (D - 2) + 1)) →
      quotientPiece (Ideal.span (Set.range fun j => pderiv j f)) (q.val : ℤ)) ≃ₗ[WittVector p k]
        MvPolynomial (Fin (n + 1)) (WittVector p k) ⧸
          Ideal.span (Set.range fun j => pderiv j f) :=
  LinearEquiv.ofBijective _
    ⟨sumQuotientPieces_injective (fun j => pderiv j f) (D - 1) (fun _ => hf.pderiv) _,
      sumQuotientPieces_surjective_of_cutoff _ _
        (wittJacobian_homogeneous_mem_above_of_smooth f hf h0 hD)⟩

/-- The actual basis of the full integral Jacobian quotient, with precisely the
residue-selected coefficient-one monomials in the surviving degrees. -/
def wittJacobianQuotientBasis
    (f : Hypersurface.Coordinates (WittVector p k) n) (hf : f.IsHomogeneous D) (h0 : f ≠ 0)
    [AlgebraicGeometry.Smooth (Hypersurface.divisorToBase (WittVector p k) n f hf)]
    (hD : ¬p ∣ D) :
    Basis ((q : Fin ((n + 1) * (D - 2) + 1)) × wittJacobianMonomialIndex f (q.val : ℤ))
      (WittVector p k) (MvPolynomial (Fin (n + 1)) (WittVector p k) ⧸
        Ideal.span (Set.range fun j => pderiv j f)) :=
  (Pi.basis fun q : Fin ((n + 1) * (D - 2) + 1) =>
    wittJacobianMonomialBasis f hf h0 hD (q.val : ℤ)).map (wittJacobianGradedEquiv f hf h0 hD)

end Projective.Koszul
