import PoleReduction.DifferentialForms.GradedMonomialBasis
import PoleReduction.DifferentialForms.ComplementNumeratorBaseChange
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.List.NodupEquivFin

/-!
# Ordered homogeneous numerator coordinates

Enumerate exponent tuples of a fixed total degree in lexicographic order.
Negative degrees have no monomials. Coefficients and finite monomial sums give
coordinates over any commutative ring.
-/

namespace Projective.VerifiedAlgorithm

/-- Monomials of integer degree `z` in `N + 1` variables, in lexicographic order. -/
def homogeneousMonomials (N : Nat) (z : Int) : List (Fin (N + 1) -> Nat) :=
  if z < 0 then [] else List.Nat.antidiagonalTuple (N + 1) z.toNat

theorem homogeneousMonomials_nodup (N : Nat) (z : Int) :
    (homogeneousMonomials N z).Nodup := by
  unfold homogeneousMonomials
  split
  next =>
    exact List.nodup_nil
  next =>
    exact List.Nat.nodup_antidiagonalTuple _ _

theorem homogeneousMonomials_ordered (N : Nat) (z : Int) :
    (homogeneousMonomials N z).Pairwise (fun u v => toLex u <= toLex v) := by
  unfold homogeneousMonomials
  split
  next =>
    exact List.Pairwise.nil
  next =>
    exact (List.Nat.antidiagonalTuple_pairwise_pi_lex _ _).imp
      (fun {_ _} h => le_of_lt h)

theorem homogeneousMonomials_complete (N : Nat) (z : Int) (u : Fin (N + 1) -> Nat) :
    Membership.mem (homogeneousMonomials N z) u <->
      ((Finset.univ.sum fun i => u i : Nat) : Int) = z := by
  unfold homogeneousMonomials
  split
  next =>
    simp only [List.not_mem_nil, false_iff]
    omega
  next =>
    rw [List.Nat.mem_antidiagonalTuple]
    omega

theorem homogeneousMonomials_eq_nil_of_neg (N : Nat) {z : Int} (hz : z < 0) :
    homogeneousMonomials N z = [] := by
  simp [homogeneousMonomials, hz]

noncomputable section

/-- The list indices identify the exponent vectors of the existing monomial basis.
The inverse finds the exponent vector in the displayed list. -/
def homogeneousMonomialIndex (N : Nat) (z : Int) :
    Equiv (Fin (homogeneousMonomials N z).length)
      (Koszul.degreeMonomials (Fin (N + 1)) z) :=
  ((homogeneousMonomials_nodup N z).getEquiv _).trans
    (Finsupp.equivFunOnFinite.symm.subtypeEquiv (by
      intro u
      simp only [homogeneousMonomials_complete,
        Koszul.weight_one_int, Finsupp.degree_eq_sum,
        Finsupp.coe_equivFunOnFinite_symm]))

@[simp]
theorem homogeneousMonomialIndex_apply (N : Nat) (z : Int)
    (i : Fin (homogeneousMonomials N z).length) :
    (homogeneousMonomialIndex N z i).val =
      Finsupp.equivFunOnFinite.symm ((homogeneousMonomials N z).get i) := rfl

variable (R : Type*) [CommRing R]

/-- Synthesis uses the displayed monomials, with the supplied coefficients. -/
def homogeneousSynthesis (N : Nat) (z : Int)
    (c : Fin (homogeneousMonomials N z).length -> R) :
    Koszul.coefficientSpace R (Fin (N + 1)) z :=
  Finset.univ.sum fun i => HSMul.hSMul (c i) (Koszul.homogeneousMonomial R (Fin (N + 1)) z
    (homogeneousMonomialIndex N z i))

theorem homogeneousSynthesis_coeff (N : Nat) (z : Int)
    (c : Fin (homogeneousMonomials N z).length -> R)
    (j : Fin (homogeneousMonomials N z).length) :
    (homogeneousSynthesis R N z c).val.coeff
      (homogeneousMonomialIndex N z j).val = c j := by
  classical
  have hi (i : Fin (homogeneousMonomials N z).length) :
      (homogeneousMonomialIndex N z i).val =
        (homogeneousMonomialIndex N z j).val <-> i = j := by
    exact Subtype.val_injective.eq_iff.trans (homogeneousMonomialIndex N z).injective.eq_iff
  simp only [homogeneousSynthesis, Submodule.coe_sum, Submodule.coe_smul,
    Koszul.homogeneousMonomial_val, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, hi, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Coefficient extraction and finite monomial sums are inverse coordinate maps. -/
def homogeneousCoefficientCoordinates (N : Nat) (z : Int) :
    LinearEquiv (RingHom.id R) (Fin (homogeneousMonomials N z).length -> R)
      (Koszul.coefficientSpace R (Fin (N + 1)) z) where
  toFun := homogeneousSynthesis R N z
  invFun b i := b.val.coeff (homogeneousMonomialIndex N z i).val
  left_inv c := by
    funext i
    exact homogeneousSynthesis_coeff R N z c i
  right_inv b := by
    classical
    apply Subtype.ext
    apply MvPolynomial.ext
    intro u
    by_cases hu : Finsupp.weight (1 : Fin (N + 1) -> Int) u = z
    case pos =>
      cases (homogeneousMonomialIndex N z).surjective (Subtype.mk u hu) with
      | intro i hi =>
        have he : (homogeneousMonomialIndex N z i).val = u := congrArg Subtype.val hi
        rw [<- he, homogeneousSynthesis_coeff]
    case neg =>
      have hb : b.val.coeff u = 0 := by
        by_contra h
        exact hu (b.property h)
      have hsum : (homogeneousSynthesis R N z
          (fun i => b.val.coeff (homogeneousMonomialIndex N z i).val)).val.coeff u = 0 := by
        by_contra h
        exact hu ((homogeneousSynthesis R N z _).property h)
      rw [hsum, hb]
  map_add' c e := by
    classical
    simp [homogeneousSynthesis, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    classical
    simp [homogeneousSynthesis, Finset.smul_sum, smul_smul]

/-- Numerator coordinates for ambient dimension `n + 1` and pole order `m`.
The numerator degree is computed in the integers before enumeration. -/
def homogeneousCoordinates (n d m : Nat) :
    LinearEquiv (RingHom.id R) (Fin (homogeneousMonomials (n + 1)
      ((m : Int) * (d : Int) - (n + 2 : Nat))).length -> R)
      (DifferentialForms.complementNumeratorSpace R n d m) :=
  homogeneousCoefficientCoordinates R (n + 1) ((m : Int) * (d : Int) - (n + 2 : Nat))

@[simp]
theorem homogeneousCoordinates_coeff (n d m : Nat)
    (c : Fin (homogeneousMonomials (n + 1)
      ((m : Int) * (d : Int) - (n + 2 : Nat))).length -> R)
    (i : Fin (homogeneousMonomials (n + 1)
      ((m : Int) * (d : Int) - (n + 2 : Nat))).length) :
    (homogeneousCoordinates R n d m c).val.coeff
      (homogeneousMonomialIndex (n + 1) ((m : Int) * (d : Int) - (n + 2 : Nat)) i).val =
        c i :=
  homogeneousSynthesis_coeff R (n + 1) ((m : Int) * (d : Int) - (n + 2 : Nat)) c i

@[simp]
theorem homogeneousCoordinates_symm_apply (n d m : Nat)
    (b : DifferentialForms.complementNumeratorSpace R n d m)
    (i : Fin (homogeneousMonomials (n + 1)
      ((m : Int) * (d : Int) - (n + 2 : Nat))).length) :
    (homogeneousCoordinates R n d m).symm b i = b.val.coeff
      (homogeneousMonomialIndex (n + 1) ((m : Int) * (d : Int) - (n + 2 : Nat)) i).val := rfl

end

end Projective.VerifiedAlgorithm
