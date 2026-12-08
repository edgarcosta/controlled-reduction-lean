import PoleReduction.DifferentialForms.ControlledProjectiveReduction
import Mathlib.Algebra.MvPolynomial.Division

/-! # Polynomial numerators with missing coordinates

Divisibility by the missing coordinate product is the exact domain on which
`x^v g / x_T` is a polynomial.
-/

set_option autoImplicit false
noncomputable section
universe u
open MvPolynomial
namespace Projective.DifferentialForms.Remark116
variable {n : Nat}

abbrev Vars (n : Nat) := Fin (n + 2)
abbrev Exponent (n : Nat) := Finsupp (Vars n) Nat
abbrev Polynomial (R : Type u) [CommRing R] (n : Nat) := MvPolynomial (Vars n) R
def baseDegree (n d : Nat) : Nat := (n + 1) * (d - 1)

def missing (T : Finset (Vars n)) (v : Exponent n) : Finset (Vars n) :=
  T.filter (fun i => v i = 0)

def domain (R : Type u) [CommRing R] (n d : Nat)
    (T : Finset (Vars n)) (v : Exponent n) : Submodule R (Polynomial R n) :=
  Min.min (Koszul.coefficientSpace R (Vars n) (baseDegree n d : Int))
    (LinearMap.mulLeft R (monomial (controlledShift (missing T v)) (1 : R))).range

abbrev Numerators (R : Type u) [CommRing R] (n d : Nat)
    (T : Finset (Vars n)) (v : Exponent n) := (domain R n d T v : Type u)

def seedPolynomial {R : Type u} [CommRing R] {n d : Nat}
    (T : Finset (Vars n)) (v : Exponent n) (g : Numerators R n d T v) : Polynomial R n :=
  divMonomial (monomial v 1 * g.val) (controlledShift T)

abbrev SeedMap (R : Type u) [CommRing R] (n d D : Nat)
    (T : Finset (Vars n)) (v : Exponent n) :=
  LinearMap (RingHom.id R) (Numerators R n d T v) (Koszul.coefficientSpace R (Vars n) (D : Int))

@[simp]
theorem controlledShift_apply (T : Finset (Vars n)) (i : Vars n) :
    controlledShift T i = if i ∈ T then 1 else 0 := by
  classical
  simp [controlledShift, Finsupp.finsetSum_apply, Finsupp.single_apply]

@[simp]
theorem controlledShift_degree (T : Finset (Vars n)) :
    (controlledShift T).degree = T.card := by
  classical
  simp [controlledShift, map_sum, Finsupp.degree_single]

theorem monomial_dvd_iff (R : Type u) [CommRing R] (a : Exponent n)
    (g : Polynomial R n) :
    monomial a (1 : R) ∣ g ↔ ∀ b, g.coeff b ≠ 0 → a ≤ b := by
  classical
  rw [monomial_one_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h b hb
    by_contra hab
    have := congrArg (fun p : Polynomial R n => p.coeff b) h
    exact hb (by simpa [coeff_modMonomial_of_not_le g hab] using this)
  · intro h
    ext b
    by_cases hab : a ≤ b
    · simp [coeff_modMonomial_of_le g hab]
    · have hz : g.coeff b = 0 := by
        by_contra hb
        exact hab (h b hb)
      simp [coeff_modMonomial_of_not_le g hab, hz]

theorem polynomial_domain_iff (R : Type u) [CommRing R] (n : Nat) :
  forall (T : Finset (Vars n)) (v : Exponent n) (g : Polynomial R n),
    Dvd.dvd (monomial (controlledShift T) (1 : R)) (monomial v 1 * g) ↔
      Dvd.dvd (monomial (controlledShift (missing T v)) (1 : R)) g := by
  classical
  intro T v g
  rw [monomial_dvd_iff, monomial_dvd_iff]
  have hshift (b : Exponent n) :
      controlledShift T ≤ v + b ↔ controlledShift (missing T v) ≤ b := by
    simp only [Finsupp.le_def, controlledShift_apply, Finsupp.add_apply]
    constructor
    · intro h i
      by_cases hi : i ∈ missing T v
      · have hit := (Finset.mem_filter.mp hi).1
        have hiv := (Finset.mem_filter.mp hi).2
        simpa [hi, hit, hiv] using h i
      · simp [hi]
    · intro h i
      by_cases hi : i ∈ T
      · by_cases hv : v i = 0
        · have him : i ∈ missing T v := Finset.mem_filter.mpr ⟨hi, hv⟩
          simpa [hi, hv, him] using h i
        · simp only [hi, ite_true]
          omega
      · simp [hi]
  constructor
  · intro h b hb
    exact (hshift b).mp (h (v + b) (by simpa using hb))
  · intro h b hb
    rw [coeff_monomial_mul'] at hb
    split_ifs at hb with hv
    · have hb' : g.coeff (b - v) ≠ 0 := by simpa using hb
      have := (hshift (b - v)).mpr (h _ hb')
      simpa [add_tsub_cancel_of_le hv] using this
    · exact (hb rfl).elim

theorem missing_nonempty (n d : Nat) :
  forall (T : Finset (Vars n)) (v : Exponent n), v.degree = d → d < T.card →
    (missing T v).Nonempty := by
  classical
  intro T v hv hd
  by_contra h
  have hpos (i : Vars n) (hi : i ∈ T) : 1 ≤ v i := by
    have : v i ≠ 0 := fun hz => h ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩⟩
    omega
  have hle : T.card ≤ v.degree := by
    calc
      T.card = ∑ i ∈ T, 1 := by simp
      _ ≤ ∑ i ∈ T, v i := Finset.sum_le_sum hpos
      _ ≤ ∑ i, v i := Finset.sum_le_univ_sum_of_nonneg (by intros; exact Nat.zero_le _)
      _ = v.degree := (Finsupp.degree_eq_sum v).symm
  omega

theorem domain_dvd {R : Type u} [CommRing R] {n d : Nat}
    {T : Finset (Vars n)} {v : Exponent n} (g : Numerators R n d T v) :
    monomial (controlledShift (missing T v)) (1 : R) ∣ g.val := by
  obtain ⟨h, hh⟩ := g.property.2
  exact ⟨h, hh.symm⟩

theorem seed_mul {R : Type u} [CommRing R] {n d : Nat}
    (T : Finset (Vars n)) (v : Exponent n) (g : Numerators R n d T v) :
    seedPolynomial T v g * monomial (controlledShift T) 1 = monomial v 1 * g.val := by
  obtain ⟨h, hh⟩ := (polynomial_domain_iff R n T v g.val).mpr (domain_dvd g)
  simp [seedPolynomial, hh, mul_comm]

theorem polynomial_seed (R : Type u) [CommRing R] (n d D : Nat) :
  forall (T : Finset (Vars n)) (v : Exponent n), v.degree = d →
    D + T.card = baseDegree n d + d →
    exists q : SeedMap R n d D T v, forall g,
      (q g).val = seedPolynomial T v g ∧
      (q g).val * monomial (controlledShift T) 1 = monomial v 1 * g.val := by
  classical
  intro T v hv hD
  have hhom (g : Numerators R n d T v) :
      (seedPolynomial T v g).IsWeightedHomogeneous (1 : Vars n → Int) (D : Int) := by
    have hm : (monomial v (1 : R)).IsWeightedHomogeneous (1 : Vars n → Int) (d : Int) := by
      rw [← hv, ← Koszul.weight_one_int]
      exact isWeightedHomogeneous_monomial _ _ _ rfl
    have hh := hm.mul g.property.1
    intro b hb
    have he := hh (show (monomial v (1 : R) * g.val).coeff (controlledShift T + b) ≠ 0 from hb)
    rw [map_add, Koszul.weight_one_int, controlledShift_degree] at he
    have hDz : (D : Int) + T.card = (baseDegree n d : Int) + d := by exact_mod_cast hD
    omega
  let q : SeedMap R n d D T v :=
    { toFun := fun g => ⟨seedPolynomial T v g, hhom g⟩
      map_add' := by
        intro g h
        apply Subtype.ext
        simp [seedPolynomial, mul_add, add_divMonomial]
      map_smul' := by
        intro r g
        apply Subtype.ext
        ext b
        simp [seedPolynomial] }
  exact ⟨q, fun g => ⟨rfl, seed_mul T v g⟩⟩

theorem linear_degree_domain_zero (R : Type u) [CommRing R] (n : Nat) :
  forall (T : Finset (Vars n)) (v : Exponent n), v.degree = 1 → 1 < T.card →
    forall g : Numerators R n 1 T v, g = 0 := by
  classical
  intro T v hv hT g
  obtain ⟨i, hi⟩ := missing_nonempty n 1 T v hv hT
  apply Subtype.ext
  ext b
  change g.val.coeff b = 0
  by_contra hb
  have hdeg := g.property.1 hb
  have hle := (monomial_dvd_iff R _ _).mp (domain_dvd g) b hb
  have hbi : 1 ≤ b i := by simpa [hi] using hle i
  have hbd := Finsupp.le_degree i b
  simp [Koszul.weight_one_int, baseDegree] at hdeg
  omega

end Projective.DifferentialForms.Remark116
