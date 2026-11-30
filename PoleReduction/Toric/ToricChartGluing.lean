import PoleReduction.Toric.ToricFan

/-! # Monomial changes of coordinates between smooth toric charts

Coordinates outside the common rays are units on the overlap. Laurent monomial
substitution identifies its two presentations as principal opens.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u

namespace Projective.ToricChart

variable {R : Type u} [CommRing R] {σ : Type u}

/-! ## Part B: Laurent monomials and the gluing of cone charts -/

/-- The Laurent monomial `prod_i x_i ^ e_i` in a commutative ring, with negative
powers taken through `Ring.inverse`. It is a genuine Laurent monomial when every
`x_i` with `e_i < 0` is a unit. -/
def laurentMonomial [Fintype σ] {A : Type*} [CommRing A] (x : σ → A) (e : σ → ℤ) : A :=
  ∏ i, if 0 ≤ e i then x i ^ (e i).toNat else Ring.inverse (x i) ^ (e i).natAbs

private def toricPower {A : Type*} [CommRing A] (a : A) (n : ℤ) : A :=
  if 0 ≤ n then a ^ n.toNat else Ring.inverse a ^ n.natAbs

private theorem toricPower_zero {A : Type*} [CommRing A] (a : A) :
    toricPower a 0 = 1 := by
  simp only [toricPower, ite_eq_left (le_refl (0 : ℤ)), Int.toNat_zero, pow_zero]

private theorem toricPower_one {A : Type*} [CommRing A] (n : ℤ) :
    toricPower (1 : A) n = 1 := by
  simp only [toricPower, Ring.inverse_one, one_pow, ite_self]

private theorem toricPower_unit {A : Type*} [CommRing A] (v : Aˣ) (n : ℤ) :
    toricPower (v : A) n = ((v ^ n : Aˣ) : A) := by
  by_cases hn : 0 ≤ n
  · calc
      toricPower (v : A) n = (v : A) ^ n.toNat := by
        rw [toricPower, ite_eq_left hn]
      _ = ((v ^ (n.toNat : ℤ) : Aˣ) : A) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      _ = ((v ^ n : Aˣ) : A) := by
        rw [Int.toNat_of_nonneg hn]
  · calc
      toricPower (v : A) n = ((v⁻¹ : Aˣ) : A) ^ n.natAbs := by
        rw [toricPower, ite_eq_right hn, Ring.inverse_unit]
      _ = (((v⁻¹) ^ n.natAbs : Aˣ) : A) :=
        (Units.val_pow_eq_pow_val _ _).symm
      _ = ((v ^ (-(n.natAbs : ℤ)) : Aˣ) : A) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      _ = ((v ^ n : Aˣ) : A) := by
        exact congrArg (fun t : ℤ => ((v ^ t : Aˣ) : A))
          (Int.eq_neg_natAbs_of_nonpos
            (le_of_lt (lt_of_not_ge hn))).symm

private theorem toricPower_add {A : Type*} [CommRing A] (a : A) (m n : ℤ)
    (ha : (m < 0 ∨ n < 0) → IsUnit a) :
    toricPower a (m + n) = toricPower a m * toricPower a n := by
  classical
  by_cases hu : IsUnit a
  · rcases hu with ⟨v, rfl⟩
    simp only [toricPower_unit, zpow_add, Units.val_mul]
  · have hm : 0 ≤ m := le_of_not_gt (fun h => hu (ha (Or.inl h)))
    have hn : 0 ≤ n := le_of_not_gt (fun h => hu (ha (Or.inr h)))
    simp only [toricPower, ite_eq_left hm, ite_eq_left hn, ite_eq_left (add_nonneg hm hn),
      Int.toNat_add hm hn, pow_add]

private theorem toricPower_isUnit {A : Type*} [CommRing A] (a : A) (n : ℤ)
    (ha : n ≠ 0 → IsUnit a) : IsUnit (toricPower a n) := by
  by_cases hn : n = 0
  · rw [hn, toricPower_zero]
    exact isUnit_one
  · rcases ha hn with ⟨v, rfl⟩
    rw [toricPower_unit]
    exact (v ^ n).isUnit

private theorem toricPower_map {A : Type*} {B : Type*}
    [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A) (n : ℤ) (ha : n < 0 → IsUnit a) :
    φ (toricPower a n) = toricPower (φ a) n := by
  by_cases hn : 0 ≤ n
  · simp only [toricPower, ite_eq_left hn, map_pow]
  · rcases ha (lt_of_not_ge hn) with ⟨v, rfl⟩
    have hv : φ (v : A) = ((Units.map φ.toMonoidHom v : Bˣ) : B) := rfl
    rw [toricPower_unit, hv, toricPower_unit]
    change ((Units.map φ.toMonoidHom (v ^ n) : Bˣ) : B) =
      (((Units.map φ.toMonoidHom v) ^ n : Bˣ) : B)
    rw [map_zpow]

private theorem toricPower_mul {A : Type*} [CommRing A] (a b : A) (n : ℤ)
    (ha : n < 0 → IsUnit a) (hb : n < 0 → IsUnit b) :
    toricPower (a * b) n = toricPower a n * toricPower b n := by
  by_cases hn : 0 ≤ n
  · simp only [toricPower, ite_eq_left hn, mul_pow]
  · rcases ha (lt_of_not_ge hn) with ⟨v, rfl⟩
    rcases hb (lt_of_not_ge hn) with ⟨w, rfl⟩
    change toricPower ((v * w : Aˣ) : A) n =
      toricPower (v : A) n * toricPower (w : A) n
    rw [toricPower_unit, mul_zpow, Units.val_mul, toricPower_unit, toricPower_unit]

private theorem toricPower_prod {A : Type*} {ι : Type*} [CommRing A]
    (s : Finset ι) (a : ι → A) (n : ℤ)
    (ha : ∀ i ∈ s, n < 0 → IsUnit (a i)) :
    toricPower (∏ i ∈ s, a i) n = ∏ i ∈ s, toricPower (a i) n := by
  classical
  revert ha
  induction s using Finset.induction_on with
  | empty =>
      intro ha
      simp only [Finset.prod_empty, toricPower_one]
  | @insert i s hi ih =>
      intro ha
      have hs : ∀ j ∈ s, n < 0 → IsUnit (a j) :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      simp only [Finset.prod_insert hi]
      rw [toricPower_mul _ _ _ (ha i (Finset.mem_insert_self i s))
        (fun hn => IsUnit.prod_iff.mpr (fun j hj => hs j hj hn)), ih hs]

private theorem toricPower_sum {A : Type*} {ι : Type*} [CommRing A]
    (s : Finset ι) (a : A) (d : ι → ℤ)
    (ha : ∀ i ∈ s, d i < 0 → IsUnit a) :
    toricPower a (∑ i ∈ s, d i) = ∏ i ∈ s, toricPower a (d i) := by
  classical
  revert ha
  induction s using Finset.induction_on with
  | empty =>
      intro ha
      simp only [Finset.sum_empty, Finset.prod_empty, toricPower_zero]
  | @insert i s hi ih =>
      intro ha
      have hs : ∀ j ∈ s, d j < 0 → IsUnit a :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hsum : (∑ j ∈ s, d j) < 0 → IsUnit a := by
        intro hneg
        by_contra hunit
        have hnonneg : 0 ≤ ∑ j ∈ s, d j := by
          apply Finset.sum_nonneg
          intro j hj
          exact le_of_not_gt (fun h => hunit (hs j hj h))
        exact (not_lt_of_ge hnonneg) hneg
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      rw [toricPower_add _ _ _
        (fun h => h.elim (ha i (Finset.mem_insert_self i s)) hsum), ih hs]

private theorem toricPower_comp {A : Type*} [CommRing A] (a : A) (m n : ℤ)
    (ha : (m < 0 ∨ n < 0 ∧ m ≠ 0) → IsUnit a) :
    toricPower (toricPower a m) n = toricPower a (m * n) := by
  classical
  by_cases hu : IsUnit a
  · rcases hu with ⟨v, rfl⟩
    simp only [toricPower_unit, zpow_mul]
  · by_cases hm0 : m = 0
    · simp only [hm0, zero_mul, toricPower_zero, toricPower_one]
    · have hm : 0 ≤ m := le_of_not_gt (fun h => hu (ha (Or.inl h)))
      have hn : 0 ≤ n :=
        le_of_not_gt (fun h => hu (ha (Or.inr ⟨h, hm0⟩)))
      simp only [toricPower, ite_eq_left hm, ite_eq_left hn, ite_eq_left (mul_nonneg hm hn),
        Int.toNat_mul hm hn, pow_mul]

section Laurent

variable [Fintype σ] {A B : Type*} [CommRing A] [CommRing B]

/-- The monomial with zero exponent is one. -/
theorem laurentMonomial_zero (x : σ → A) : laurentMonomial x 0 = 1 := by
  simp [laurentMonomial]

/-- With nonnegative exponents a Laurent monomial is an ordinary monomial. -/
theorem laurentMonomial_of_nonneg (x : σ → A) (e : σ → ℤ) (he : ∀ i, 0 ≤ e i) :
    laurentMonomial x e = ∏ i, x i ^ (e i).toNat := by
  simp [laurentMonomial, he]

/-- Exponents add when every coordinate with a negative exponent is a unit. -/
theorem laurentMonomial_add (x : σ → A) (e e' : σ → ℤ)
    (hx : ∀ i, (e i < 0 ∨ e' i < 0) → IsUnit (x i)) :
    laurentMonomial x (e + e') = laurentMonomial x e * laurentMonomial x e' := by
  change (∏ i, toricPower (x i) (e i + e' i)) =
    (∏ i, toricPower (x i) (e i)) * ∏ i, toricPower (x i) (e' i)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact toricPower_add (x i) (e i) (e' i) (hx i)

/-- A Laurent monomial in units is a unit. -/
theorem isUnit_laurentMonomial (x : σ → A) (e : σ → ℤ) (hx : ∀ i, e i ≠ 0 → IsUnit (x i)) :
    IsUnit (laurentMonomial x e) := by
  change IsUnit (∏ i, toricPower (x i) (e i))
  exact IsUnit.prod_iff.mpr
    (fun i _ => toricPower_isUnit (x i) (e i) (hx i))

/-- Ring homomorphisms commute with Laurent monomials whose negative exponents sit on
units. -/
theorem map_laurentMonomial (φ : A →+* B) (x : σ → A) (e : σ → ℤ)
    (hx : ∀ i, e i < 0 → IsUnit (x i)) :
    φ (laurentMonomial x e) = laurentMonomial (fun i => φ (x i)) e := by
  change φ (∏ i, toricPower (x i) (e i)) = ∏ i, toricPower (φ (x i)) (e i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact toricPower_map φ (x i) (e i) (hx i)

private theorem laurentMonomial_coordinate [DecidableEq σ] (x : σ → A) (i : σ) :
    laurentMonomial x (fun l => if l = i then 1 else 0) = x i := by
  classical
  unfold laurentMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro l hl hli
    simp only [ite_eq_right hli, ite_eq_left (le_refl (0 : ℤ)), Int.toNat_zero, pow_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end Laurent

/-- Laurent substitution multiplies exponent matrices when all required inverses
occur at units. -/
theorem laurentMonomial_comp [Fintype σ] {A : Type*} [CommRing A]
    (x : σ → A) (e : σ → σ → ℤ) (d : σ → ℤ)
    (hx : ∀ i j, (e i j < 0 ∨ d j < 0 ∧ e i j ≠ 0) → IsUnit (x i)) :
    laurentMonomial (fun j => laurentMonomial x (fun i => e i j)) d =
      laurentMonomial x (fun i => ∑ j, e i j * d j) := by
  change (∏ j, toricPower (∏ i, toricPower (x i) (e i j)) (d j)) =
    ∏ i, toricPower (x i) (∑ j, e i j * d j)
  calc
    _ = ∏ j, ∏ i, toricPower (toricPower (x i) (e i j)) (d j) := by
      apply Finset.prod_congr rfl
      intro j hj
      apply toricPower_prod
      intro i hi hd
      apply toricPower_isUnit
      intro he
      exact hx i j (Or.inr ⟨hd, he⟩)
    _ = ∏ j, ∏ i, toricPower (x i) (e i j * d j) := by
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro i hi
      exact toricPower_comp (x i) (e i j) (d j) (hx i j)
    _ = ∏ i, ∏ j, toricPower (x i) (e i j * d j) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      symm
      apply toricPower_sum
      intro j hj hneg
      by_cases he : e i j < 0
      · exact hx i j (Or.inl he)
      · have he0 : e i j ≠ 0 := by
          intro he0
          rw [he0, zero_mul] at hneg
          exact (lt_irrefl 0) hneg
        have hd : d j < 0 := by
          by_contra hd
          exact (not_lt_of_ge
            (mul_nonneg (le_of_not_gt he) (le_of_not_gt hd))) hneg
        exact hx i j (Or.inr ⟨hd, he0⟩)

private theorem dotProduct_eq_sum_repr [Fintype σ]
    (b : Module.Basis σ ℤ (σ → ℤ)) (u v : σ → ℤ) :
    dotProduct u v = ∑ j, b.repr v j * dotProduct u (b j) := by
  classical
  calc
    dotProduct u v = dotProduct u (∑ j, b.repr v j • b j) := by
      rw [b.sum_repr]
    _ = ∑ j, b.repr v j * dotProduct u (b j) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ac_rfl

private theorem aeval_chartMonomial_laurent [Fintype σ]
    {A : Type*} [CommRing A] [Algebra R A]
    (b : Module.Basis σ ℤ (σ → ℤ)) (v u : σ → ℤ)
    (hu : ∀ i, 0 ≤ dotProduct (u - v) (b i)) (x : σ → A) (a : R) :
    aeval x (monomial (chartExponent b v u) a) =
      algebraMap R A a * laurentMonomial x (fun i => dotProduct (u - v) (b i)) := by
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (x i)),
    laurentMonomial_of_nonneg x _ hu]
  simp only [chartExponent, Finsupp.equivFunOnFinite_symm_apply_apply]

namespace SmoothFan

variable [Fintype σ] {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)
  {A B : Type*} [CommRing A] [CommRing B]

/-- The coordinates of the chart `c'` at a point `x` of the chart `c`:
`y'_j = prod_i x_i ^ <m'_j, b_i>`, the unimodular monomial change of coordinates. -/
def transitionPoint (c c' : F.Cone) (x : σ → A) : σ → A :=
  fun j => laurentMonomial x (fun i => F.transitionExponent c c' i j)

/-- The equation of the overlap with `c'` in the coordinates of `c`: the product of
the coordinates of `c` whose rays are not rays of `c'`. -/
def overlapElement [DecidableEq σ] (c c' : F.Cone) : MvPolynomial σ R :=
  ∏ i ∈ (F.commonRays c c')ᶜ, X i

private theorem transitionExponent_nonneg_of_mem_commonRays (c c' : F.Cone)
    {i : σ} (hi : i ∈ F.commonRays c c') (j : σ) :
    0 ≤ F.transitionExponent c c' i j := by
  classical
  obtain ⟨l, hl⟩ := (F.mem_commonRays).mp hi
  rw [F.transitionExponent_common c c' i l hl j]
  split_ifs <;> omega

private theorem transitionExponent_comp (c c' c'' : F.Cone) (i k : σ) :
    (∑ j, F.transitionExponent c c' i j * F.transitionExponent c' c'' j k) =
      F.transitionExponent c c'' i k := by
  have hs := congrArg (fun w : σ → ℤ => (F.basis c'').repr w k)
    ((F.basis c').sum_repr (F.basis c i))
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, transitionExponent] using hs

/-- The identity change of coordinates. -/
theorem transitionPoint_self (c : F.Cone) (x : σ → A) : F.transitionPoint c c x = x := by
  classical
  funext j
  have he : (fun i => F.transitionExponent c c i j) =
      (fun i => if i = j then 1 else 0) := by
    funext i
    rw [F.transitionExponent_common c c i i rfl j]
    by_cases hij : i = j
    · subst i
      rfl
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
  change laurentMonomial x (fun i => F.transitionExponent c c i j) = x j
  rw [he]
  exact laurentMonomial_coordinate x j

/-- The coordinates of `c'` whose rays are not rays of `c` are units at every point
of `c` where the coordinates of `c` outside the common rays are units. -/
theorem isUnit_transitionPoint (c c' : F.Cone) (x : σ → A)
    (hx : ∀ i ∉ F.commonRays c c', IsUnit (x i)) (j : σ) (hj : j ∉ F.commonRays c' c) :
    IsUnit (F.transitionPoint c c' x j) := by
  classical
  change IsUnit (laurentMonomial x (fun i => F.transitionExponent c c' i j))
  refine isUnit_laurentMonomial x _ ?_
  intro i hi
  apply hx i
  intro hic
  obtain ⟨l, hl⟩ := (F.mem_commonRays).mp hic
  have hlj : l ≠ j := by
    intro hlj
    subst l
    exact hj ((F.mem_commonRays).mpr ⟨i, hl.symm⟩)
  apply hi
  rw [F.transitionExponent_common c c' i l hl j, ite_eq_right (Ne.symm hlj)]

/-- On a common ray `b_i = b'_j`, the coordinate `y'_j` is `y_i` times a unit. -/
theorem transitionPoint_common (c c' : F.Cone) (x : σ → A)
    (hx : ∀ i ∉ F.commonRays c c', IsUnit (x i)) (i j : σ) (h : F.basis c' j = F.basis c i) :
    ∃ v : Aˣ, F.transitionPoint c c' x j = v * x i := by
  classical
  let d : σ → ℤ := fun l => if l = i then 1 else 0
  let e : σ → ℤ := fun l => F.transitionExponent c c' l j - d l
  have he : ∀ l ∈ F.commonRays c c', e l = 0 := by
    intro l hl
    obtain ⟨k, hk⟩ := (F.mem_commonRays).mp hl
    have hki : k = j ↔ l = i := by
      constructor
      · intro hkj
        subst k
        exact (F.basis c).injective (hk.symm.trans h)
      · intro hli
        subst l
        exact (F.basis c').injective (hk.trans h.symm)
    dsimp [e, d]
    rw [F.transitionExponent_common c c' l k hk j]
    by_cases hli : l = i
    · have hkj : k = j := hki.mpr hli
      subst l
      subst k
      simp only [sub_self]
    · have hjk : j ≠ k := fun hjk => hli (hki.mp hjk.symm)
      rw [ite_eq_right hjk, ite_eq_right hli, sub_self]
  have hue : IsUnit (laurentMonomial x e) := by
    refine isUnit_laurentMonomial x e ?_
    intro l hl
    exact hx l (fun hlc => hl (he l hlc))
  obtain ⟨v, hv⟩ := hue
  have hsum : (fun l => F.transitionExponent c c' l j) = e + d := by
    funext l
    change F.transitionExponent c c' l j =
      F.transitionExponent c c' l j - d l + d l
    exact (sub_add_cancel _ _).symm
  have hadd : ∀ l, (e l < 0 ∨ d l < 0) → IsUnit (x l) := by
    intro l hl
    rcases hl with hl | hl
    · apply hx l
      intro hlc
      have he0 : e l = 0 := he l hlc
      omega
    · have hd0 : 0 ≤ d l := by
        dsimp [d]
        split_ifs <;> omega
      omega
  refine ⟨v, ?_⟩
  change laurentMonomial x (fun l => F.transitionExponent c c' l j) = (v : A) * x i
  rw [hsum, laurentMonomial_add x e d hadd, ← hv]
  change (v : A) * laurentMonomial x (fun l => if l = i then 1 else 0) =
    (v : A) * x i
  rw [laurentMonomial_coordinate]

/-- The cocycle identity of the monomial changes of coordinates, at every point of `c`
where the coordinates of `c` whose rays are not common to all three cones are units. -/
theorem transitionPoint_trans (c c' c'' : F.Cone) (x : σ → A)
    (hx : ∀ i, (i ∉ F.commonRays c c' ∨ i ∉ F.commonRays c c'') → IsUnit (x i)) :
    F.transitionPoint c' c'' (F.transitionPoint c c' x) = F.transitionPoint c c'' x := by
  classical
  funext k
  change laurentMonomial
    (fun j => laurentMonomial x (fun i => F.transitionExponent c c' i j))
    (fun j => F.transitionExponent c' c'' j k) =
      laurentMonomial x (fun i => F.transitionExponent c c'' i k)
  have hunit : ∀ i j,
      (F.transitionExponent c c' i j < 0 ∨
        F.transitionExponent c' c'' j k < 0 ∧
          F.transitionExponent c c' i j ≠ 0) → IsUnit (x i) := by
    intro i j hij
    by_cases hi : i ∉ F.commonRays c c' ∨ i ∉ F.commonRays c c''
    · exact hx i hi
    · have hi' : i ∈ F.commonRays c c' := by
        by_contra hn
        exact hi (Or.inl hn)
      have hi'' : i ∈ F.commonRays c c'' := by
        by_contra hn
        exact hi (Or.inr hn)
      obtain ⟨l, hl⟩ := (F.mem_commonRays).mp hi'
      obtain ⟨m, hm⟩ := (F.mem_commonRays).mp hi''
      have he : F.transitionExponent c c' i j = if j = l then 1 else 0 :=
        F.transitionExponent_common c c' i l hl j
      have he0 : 0 ≤ F.transitionExponent c c' i j := by
        rw [he]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      rcases hij with hneg | ⟨hneg, hne⟩
      · exact False.elim ((not_lt_of_ge he0) hneg)
      · have hjl : j = l := by
          by_contra hjl
          apply hne
          rw [he, ite_eq_right hjl]
        have hlm : F.basis c'' m = F.basis c' l := hm.trans hl.symm
        have hnext : 0 ≤ F.transitionExponent c' c'' l k := by
          rw [F.transitionExponent_common c' c'' l m hlm k]
          split_ifs
          · exact zero_le_one
          · exact le_rfl
        rw [hjl] at hneg
        exact False.elim ((not_lt_of_ge hnext) hneg)
  rw [laurentMonomial_comp x (F.transitionExponent c c')
    (fun j => F.transitionExponent c' c'' j k) hunit]
  congr 1
  funext i
  exact F.transitionExponent_comp c c' c'' i k

/-- Ring homomorphisms commute with the change of coordinates. -/
theorem map_transitionPoint (φ : A →+* B) (c c' : F.Cone) (x : σ → A)
    (hx : ∀ i ∉ F.commonRays c c', IsUnit (x i)) (j : σ) :
    φ (F.transitionPoint c c' x j) = F.transitionPoint c c' (fun i => φ (x i)) j := by
  change φ (laurentMonomial x (fun i => F.transitionExponent c c' i j)) =
    laurentMonomial (fun i => φ (x i)) (fun i => F.transitionExponent c c' i j)
  refine map_laurentMonomial φ x _ ?_
  intro i hi
  apply hx i
  intro hic
  have hnonneg : 0 ≤ F.transitionExponent c c' i j :=
    F.transitionExponent_nonneg_of_mem_commonRays c c' hic j
  omega

/-- The unit character relating the chart equations of `c` and `c'`, in the
coordinates of `c`: `chi^(v_c - v_c')`. -/
def equationCharacter (c c' : F.Cone) (x : σ → A) : A :=
  laurentMonomial x (fun i => dotProduct (F.vertex c - F.vertex c') (F.basis c i))

/-- The character `chi^(v_c - v_c')` only involves coordinates outside the common
rays, so it is a unit on the overlap. -/
theorem isUnit_equationCharacter (c c' : F.Cone) (x : σ → A)
    (hx : ∀ i ∉ F.commonRays c c', IsUnit (x i)) :
    IsUnit (F.equationCharacter c c' x) := by
  change IsUnit (laurentMonomial x
    (fun i => dotProduct (F.vertex c - F.vertex c') (F.basis c i)))
  refine isUnit_laurentMonomial x _ ?_
  intro i hi
  apply hx i
  intro hic
  obtain ⟨j, hj⟩ := (F.mem_commonRays).mp hic
  exact hi (F.dotProduct_vertex_sub_common c c' i j hj)

/-- The transition of the fixed section: on the overlap,
`s_c' = chi^(v_c - v_c') s_c`. -/
theorem aeval_transitionPoint_equation [Algebra R A] (c c' : F.Cone) (x : σ → A)
    (hx : ∀ i ∉ F.commonRays c c', IsUnit (x i)) :
    aeval (F.transitionPoint c c' x) (F.equation c') =
      F.equationCharacter c c' x * aeval x (F.equation c) := by
  classical
  have hmon (u : σ → ℤ) (hu : u ∈ f.coeff.support) :
      aeval (F.transitionPoint c c' x)
          (monomial (chartExponent (F.basis c') (F.vertex c') u) (f.coeff u)) =
        F.equationCharacter c c' x *
          aeval x (monomial (chartExponent (F.basis c) (F.vertex c) u) (f.coeff u)) := by
    let d : σ → ℤ := fun j => dotProduct (u - F.vertex c') (F.basis c' j)
    let e : σ → ℤ := fun i => dotProduct (u - F.vertex c) (F.basis c i)
    let q : σ → ℤ :=
      fun i => dotProduct (F.vertex c - F.vertex c') (F.basis c i)
    have hd : ∀ j, 0 ≤ d j := F.vertex_le c' u hu
    have he : ∀ i, 0 ≤ e i := F.vertex_le c u hu
    have hmatrix : (fun i => ∑ j, F.transitionExponent c c' i j * d j) = e + q := by
      funext i
      change (∑ j, (F.basis c').repr (F.basis c i) j *
        dotProduct (u - F.vertex c') (F.basis c' j)) =
          dotProduct (u - F.vertex c) (F.basis c i) +
            dotProduct (F.vertex c - F.vertex c') (F.basis c i)
      rw [← dotProduct_eq_sum_repr (F.basis c')
        (u - F.vertex c') (F.basis c i)]
      simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      omega
    have hunit : ∀ i j, (F.transitionExponent c c' i j < 0 ∨
        d j < 0 ∧ F.transitionExponent c c' i j ≠ 0) → IsUnit (x i) := by
      intro i j hij
      rcases hij with hij | hij
      · apply hx i
        intro hic
        exact (not_lt_of_ge
          (F.transitionExponent_nonneg_of_mem_commonRays c c' hic j)) hij
      · exact False.elim ((not_lt_of_ge (hd j)) hij.1)
    have hadd : ∀ i, (e i < 0 ∨ q i < 0) → IsUnit (x i) := by
      intro i hi
      rcases hi with hi | hi
      · exact False.elim ((not_lt_of_ge (he i)) hi)
      · apply hx i
        intro hic
        obtain ⟨j, hj⟩ := (F.mem_commonRays).mp hic
        have hq : q i = 0 := F.dotProduct_vertex_sub_common c c' i j hj
        rw [hq] at hi
        exact (lt_irrefl 0) hi
    have hcomp : laurentMonomial (F.transitionPoint c c' x) d =
        laurentMonomial x e * laurentMonomial x q := by
      change laurentMonomial
        (fun j => laurentMonomial x (fun i => F.transitionExponent c c' i j)) d = _
      rw [laurentMonomial_comp x (F.transitionExponent c c') d hunit,
        hmatrix, laurentMonomial_add x e q hadd]
    rw [aeval_chartMonomial_laurent (F.basis c') (F.vertex c') u hd,
      aeval_chartMonomial_laurent (F.basis c) (F.vertex c) u he]
    change algebraMap R A (f.coeff u) *
        laurentMonomial (F.transitionPoint c c' x) d =
      laurentMonomial x q * (algebraMap R A (f.coeff u) * laurentMonomial x e)
    rw [hcomp]
    ac_rfl
  unfold equation chartPolynomial
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  exact hmon u hu

/-! ### The overlap of two charts -/

section Overlap

variable [DecidableEq σ]

/-- The coordinates of `c` on the overlap `D(overlapElement c c')`. -/
abbrev overlapPoint (c c' : F.Cone) : σ → Localization.Away (F.overlapElement c c') :=
  fun i => algebraMap (MvPolynomial σ R) _ (X i)

/-- On the overlap, the coordinates of `c` outside the common rays are units. -/
theorem isUnit_overlapPoint (c c' : F.Cone) (i : σ) (hi : i ∉ F.commonRays c c') :
    IsUnit (F.overlapPoint c c' i) := by
  refine isUnit_of_dvd_unit (map_dvd _ ?_)
    (IsLocalization.Away.algebraMap_isUnit (F.overlapElement c c'))
  exact Finset.dvd_prod_of_mem _ (Finset.mem_compl.mpr hi)

/-- The unimodular monomial change of coordinates from the chart `c'` to the overlap,
written in the coordinates of `c`. -/
def transition (c c' : F.Cone) :
    MvPolynomial σ R →ₐ[R] Localization.Away (F.overlapElement c c') :=
  aeval (F.transitionPoint c c' (F.overlapPoint c c'))

/-- The overlap equation of `c'` becomes a unit on the overlap seen from `c`. -/
theorem isUnit_transition_overlapElement (c c' : F.Cone) :
    IsUnit (F.transition c c' (F.overlapElement c' c)) := by
  change IsUnit (F.transition c c' (∏ i ∈ (F.commonRays c' c)ᶜ, X i))
  rw [map_prod]
  refine IsUnit.prod_iff.mpr ?_
  intro j hj
  change IsUnit (aeval (F.transitionPoint c c' (F.overlapPoint c c')) (X j))
  rw [MvPolynomial.aeval_X]
  exact F.isUnit_transitionPoint c c' (F.overlapPoint c c')
    (F.isUnit_overlapPoint c c') j (Finset.mem_compl.mp hj)

/-- The overlap seen from `c'` maps to the overlap seen from `c`. -/
def overlapHom (c c' : F.Cone) :
    Localization.Away (F.overlapElement c' c) →ₐ[R] Localization.Away (F.overlapElement c c') :=
  IsLocalization.Away.liftAlgHom (F.overlapElement c' c)
    (F.isUnit_transition_overlapElement c c')

/-- The overlap map sends each coordinate to its Laurent monomial. -/
theorem overlapHom_X (c c' : F.Cone) (j : σ) :
    F.overlapHom c c' (algebraMap (MvPolynomial σ R) _ (X j)) =
      F.transitionPoint c c' (F.overlapPoint c c') j := by
  simp [overlapHom, transition]

/-- The two changes of coordinates between `c` and `c'` are inverse to each other. -/
theorem overlapHom_comp_overlapHom (c c' : F.Cone) :
    (F.overlapHom c' c).comp (F.overlapHom c c') = AlgHom.id R _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (F.overlapElement c' c))
  apply MvPolynomial.algHom_ext
  intro j
  change F.overlapHom c' c
      (F.overlapHom c c' (algebraMap (MvPolynomial σ R) _ (X j))) =
    algebraMap (MvPolynomial σ R) _ (X j)
  rw [F.overlapHom_X c c']
  change (F.overlapHom c' c).toRingHom
      (F.transitionPoint c c' (F.overlapPoint c c') j) = _
  rw [F.map_transitionPoint (F.overlapHom c' c).toRingHom c c'
    (F.overlapPoint c c') (F.isUnit_overlapPoint c c') j]
  have hmap : (fun i => (F.overlapHom c' c).toRingHom (F.overlapPoint c c' i)) =
      F.transitionPoint c' c (F.overlapPoint c' c) := by
    funext i
    exact F.overlapHom_X c' c i
  rw [hmap]
  have hx : ∀ i, (i ∉ F.commonRays c' c ∨ i ∉ F.commonRays c' c') →
      IsUnit (F.overlapPoint c' c i) := by
    intro i hi
    rcases hi with hi | hi
    · exact F.isUnit_overlapPoint c' c i hi
    · exact False.elim (hi ((F.mem_commonRays).mpr ⟨i, rfl⟩))
  have ht := congrFun (F.transitionPoint_trans c' c c' (F.overlapPoint c' c) hx) j
  rw [F.transitionPoint_self] at ht
  exact ht

/-- The overlap of two cone charts is a principal open of each, and the two
presentations are identified by the monomial change of coordinates. -/
def overlapEquiv (c c' : F.Cone) :
    Localization.Away (F.overlapElement c' c) ≃ₐ[R] Localization.Away (F.overlapElement c c') :=
  AlgEquiv.ofAlgHom (F.overlapHom c c') (F.overlapHom c' c)
    (F.overlapHom_comp_overlapHom c' c) (F.overlapHom_comp_overlapHom c c')

/-- On the overlap, the chart equations differ by the unit character
`chi^(v_c - v_c')`. -/
theorem overlapHom_equation (c c' : F.Cone) :
    F.overlapHom c c' (algebraMap (MvPolynomial σ R) _ (F.equation c')) =
      F.equationCharacter c c' (F.overlapPoint c c') *
        algebraMap (MvPolynomial σ R) _ (F.equation c) := by
  have heval : aeval (F.overlapPoint c c') =
      Algebra.algHom R (MvPolynomial σ R)
        (Localization.Away (F.overlapElement c c')) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ i
  rw [overlapHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change aeval (F.transitionPoint c c' (F.overlapPoint c c')) (F.equation c') = _
  rw [F.aeval_transitionPoint_equation c c' (F.overlapPoint c c')
    (F.isUnit_overlapPoint c c')]
  rw [heval]
  rfl

end Overlap

end SmoothFan


end Projective.ToricChart
