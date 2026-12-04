import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.Abel

/-!
# A finite Koszul complex and exactness from regular elements in its ideal

The total module is built recursively by adjoining one exterior generator.
Its degree-k part has the usual subset basis. This recursive presentation
keeps the differential and its contraction homotopies explicit.
-/

noncomputable section
open CategoryTheory
open scoped Pointwise

namespace Projective.Koszul
universe u v
variable {R : Type u} [CommRing R]

/-- The total exterior module on n generators, with coefficients in M. -/
def term (M : ModuleCat.{v} R) : ℕ → ModuleCat.{v} R
  | 0 => M
  | n + 1 => ModuleCat.of R (term M n × term M n)

/-- Exterior degree, including the zero modules in negative degrees. -/
def degree (M : ModuleCat.{v} R) : (n : ℕ) → ℤ → Submodule R (term M n)
  | 0, k => if k = 0 then ⊤ else ⊥
  | n + 1, k => (degree M n k).prod (degree M n (k - 1))

@[simp]
theorem mem_degree_succ (M : ModuleCat.{v} R) (n : ℕ) (k : ℤ)
    (z : term M (n + 1)) :
    z ∈ degree M (n + 1) k ↔
      z.1 ∈ degree M n k ∧ z.2 ∈ degree M n (k - 1) := Iff.rfl

theorem eq_zero_of_degree_gt (M : ModuleCat.{v} R) (n : ℕ) (k : ℤ)
    (z : term M n) (hz : z ∈ degree M n k) (hk : (n : ℤ) < k) : z = 0 := by
  induction n generalizing k with
  | zero =>
    have hk0 : k ≠ 0 := by omega
    simpa [degree, hk0] using hz
  | succ n ih =>
    exact Prod.ext (ih k z.1 hz.1 (by omega)) (ih (k - 1) z.2 hz.2 (by omega))

theorem eq_zero_of_degree_neg (M : ModuleCat.{v} R) (n : ℕ) (k : ℤ)
    (z : term M n) (hz : z ∈ degree M n k) (hk : k < 0) : z = 0 := by
  induction n generalizing k with
  | zero =>
    have hk0 : k ≠ 0 := by omega
    simpa [degree, hk0] using hz
  | succ n ih =>
    exact Prod.ext (ih k z.1 hz.1 hk) (ih (k - 1) z.2 hz.2 (by omega))

/-- The differential on K(x::xs) = K(xs) + e_x wedge K(xs). -/
def differential (M : ModuleCat.{v} R) : (xs : List R) → Module.End R (term M xs.length)
  | [] => 0
  | x :: xs =>
    (((differential M xs).comp (LinearMap.fst R _ _)) +
      x • LinearMap.snd R _ _).prod
      (-((differential M xs).comp (LinearMap.snd R _ _)))

@[simp]
theorem differential_cons (M : ModuleCat.{v} R) (x : R) (xs : List R)
    (z : term M (x :: xs).length) :
    differential M (x :: xs) z =
      (differential M xs z.1 + x • z.2, -differential M xs z.2) := rfl

@[simp]
theorem differential_sq (M : ModuleCat.{v} R) (xs : List R)
    (z : term M xs.length) :
    differential M xs (differential M xs z) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (differential M xs (differential M xs z.1 + x • z.2) +
      x • (-differential M xs z.2),
      -differential M xs (-differential M xs z.2)) = (0, 0)
    simp [ih]

theorem differential_mem (M : ModuleCat.{v} R) (xs : List R) (k : ℤ)
    (z : term M xs.length) (hz : z ∈ degree M xs.length k) :
    differential M xs z ∈ degree M xs.length (k - 1) := by
  induction xs generalizing k with
  | nil => exact Submodule.zero_mem _
  | cons x xs ih =>
    exact ⟨Submodule.add_mem _ (ih k z.1 hz.1) (Submodule.smul_mem _ x hz.2),
      Submodule.neg_mem _ (ih (k - 1) z.2 hz.2)⟩

/-- The map induced by a linear map on the coefficient module. -/
def termMap {M N : ModuleCat.{v} R} (f : M →ₗ[R] N) :
    (n : ℕ) → term M n →ₗ[R] term N n
  | 0 => f
  | n + 1 => (termMap f n).prodMap (termMap f n)

@[simp]
theorem termMap_succ {M N : ModuleCat.{v} R} (f : M →ₗ[R] N) (n : ℕ)
    (z : term M (n + 1)) :
    termMap f (n + 1) z = (termMap f n z.1, termMap f n z.2) := rfl

theorem termMap_differential {M N : ModuleCat.{v} R} (f : M →ₗ[R] N)
    (xs : List R) (z : term M xs.length) :
    termMap f xs.length (differential M xs z) =
      differential N xs (termMap f xs.length z) := by
  induction xs with
  | nil => exact map_zero f
  | cons x xs ih =>
    change (termMap f xs.length (differential M xs z.1 + x • z.2),
      termMap f xs.length (-differential M xs z.2)) =
      (differential N xs (termMap f xs.length z.1) + x • termMap f xs.length z.2,
      -differential N xs (termMap f xs.length z.2))
    simp [ih]

theorem termMap_mem {M N : ModuleCat.{v} R} (f : M →ₗ[R] N)
    (n : ℕ) (k : ℤ) (z : term M n) (hz : z ∈ degree M n k) :
    termMap f n z ∈ degree N n k := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · simp [degree, hk]
    · have hz0 : z = 0 := by simpa [degree, hk] using hz
      simp [hz0]
  | succ n ih => exact ⟨ih k z.1 hz.1, ih (k - 1) z.2 hz.2⟩

theorem termMap_lift_degree {M N : ModuleCat.{v} R} (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (n : ℕ) (k : ℤ)
    (z : term N n) (hz : z ∈ degree N n k) :
    ∃ y : term M n, y ∈ degree M n k ∧ termMap f n y = z := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · obtain ⟨y, hy⟩ := hf z
      exact ⟨y, by subst k; exact Submodule.mem_top, hy⟩
    · have hz0 : z = 0 := by simpa [degree, hk] using hz
      exact ⟨0, Submodule.zero_mem _, by simp [hz0]⟩
  | succ n ih =>
    obtain ⟨a, ha, hqa⟩ := ih k z.1 hz.1
    obtain ⟨b, hb, hqb⟩ := ih (k - 1) z.2 hz.2
    exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext hqa hqb⟩

theorem termMap_smul_eq_zero {M N : ModuleCat.{v} R} (f : M →ₗ[R] N) (r : R)
    (hf : ∀ x, f (r • x) = 0) (n : ℕ) (z : term M n) :
    termMap f n (r • z) = 0 := by
  induction n with
  | zero => exact hf z
  | succ n ih => exact Prod.ext (ih z.1) (ih z.2)

theorem termMap_kernel_lift_degree {M N : ModuleCat.{v} R} (f : M →ₗ[R] N) (r : R)
    (hf : ∀ x, f x = 0 → ∃ y, r • y = x) (n : ℕ) (k : ℤ)
    (z : term M n) (hz : z ∈ degree M n k) (hzero : termMap f n z = 0) :
    ∃ y : term M n, y ∈ degree M n k ∧ r • y = z := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · obtain ⟨y, hy⟩ := hf z hzero
      exact ⟨y, by subst k; exact Submodule.mem_top, hy⟩
    · have hz0 : z = 0 := by simpa [degree, hk] using hz
      exact ⟨0, Submodule.zero_mem _, by simp [hz0]⟩
  | succ n ih =>
    obtain ⟨a, ha, hqa⟩ := ih k z.1 hz.1 (congrArg Prod.fst hzero)
    obtain ⟨b, hb, hqb⟩ := ih (k - 1) z.2 hz.2 (congrArg Prod.snd hzero)
    exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext hqa hqb⟩

theorem term_smul_regular (M : ModuleCat.{v} R) (r : R) (hr : IsSMulRegular M r)
    (n : ℕ) : IsSMulRegular (term M n) r := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    intro a b hab
    exact Prod.ext (ih (congrArg Prod.fst hab)) (ih (congrArg Prod.snd hab))

/-- An explicit homogeneous homotopy for multiplication by a scalar. -/
structure NullHomotopy (M : ModuleCat.{v} R) (xs : List R) (r : R) where
  hom : Module.End R (term M xs.length)
  identity : ∀ z, differential M xs (hom z) + hom (differential M xs z) = r • z
  homogeneous : ∀ k z, z ∈ degree M xs.length k →
    hom z ∈ degree M xs.length (k + 1)

namespace NullHomotopy

def head (M : ModuleCat.{v} R) (x : R) (xs : List R) :
    NullHomotopy M (x :: xs) x where
  hom := (0 : term M (x :: xs).length →ₗ[R] term M xs.length).prod
    (LinearMap.fst R _ _)
  identity z := by
    change (differential M xs 0 + x • z.1 + 0,
      -differential M xs z.1 + (differential M xs z.1 + x • z.2)) =
      (x • z.1, x • z.2)
    simp
  homogeneous k z hz := by
    change (0 : term M xs.length) ∈ degree M xs.length (k + 1) ∧
      z.1 ∈ degree M xs.length (k + 1 - 1)
    exact ⟨Submodule.zero_mem _, by simpa using hz.1⟩

def tail {M : ModuleCat.{v} R} {xs : List R} {r : R}
    (h : NullHomotopy M xs r) (x : R) : NullHomotopy M (x :: xs) r where
  hom := h.hom.prodMap (-h.hom)
  identity z := by
    apply Prod.ext
    · change differential M xs (h.hom z.1) + x • (-h.hom z.2) +
        h.hom (differential M xs z.1 + x • z.2) = r • z.1
      calc
        _ = differential M xs (h.hom z.1) + h.hom (differential M xs z.1) := by
          simp only [map_add, map_smul, smul_neg]
          abel
        _ = _ := h.identity z.1
    · change -differential M xs (-h.hom z.2) +
        -h.hom (-differential M xs z.2) = r • z.2
      simpa only [map_neg, neg_neg] using h.identity z.2
  homogeneous k z hz := by
    change h.hom z.1 ∈ degree M xs.length (k + 1) ∧
      -h.hom z.2 ∈ degree M xs.length (k + 1 - 1)
    exact ⟨h.homogeneous k z.1 hz.1,
      by simpa using Submodule.neg_mem _ (h.homogeneous (k - 1) z.2 hz.2)⟩

def zero (M : ModuleCat.{v} R) (xs : List R) : NullHomotopy M xs 0 where
  hom := 0
  identity z := by simp
  homogeneous k z hz := Submodule.zero_mem _

def add {M : ModuleCat.{v} R} {xs : List R} {r s : R}
    (h : NullHomotopy M xs r) (h' : NullHomotopy M xs s) :
    NullHomotopy M xs (r + s) where
  hom := h.hom + h'.hom
  identity z := by
    change differential M xs (h.hom z + h'.hom z) +
      (h.hom (differential M xs z) + h'.hom (differential M xs z)) = _
    calc
      _ = (differential M xs (h.hom z) + h.hom (differential M xs z)) +
        (differential M xs (h'.hom z) + h'.hom (differential M xs z)) := by
          rw [map_add]; abel
      _ = _ := by rw [h.identity, h'.identity, add_smul]
  homogeneous k z hz := Submodule.add_mem _ (h.homogeneous k z hz)
    (h'.homogeneous k z hz)

def smul {M : ModuleCat.{v} R} {xs : List R} {r : R}
    (h : NullHomotopy M xs r) (a : R) : NullHomotopy M xs (a * r) where
  hom := a • h.hom
  identity z := by
    change differential M xs (a • h.hom z) + a • h.hom (differential M xs z) = _
    rw [map_smul, ← smul_add, h.identity, mul_smul]
  homogeneous k z hz := Submodule.smul_mem _ a (h.homogeneous k z hz)

end NullHomotopy

theorem nullHomotopy_of_mem (M : ModuleCat.{v} R) (xs : List R) (r : R)
    (hr : r ∈ xs) : Nonempty (NullHomotopy M xs r) := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨NullHomotopy.head M r xs⟩
    · obtain ⟨h⟩ := ih hr
      exact ⟨h.tail x⟩

/-- Every element of the Koszul ideal acts null-homotopically, preserving degree. -/
theorem nullHomotopy_of_mem_ideal (M : ModuleCat.{v} R) (xs : List R) (r : R)
    (hr : r ∈ Ideal.ofList xs) : Nonempty (NullHomotopy M xs r) := by
  induction hr using Submodule.span_induction with
  | mem r hr => exact nullHomotopy_of_mem M xs r hr
  | zero => exact ⟨NullHomotopy.zero M xs⟩
  | add r s _ _ ih ih' =>
    obtain ⟨h⟩ := ih
    obtain ⟨h'⟩ := ih'
    exact ⟨h.add h'⟩
  | smul a r _ ih =>
    obtain ⟨h⟩ := ih
    exact ⟨h.smul a⟩

/-- The Koszul grade bound: a regular sequence of length t in the generated ideal
forces exactness in exterior degrees greater than length(xs) - t. -/
theorem exact_above_of_regular_in_ideal (M : ModuleCat.{v} R) (xs us : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (k : ℤ)
    (hk : (xs.length : ℤ) - (us.length : ℤ) < k)
    (z : term M xs.length) (hz : z ∈ degree M xs.length k)
    (hcycle : differential M xs z = 0) :
    ∃ y : term M xs.length, y ∈ degree M xs.length (k + 1) ∧
      differential M xs y = z := by
  induction us generalizing M k with
  | nil =>
    have hz0 := eq_zero_of_degree_gt M xs.length k z hz (by simpa using hk)
    exact ⟨0, Submodule.zero_mem _, by simp [hz0]⟩
  | cons u us ih =>
    obtain ⟨hu, hus⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff M u us).mp hreg
    let N : ModuleCat.{v} R := ModuleCat.of R (QuotSMulTop u M)
    let q : M →ₗ[R] N := (u • (⊤ : Submodule R M)).mkQ
    have hq : Function.Surjective q := Submodule.mkQ_surjective _
    have hqu (a : M) : q (u • a) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨a, Submodule.mem_top, rfl⟩
    have hqker (a : M) (ha : q a = 0) : ∃ b, u • b = a := by
      have hamem := (Submodule.Quotient.mk_eq_zero _).mp ha
      obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hamem
      exact ⟨b, hb⟩
    obtain ⟨h⟩ := nullHomotopy_of_mem_ideal M xs u (hmem u (by simp))
    let y := h.hom z
    have hy : y ∈ degree M xs.length (k + 1) := h.homogeneous k z hz
    have hdy : differential M xs y = u • z := by
      have hi := h.identity z
      simpa only [hcycle, map_zero, add_zero] using hi
    have hQycycle : differential N xs (termMap q xs.length y) = 0 := by
      rw [← termMap_differential, hdy]
      exact termMap_smul_eq_zero q u hqu xs.length z
    obtain ⟨wbar, hwbar, hdwbar⟩ := ih N hus
      (fun a ha => hmem a (by simp [ha])) (k + 1) (by simp only [List.length_cons] at hk; omega)
      (termMap q xs.length y) (termMap_mem q xs.length (k + 1) y hy) hQycycle
    obtain ⟨w, hw, hQw⟩ := termMap_lift_degree q hq xs.length (k + 1 + 1) wbar hwbar
    have hdiff : y - differential M xs w ∈ degree M xs.length (k + 1) := by
      apply Submodule.sub_mem _ hy
      simpa using differential_mem M xs (k + 1 + 1) w hw
    have hQdiff : termMap q xs.length (y - differential M xs w) = 0 := by
      rw [map_sub, termMap_differential, hQw, hdwbar, sub_self]
    obtain ⟨v, hv, huv⟩ := termMap_kernel_lift_degree q u hqker xs.length (k + 1)
      (y - differential M xs w) hdiff hQdiff
    refine ⟨v, hv, term_smul_regular M u hu xs.length ?_⟩
    have hd := congrArg (differential M xs) huv
    simpa only [map_smul, map_sub, differential_sq, sub_zero, hdy] using hd

/-- Equal lengths give exactness in every positive exterior degree. -/
theorem exact_positive_of_regular_in_ideal (M : ModuleCat.{v} R) (xs us : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (hlen : us.length = xs.length)
    (k : ℤ) (hk : 0 < k) (z : term M xs.length)
    (hz : z ∈ degree M xs.length k) (hcycle : differential M xs z = 0) :
    ∃ y : term M xs.length, y ∈ degree M xs.length (k + 1) ∧
      differential M xs y = z :=
  exact_above_of_regular_in_ideal M xs us hreg hmem k (by simpa [hlen] using hk)
    z hz hcycle

/-- The homogeneous differential from degree k+1 to degree k. -/
def dAt (M : ModuleCat.{v} R) (xs : List R) (k : ℤ) :
    degree M xs.length (k + 1) →ₗ[R] degree M xs.length k where
  toFun z := ⟨differential M xs z, by
    simpa using differential_mem M xs (k + 1) z z.property⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' a b := Subtype.ext (map_smul _ _ _)

/-- The integer-indexed finite Koszul chain complex. -/
abbrev complex (M : ModuleCat.{v} R) (xs : List R) : ChainComplex (ModuleCat.{v} R) ℤ :=
  ChainComplex.of (fun k => ModuleCat.of R (degree M xs.length k))
    (fun k => ModuleCat.ofHom (dAt M xs k)) (fun k => by
      ext z
      exact differential_sq M xs z)

@[simp]
theorem complex_d_apply (M : ModuleCat.{v} R) (xs : List R)
    (i j : ℤ) (hij : i = j + 1) (z : (complex M xs).X i) :
    (((complex M xs).d i j) z : term M xs.length) = differential M xs z := by
  subst i
  simp only [complex, ChainComplex.of_d]
  rfl

/-- Exactness of the actual chain maps in degrees above the grade bound. -/
theorem complex_exact_above_of_regular_in_ideal (M : ModuleCat.{v} R) (xs us : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M us)
    (hmem : ∀ u ∈ us, u ∈ Ideal.ofList xs) (k : ℤ)
    (hk : (xs.length : ℤ) - (us.length : ℤ) < k) :
    Function.Exact (((complex M xs).d (k + 1) k).hom)
      (((complex M xs).d k (k - 1)).hom) := by
  intro z
  constructor
  · intro hz
    have hcycle : differential M xs z = 0 := by
      have h := congrArg Subtype.val hz
      simpa only [complex_d_apply M xs k (k - 1) (by omega), ZeroMemClass.coe_zero] using h
    obtain ⟨y, hy, hdy⟩ := exact_above_of_regular_in_ideal M xs us hreg hmem
      k hk z z.property hcycle
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    simpa only [complex_d_apply M xs (k + 1) k rfl] using hdy
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    change (((complex M xs).d k (k - 1))
      (((complex M xs).d (k + 1) k) y) : term M xs.length) = 0
    rw [complex_d_apply M xs k (k - 1) (by omega),
      complex_d_apply M xs (k + 1) k rfl, differential_sq]

end Projective.Koszul
