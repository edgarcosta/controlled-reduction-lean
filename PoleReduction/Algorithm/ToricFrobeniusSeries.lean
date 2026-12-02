import PoleReduction.Algorithm.LaurentFrobeniusExpansion
import PoleReduction.Algorithm.ToricReductionInterpretation
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Laurent Frobenius tails and the ambient column

The p-power Dwork comparison is a cited statement about actual Laurent classes.
The integral correction and the toric pole bound give every term its lattice
precision. Cofinal convergence then bounds the omitted tail, with column weight
N-m at positive poles. At pole zero the binomial series has only its constant
term; separatedness of the computed lattice gives the exact ambient column.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Projective.FrobeniusColumn
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "H" => ToricOpenCohomology I
local notation "L" => toricOpenLattice I
local notation "P" => toricSourceLattice I

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

local instance : Module W H := Module.compHom _ (algebraMap W K)

local instance : IsScalarTower W K H :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

private theorem prime_ne_zero : (C.p : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr C.prime.out.ne_zero

theorem numeratorClass_raise_pow (m s : Nat)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) :
    toricNumeratorClass I (m + s) (toricLift I ^ s * g) = toricNumeratorClass I m g := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc,
        toricNumeratorClass_mul_equation, ih]

/-- The computed open lattice is exactly the source lattice at pole N. -/
theorem toricSourceLattice_top (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) : P I.N = L := by
  rw [toricOpenLattice_eq_boundedPole I hcheck hcomp]
  apply le_antisymm
  · rintro x ⟨g, rfl⟩
    exact Submodule.subset_span ⟨I.N, toricTopNumerator I g.val, le_rfl,
      (toricTopNumerator_supported I _ _).mpr g.property, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨m, g, hm, hg, rfl⟩
    let q := (toricTopNumerator I).symm g
    have hq : SupportedIn (newtonPolytope (toricLift I)) m q := by
      rw [(toricLift_newton I).1]
      exact (toricTopNumerator_supported I m q).mp (by simpa [q] using hg)
    refine ⟨⟨toricLift I ^ (I.N - m) * q, ?_⟩, ?_⟩
    · change SupportedIn (newtonPolytope I.equation) I.N _
      rw [← (toricLift_newton I).1]
      exact supportedIn_raisePole _ _ hm hq
    · change toricNumeratorClass I I.N (toricLift I ^ (I.N - m) * q) = _
      have he := numeratorClass_raise_pow I m (I.N - m) q
      rw [Nat.add_sub_of_le hm] at he
      rw [he]
      change laurentPoleClass K (toricTopEquation I) (toricTopNumerator I q) m = _
      rw [AlgEquiv.apply_symm_apply]

/-- The proved toric coordinate bound clears each supported source into L. -/
theorem toricSourceLattice_clears (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (t : Nat) :
    Clears P L C.p t (poleExponent C.p I.N t) := by
  classical
  rintro x ⟨g, rfl⟩
  let B := computedToricBasis I hcheck hcomp
  have hc := computedToricCoordinates I hcheck hcomp (toricTopNumerator I g.val) t
    ((toricTopNumerator_supported I _ _).mpr g.property)
  choose a ha using hc
  let y := (C.p : K) ^ poleExponent C.p I.N t • toricNumeratorClass I t g.val
  change ∀ i, algebraMap W K (a i) = B.basis.repr y i at ha
  have hy : y ∈ L := by
    rw [← B.basis.sum_repr y]
    apply (toricOpenLattice I).sum_mem
    intro i _
    rw [← ha i, algebraMap_smul]
    exact (toricOpenLattice I).smul_mem (a i) (Submodule.subset_span ⟨i, (B.represents i).symm⟩)
  change (C.p : W) ^ poleExponent C.p I.N t • toricNumeratorClass I t g.val ∈ L
  rw [← algebraMap_smul K ((C.p : W) ^ poleExponent C.p I.N t)]
  simpa only [map_pow, map_natCast] using hy

/-- The terms of the rescaled series are p^(m-1+i) binom(-m,i) [ghat E^i tau/f^(p(m+i))]. -/
def toricFrobeniusTerm (m : Nat) (g : AddMonoidAlgebra W (Fin I.N -> Int))
    (i : Nat) : H :=
  ((C.p : W) ^ (m - 1 + i) * (DworkLift.negBinom m i : W)) •
    toricNumeratorClass I (C.p * (m + i))
      (laurentFrobeniusLift C g * laurentFrobeniusCorrection C (toricLift I) ^ i)

private theorem correction_product_supported {m : Nat}
    (g : supportedNumeratorSpace I W m) (i : Nat) :
    SupportedIn (newtonPolytope I.equation) (C.p * (m + i))
      (laurentFrobeniusLift C g.val * laurentFrobeniusCorrection C (toricLift I) ^ i) := by
  have hf : SupportedIn (newtonPolytope I.equation) 1 (toricLift I) := by
    rw [← (toricLift_newton I).1]
    exact supportedIn_newtonPolytope _
  have hDelta : Convex Real (newtonPolytope I.equation) := convex_convexHull Real _
  have hE := (laurentFrobeniusCorrection_spec C hDelta
    (toricLift I) hf).2
  exact lifted_product_supported C hDelta g.property hE i

theorem toricFrobeniusTerm_mem {m : Nat} (g : supportedNumeratorSpace I W m) (i : Nat) :
    toricFrobeniusTerm I m g.val i ∈ powerLattice (P (C.p * (m + i))) C.p (m - 1 + i) := by
  refine ⟨(DworkLift.negBinom m i : W) • toricNumeratorClass I (C.p * (m + i))
    (laurentFrobeniusLift C g.val * laurentFrobeniusCorrection C (toricLift I) ^ i),
    (P _).smul_mem _ ⟨⟨_, correction_product_supported I g i⟩, rfl⟩, ?_⟩
  exact (mul_smul _ _ _).symm

/-- The p-power counterpart of ToricDworkComparison, on the specified Laurent lift.
CHK equation (4-1), https://msp.org/obs/2019/2-1/obs-v2-n1-p14-s.pdf#page=9,
and the rigid comparison supply this hypothesis. It mentions no finite program. -/
def LaurentDworkComparison (frob : H -> H) : Prop :=
  ∀ m (g : supportedNumeratorSpace I W m) r, ∃ cutoff, ∀ s, cutoff <= s ->
    frob (toricNumeratorClass I m g.val) -
        ∑ i ∈ Finset.range s, toricNumeratorClass I (C.p * (m + i))
          (laurentFrobeniusTermNumerator C m (toricLift I) g.val i) ∈
      powerLattice L C.p r

/-- This rescaling of the actual Frobenius class represents the infinite sum. -/
def toricFrobeniusSeries (frob : H -> H) (m : Nat)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) : H :=
  ((C.p : K) ^ m / (C.p : K) ^ (I.N + 1)) • frob (toricNumeratorClass I m g)

private theorem rescaled_term {m : Nat} (hm : 1 <= m)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) (i : Nat) :
    ((C.p : K) ^ m / (C.p : K) ^ (I.N + 1)) •
      toricNumeratorClass I (C.p * (m + i))
        (laurentFrobeniusTermNumerator C m (toricLift I) g i) =
      toricFrobeniusTerm I m g i := by
  rw [laurentFrobeniusTermNumerator_divisible, map_smul, map_smul, toricFrobeniusTerm,
    mul_smul, ← algebraMap_smul K ((C.p : W) ^ (I.N + i)),
    ← algebraMap_smul K ((C.p : W) ^ (m - 1 + i))]
  simp only [map_pow, map_natCast, smul_smul]
  congr 1
  have hpm : (C.p : K) ^ m = (C.p : K) ^ (m - 1) * C.p := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hpm]
  simp only [pow_add, pow_one]
  field_simp [prime_ne_zero (C := C)]

private theorem rescale_error (m r : Nat) {x : H}
    (hx : x ∈ powerLattice L C.p (I.N + 1 + r)) :
    ((C.p : K) ^ m / (C.p : K) ^ (I.N + 1)) • x ∈ powerLattice L C.p r := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(C.p : W) ^ m • y, (toricOpenLattice I).smul_mem _ hy, ?_⟩
  simp only [← algebraMap_smul K ((C.p : W) ^ _), map_pow, map_natCast, smul_smul]
  congr 1
  rw [pow_add]
  field_simp [prime_ne_zero (C := C)]
  ring

private theorem series_expansion (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {m : Nat} (hm : 1 <= m) (g : supportedNumeratorSpace I W m) :
    Expansion P L C.p m (toricFrobeniusSeries I frob m g.val)
      (toricFrobeniusTerm I m g.val) := by
  refine ⟨toricFrobeniusTerm_mem I g, ?_⟩
  intro r J
  obtain ⟨s, hs⟩ := hF m g (I.N + 1 + r)
  refine ⟨max J s, le_max_left _ _, ?_⟩
  have h := rescale_error I m r (hs (max J s) (le_max_right _ _))
  rw [smul_sub, Finset.smul_sum] at h
  simpa only [toricFrobeniusSeries, rescaled_term I hm] using h

private theorem column_eq_series (frob : H -> H) {m : Nat} (hm : m <= I.N)
    (g : AddMonoidAlgebra W (Fin I.N -> Int)) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I m g) =
      (C.p : W) ^ (I.N - m) • toricFrobeniusSeries I frob m g := by
  rw [toricFrobeniusSeries, ← algebraMap_smul K ((C.p : W) ^ (I.N - m))]
  simp only [map_pow, map_natCast, smul_smul]
  congr 1
  rw [show I.N + 1 = (I.N - m) + m + 1 by omega, pow_add, pow_add, pow_one]
  field_simp [prime_ne_zero (C := C)]

/-- The normalized Frobenius column is p^(N-m) times the convergent Laurent series. -/
theorem toricFrobenius_expansion (frob : H -> H) (hF : LaurentDworkComparison I frob)
    {m : Nat} (hm : 1 <= m) (hmN : m <= I.N) (g : supportedNumeratorSpace I W m) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I m g.val) =
        (C.p : W) ^ (I.N - m) • toricFrobeniusSeries I frob m g.val ∧
      Expansion P L C.p m (toricFrobeniusSeries I frob m g.val)
        (toricFrobeniusTerm I m g.val) :=
  ⟨column_eq_series I frob hmN g.val, series_expansion I frob hF hm g⟩

/-- Positive-pole columns have the integral weight N-m. -/
theorem toricFrobenius_divisible (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H)
    (hF : LaurentDworkComparison I frob) {m : Nat} (hm : 1 <= m) (hmN : m <= I.N)
    (g : supportedNumeratorSpace I W m) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I m g.val) ∈
      powerLattice L C.p (I.N - m) := by
  have hN := Nat.sub_add_cancel I.dimension_pos
  have hnp : I.N - 1 + 1 < C.p := by
    rw [hN]
    exact (le_max_right 2 I.N).trans_lt I.characteristic_gt
  rw [column_eq_series I frob hmN g.val]
  refine ⟨toricFrobeniusSeries I frob m g.val, ?_, rfl⟩
  exact integral (n := I.N - 1) C.prime.out hnp hm
    (fun t _ => by simpa only [hN] using toricSourceLattice_clears I hcheck hcomp t)
    (series_expansion I frob hF hm g)

/-- A single gamma(m+cutoff) bound controls the normalized omitted tail in p^(N-m+r)L. -/
theorem toricFrobenius_tail (hcheck : toricRankCheck I = true)
    (hcomp : ToricFilteredComparison I) (frob : H -> H)
    (hF : LaurentDworkComparison I frob) {m cutoff r : Nat}
    (hm : 1 <= m) (hmN : m <= I.N) (g : supportedNumeratorSpace I W m)
    (hgap : r <= frobeniusGap C.p I.N (m + cutoff)) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I m g.val) -
        (C.p : W) ^ (I.N - m) • ∑ i ∈ Finset.range cutoff, toricFrobeniusTerm I m g.val i ∈
      powerLattice L C.p (I.N - m + r) := by
  have hN := Nat.sub_add_cancel I.dimension_pos
  have hnp : I.N - 1 + 1 < C.p := by
    rw [hN]
    exact (le_max_right 2 I.N).trans_lt I.characteristic_gt
  have h := truncation C.prime.out hnp hm
    (fun t _ => by simpa only [hN] using toricSourceLattice_clears I hcheck hcomp t)
    (series_expansion I frob hF hm g) (by simpa only [hN] using hgap)
  rw [column_eq_series I frob hmN g.val, ← smul_sub]
  exact powerLattice_smul h (I.N - m)

private theorem lattice_separated {x : H} (hx : ∀ r, x ∈ powerLattice L C.p r) : x = 0 := by
  let : Module.Finite W L := Module.Finite.span_of_finite W (Set.finite_range _)
  have hproper : (Ideal.span {(C.p : W)} : Ideal W) ≠ ⊤ := by
    intro h
    exact (WittVector.irreducible C.p).not_isUnit (Ideal.span_singleton_eq_top.mp h)
  have hhaus := IsHausdorff.of_isLocalRing (Ideal.span {(C.p : W)}) L hproper
  have hxL : x ∈ L := by simpa using hx 0
  have hz : (⟨x, hxL⟩ : L) = 0 := by
    apply hhaus.haus
    intro r
    rw [SModEq.sub_mem, sub_zero, Submodule.mem_smul_top_iff, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨y, hy, he⟩ := hx r
    exact ⟨y, hy, he⟩
  exact congrArg Subtype.val hz

/-- Pole zero is exact: p^(-1) Phi(tau) = p^(N-1) tau. -/
theorem toricFrobenius_ambient (frob : H -> H) (hF : LaurentDworkComparison I frob) :
    (C.p : K)⁻¹ • frob (toricNumeratorClass I 0 1) =
      (C.p : W) ^ (I.N - 1) • toricNumeratorClass I 0 1 := by
  have hsum (s : Nat) (hs : 1 <= s) :
      (∑ i ∈ Finset.range s, toricNumeratorClass I (C.p * (0 + i))
        (laurentFrobeniusTermNumerator C 0 (toricLift I) 1 i)) =
        (C.p : W) ^ I.N • toricNumeratorClass I 0 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [laurentFrobeniusTermNumerator, DworkLift.negBinom]
    · intro i _ hi
      simp [laurentFrobeniusTermNumerator, DworkLift.negBinom,
        Ring.choose_zero_pos Int (Nat.pos_of_ne_zero hi)]
    · simp only [Finset.mem_range]
      omega
  have he : frob (toricNumeratorClass I 0 1) =
      (C.p : W) ^ I.N • toricNumeratorClass I 0 1 := by
    apply sub_eq_zero.mp
    apply lattice_separated I
    intro r
    obtain ⟨s, hs⟩ := hF 0 ⟨1, one_mem_supportedNumeratorSpace I W⟩ r
    have h := hs (max s 1) (le_max_left _ _)
    rwa [hsum _ (le_max_right _ _)] at h
  rw [he, ← algebraMap_smul K ((C.p : W) ^ I.N),
    ← algebraMap_smul K ((C.p : W) ^ (I.N - 1))]
  simp only [map_pow, map_natCast, smul_smul]
  congr 1
  have hpN : (C.p : K) ^ I.N = (C.p : K) ^ (I.N - 1) * C.p := by
    rw [← pow_succ, Nat.sub_add_cancel I.dimension_pos]
  rw [hpN]
  field_simp [prime_ne_zero (C := C)]

end Projective.VerifiedAlgorithm
