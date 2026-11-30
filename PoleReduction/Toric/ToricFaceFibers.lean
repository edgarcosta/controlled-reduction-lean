import PoleReduction.Toric.ToricChartTransversality
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Face nondegeneracy from geometric fibers

The Nullstellensatz transfers face nondegeneracy from an algebraically closed
extension. Over a discrete valuation ring, the two geometric fibers suffice.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u

namespace Projective.ToricChart

variable {R : Type u} [CommRing R] {σ : Type u}

/-! ## Part C: face nondegeneracy from the geometric fibers -/

/-- Face nondegeneracy of `f` over one field `L`: for every face (every cocharacter
`w`), the initial form and its logarithmic derivatives have no common zero on the
torus over `L`. -/
def FaceNondegenerateOver [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ)) (L : Type*) [Field L]
    [Algebra R L] : Prop :=
  ∀ (w : σ → ℤ) (z : σ → Lˣ), CHK.evalAlgHom R L z (initialForm f w) = 0 →
    ∃ i, CHK.evalAlgHom R L z (logDeriv i (initialForm f w)) ≠ 0

/-- `FaceNondegenerate` is nondegeneracy over every algebraically closed field. -/
theorem faceNondegenerate_iff [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ)) :
    FaceNondegenerate f ↔
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L], FaceNondegenerateOver f L :=
  ⟨fun h L _ _ _ w z hz => h w L z hz, fun h w L _ _ _ z hz => h L w z hz⟩

private theorem unit_positive_negative_parts {A : Type*} [CommRing A]
    (v : Aˣ) (n : ℤ) :
    (v : A) ^ n.toNat * ((v⁻¹ : Aˣ) : A) ^ (-n).toNat = ((v ^ n : Aˣ) : A) := by
  have hn : (n.toNat : ℤ) + -((-n).toNat : ℤ) = n := by
    simpa only [sub_eq_add_neg] using Int.toNat_sub_toNat_neg n
  have hu := congrArg (fun a : Aˣ => (a : A))
    (zpow_add v (n.toNat : ℤ) (-((-n).toNat : ℤ)))
  rw [hn] at hu
  simpa only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_mul,
    Units.val_pow_eq_pow_val] using hu.symm

private def torusPolynomial [Fintype σ] (k : Type*) [CommRing k] [Algebra R k]
    (g : AddMonoidAlgebra R (σ → ℤ)) : MvPolynomial (σ ⊕ σ) k :=
  g.coeff.sum fun u c => C (algebraMap R k c) *
    ∏ i, (X (Sum.inl i) ^ (u i).toNat * X (Sum.inr i) ^ (-u i).toNat)

private theorem aeval_torusPolynomial [Fintype σ]
    {k : Type*} {L : Type*} [CommRing k] [CommRing L]
    [Algebra R k] [Algebra R L] [Algebra k L] [IsScalarTower R k L]
    (g : AddMonoidAlgebra R (σ → ℤ)) (z : σ → Lˣ) :
    aeval (Sum.elim (fun i => (z i : L)) (fun i => (((z i)⁻¹ : Lˣ) : L)))
      (torusPolynomial k g) = CHK.evalAlgHom R L z g := by
  classical
  unfold torusPolynomial CHK.evalAlgHom
  rw [AddMonoidAlgebra.lift_apply]
  change aeval (Sum.elim (fun i => (z i : L))
      (fun i => (((z i)⁻¹ : Lˣ) : L)))
      (g.coeff.sum fun u c => C (algebraMap R k c) *
        ∏ i, (X (Sum.inl i) ^ (u i).toNat * X (Sum.inr i) ^ (-u i).toNat)) =
    g.coeff.sum (fun u c => c • CHK.monomial L z u)
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [map_mul, MvPolynomial.aeval_C, map_prod]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X]
  rw [← IsScalarTower.algebraMap_apply R k L (g.coeff u), Algebra.smul_def,
    CHK.monomial_eq_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact unit_positive_negative_parts (z i) (u i)

/-- A finite tuple over an extension specializes to an algebraically closed field,
preserving every polynomial relation over the base field. -/
private theorem exists_aeval_specialization
    {k : Type*} {K : Type*} {L : Type*} {τ : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [IsAlgClosed K] [Finite τ] (x : τ → L) :
    ∃ y : τ → K, ∀ p : MvPolynomial τ k, aeval x p = 0 → aeval y p = 0 := by
  classical
  let I : Ideal (MvPolynomial τ k) :=
    RingHom.ker (aeval (R := k) x).toRingHom
  have hI : I.IsPrime := RingHom.ker_isPrime (aeval (R := k) x).toRingHom
  have hV : (MvPolynomial.zeroLocus K I).Nonempty := by
    by_contra hV
    have hempty : MvPolynomial.zeroLocus K I = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hV
    have hrad := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I
    rw [hempty, MvPolynomial.vanishingIdeal_empty, hI.radical] at hrad
    exact hI.ne_top hrad.symm
  obtain ⟨y, hy⟩ := hV
  refine ⟨y, ?_⟩
  intro p hp
  exact (MvPolynomial.mem_zeroLocus_iff.mp hy) p hp

/-- Nondegeneracy over an algebraically closed extension `K` of a field `k` passes to
every field extension `L` of `k` (Nullstellensatz: the equations generate the unit
ideal over `k`). -/
theorem FaceNondegenerateOver.of_isAlgClosed [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    {k K L : Type*} [Field k] [Field K] [Field L] [IsAlgClosed K]
    [Algebra R k] [Algebra R K] [Algebra R L] [Algebra k K] [Algebra k L]
    [IsScalarTower R k K] [IsScalarTower R k L] (h : FaceNondegenerateOver f K) :
    FaceNondegenerateOver f L := by
  classical
  intro w z hz
  by_contra hbad
  have hd : ∀ i, CHK.evalAlgHom R L z (logDeriv i (initialForm f w)) = 0 := by
    intro i
    by_contra hi
    exact hbad ⟨i, hi⟩
  let x : σ ⊕ σ → L :=
    Sum.elim (fun i => (z i : L)) (fun i => (((z i)⁻¹ : Lˣ) : L))
  obtain ⟨y, hy⟩ := exists_aeval_specialization (k := k) (K := K) x
  have hmul : ∀ i, y (Sum.inl i) * y (Sum.inr i) = 1 := by
    intro i
    have hp : aeval x
        (X (Sum.inl i) * X (Sum.inr i) - 1 : MvPolynomial (σ ⊕ σ) k) = 0 := by
      simp only [map_sub, map_mul, map_one, aeval_X]
      change (z i : L) * (((z i)⁻¹ : Lˣ) : L) - 1 = 0
      exact sub_eq_zero.mpr (z i).val_inv
    have hq := hy (X (Sum.inl i) * X (Sum.inr i) - 1) hp
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_one, aeval_X] using hq
  let zK : σ → Kˣ := fun i =>
    { val := y (Sum.inl i)
      inv := y (Sum.inr i)
      val_inv := hmul i
      inv_val := (mul_comm _ _).trans (hmul i) }
  have hyz : Sum.elim (fun i => (zK i : K))
      (fun i => (((zK i)⁻¹ : Kˣ) : K)) = y := by
    funext a
    cases a <;> rfl
  have heval (g : AddMonoidAlgebra R (σ → ℤ))
      (hg : CHK.evalAlgHom R L z g = 0) : CHK.evalAlgHom R K zK g = 0 := by
    have hp : aeval x (torusPolynomial (k := k) g) = 0 := by
      change aeval (Sum.elim (fun i => (z i : L))
        (fun i => (((z i)⁻¹ : Lˣ) : L))) (torusPolynomial (k := k) g) = 0
      rw [aeval_torusPolynomial (k := k) (L := L) g z]
      exact hg
    have hq := hy (torusPolynomial (k := k) g) hp
    rw [← hyz, aeval_torusPolynomial (k := k) (L := K) g zK] at hq
    exact hq
  obtain ⟨i, hi⟩ := h w zK (heval (initialForm f w) hz)
  exact hi (heval (logDeriv i (initialForm f w)) (hd i))

/-- Nondegeneracy over an algebraic closure of the residue field of every prime of `R`
gives `FaceNondegenerate`. -/
theorem faceNondegenerate_of_residueFields [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (h : ∀ (P : Ideal R) [P.IsPrime], FaceNondegenerateOver f (AlgebraicClosure P.ResidueField)) :
    FaceNondegenerate f := by
  classical
  apply (faceNondegenerate_iff f).mpr
  intro L _ _ _
  let P : Ideal R := RingHom.ker (algebraMap R L)
  let : P.IsPrime := RingHom.ker_isPrime (algebraMap R L)
  have hu : P.primeCompl ≤ (IsUnit.submonoid L).comap (algebraMap R L) := by
    intro r hr
    change IsUnit (algebraMap R L r)
    change algebraMap R L r ≠ 0 at hr
    exact isUnit_iff_ne_zero.mpr hr
  let φ : P.ResidueField →+* L :=
    Ideal.ResidueField.lift P (algebraMap R L) le_rfl hu
  let : Algebra P.ResidueField L := φ.toAlgebra
  let : IsScalarTower R P.ResidueField L :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R L r = φ (algebraMap R P.ResidueField r)
      exact (Ideal.ResidueField.lift_algebraMap P (algebraMap R L) le_rfl hu r).symm
  exact FaceNondegenerateOver.of_isAlgClosed f (k := P.ResidueField)
    (K := AlgebraicClosure P.ResidueField) (L := L) (h P)

/-- The hypothesis of `sec:toric-geometry` for a discrete valuation ring such as
`W(F_q)`: nondegeneracy over both geometric fibers gives `FaceNondegenerate`. -/
theorem faceNondegenerate_of_geometricFibers [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing R)))
    (hp : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField R))) :
    FaceNondegenerate f := by
  classical
  apply (faceNondegenerate_iff f).mpr
  intro L _ _ _
  let P : Ideal R := RingHom.ker (algebraMap R L)
  let : P.IsPrime := RingHom.ker_isPrime (algebraMap R L)
  by_cases hP : P = ⊥
  · have hinj : Function.Injective (algebraMap R L) := by
      intro a b hab
      apply sub_eq_zero.mp
      have hs : a - b ∈ P := by
        change algebraMap R L (a - b) = 0
        rw [map_sub, hab, sub_self]
      rw [hP] at hs
      exact Ideal.mem_bot.mp hs
    let φ : FractionRing R →+* L := IsFractionRing.lift hinj
    let : Algebra (FractionRing R) L := φ.toAlgebra
    let : IsScalarTower R (FractionRing R) L :=
      IsScalarTower.of_algebraMap_eq fun r => by
        change algebraMap R L r = φ (algebraMap R (FractionRing R) r)
        exact (IsFractionRing.lift_algebraMap (K := FractionRing R) hinj r).symm
    exact FaceNondegenerateOver.of_isAlgClosed f (k := FractionRing R)
      (K := AlgebraicClosure (FractionRing R)) (L := L) h0
  · have hm : P = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal hP)
    have hk : IsLocalRing.maximalIdeal R ≤ RingHom.ker (algebraMap R L) := by
      change IsLocalRing.maximalIdeal R ≤ P
      exact hm.symm.le
    let φ : IsLocalRing.ResidueField R →+* L :=
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) (algebraMap R L)
        (fun r hr => hk hr)
    let : Algebra (IsLocalRing.ResidueField R) L := φ.toAlgebra
    let : IsScalarTower R (IsLocalRing.ResidueField R) L :=
      IsScalarTower.of_algebraMap_eq fun r => by
        change algebraMap R L r = φ (algebraMap R (IsLocalRing.ResidueField R) r)
        simp only [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_def, φ]
        rfl
    exact FaceNondegenerateOver.of_isAlgClosed f (k := IsLocalRing.ResidueField R)
      (K := AlgebraicClosure (IsLocalRing.ResidueField R)) (L := L) hp

end Projective.ToricChart
