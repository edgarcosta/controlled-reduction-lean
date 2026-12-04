import PoleReduction.Algorithm.ToricKoszulComplex
import PoleReduction.Algorithm.IntegralComputedComplements
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Exactness from the residue field to the fraction field

The minor selected over the residue field stays nonzero in the Witt fraction
field. For a complex, the two rank inequalities and rank-nullity transfer
exactness. Coefficient base change applies this to the actual supported lift.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Matrix

variable (C : CoefficientInput)

private theorem rank_residue_le_fraction_fin {m n : Nat}
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k)) :
    (D.map WittVector.constantCoeff).rank ≤
      (D.map (algebraMap _ (FractionRing (WittVector C.p C.k)))).rank := by
  classical
  let s := residueElimination C D
  let U : Matrix s.PivotRows s.PivotRows (WittVector C.p C.k) :=
    D.submatrix Subtype.val s.pivotIndex
  have hres : WittVector.constantCoeff U.det ≠ 0 := by
    rw [RingHom.map_det]
    exact (orderedElimination_spec C (D.map WittVector.constantCoeff)).2.2.2.2.1
  have hu : U.det ≠ 0 := fun h => hres (by rw [h, map_zero])
  have hgen : (U.map (algebraMap _ (FractionRing (WittVector C.p C.k)))).det ≠ 0 := by
    change ((algebraMap (WittVector C.p C.k)
      (FractionRing (WittVector C.p C.k))).mapMatrix U).det ≠ 0
    rw [← RingHom.map_det]
    simpa only [map_zero] using
      (IsFractionRing.injective (WittVector C.p C.k)
        (FractionRing (WittVector C.p C.k))).ne hu
  rw [(orderedElimination_spec C (D.map WittVector.constantCoeff)).2.2.2.1]
  calc Fintype.card s.PivotRows =
        (U.map (algebraMap _ (FractionRing (WittVector C.p C.k)))).rank :=
      (Matrix.rank_of_det_ne_zero hgen).symm
    _ ≤ _ := Matrix.rank_submatrix_le
      (D.map (algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k))))
      (fun i : s.PivotRows => i.val) s.pivotIndex

/-- A nonzero residue minor remains nonzero in the Witt fraction field. -/
theorem wittMatrix_rank_residue_le_fraction {m n : Type} [Finite m] [Fintype n]
    (D : Matrix m n (WittVector C.p C.k)) :
    (D.map WittVector.constantCoeff).rank ≤
      (D.map (algebraMap _ (FractionRing (WittVector C.p C.k)))).rank := by
  classical
  let _ := Fintype.ofFinite m
  have h := rank_residue_le_fraction_fin C
    (D.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)
  simpa only [← Matrix.submatrix_map, Matrix.rank_submatrix] using h

/-- In a finite complex, exactness is equivalent to the sum of adjacent ranks. -/
theorem matrix_exact_iff_rank_add {K a b c : Type} [Field K]
    [Fintype a] [Fintype b]
    (A : Matrix b a K) (B : Matrix c b K) (hzero : B * A = 0) :
    Function.Exact A.mulVecLin B.mulVecLin ↔ A.rank + B.rank = Fintype.card b := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hzero, Matrix.mulVecLin_zero]
  have hd := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hd
  change B.rank + Module.finrank K (LinearMap.ker B.mulVecLin) = Fintype.card b at hd
  constructor
  · intro h
    rw [LinearMap.exact_iff.mp h] at hd
    exact (Nat.add_comm _ _).trans hd
  · intro h
    apply LinearMap.exact_iff.mpr
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    change A.rank = _
    omega

/-- Exactness modulo p transfers along a complex of finite free Witt modules. -/
theorem wittMatrix_exact_fraction_of_residue {a b c : Type}
    [Fintype a] [Fintype b] [Finite c]
    (A : Matrix b a (WittVector C.p C.k))
    (B : Matrix c b (WittVector C.p C.k)) (hzero : B * A = 0)
    (hex : Function.Exact (A.map WittVector.constantCoeff).mulVecLin
      (B.map WittVector.constantCoeff).mulVecLin) :
    Function.Exact
      (A.map (algebraMap _ (FractionRing (WittVector C.p C.k)))).mulVecLin
      (B.map (algebraMap _ (FractionRing (WittVector C.p C.k)))).mulVecLin := by
  classical
  let phi := algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k))
  have hle : LinearMap.range (A.map phi).mulVecLin ≤
      LinearMap.ker (B.map phi).mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.map_mul,
      hzero, Matrix.map_zero, Matrix.mulVecLin_zero]
    exact map_zero phi
  apply LinearMap.exact_iff.mpr
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hdimres := (B.map WittVector.constantCoeff).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hex, Module.finrank_pi] at hdimres
  have hdimgen := (B.map phi).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hdimgen
  have ha := wittMatrix_rank_residue_le_fraction C A
  have hb := wittMatrix_rank_residue_le_fraction C B
  have hc := Submodule.finrank_mono hle
  change Module.finrank _ (LinearMap.range (A.map phi).mulVecLin) = _
  change Module.finrank _ (LinearMap.range (A.map WittVector.constantCoeff).mulVecLin) ≤
    Module.finrank _ (LinearMap.range (A.map phi).mulVecLin) at ha
  change Module.finrank _ (LinearMap.range (B.map WittVector.constantCoeff).mulVecLin) ≤
    Module.finrank _ (LinearMap.range (B.map phi).mulVecLin) at hb
  omega

variable {C} (I : ToricInput C)

private theorem toricKoszulGenerator_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (f : AddMonoidAlgebra R (Fin I.N → Int)) (k : Nat)
    (i : Option (Fin I.N)) :
    laurentGenerator I (AddMonoidAlgebra.mapRingHom _ phi f) k i =
      AddMonoidAlgebra.mapRingHom _ phi (laurentGenerator I f k i) := by
  cases i with
  | none => rfl
  | some i =>
    by_cases hk : k = 1
    · simp [laurentGenerator, hk]
    · simp only [laurentGenerator, hk, ite_false]
      ext u
      simp [Projective.ToricChart.logDeriv, CHKToricRow.weighted]

theorem toricKoszulDifferential_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (f : AddMonoidAlgebra R (Fin I.N → Int)) (k q : Nat) :
    toricKoszulDifferential I (AddMonoidAlgebra.mapRingHom _ phi f) k q =
      (toricKoszulDifferential I f k q).map phi := by
  classical
  cases q with
  | zero => exact toricRelationMatrix_map I phi f k
  | succ q =>
    have hm (u v : Fin I.N → Int) (i : Option (Fin I.N)) :
        (AddMonoidAlgebra.single u 1 *
          laurentGenerator I (AddMonoidAlgebra.mapRingHom _ phi f) k i).coeff v =
        phi ((AddMonoidAlgebra.single u 1 * laurentGenerator I f k i).coeff v) := by
      rw [toricKoszulGenerator_map, ← AddMonoidAlgebra.coeff_mapRingHom,
        map_mul, AddMonoidAlgebra.mapRingHom_single, map_one]
    cases q <;> ext row col <;>
      simp only [toricKoszulDifferential, Matrix.map, map_sum, hm,
        apply_ite phi, map_zero, map_mul, map_pow, map_neg, map_one] <;> rfl

/-- Exactness of the residue complex transfers to the actual Witt lift over K. -/
theorem toricKoszulExactness_transfer (k q : Nat)
    (hres : Function.Exact (toricKoszulDifferential I I.equation k (q + 1)).mulVecLin
      (toricKoszulDifferential I I.equation k q).mulVecLin) :
    Function.Exact
      (toricKoszulDifferential I (AddMonoidAlgebra.mapRingHom _
        (algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k)))
          (toricLift I)) k (q + 1)).mulVecLin
      (toricKoszulDifferential I (AddMonoidAlgebra.mapRingHom _
        (algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k)))
          (toricLift I)) k q).mulVecLin := by
  classical
  have hm := toricKoszulDifferential_map I WittVector.constantCoeff (toricLift I)
  have hr : Function.Exact
      ((toricKoszulDifferential I (toricLift I) k (q + 1)).map
        WittVector.constantCoeff).mulVecLin
      ((toricKoszulDifferential I (toricLift I) k q).map
        WittVector.constantCoeff).mulVecLin := by
    rw [← hm, ← hm, toricLift_residue]
    exact hres
  simp only [toricKoszulDifferential_map]
  exact wittMatrix_exact_fraction_of_residue C _ _
    (toricKoszulDifferential_mul_toricLift I k q) hr

end Projective.VerifiedAlgorithm
