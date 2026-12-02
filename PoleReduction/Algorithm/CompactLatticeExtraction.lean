import PoleReduction.Algorithm.CompactResidueComparison
import PoleReduction.Algorithm.VerifiedToricColumns
import PoleReduction.Toric.CompactLatticeTransfer
import Mathlib.Data.List.Pi

/-!
# Extraction onto the saturated interior lattice

The compact lattice is the intersection of the computed open lattice with the
actual interior space. A minor of minimum valuation gives integral coordinates
and a retraction that preserves every power of this lattice.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8

namespace Projective.VerifiedAlgorithm

open Matrix Projective.Toric Projective.ToricChart
open scoped BigOperators Pointwise

variable {C : CoefficientInput} (I : ToricInput C)

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W
local notation "H" => ToricOpenCohomology I

local instance : Module W H := Module.compHom _ (algebraMap W K)

local instance : IsScalarTower W K H :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

abbrev CompactInteriorIndex :=
  (j : Fin I.N) × Fin (interiorMonomials I (j.val + 1)).length

/-- All interior monomials at poles 1 through N, in the existing pole order. -/
def compactInteriorColumns : Matrix (ComputedToricIndex I) (CompactInteriorIndex I) W :=
  fun i j => toricIntegralTerminalCoordinates I (j.1.val + 1) (by omega)
    (compactInteriorNumerator I (j.1.val + 1) j.2) i

theorem compactInteriorColumns_map (i : ComputedToricIndex I) (j : CompactInteriorIndex I) :
    algebraMap W K (compactInteriorColumns I i j) =
      compactInteriorMatrix I (j.1.val + 1) i j.2 := by
  simpa only [compactInteriorColumns, compactInteriorMatrix, dite_eq_left (by omega :
    j.1.val + 1 <= I.N)] using congrFun
      (toricIntegralTerminalCoordinates_map I (j.1.val + 1) (by omega)
        (compactInteriorNumerator I (j.1.val + 1) j.2)) i

section OrderedFunctions

variable {α : Type*}

private def orderedFunctions (xs : List α) (d : Nat) : List (Fin d -> α) :=
  (List.pi (List.finRange d) (fun _ => xs)).map (fun f i => f i (List.mem_finRange i))

private theorem mem_orderedFunctions (xs : List α) (hxs : ∀ x, x ∈ xs)
    (d : Nat) (f : Fin d -> α) : f ∈ orderedFunctions xs d := by
  apply List.mem_map.mpr
  exact ⟨(fun i _ => f i), (List.mem_pi _ _).mpr (fun i _ => hxs (f i)), rfl⟩

end OrderedFunctions

/-- Rational ranks use ordered elimination over the generic coefficient field. -/
private def finiteMatrixRank {F : Type} [Field F] [DecidableEq F] {m n : Nat}
    (M : Matrix (Fin m) (Fin n) F) : Nat :=
  Fintype.card (eliminationPrefix M n).PivotRows

private abbrev CompactGenericField :=
  FractionRing (MvPolynomial (Fin (laurentMonomials I 1).length) Rat)

private def compactGenericEquation : AddMonoidAlgebra (CompactGenericField I) (Fin I.N -> Int) :=
  ∑ j, AddMonoidAlgebra.single ((laurentMonomials I 1).get j)
    (algebraMap (MvPolynomial (Fin (laurentMonomials I 1).length) Rat)
      (CompactGenericField I) (MvPolynomial.X j))

/-- The generic interior rank sum; its equality with the actual rank is supplied. -/
def compactRank : Nat := by
  classical
  exact ∑ j : Fin I.N,
    let m := j.val + 1
    let R := toricRelationMatrix I (compactGenericEquation I) m
    let B : Matrix (Fin (laurentMonomials I m).length)
        (Fin (interiorMonomials I m).length) (CompactGenericField I) :=
      fun i k => if (laurentMonomials I m).get i = (interiorMonomials I m).get k then 1 else 0
    let RB := fun i => Sum.elim (R i) (B i)
    finiteMatrixRank (Matrix.submatrix RB id finSumFinEquiv.symm) - finiteMatrixRank R

/-- Supplied finite-coordinate comparisons for the actual interior image.
Batyrev, public Habilitation, Part II, Theorem 8.0.2, Lemma 8.0.9,
and Proposition 9.0.2, pp. 97-99, describe the complex filtered image.
The column-span and generic-rank identifications here remain hypotheses. -/
structure CompactInteriorComparison : Prop where
  bounded : compactInteriorSpace I = LinearMap.range
    ((toricCoordinateClass I).comp
      ((compactInteriorColumns I).map (algebraMap W K)).mulVecLin)
  dimension : Module.finrank K (compactInteriorSpace I) = compactRank I

theorem toricInterior_finite (hint : CompactInteriorComparison I) :
    Module.Finite K (toricInteriorSpace I) := by
  have : Module.Finite K (compactInteriorSpace I) := by
    rw [hint.bounded]
    infer_instance
  exact Module.Finite.equiv (LinearEquiv.ofEq _ _ (compactInteriorSpace_eq I))

section MinorSearch

variable {α β : Type} [Fintype α] [Fintype β]
    (rows : List α) (cols : List β) (B : Matrix α β (WittVector C.p C.k)) (d : Nat)

private def minorList : List ((Fin d -> α) × (Fin d -> β)) :=
  (orderedFunctions rows d).product (orderedFunctions cols d)

private def minorSearch (n : Nat) : Option ((Fin d -> α) × (Fin d -> β)) :=
  letI : DecidableEq (A C n) := (aEnumeration C n).symm.decidableEq
  (minorList rows cols d).find? (fun s =>
    decide (WittVector.truncate n (B.submatrix s.1 s.2).det ≠ 0))

omit [Fintype α] [Fintype β] in
private theorem minorSearch_none (n : Nat)
    (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
    (hn : minorSearch (C := C) rows cols B d n = none) (r : Fin d -> α) (c : Fin d -> β) :
    WittVector.truncate n (B.submatrix r c).det = 0 := by
  classical
  have hh := List.find?_eq_none.mp hn (r, c)
    (List.mem_product.mpr ⟨mem_orderedFunctions rows hr d r,
      mem_orderedFunctions cols hc d c⟩)
  simpa only [decide_eq_true_eq, not_not] using hh

omit [Fintype α] in
private theorem exists_minor [Finite α] (hd : (B.map (algebraMap W K)).rank = d) :
    ∃ (r : Fin d -> α) (c : Fin d -> β), (B.submatrix r c).det ≠ 0 := by
  classical
  let := Fintype.ofFinite α
  let er := (Fintype.equivFin α).symm
  let ec := (Fintype.equivFin β).symm
  let M := (B.map (algebraMap W K)).submatrix er ec
  let s := eliminationPrefix M (Fintype.card β)
  have hi := eliminationPrefix_invariant M (Fintype.card β)
  have hs : Fintype.card s.PivotRows = d := by
    rw [← s.rank_eq M hi, Matrix.rank_submatrix]
    exact hd
  let e : Fin d ≃ s.PivotRows := (Fintype.equivOfCardEq (by simpa using hs.symm))
  refine ⟨fun i => er (e i).val, fun i => ec (s.pivotIndex (e i)), ?_⟩
  have hn : ((s.minor M).submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact s.minor_det_ne_zero M hi
  intro hz
  apply hn
  change ((B.submatrix (fun i => er (e i).val)
    (fun i => ec (s.pivotIndex (e i)))).map (algebraMap W K)).det = 0
  have hh := (algebraMap W K).map_det
    (B.submatrix (fun i => er (e i).val) (fun i => ec (s.pivotIndex (e i))))
  simpa only [hz, map_zero, RingHom.mapMatrix_apply] using hh.symm

omit [Fintype α] in
private theorem minorSearch_exists [Finite α] (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
    (hd : (B.map (algebraMap W K)).rank = d) :
    ∃ n, (minorSearch (C := C) rows cols B d n).isSome = true := by
  classical
  obtain ⟨r, c, hdet⟩ := exists_minor B d hd
  have hn : ∃ n, WittVector.truncate n (B.submatrix r c).det ≠ 0 := by
    by_contra h
    apply hdet
    ext n
    have hz := not_exists.mp h (n + 1)
    have hh : ∀ i < n + 1, (B.submatrix r c).det.coeff i = 0 :=
      (WittVector.mem_ker_truncate (n + 1) _).mp (by simpa using not_not.mp hz)
    simpa using hh n (by omega)
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, List.find?_isSome.mpr ?_⟩
  exact ⟨(r, c), List.mem_product.mpr ⟨mem_orderedFunctions rows hr d r,
    mem_orderedFunctions cols hc d c⟩, by simpa using hn⟩

private def minorPrecision (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
    (hd : (B.map (algebraMap W K)).rank = d) : Nat :=
  Nat.find (minorSearch_exists rows cols B d hr hc hd)

private def selectedMinor (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
    (hd : (B.map (algebraMap W K)).rank = d) : (Fin d -> α) × (Fin d -> β) :=
  (minorSearch (C := C) rows cols B d (minorPrecision rows cols B d hr hc hd)).get
    (Nat.find_spec (minorSearch_exists rows cols B d hr hc hd))

private theorem selectedMinor_spec (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
    (hd : (B.map (algebraMap W K)).rank = d) :
    let n := minorPrecision rows cols B d hr hc hd
    let s := selectedMinor rows cols B d hr hc hd
    0 < n ∧ WittVector.truncate n (B.submatrix s.1 s.2).det ≠ 0 ∧
      ∀ (r : Fin d -> α) (c : Fin d -> β),
        WittVector.truncate (n - 1) (B.submatrix r c).det = 0 := by
  classical
  dsimp only
  let n := minorPrecision rows cols B d hr hc hd
  have hs : minorSearch (C := C) rows cols B d n =
      some (selectedMinor rows cols B d hr hc hd) := (Option.some_get _).symm
  have hdet : WittVector.truncate n (B.submatrix
      (selectedMinor rows cols B d hr hc hd).1
      (selectedMinor rows cols B d hr hc hd).2).det ≠ 0 :=
    by simpa using List.find?_some hs
  have hn : 0 < n := by
    by_contra h
    have hn : n = 0 := by omega
    exact hdet (by rw [hn]; exact zero_precision C _)
  refine ⟨hn, hdet, ?_⟩
  intro r c
  apply minorSearch_none rows cols B d (n - 1) hr hc _ r c
  have hh := Nat.find_min (minorSearch_exists rows cols B d hr hc hd)
    (show n - 1 < n by omega)
  exact Option.not_isSome_iff_eq_none.mp hh

end MinorSearch

theorem wittFactor_unit {y : WittVector C.p C.k} (e : Nat)
    (hy : WittVector.truncate e y = 0)
    (hy' : WittVector.truncate (e + 1) y ≠ 0) :
    ∃ u : Wˣ, y = (C.p : W) ^ e * u := by
  have hydiv : (C.p : W) ^ e ∣ y := by
    simpa only [map_zero, sub_zero] using (truncate_eq_iff_dvd C e y 0).mp
      (by simpa only [map_zero] using hy)
  obtain ⟨b, hb⟩ := hydiv
  have hb0 : b.coeff 0 ≠ 0 := by
    intro hz
    have hp : (C.p : W) ∣ b := by
      have ht : WittVector.truncate 1 b = 0 := by
        apply RingHom.mem_ker.mp
        rw [WittVector.mem_ker_truncate]
        intro i hi
        have he : i = 0 := by omega
        simpa only [he] using hz
      simpa only [pow_one, sub_zero] using (truncate_eq_iff_dvd C 1 b 0).mp
        (by simpa only [map_zero] using ht)
    obtain ⟨c, hc⟩ := hp
    apply hy'
    have he : y = (C.p : W) ^ (e + 1) * c := by rw [hb, hc, pow_succ, mul_assoc]
    exact (truncate_eq_iff_dvd C (e + 1) y 0).mpr (by simp [he])
  let u : Wˣ := WittVector.mkUnit (a := Units.mk0 _ hb0) rfl
  exact ⟨u, hb⟩

private theorem wittRatio_integral {x y : WittVector C.p C.k} (e : Nat)
    (hx : WittVector.truncate e x = 0) (hy : WittVector.truncate e y = 0)
    (hy' : WittVector.truncate (e + 1) y ≠ 0) :
    ∃ z : W, algebraMap W K z = algebraMap W K x / algebraMap W K y := by
  have hxdiv : (C.p : W) ^ e ∣ x := by
    simpa only [map_zero, sub_zero] using (truncate_eq_iff_dvd C e x 0).mp
      (by simpa only [map_zero] using hx)
  obtain ⟨a, ha⟩ := hxdiv
  obtain ⟨u, hu⟩ := wittFactor_unit e hy hy'
  refine ⟨a * (↑u⁻¹ : W), ?_⟩
  have hp : algebraMap W K ((C.p : W) ^ e) ≠ 0 :=
    by simpa only [map_zero] using
      (IsFractionRing.injective W K).ne (pow_ne_zero e (WittVector.p_nonzero _ _))
  rw [ha, hu, map_mul, map_mul, map_mul, map_units_inv,
    mul_div_mul_left _ _ hp, div_eq_mul_inv]

private def truncatedMultiple (e M : Nat) (x : WittVector C.p C.k)
    (hx : WittVector.truncate e x = 0) : {a : A C M // (C.p : A C M) ^ e ∣ a} :=
  ⟨WittVector.truncate M x, by
    have hxdiv : (C.p : W) ^ e ∣ x := by
      simpa only [sub_zero] using (truncate_eq_iff_dvd C e x 0).mp
        (by simpa only [map_zero] using hx)
    simpa only [map_pow, map_natCast] using (map_dvd (WittVector.truncate M) hxdiv)⟩

private def finiteDetRatio {e M : Nat} (h : e <= M)
    (x y : {a : A C M // (C.p : A C M) ^ e ∣ a}) : A C (M - e) :=
  dividePrimePower C h x * (unitInverse C (dividePrimePower C h y)).getD 0

private theorem finiteDetRatio_spec {e M : Nat} (h : e <= M)
    {x y : WittVector C.p C.k} (hx : WittVector.truncate e x = 0)
    (hy : WittVector.truncate e y = 0) (hy' : WittVector.truncate (e + 1) y ≠ 0)
    (z : W) (hz : algebraMap W K z = algebraMap W K x / algebraMap W K y) :
    finiteDetRatio (C := C) h (truncatedMultiple e M x hx) (truncatedMultiple e M y hy) =
      WittVector.truncate (M - e) z := by
  obtain ⟨u, hu⟩ := wittFactor_unit e hy hy'
  have hy0 : algebraMap W K y ≠ 0 := by
    apply (map_ne_zero_iff _ (IsFractionRing.injective W K)).mpr
    intro hzero
    exact hy' (by rw [hzero, map_zero])
  have he : x = z * y := by
    apply IsFractionRing.injective W K
    rw [map_mul, hz, div_mul_cancel₀ _ hy0]
  have hx' : x = (C.p : W) ^ e * (z * (u : W)) := by rw [he, hu]; ring
  have hn := dividePrimePower_spec C h (truncatedMultiple e M x hx) (z * (u : W))
    (by change WittVector.truncate M x = _; rw [hx'])
  have hd := dividePrimePower_spec C h (truncatedMultiple e M y hy) (u : W)
    (by change WittVector.truncate M y = _; rw [hu])
  obtain ⟨v, hv, hmul⟩ := unitInverse_spec C (WittVector.truncate (M - e) (u : W))
    (u.isUnit.map (WittVector.truncate (M - e)))
  rw [finiteDetRatio, hn, hd, hv, Option.getD_some, map_mul, mul_assoc, hmul, mul_one]

section SaturatedMatrix

variable {α β : Type} [Fintype α] [Fintype β]
    (B : Matrix α β (WittVector C.p C.k)) {d : Nat}
    (r : Fin d -> α) (c : Fin d -> β)

private def saturatedMatrix : Matrix α (Fin d) K :=
  (B.map (algebraMap W K)).submatrix id c *
    (((B.map (algebraMap W K)).submatrix r c).det⁻¹ •
      ((B.map (algebraMap W K)).submatrix r c).adjugate)

omit [Fintype α] [Fintype β] in
private theorem saturatedMatrix_eq : saturatedMatrix B r c =
    (B.map (algebraMap W K)).submatrix id c *
      ((B.map (algebraMap W K)).submatrix r c)⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

omit [Fintype α] [Fintype β] in
private theorem minor_map_det :
    ((B.map (algebraMap W K)).submatrix r c).det =
      algebraMap W K (B.submatrix r c).det := by
  exact ((algebraMap W K).map_det (B.submatrix r c)).symm

omit [Fintype α] [Fintype β] in
private theorem saturatedMatrix_rows (hdet : (B.submatrix r c).det ≠ 0) :
    (saturatedMatrix B r c).submatrix r id = 1 := by
  rw [saturatedMatrix_eq, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  change (B.map (algebraMap W K)).submatrix r c *
    ((B.map (algebraMap W K)).submatrix r c)⁻¹ = 1
  apply Matrix.mul_nonsing_inv
  rw [minor_map_det]
  exact isUnit_iff_ne_zero.mpr (by
    simpa only [map_zero] using (IsFractionRing.injective W K).ne hdet)

omit [Fintype α] in
private theorem saturatedMatrix_range_le :
    LinearMap.range (saturatedMatrix B r c).mulVecLin <=
      LinearMap.range (B.map (algebraMap W K)).mulVecLin := by
  rw [saturatedMatrix, Matrix.mulVecLin_mul]
  apply (LinearMap.range_comp_le_range _ _).trans
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨c j, rfl⟩

omit [Fintype α] [Fintype β] in
private theorem saturatedMatrix_rank (hdet : (B.submatrix r c).det ≠ 0) :
    (saturatedMatrix B r c).rank = d := by
  have hinj : Function.Injective (saturatedMatrix B r c).mulVecLin := by
    intro x y h
    have he := congrArg (fun z : α -> K => z ∘ r) h
    have hf (z : Fin d -> K) : ((saturatedMatrix B r c).mulVec z) ∘ r = z := by
      change ((saturatedMatrix B r c).submatrix r id).mulVec z = z
      rw [saturatedMatrix_rows B r c hdet, Matrix.one_mulVec]
    exact (hf x).symm.trans (he.trans (hf y))
  change Module.finrank K (LinearMap.range _) = d
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

omit [Fintype α] in
private theorem saturatedMatrix_range (hdet : (B.submatrix r c).det ≠ 0)
    (hd : (B.map (algebraMap W K)).rank = d) :
    LinearMap.range (saturatedMatrix B r c).mulVecLin =
      LinearMap.range (B.map (algebraMap W K)).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq (saturatedMatrix_range_le B r c)
  exact (saturatedMatrix_rank B r c hdet).trans hd.symm

omit [Fintype α] in
private theorem saturatedMatrix_retract (hdet : (B.submatrix r c).det ≠ 0)
    (hd : (B.map (algebraMap W K)).rank = d) (x : α -> K)
    (hx : x ∈ LinearMap.range (B.map (algebraMap W K)).mulVecLin) :
    (saturatedMatrix B r c).mulVec (x ∘ r) = x := by
  rw [← saturatedMatrix_range B r c hdet hd] at hx
  obtain ⟨y, rfl⟩ := hx
  change (saturatedMatrix B r c).mulVec (((saturatedMatrix B r c).mulVec y) ∘ r) = _
  have he : ((saturatedMatrix B r c).mulVec y) ∘ r = y := by
    change ((saturatedMatrix B r c).submatrix r id).mulVec y = y
    rw [saturatedMatrix_rows B r c hdet, Matrix.one_mulVec]
  rw [he]
  rfl

omit [Fintype α] [Fintype β] in
private theorem saturatedMatrix_entry (hdet : (B.submatrix r c).det ≠ 0)
    (i : α) (j : Fin d) :
    saturatedMatrix B r c i j =
      algebraMap W K (B.submatrix (Function.update r j i) c).det /
        algebraMap W K (B.submatrix r c).det := by
  classical
  let D := (B.map (algebraMap W K)).submatrix r c
  have hD : IsUnit D.det := by
    rw [minor_map_det]
    exact isUnit_iff_ne_zero.mpr (by
      simpa only [map_zero] using (IsFractionRing.injective W K).ne hdet)
  have he := congrFun (Matrix.det_smul_inv_vecMul_eq_cramer_transpose D
    (fun k => algebraMap W K (B i (c k))) hD) j
  rw [Matrix.cramer_transpose_apply] at he
  have hrow : D.updateRow j (fun k => algebraMap W K (B i (c k))) =
      (B.submatrix (Function.update r j i) c).map (algebraMap W K) := by
    ext k l
    by_cases hk : k = j <;> simp [D, Matrix.updateRow_apply, hk]
  rw [hrow] at he
  have hmap := (algebraMap W K).map_det (B.submatrix (Function.update r j i) c)
  simp only [RingHom.mapMatrix_apply] at hmap
  rw [← hmap] at he
  rw [Matrix.inv_def, Ring.inverse_eq_inv] at he
  change D.det * saturatedMatrix B r c i j = _ at he
  rw [minor_map_det B r c] at he
  apply (eq_div_iff (by simpa only [map_zero] using
    (IsFractionRing.injective W K).ne hdet)).mpr
  exact (mul_comm _ _).trans he

omit [Fintype α] [Fintype β] in
private theorem saturatedMatrix_integral (e : Nat)
    (hz : ∀ (r' : Fin d -> α) (c' : Fin d -> β),
      WittVector.truncate e (B.submatrix r' c').det = 0)
    (hn : WittVector.truncate (e + 1) (B.submatrix r c).det ≠ 0)
    (i : α) (j : Fin d) : ∃ a : W, algebraMap W K a = saturatedMatrix B r c i j := by
  have hdet : (B.submatrix r c).det ≠ 0 := by
    intro h
    exact hn (by rw [h, map_zero])
  rw [saturatedMatrix_entry B r c hdet]
  exact wittRatio_integral e (hz _ _) (hz _ _) hn

end SaturatedMatrix

private def compactRowOrder : List (ComputedToricIndex I) := Finset.univ.sort (· <= ·)

private def compactColumnOrder : List (CompactInteriorIndex I) :=
  (List.finRange I.N).flatMap fun j =>
    (List.finRange (interiorMonomials I (j.val + 1)).length).map (Sigma.mk j)

private theorem compactRowOrder_complete (i : ComputedToricIndex I) :
    i ∈ compactRowOrder I := by simp [compactRowOrder]

private theorem compactColumnOrder_complete (i : CompactInteriorIndex I) :
    i ∈ compactColumnOrder I := by
  rcases i with ⟨j, k⟩
  exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr ⟨k, by simp, rfl⟩⟩

variable (hcheck : toricRankCheck I = true) (hcomp : ToricFilteredComparison I)

private theorem compactCoordinates_class (x : ComputedToricIndex I -> K) :
    (computedToricCohomologyBasis I hcheck hcomp).equivFun (toricCoordinateClass I x) = x := by
  ext i
  exact DFunLike.congr_fun (toricCoordinateClass_coordinates I hcheck hcomp x) i

include hcheck hcomp in
private theorem compactCoordinateClass_injective : Function.Injective (toricCoordinateClass I) := by
  intro x y h
  have he := congrArg (computedToricCohomologyBasis I hcheck hcomp).equivFun h
  simpa only [compactCoordinates_class] using he

variable (hint : CompactInteriorComparison I)

include hcheck hcomp hint in
private theorem compactInteriorColumns_rank :
    ((compactInteriorColumns I).map (algebraMap W K)).rank = compactRank I := by
  let A := ((compactInteriorColumns I).map (algebraMap W K)).mulVecLin
  have he := (Submodule.equivMapOfInjective (toricCoordinateClass I)
    (compactCoordinateClass_injective I hcheck hcomp) (LinearMap.range A)).finrank_eq
  have hr : (LinearMap.range A).map (toricCoordinateClass I) = compactInteriorSpace I := by
    rw [← LinearMap.range_comp]
    exact hint.bounded.symm
  rw [hr, hint.dimension] at he
  exact he

/-- The first nonzero residue of a maximal minor fixes its valuation and indices. -/
def compactMinorPrecision : Nat :=
  minorPrecision (compactRowOrder I) (compactColumnOrder I) (compactInteriorColumns I)
    (compactRank I) (compactRowOrder_complete I) (compactColumnOrder_complete I)
    (compactInteriorColumns_rank I hcheck hcomp hint)

def compactMinorIndices : (Fin (compactRank I) -> ComputedToricIndex I) ×
    (Fin (compactRank I) -> CompactInteriorIndex I) :=
  selectedMinor (compactRowOrder I) (compactColumnOrder I) (compactInteriorColumns I)
    (compactRank I) (compactRowOrder_complete I) (compactColumnOrder_complete I)
    (compactInteriorColumns_rank I hcheck hcomp hint)

/-- This cost belongs to evaluating the saturation matrix, separately from extraction. -/
def compactMinorExponent : Nat := compactMinorPrecision I hcheck hcomp hint - 1

private theorem compactMinor_spec :
    let n := compactMinorPrecision I hcheck hcomp hint
    let s := compactMinorIndices I hcheck hcomp hint
    0 < n ∧ WittVector.truncate n ((compactInteriorColumns I).submatrix s.1 s.2).det ≠ 0 ∧
      ∀ (r : Fin (compactRank I) -> ComputedToricIndex I)
        (c : Fin (compactRank I) -> CompactInteriorIndex I),
        WittVector.truncate (n - 1) ((compactInteriorColumns I).submatrix r c).det = 0 :=
  selectedMinor_spec (compactRowOrder I) (compactColumnOrder I) (compactInteriorColumns I)
    (compactRank I) (compactRowOrder_complete I) (compactColumnOrder_complete I)
    (compactInteriorColumns_rank I hcheck hcomp hint)

private theorem compactMinor_det_ne_zero :
    ((compactInteriorColumns I).submatrix (compactMinorIndices I hcheck hcomp hint).1
      (compactMinorIndices I hcheck hcomp hint).2).det ≠ 0 := by
  intro h
  exact (compactMinor_spec I hcheck hcomp hint).2.1 (by rw [h, map_zero])

theorem compactMinor_certificate :
    WittVector.truncate (compactMinorExponent I hcheck hcomp hint + 1)
      ((compactInteriorColumns I).submatrix (compactMinorIndices I hcheck hcomp hint).1
        (compactMinorIndices I hcheck hcomp hint).2).det ≠ 0 ∧
      ∀ (r : Fin (compactRank I) -> ComputedToricIndex I)
        (c : Fin (compactRank I) -> CompactInteriorIndex I),
        WittVector.truncate (compactMinorExponent I hcheck hcomp hint)
          ((compactInteriorColumns I).submatrix r c).det = 0 := by
  have hs := compactMinor_spec I hcheck hcomp hint
  constructor
  · intro hz
    have hc := (WittVector.mem_ker_truncate _ _).mp hz
    apply hs.2.1
    apply RingHom.mem_ker.mp
    rw [WittVector.mem_ker_truncate]
    intro i hi
    apply hc i
    change i < compactMinorPrecision I hcheck hcomp hint - 1 + 1
    omega
  · exact hs.2.2

/-- Its selected rows form the identity; its columns are an integral basis of S. -/
def compactExtractionMatrix : Matrix (ComputedToricIndex I) (Fin (compactRank I)) K :=
  saturatedMatrix (compactInteriorColumns I) (compactMinorIndices I hcheck hcomp hint).1
    (compactMinorIndices I hcheck hcomp hint).2

theorem compactExtractionMatrix_rows :
    (compactExtractionMatrix I hcheck hcomp hint).submatrix
      (compactMinorIndices I hcheck hcomp hint).1 id = 1 :=
  saturatedMatrix_rows _ _ _ (compactMinor_det_ne_zero I hcheck hcomp hint)

theorem compactExtractionMatrix_integral (i : ComputedToricIndex I) (j : Fin (compactRank I)) :
    ∃ a : W, algebraMap W K a = compactExtractionMatrix I hcheck hcomp hint i j := by
  have hs := compactMinor_spec I hcheck hcomp hint
  apply saturatedMatrix_integral _ _ _ (compactMinorPrecision I hcheck hcomp hint - 1) hs.2.2
  have he : compactMinorPrecision I hcheck hcomp hint - 1 + 1 =
      compactMinorPrecision I hcheck hcomp hint := by omega
  rw [he]
  exact hs.2.1

/-- Divide both determinants by p^delta, then invert the unit denominator by finite search. -/
def compactFiniteExtractionMatrix (M : Nat) (h : compactMinorExponent I hcheck hcomp hint <= M) :
    Matrix (ComputedToricIndex I) (Fin (compactRank I))
      (A C (M - compactMinorExponent I hcheck hcomp hint)) :=
  fun i j => finiteDetRatio (C := C) h
    (truncatedMultiple _ M ((compactInteriorColumns I).submatrix
      (Function.update (compactMinorIndices I hcheck hcomp hint).1 j i)
      (compactMinorIndices I hcheck hcomp hint).2).det
      ((compactMinor_certificate I hcheck hcomp hint).2 _ _))
    (truncatedMultiple _ M ((compactInteriorColumns I).submatrix
      (compactMinorIndices I hcheck hcomp hint).1 (compactMinorIndices I hcheck hcomp hint).2).det
      ((compactMinor_certificate I hcheck hcomp hint).2 _ _))

theorem compactFiniteExtractionMatrix_spec (M : Nat)
    (h : compactMinorExponent I hcheck hcomp hint <= M)
    (i : ComputedToricIndex I) (j : Fin (compactRank I))
    (z : W) (hz : algebraMap W K z = compactExtractionMatrix I hcheck hcomp hint i j) :
    compactFiniteExtractionMatrix I hcheck hcomp hint M h i j =
      WittVector.truncate (M - compactMinorExponent I hcheck hcomp hint) z := by
  apply finiteDetRatio_spec h _ _ (compactMinor_certificate I hcheck hcomp hint).1 z
  rw [hz]
  exact saturatedMatrix_entry _ _ _ (compactMinor_det_ne_zero I hcheck hcomp hint) i j

private theorem compactMatrix_class_mem (x : Fin (compactRank I) -> K) :
    toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec x) ∈
      compactInteriorSpace I := by
  rw [hint.bounded]
  have hx := saturatedMatrix_range_le (compactInteriorColumns I)
    (compactMinorIndices I hcheck hcomp hint).1 (compactMinorIndices I hcheck hcomp hint).2
    (show (compactExtractionMatrix I hcheck hcomp hint).mulVec x ∈
      LinearMap.range (compactExtractionMatrix I hcheck hcomp hint).mulVecLin from ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, congrArg (toricCoordinateClass I) hy⟩

/-- Retraction onto V uses the computed open coordinates and the selected rows. -/
def compactExtraction : H →ₗ[K] compactInteriorSpace I :=
  ((toricCoordinateClass I).comp
    ((compactExtractionMatrix I hcheck hcomp hint).mulVecLin.comp
      ((LinearMap.pi fun j => LinearMap.proj ((compactMinorIndices I hcheck hcomp hint).1 j)).comp
        (computedToricCohomologyBasis I hcheck hcomp).equivFun.toLinearMap))).codRestrict _
    (fun _ => compactMatrix_class_mem I hcheck hcomp hint _)

theorem compactExtraction_identity (x : compactInteriorSpace I) :
    compactExtraction I hcheck hcomp hint x.val = x := by
  apply Subtype.ext
  have hx := hint.bounded.le x.property
  obtain ⟨y, hy⟩ := hx
  have hc : (computedToricCohomologyBasis I hcheck hcomp).equivFun x.val =
      ((compactInteriorColumns I).map (algebraMap W K)).mulVec y := by
    rw [← hy]
    exact compactCoordinates_class I hcheck hcomp _
  change toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec
    ((computedToricCohomologyBasis I hcheck hcomp).equivFun x.val ∘
      (compactMinorIndices I hcheck hcomp hint).1)) = x.val
  rw [hc]
  exact (congrArg (toricCoordinateClass I) (saturatedMatrix_retract _ _ _
    (compactMinor_det_ne_zero I hcheck hcomp hint)
    (compactInteriorColumns_rank I hcheck hcomp hint)
    (((compactInteriorColumns I).map (algebraMap W K)).mulVec y) ⟨y, rfl⟩)).trans hy

def compactSynthesis : (Fin (compactRank I) -> K) →ₗ[K] compactInteriorSpace I :=
  ((toricCoordinateClass I).comp
    (compactExtractionMatrix I hcheck hcomp hint).mulVecLin).codRestrict _
      (compactMatrix_class_mem I hcheck hcomp hint)

def compactIntegralSynthesis : (Fin (compactRank I) -> W) →ₗ[W] compactInteriorSpace I :=
  (compactSynthesis I hcheck hcomp hint).restrictScalars W |>.comp
    (LinearMap.pi fun j => (Algebra.linearMap W K).comp (LinearMap.proj j))

/-- The integral span of the constructed columns in the actual interior space. -/
def compactLattice : Submodule W (compactInteriorSpace I) :=
  LinearMap.range (compactIntegralSynthesis I hcheck hcomp hint)

private theorem compactClass_mem_open (x : ComputedToricIndex I -> W) :
    toricCoordinateClass I (fun i => algebraMap W K (x i)) ∈ toricOpenLattice I := by
  apply (Submodule.mem_span_range_iff_exists_fun W).mpr
  exact ⟨x, by simp [toricCoordinateClass, algebraMap_smul]⟩

private theorem compactCoordinates_integral (x : H) (hx : x ∈ toricOpenLattice I) :
    ∃ y : ComputedToricIndex I -> W,
      (computedToricCohomologyBasis I hcheck hcomp).equivFun x =
        fun i => algebraMap W K (y i) := by
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun W).mp hx
  have he : toricCoordinateClass I (fun i => algebraMap W K (y i)) = x := by
    simpa [toricCoordinateClass, algebraMap_smul] using hy
  refine ⟨y, ?_⟩
  rw [← he, compactCoordinates_class]

private theorem compactExtraction_mem (x : H) (hx : x ∈ toricOpenLattice I) :
    compactExtraction I hcheck hcomp hint x ∈ compactLattice I hcheck hcomp hint := by
  obtain ⟨y, hy⟩ := compactCoordinates_integral I hcheck hcomp x hx
  refine ⟨y ∘ (compactMinorIndices I hcheck hcomp hint).1, ?_⟩
  apply Subtype.ext
  change toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec
    (fun j => algebraMap W K (y ((compactMinorIndices I hcheck hcomp hint).1 j)))) =
    toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec
      ((computedToricCohomologyBasis I hcheck hcomp).equivFun x ∘
        (compactMinorIndices I hcheck hcomp hint).1))
  rw [hy]
  rfl

private theorem compactLattice_mem_open (x : compactInteriorSpace I)
    (hx : x ∈ compactLattice I hcheck hcomp hint) : x.val ∈ toricOpenLattice I := by
  classical
  obtain ⟨z, rfl⟩ := hx
  have hentries : ∀ i, ∃ a : W, algebraMap W K a =
      (compactExtractionMatrix I hcheck hcomp hint).mulVec
        (fun j => algebraMap W K (z j)) i := by
    intro i
    choose a ha using compactExtractionMatrix_integral I hcheck hcomp hint i
    refine ⟨∑ j, a j * z j, ?_⟩
    simp only [map_sum, map_mul, ha, Matrix.mulVec, dotProduct]
  choose a ha using hentries
  change toricCoordinateClass I ((compactExtractionMatrix I hcheck hcomp hint).mulVec
    (fun j => algebraMap W K (z j))) ∈ toricOpenLattice I
  rw [← funext ha]
  exact compactClass_mem_open I a

/-- The constructed integral columns span exactly L intersect V. -/
theorem compactLattice_eq_intersection : compactLattice I hcheck hcomp hint =
    (toricOpenLattice I).comap ((compactInteriorSpace I).subtype.restrictScalars W) := by
  ext x
  constructor
  · exact compactLattice_mem_open I hcheck hcomp hint x
  · intro hx
    rw [← compactExtraction_identity I hcheck hcomp hint x]
    exact compactExtraction_mem I hcheck hcomp hint x.val hx

/-- Both extraction and the chosen lattice comparison lose zero digits. -/
def compactExtractionExponent : Nat := 0

theorem compactExtraction_bound :
    (∀ x ∈ toricOpenLattice I,
      (C.p : K) ^ compactExtractionExponent • compactExtraction I hcheck hcomp hint x ∈
        compactLattice I hcheck hcomp hint) ∧
      ∀ x : compactInteriorSpace I, compactExtraction I hcheck hcomp hint x.val = x := by
  constructor
  · intro x hx
    simpa only [compactExtractionExponent, pow_zero, one_smul] using
      compactExtraction_mem I hcheck hcomp hint x hx
  · exact compactExtraction_identity I hcheck hcomp hint

theorem compactLatticeComparison (x : H) (hx : x ∈ toricOpenLattice I)
    (hV : x ∈ compactInteriorSpace I) :
    (C.p : W) ^ compactExtractionExponent • (⟨x, hV⟩ : compactInteriorSpace I) ∈
      compactLattice I hcheck hcomp hint := by
  rw [compactLattice_eq_intersection]
  change (C.p : W) ^ compactExtractionExponent • x ∈ toricOpenLattice I
  simpa only [compactExtractionExponent, pow_zero, one_smul] using hx

/-- An open clearing exponent also clears an interior class in the constructed lattice. -/
theorem compactLattice_clears (e : Nat) (x : H) (hV : x ∈ compactInteriorSpace I)
    (hx : (C.p : W) ^ e • x ∈ toricOpenLattice I) :
    (C.p : W) ^ e • (⟨x, hV⟩ : compactInteriorSpace I) ∈ compactLattice I hcheck hcomp hint := by
  let LV := (compactLattice I hcheck hcomp hint).map
    ((compactInteriorSpace I).subtype.restrictScalars W)
  have hc : ∀ y ∈ toricOpenLattice I, y ∈ compactInteriorSpace I -> (C.p : W) ^ 0 • y ∈ LV := by
    intro y hy hVy
    apply Submodule.mem_map.mpr
    refine ⟨⟨y, hVy⟩, ?_, by simp⟩
    simpa only [compactExtractionExponent, pow_zero, one_smul] using
      compactLatticeComparison I hcheck hcomp hint y hy hVy
  have he := Submodule.pow_smul_mem_of_lattice_comparison (toricOpenLattice I) LV
    (compactInteriorSpace I) C.p e 0 hc x hV hx
  obtain ⟨z, hz, hez⟩ := he
  have hz' : z = (C.p : W) ^ e • (⟨x, hV⟩ : compactInteriorSpace I) := by
    apply Subtype.ext
    change z.val = (C.p : W) ^ e • x
    change z.val = (C.p : W) ^ (e + 0) • x at hez
    simpa only [add_zero] using hez
  exact hz' ▸ hz

/-- Retraction carries an ambient rounding error of order e into p^e S. -/
theorem compactExtraction_error (e : Nat) (x y : H)
    (hxy : x - y ∈ Projective.FrobeniusColumn.powerLattice (toricOpenLattice I) C.p e) :
    compactExtraction I hcheck hcomp hint x - compactExtraction I hcheck hcomp hint y ∈
      Projective.FrobeniusColumn.powerLattice (compactLattice I hcheck hcomp hint) C.p e := by
  obtain ⟨z, hz, he⟩ := hxy
  refine ⟨compactExtraction I hcheck hcomp hint z,
    compactExtraction_mem I hcheck hcomp hint z hz, ?_⟩
  have hh := congrArg (compactExtraction I hcheck hcomp hint) he
  simpa only [map_sub, LinearMap.map_smul_of_tower] using hh

local instance (T : ToricOutputContract I) : Module W (CompactPrimitiveCohomology I T) :=
  Module.compHom _ (algebraMap W K)

local instance (T : ToricOutputContract I) : IsScalarTower W K (CompactPrimitiveCohomology I T) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The lattice on primitive compact cohomology uses the actual residue map. -/
def compactResidueLattice (T : ToricOutputContract I) :
    Submodule W (CompactPrimitiveCohomology I T) :=
  (compactLattice I hcheck hcomp hint).map ((compactResidueEquiv I T).toLinearMap.restrictScalars W)

def compactResidueExtraction (T : ToricOutputContract I) : H →ₗ[K] CompactPrimitiveCohomology I T :=
  (compactResidueEquiv I T).toLinearMap.comp (compactExtraction I hcheck hcomp hint)

theorem compactResidueExtraction_identity (T : ToricOutputContract I)
    (x : compactInteriorSpace I) :
    compactResidueExtraction I hcheck hcomp hint T x.val = compactResidueEquiv I T x := by
  change compactResidueEquiv I T (compactExtraction I hcheck hcomp hint x.val) = _
  rw [compactExtraction_identity]

theorem compactResidueExtraction_bound (T : ToricOutputContract I)
    (x : H) (hx : x ∈ toricOpenLattice I) :
    compactResidueExtraction I hcheck hcomp hint T x ∈
      compactResidueLattice I hcheck hcomp hint T :=
  Submodule.mem_map.mpr ⟨compactExtraction I hcheck hcomp hint x,
    compactExtraction_mem I hcheck hcomp hint x hx, rfl⟩

end Projective.VerifiedAlgorithm
