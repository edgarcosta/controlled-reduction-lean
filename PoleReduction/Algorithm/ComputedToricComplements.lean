import PoleReduction.Algorithm.ToricRankCheck
import PoleReduction.Algorithm.LaurentCoefficientMatrices
import PoleReduction.DifferentialForms.KoszulHilbertFunction
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Projection

/-!
# Selected Laurent numerators and supported division

The residue pivots select coefficient-one Laurent numerators and give an exact
integral decomposition in every positive degree. Division coefficients lie in
the preceding Newton window. Finite splitting matrices reduce the same exact
integral matrices.

At degree one, the selected numerators complement the multiples of the equation.
The residue rank check proves exactness over both field fibers and gives the
same Hilbert count. The selected integral generators are therefore independent
modulo all relation columns. Full row rank in degree N+1 makes the terminal
remainder zero. The cited regularity and vanishing prove completeness of the check.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Matrix
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

private theorem toricKoszulIndex_top_empty (k : Nat) :
    IsEmpty (ToricKoszulIndex I k (I.N + 2)) := by
  refine ⟨fun x => ?_⟩
  have h := Finset.card_le_univ x.1.val
  rw [x.1.property.1, Fintype.card_fin] at h
  omega

private theorem koszul_hilbert_of_exact {K : Type} [Field K]
    (f : AddMonoidAlgebra K (Fin I.N -> Int)) (k : Nat)
    (hex : ∀ q, Function.Exact (toricKoszulDifferential I f k (q + 1)).mulVecLin
      (toricKoszulDifferential I f k q).mulVecLin) :
    (Module.finrank K ((ToricKoszulIndex I k 0 -> K) ⧸
      LinearMap.range (toricRelationMatrix I f k).mulVecLin) : Int) =
        ∑ q ∈ Finset.range (I.N + 2), (-1 : Int) ^ q *
          (Fintype.card (ToricKoszulIndex I k q) : Int) := by
  let a (q : Nat) := Fintype.card (ToricKoszulIndex I k q)
  let b (q : Nat) := Module.finrank K
    (LinearMap.range (toricKoszulDifferential I f k q).mulVecLin)
  apply Projective.Koszul.alternating_sum_dimensions a b _ (I.N + 1)
  · have h := (LinearMap.range (toricRelationMatrix I f k).mulVecLin).finrank_quotient_add_finrank
    have ha : a 0 = (laurentMonomials I k).length := by
      dsimp only [a]
      rw [Fintype.card_eq_nat_card]
      exact Nat.card_fin _
    rw [ha]
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    convert h.symm using 1
    rfl
  · intro q
    have h := (toricKoszulDifferential I f k q).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.exact_iff.mp (hex q), Module.finrank_pi] at h
    exact h.symm
  · have := toricKoszulIndex_top_empty I k
    have hz : Module.finrank K (ToricKoszulIndex I k (I.N + 2) -> K) = 0 := by
      simp only [Module.finrank_pi, Fintype.card_eq_zero]
    exact Nat.eq_zero_of_le_zero (hz ▸
      (toricKoszulDifferential I f k (I.N + 1)).mulVecLin.finrank_range_le)

private theorem toricLift_supported :
    SupportedIn (newtonPolytope I.equation) 1 (toricLift I) := by
  rw [<- (toricLift_newton I).1]
  exact supportedIn_newtonPolytope _

private theorem relationQuotient_free_of_field_dimension {m n : Nat}
    (D : Matrix (Fin m) (Fin n) (WittVector C.p C.k))
    (hdim : Module.finrank (FractionRing (WittVector C.p C.k))
      ((Fin m -> FractionRing (WittVector C.p C.k)) ⧸
        LinearMap.range (D.map (algebraMap (WittVector C.p C.k)
          (FractionRing (WittVector C.p C.k)))).mulVecLin) =
          m - (D.map WittVector.constantCoeff).rank) :
    Module.Free (WittVector C.p C.k) (RelationQuotient C D) ∧
      Module.finrank (WittVector C.p C.k) (RelationQuotient C D) =
        m - (D.map WittVector.constantCoeff).rank := by
  classical
  let W := WittVector C.p C.k
  let F := FractionRing W
  let phi := algebraMap W F
  let DF := D.map phi
  let B := (complementColumns C D).map phi
  let Q := (computedQuotientCoordinates C D).map phi
  let S := (computedRelationCoefficients C D).map phi
  let J := LinearMap.range DF.mulVecLin
  let L : (ComplementRows C D -> F) →ₗ[F] ((Fin m -> F) ⧸ J) :=
    J.mkQ.comp B.mulVecLin
  have hdec : DF * S + B * Q = 1 := by
    simpa only [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_mul] using
      congrArg phi.mapMatrix (computedDecomposition C D)
  have hsurj : Function.Surjective L := by
    intro z
    obtain ⟨x, rfl⟩ := J.mkQ_surjective z
    refine ⟨Q.mulVec x, ?_⟩
    have h := congrArg (fun T : Matrix (Fin m) (Fin m) F => T.mulVec x) hdec
    rw [Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have hzero : J.mkQ (DF.mulVec (S.mulVec x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    have he := congrArg J.mkQ h
    simpa only [L, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      map_add, hzero, zero_add] using he
  have hinj : Function.Injective L := by
    apply (OrzechProperty.bijective_of_surjective_of_finrank_le L hsurj ?_).1
    rw [Module.finrank_pi, complementRows_card]
    exact hdim.ge
  have hint : Function.Injective (complementQuotientMap C D) := by
    apply (complementQuotientMap C D).ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have hxzero : complementQuotientMap C D x = 0 := hx
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hxzero
    have hL : L (phi ∘ x) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero J).mpr
      refine ⟨phi ∘ v, ?_⟩
      change DF.mulVec (phi ∘ v) = B.mulVec (phi ∘ x)
      funext i
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec]
      exact congrArg (fun z => phi (z i)) hv
    have hfx : phi ∘ x = 0 := hinj (hL.trans (map_zero L).symm)
    funext i
    apply IsFractionRing.injective W F
    simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hfx i
  let e := LinearEquiv.ofBijective (complementQuotientMap C D)
    ⟨hint, complementQuotientMap_surjective C D⟩
  refine ⟨Module.Free.of_equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_pi, complementRows_card]

/-- A passing check gives the Hilbert count by Euler cancellation. -/
theorem toricKoszul_hilbert (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 <= k) (hkN : k <= I.N + 1) :
    (Module.finrank C.k ((ToricKoszulIndex I k 0 -> C.k) ⧸
      LinearMap.range (toricRelationMatrix I I.equation k).mulVecLin) : Int) =
        ∑ q ∈ Finset.range (I.N + 2), (-1 : Int) ^ q *
          (Fintype.card (ToricKoszulIndex I k q) : Int) :=
  koszul_hilbert_of_exact I I.equation k (toricRankCheck_exact I hcheck k hk hkN)

/-- The checked residue complex and its lift have equal quotient dimensions. -/
theorem toricRelationQuotient_field_finrank (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 <= k) (hkN : k <= I.N + 1) :
    Module.finrank (FractionRing (WittVector C.p C.k))
      ((Fin (laurentMonomials I k).length -> FractionRing (WittVector C.p C.k)) ⧸
        LinearMap.range (toricRelationMatrix I (AddMonoidAlgebra.mapRingHom _
          (algebraMap (WittVector C.p C.k) (FractionRing (WittVector C.p C.k)))
            (toricLift I)) k).mulVecLin) =
    Module.finrank C.k ((Fin (laurentMonomials I k).length -> C.k) ⧸
      LinearMap.range (toricRelationMatrix I I.equation k).mulVecLin) :=
  Int.ofNat.inj ((koszul_hilbert_of_exact I _ k
    (toricRankCheck_exact_fraction I hcheck k hk hkN)).trans
      (toricKoszul_hilbert I hcheck k hk hkN).symm)

/-- A passing rank check proves integral freeness and the residue rank. -/
theorem toricRelationQuotient_free_finrank
    (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 <= k) (hkN : k <= I.N + 1) :
    Module.Free (WittVector C.p C.k)
      (RelationQuotient C (toricRelationMatrix I (toricLift I) k)) ∧
      Module.finrank (WittVector C.p C.k)
        (RelationQuotient C (toricRelationMatrix I (toricLift I) k)) =
          (laurentMonomials I k).length -
            ((toricRelationMatrix I (toricLift I) k).map WittVector.constantCoeff).rank := by
  apply relationQuotient_free_of_field_dimension
  have hdim := toricRelationQuotient_field_finrank I hcheck k hk hkN
  rw [toricRelationMatrix_map] at hdim
  rw [hdim, Submodule.finrank_quotient, Module.finrank_pi, Fintype.card_fin]
  have hmap := toricRelationMatrix_map I WittVector.constantCoeff (toricLift I) k
  rw [toricLift_residue] at hmap
  rw [← hmap]
  rfl

/-- The relation columns span a submodule of the actual supported numerators. -/
def toricRelationSpace {R : Type} [CommRing R]
    (f : AddMonoidAlgebra R (Fin I.N -> Int)) (k : Nat) :
    Submodule R (supportedNumeratorSpace I R k) :=
  (LinearMap.range (toricRelationMatrix I f k).mulVecLin).map
    (supportedCoordinates I R k).toLinearMap

/-- In higher degrees the relation space is exactly f*P_(k-1) plus the
logarithmic derivative multiples with coefficients in P_(k-1). -/
theorem mem_toricRelationSpace_iff {R : Type} [CommRing R]
    (f : AddMonoidAlgebra R (Fin I.N -> Int))
    (hf : SupportedIn (newtonPolytope I.equation) 1 f)
    (k : Nat) (hk : 2 <= k) (b : supportedNumeratorSpace I R k) :
    b ∈ toricRelationSpace I f k ↔
      ∃ g : Option (Fin I.N) -> supportedNumeratorSpace I R (k - 1),
        b.val = f * (g none).val + ∑ i, (g (some i)).val * logDeriv i f := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => supportedSynthesis I R (k - 1)
      (fun j => c (toricGeneratorColumnIndex I k (i, j))), ?_⟩
    change (supportedSynthesis I R k ((toricRelationMatrix I f k).mulVec c)).val = _
    have h := toricRelationMatrix_apply I f hf k (by omega) c
    simpa only [laurentGeneratorNumerator, show k ≠ 1 by omega, ite_false] using h
  · rintro ⟨g, hg⟩
    let c := fun j => (supportedCoordinates I R (k - 1)).symm
      (g ((toricGeneratorColumnIndex I k).symm j).1)
        ((toricGeneratorColumnIndex I k).symm j).2
    refine ⟨_, ⟨c, rfl⟩, ?_⟩
    apply Subtype.ext
    change (supportedSynthesis I R k ((toricRelationMatrix I f k).mulVec c)).val = b.val
    have h := toricRelationMatrix_apply I f hf k (by omega) c
    have hc (i) : supportedSynthesis I R (k - 1)
        (fun j => c (toricGeneratorColumnIndex I k (i, j))) = g i := by
      change supportedCoordinates I R (k - 1)
        (fun j => (supportedCoordinates I R (k - 1)).symm
          (g ((toricGeneratorColumnIndex I k).symm
            (toricGeneratorColumnIndex I k (i, j))).1)
          ((toricGeneratorColumnIndex I k).symm
            (toricGeneratorColumnIndex I k (i, j))).2) = _
      simp only [Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    simpa only [laurentGeneratorNumerator, show k ≠ 1 by omega, ite_false, hc] using hg.symm

abbrev ToricComplementRows (k : Nat) :=
  ComplementRows C (toricRelationMatrix I (toricLift I) k)

/-- The span of the unused coordinate columns, in the actual Laurent space. -/
def computedToricComplements (k : Nat) :
    Submodule (WittVector C.p C.k) (supportedNumeratorSpace I (WittVector C.p C.k) k) :=
  (computedIntegralComplement C (toricRelationMatrix I (toricLift I) k)).map
    (supportedCoordinates I (WittVector C.p C.k) k).toLinearMap

def computedToricComplementColumns (k : Nat) :
    (ToricComplementRows I k -> WittVector C.p C.k) →ₗ[WittVector C.p C.k]
      supportedNumeratorSpace I (WittVector C.p C.k) k :=
  (supportedCoordinates I (WittVector C.p C.k) k).toLinearMap.comp
    (complementColumns C (toricRelationMatrix I (toricLift I) k)).mulVecLin

def computedToricRemainderCoordinates (k : Nat)
    (b : supportedNumeratorSpace I (WittVector C.p C.k) k) :
    ToricComplementRows I k -> WittVector C.p C.k :=
  (computedQuotientCoordinates C (toricRelationMatrix I (toricLift I) k)).mulVec
    ((supportedCoordinates I (WittVector C.p C.k) k).symm b)

def computedToricRemainder (k : Nat)
    (b : supportedNumeratorSpace I (WittVector C.p C.k) k) :
    computedToricComplements I k :=
  ⟨computedToricComplementColumns I k (computedToricRemainderCoordinates I k b),
    ⟨_, ⟨_, rfl⟩, rfl⟩⟩

/-- All division coefficients are explicit finite sums in the preceding window. -/
def computedToricDivisionCoefficients (k : Nat)
    (b : supportedNumeratorSpace I (WittVector C.p C.k) k) :
    Option (Fin I.N) -> supportedNumeratorSpace I (WittVector C.p C.k) (k - 1) :=
  fun i => supportedSynthesis I (WittVector C.p C.k) (k - 1) (fun j =>
    (computedRelationCoefficients C (toricRelationMatrix I (toricLift I) k)).mulVec
      ((supportedCoordinates I (WittVector C.p C.k) k).symm b)
      (toricGeneratorColumnIndex I k (i, j)))

theorem computedToricDivisionCoefficients_supported (k : Nat)
    (b : supportedNumeratorSpace I (WittVector C.p C.k) k) (i : Option (Fin I.N)) :
    SupportedIn (newtonPolytope I.equation) (k - 1)
      (computedToricDivisionCoefficients I k b i).val :=
  (computedToricDivisionCoefficients I k b i).property

/-- The selected columns give an exact decomposition, including at degree one. -/
theorem computedToricDecomposition (k : Nat) (hk : 1 <= k)
    (b : supportedNumeratorSpace I (WittVector C.p C.k) k) :
    b.val = (computedToricRemainder I k b).val.val +
      toricLift I * (computedToricDivisionCoefficients I k b none).val +
        if k = 1 then 0 else ∑ i,
          (computedToricDivisionCoefficients I k b (some i)).val * logDeriv i (toricLift I) := by
  let D := toricRelationMatrix I (toricLift I) k
  let x := (supportedCoordinates I (WittVector C.p C.k) k).symm b
  have h := congrArg (fun v => (supportedCoordinates I (WittVector C.p C.k) k v).val)
    (computedDecomposition_apply C D x)
  change (supportedSynthesis I (WittVector C.p C.k) k
      (D.mulVec ((computedRelationCoefficients C D).mulVec x) +
        (complementColumns C D).mulVec ((computedQuotientCoordinates C D).mulVec x))).val = _ at h
  rw [show supportedSynthesis I (WittVector C.p C.k) k =
      supportedCoordinates I (WittVector C.p C.k) k from rfl, map_add,
    Submodule.coe_add] at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [show (supportedCoordinates I (WittVector C.p C.k) k
      (D.mulVec ((computedRelationCoefficients C D).mulVec x))).val =
        laurentGeneratorNumerator I (toricLift I) k (fun j =>
          (computedRelationCoefficients C D).mulVec x (toricGeneratorColumnIndex I k j)) from
    toricRelationMatrix_apply I _ (toricLift_supported I) k hk _] at h
  change _ + (computedToricRemainder I k b).val.val = b.val at h
  dsimp only [laurentGeneratorNumerator] at h
  change b.val = (computedToricRemainder I k b).val.val +
    toricLift I * _ + _
  rw [<- h]
  exact (add_comm _ _).trans (add_assoc _ _ _).symm

private theorem supportedNumerator_zero_eq_smul {R : Type} [CommRing R]
    (g : supportedNumeratorSpace I R 0) : g.val = g.val.coeff 0 • 1 := by
  classical
  ext u
  by_cases hu : u = 0
  · subst u
    simp
  · have hz : g.val.coeff u = 0 := by
      by_contra h
      have hm := (laurentMonomials_complete I 0 u).mpr
        (g.property (Finsupp.mem_support_iff.mpr h))
      exact hu (by simpa only [laurentMonomials_zero, List.mem_singleton] using hm)
    simp [AddMonoidAlgebra.one_def, hz, hu]

/-- The degree-one decomposition separates the multiple of the equation. -/
theorem computedToricDecomposition_degree_one
    (b : supportedNumeratorSpace I (WittVector C.p C.k) 1) :
    b.val = (computedToricRemainder I 1 b).val.val +
      (computedToricDivisionCoefficients I 1 b none).val.coeff 0 • toricLift I := by
  have h := computedToricDecomposition I 1 (by decide) b
  simp only [ite_true, add_zero] at h
  rw [supportedNumerator_zero_eq_smul I (computedToricDivisionCoefficients I 1 b none)] at h
  simpa using h

private theorem toricRelationMatrix_one_column
    (row : Fin (laurentMonomials I 1).length)
    (c : Fin ((I.N + 1) * (laurentMonomials I 0).length)) :
    toricRelationMatrix I (toricLift I) 1 row c =
      if ((toricGeneratorColumnIndex I 1).symm c).1 = none then
        (toricLift I).coeff ((laurentMonomials I 1).get row) else 0 := by
  have hz (j : Fin (laurentMonomials I 0).length) :
      (laurentMonomials I 0).get j = 0 := by
    have hm := List.get_mem (laurentMonomials I 0) j
    simpa only [laurentMonomials_zero, List.mem_singleton] using hm
  dsimp only [toricRelationMatrix, Matrix.submatrix_apply, Function.id_def,
    laurentGeneratorMatrix]
  rw [hz]
  cases hb : ((toricGeneratorColumnIndex I 1).symm c).1 <;>
    simp [laurentGenerator, <- AddMonoidAlgebra.one_def]

private theorem equation_ne_zero : I.equation ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top Real
    (Fin I.N -> Real) (Fin I.N -> Real) I.full_dimensional
  simp [h, newtonPolytope] at hx

private theorem toricRelationMatrix_one_residue_ne_zero :
    (toricRelationMatrix I (toricLift I) 1).map WittVector.constantCoeff ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr
    (show I.equation.coeff ≠ 0 from fun hz => equation_ne_zero I (by ext; simp [hz]))
  obtain ⟨row, hrow⟩ := List.mem_iff_get.mp ((laurentMonomials_complete I 1 v).mpr
    (supportedIn_newtonPolytope I.equation v hv))
  let j : Fin (laurentMonomials I 0).length := ⟨0, by rw [laurentMonomials_zero]; simp⟩
  have he := congrFun (congrFun h row) (toricGeneratorColumnIndex I 1 (none, j))
  simp only [Matrix.map_apply, Matrix.zero_apply, toricRelationMatrix_one_column,
    Equiv.symm_apply_apply, ite_true, hrow] at he
  have hr := congrArg (fun g => g.coeff v) (toricLift_residue I)
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at hr
  exact (Finsupp.mem_support_iff.mp hv) (hr.symm.trans he)

private theorem toricRemainderCoordinates_equation :
    (computedQuotientCoordinates C (toricRelationMatrix I (toricLift I) 1)).mulVec
      ((supportedCoordinates I (WittVector C.p C.k) 1).symm
        ⟨toricLift I, toricLift_supported I⟩) = 0 := by
  classical
  let D := toricRelationMatrix I (toricLift I) 1
  let M := D.map WittVector.constantCoeff
  let s := residueElimination C D
  have hs := orderedElimination_spec C M
  have hp : ∃ r c, s.pivot r = some c := by
    by_contra h
    have hn (r) : s.pivot r = none := by
      cases hr : s.pivot r
      · rfl
      · exact False.elim (h ⟨r, _, hr⟩)
    have hz : s.transform * M = 0 := by
      ext r c
      exact hs.2.2.2.2.2.2 r (hn r) c
    have he := hs.2.2.1
    rw [show (orderedElimination C M).transform * M = 0 from hz, Matrix.mul_zero] at he
    exact toricRelationMatrix_one_residue_ne_zero I he.symm
  obtain ⟨r, c, hc⟩ := hp
  have hcol : ((toricGeneratorColumnIndex I 1).symm c).1 = none := by
    by_contra hn
    have hz (j) : integralCompletion C D j r = 0 := by
      simp only [integralCompletion, show (residueElimination C D).pivot r = some c from hc]
      exact (toricRelationMatrix_one_column I j c).trans (ite_eq_right hn)
    have he := congrFun (congrFun (integralCompletion_inverse C D).2 r) r
    simp [Matrix.mul_apply, hz] at he
  have he (j) : integralCompletion C D j r = (toricLift I).coeff
      ((laurentMonomials I 1).get j) := by
    simp only [integralCompletion, show (residueElimination C D).pivot r = some c from hc]
    exact (toricRelationMatrix_one_column I j c).trans (ite_eq_left hcol)
  funext i
  have hir : i.val ≠ r := by
    intro hir
    have hi := i.property
    rw [hir, hc] at hi
    cases hi
  have hi := congrFun (congrFun (integralCompletion_inverse C D).2 i.val) r
  change ∑ j, integralCompletionInverse C D i.val j * integralCompletion C D j r = _ at hi
  simpa [computedQuotientCoordinates, Matrix.mulVec, dotProduct, he, Matrix.one_apply, hir]
    using hi

/-- At degree one, the selected numerators complement the multiples of the equation. -/
theorem computedToricComplements_degree_one :
    IsCompl (computedToricComplements I 1)
      (Submodule.span (WittVector C.p C.k)
        {(⟨toricLift I, toricLift_supported I⟩ :
          supportedNumeratorSpace I (WittVector C.p C.k) 1)}) := by
  classical
  let Q := (computedQuotientCoordinates C (toricRelationMatrix I (toricLift I) 1)).mulVecLin.comp
    (supportedCoordinates I (WittVector C.p C.k) 1).symm.toLinearMap
  have hQ (v : ToricComplementRows I 1 -> WittVector C.p C.k) :
      Q (computedToricComplementColumns I 1 v) = v := by
    change (computedQuotientCoordinates C _).mulVec
      ((supportedCoordinates I (WittVector C.p C.k) 1).symm
        (supportedCoordinates I (WittVector C.p C.k) 1
          ((complementColumns C _).mulVec v))) = v
    rw [LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec,
      computedCoordinates_columns, Matrix.one_mulVec]
  refine ⟨Submodule.disjoint_def.mpr ?_, ?_⟩
  · intro b hb hf
    obtain ⟨x, ⟨v, rfl⟩, rfl⟩ := hb
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
    have hz := congrArg Q ha
    rw [map_smul, show Q ⟨toricLift I, toricLift_supported I⟩ = 0 from
      toricRemainderCoordinates_equation I, smul_zero] at hz
    have hv : v = 0 := (hQ v).symm.trans hz.symm
    change computedToricComplementColumns I 1 v = 0
    rw [hv, map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro b _
    let a := (computedToricDivisionCoefficients I 1 b none).val.coeff 0
    let f : supportedNumeratorSpace I (WittVector C.p C.k) 1 :=
      ⟨toricLift I, toricLift_supported I⟩
    have hf : a • f ∈ Submodule.span (WittVector C.p C.k) {f} :=
      Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
    refine Submodule.mem_sup.mpr ⟨(computedToricRemainder I 1 b).val,
      (computedToricRemainder I 1 b).property,
      a • f, hf, ?_⟩
    apply Subtype.ext
    exact (computedToricDecomposition_degree_one I b).symm

theorem computedToricComplement_free (k : Nat) :
    Module.Free (WittVector C.p C.k) (computedToricComplements I k) := by
  let e := (computedComplementEquiv C (toricRelationMatrix I (toricLift I) k)).trans
    ((supportedCoordinates I (WittVector C.p C.k) k).submoduleMap
      (computedIntegralComplement C (toricRelationMatrix I (toricLift I) k)))
  exact Module.Free.of_equiv e

theorem computedToricComplement_finite (k : Nat) :
    Module.Finite (WittVector C.p C.k) (computedToricComplements I k) := by
  let e := (computedComplementEquiv C (toricRelationMatrix I (toricLift I) k)).trans
    ((supportedCoordinates I (WittVector C.p C.k) k).submoduleMap
      (computedIntegralComplement C (toricRelationMatrix I (toricLift I) k)))
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- The selected higher-degree numerators complement all supported relations. -/
theorem computedToricComplements_higher_degree
    (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 <= k) (hkN : k <= I.N + 1) :
    IsCompl (computedToricComplements I k) (toricRelationSpace I (toricLift I) k) := by
  let D := toricRelationMatrix I (toricLift I) k
  obtain ⟨hfree, hrank⟩ := toricRelationQuotient_free_finrank I hcheck k hk hkN
  let _ := hfree
  have hbij := (computedIntegralComplement_spec C D hrank).2.2
  apply Submodule.isCompl_map (supportedCoordinates I (WittVector C.p C.k) k)
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro x hx hd
    have hz : (LinearMap.range D.mulVecLin).mkQ x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hd
    have he : (⟨x, hx⟩ : computedIntegralComplement C D) = 0 := by
      apply hbij.1
      change (LinearMap.range D.mulVecLin).mkQ x =
        (LinearMap.range D.mulVecLin).mkQ 0
      simpa only [map_zero] using hz
    exact congrArg Subtype.val he
  · apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr
      ⟨(complementColumns C D).mulVec ((computedQuotientCoordinates C D).mulVec x),
        ⟨_, rfl⟩,
        D.mulVec ((computedRelationCoefficients C D).mulVec x), ⟨_, rfl⟩, ?_⟩
    exact (add_comm _ _).trans (computedDecomposition_apply C D x)

/-- The actual supported Laurent quotient is free of the computed residue rank. -/
theorem toricSupportedQuotient_free_finrank
    (hcheck : toricRankCheck I = true)
    (k : Nat) (hk : 2 <= k) (hkN : k <= I.N + 1) :
    Module.Free (WittVector C.p C.k)
      (supportedNumeratorSpace I (WittVector C.p C.k) k ⧸
        toricRelationSpace I (toricLift I) k) ∧
      Module.finrank (WittVector C.p C.k)
        (supportedNumeratorSpace I (WittVector C.p C.k) k ⧸
          toricRelationSpace I (toricLift I) k) =
            (laurentMonomials I k).length -
              ((toricRelationMatrix I (toricLift I) k).map WittVector.constantCoeff).rank := by
  let e := (toricRelationSpace I (toricLift I) k).quotientEquivOfIsCompl
    (computedToricComplements I k)
    (computedToricComplements_higher_degree I hcheck k hk hkN).symm
  let eC := (computedComplementEquiv C (toricRelationMatrix I (toricLift I) k)).trans
    ((supportedCoordinates I (WittVector C.p C.k) k).submoduleMap
      (computedIntegralComplement C (toricRelationMatrix I (toricLift I) k)))
  let _ := computedToricComplement_free I k
  refine ⟨Module.Free.of_equiv e.symm, ?_⟩
  rw [e.finrank_eq, computedToricComplements, ← eC.finrank_eq,
    Module.finrank_pi, complementRows_card]

/-- Degree one splits off R*f; degrees 2 through N+1 split off every supported
multiple of f and its logarithmic derivatives, as in mem_toricRelationSpace_iff. -/
theorem computedToricComplements_spec
    (hcheck : toricRankCheck I = true) :
    IsCompl (computedToricComplements I 1)
      (Submodule.span (WittVector C.p C.k)
        {(⟨toricLift I, toricLift_supported I⟩ :
          supportedNumeratorSpace I (WittVector C.p C.k) 1)}) ∧
      ∀ k : Nat, 2 <= k -> k <= I.N + 1 ->
        IsCompl (computedToricComplements I k) (toricRelationSpace I (toricLift I) k) :=
  ⟨computedToricComplements_degree_one I,
    computedToricComplements_higher_degree I hcheck⟩

/-- Finite division and remainder matrices use the same selected minor. -/
def computedToricSplitting (k M : Nat) :=
  computedSplitting C (toricRelationMatrix I (toricLift I) k) M

theorem computedToricSplitting_eq_truncate (k M : Nat) :
    computedToricSplitting I k M =
      ((computedRelationCoefficients C (toricRelationMatrix I (toricLift I) k)).map
        (WittVector.truncate M),
       (computedQuotientCoordinates C (toricRelationMatrix I (toricLift I) k)).map
        (WittVector.truncate M)) :=
  computedSplitting_eq_truncate C _ M

/-- Decomposition and recovery on selected columns hold at every precision. -/
theorem computedToricSplitting_identities (k M : Nat) :
    let D := toricRelationMatrix I (toricLift I) k
    let S := computedToricSplitting I k M
    let B := (complementColumns C D).map (WittVector.truncate M)
    D.map (WittVector.truncate M) * S.1 + B * S.2 = 1 ∧ S.2 * B = 1 := by
  dsimp only
  rw [computedToricSplitting_eq_truncate]
  constructor
  · have h := congrArg (WittVector.truncate (p := C.p) (R := C.k) M).mapMatrix
      (computedDecomposition C (toricRelationMatrix I (toricLift I) k))
    simpa only [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_mul] using h
  · simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using
      congrArg (Matrix.map · (WittVector.truncate (p := C.p) (R := C.k) M))
        (computedCoordinates_columns C (toricRelationMatrix I (toricLift I) k))

theorem computedToricSplitting_transition (k : Nat) {j M : Nat} (h : j <= M) :
    ((computedToricSplitting I k M).1.map (TruncatedWittVector.truncate h),
      (computedToricSplitting I k M).2.map (TruncatedWittVector.truncate h)) =
        computedToricSplitting I k j :=
  computedSplitting_transition C _ h

/-- Supplied terminal relation-space surjectivity over the residue field.
Batyrev, Theorem 4.0.8(vii), public Habilitation p. 81, proves the complex
vanishing above N; CHK, Section 3, p. 225, records the lifted version.
The residue-field statement remains an explicit completeness hypothesis. -/
def ToricMacaulayVanishing : Prop :=
  ∀ b : supportedNumeratorSpace I C.k (I.N + 1),
    ∃ g : Option (Fin I.N) -> supportedNumeratorSpace I C.k I.N,
      b.val = I.equation * (g none).val + ∑ i, (g (some i)).val * logDeriv i I.equation

private theorem terminalRelation_surjective (hmac : ToricMacaulayVanishing I) :
    Function.Surjective
      (toricRelationMatrix I I.equation (I.N + 1)).mulVecLin := by
  intro x
  obtain ⟨g, hg⟩ := hmac (supportedCoordinates I C.k (I.N + 1) x)
  let c := fun j => (supportedCoordinates I C.k I.N).symm
    (g ((toricGeneratorColumnIndex I (I.N + 1)).symm j).1)
      ((toricGeneratorColumnIndex I (I.N + 1)).symm j).2
  refine ⟨c, ?_⟩
  apply (supportedCoordinates I C.k (I.N + 1)).injective
  apply Subtype.ext
  change (supportedSynthesis I C.k (I.N + 1)
    ((toricRelationMatrix I I.equation (I.N + 1)).mulVec c)).val = _
  rw [toricRelationMatrix_apply I I.equation (supportedIn_newtonPolytope _) _ (by omega)]
  have hc (i) : supportedSynthesis I C.k (I.N + 1 - 1)
      (fun j => c (toricGeneratorColumnIndex I (I.N + 1) (i, j))) = g i := by
    change supportedCoordinates I C.k I.N
      (fun j => (supportedCoordinates I C.k I.N).symm
        (g ((toricGeneratorColumnIndex I (I.N + 1)).symm
          (toricGeneratorColumnIndex I (I.N + 1) (i, j))).1)
        ((toricGeneratorColumnIndex I (I.N + 1)).symm
          (toricGeneratorColumnIndex I (I.N + 1) (i, j))).2) = _
    simp only [Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hdim := I.dimension_pos
  simp only [laurentGeneratorNumerator, show I.N + 1 ≠ 1 by omega,
    ite_false, hc]
  exact hg.symm

private theorem terminalRows_isEmpty (hcheck : toricRankCheck I = true) :
    IsEmpty (ToricComplementRows I (I.N + 1)) := by
  have hD := toricRelationMatrix_map I WittVector.constantCoeff (toricLift I) (I.N + 1)
  rw [toricLift_residue] at hD
  apply Fintype.card_eq_zero_iff.mp
  rw [complementRows_card, ← hD, ((toricRankCheck_iff I).mp hcheck).2, Nat.sub_self]

/-- A passing check gives zero terminal remainder and a finite right inverse. -/
theorem computedToricTerminalRemainder_zero (hcheck : toricRankCheck I = true) :
    computedToricComplements I (I.N + 1) = ⊥ ∧
      ∀ M : Nat,
        let D := toricRelationMatrix I (toricLift I) (I.N + 1)
        let S := computedToricSplitting I (I.N + 1) M
        D.map (WittVector.truncate M) * S.1 = 1 ∧
          S = ((computedRelationCoefficients C D).map (WittVector.truncate M),
            (computedQuotientCoordinates C D).map (WittVector.truncate M)) := by
  have : IsEmpty (ToricComplementRows I (I.N + 1)) := terminalRows_isEmpty I hcheck
  constructor
  · apply bot_unique
    rintro b ⟨x, ⟨v, rfl⟩, rfl⟩
    change supportedCoordinates I (WittVector C.p C.k) (I.N + 1)
      ((complementColumns C (toricRelationMatrix I (toricLift I) (I.N + 1))).mulVec v) = 0
    rw [show v = 0 from Subsingleton.elim _ _, Matrix.mulVec_zero, map_zero]
  · intro M
    have h := (computedToricSplitting_identities I (I.N + 1) M).1
    have hz : (complementColumns C (toricRelationMatrix I (toricLift I) (I.N + 1))).map
        (WittVector.truncate M) = 0 := by
      ext row col
      exact isEmptyElim col
    refine ⟨?_, computedToricSplitting_eq_truncate I (I.N + 1) M⟩
    simpa only [hz, Matrix.zero_mul, add_zero] using h

/-- Return finite splitting matrices only after all residue rank checks pass. -/
def checkedToricSplitting (k M : Nat) :=
  if toricRankCheck I then some (computedToricSplitting I k M) else none

theorem checkedToricSplitting_eq_some_iff (k M : Nat) (S) :
    checkedToricSplitting I k M = some S ↔
      toricRankCheck I = true ∧ computedToricSplitting I k M = S := by
  simp [checkedToricSplitting]

theorem checkedToricSplitting_isSome_iff (k M : Nat) :
    (checkedToricSplitting I k M).isSome = true ↔ toricRankCheck I = true := by
  simp [checkedToricSplitting]

theorem checkedToricSplitting_eq_none_iff (k M : Nat) :
    checkedToricSplitting I k M = none ↔ toricRankCheck I = false := by
  simp [checkedToricSplitting]

/-- The cited regularity and terminal vanishing ensure the finite check passes. -/
theorem toricRankCheck_complete (hres : ToricKoszulExactness I I.equation)
    (hmac : ToricMacaulayVanishing I) : toricRankCheck I = true := by
  apply (toricRankCheck_iff I).mpr
  constructor
  · intro k hk hkN q _
    exact (matrix_exact_iff_rank_add _ _
      (toricKoszulDifferential_mul I _ (supportedIn_newtonPolytope _) k q)).mp
        (hres k hk hkN q)
  · rw [Matrix.rank, LinearMap.range_eq_top.mpr (terminalRelation_surjective I hmac),
      finrank_top, Module.finrank_pi, Fintype.card_fin]

theorem checkedToricSplitting_complete (hres : ToricKoszulExactness I I.equation)
    (hmac : ToricMacaulayVanishing I) (k M : Nat) :
    (checkedToricSplitting I k M).isSome = true :=
  (checkedToricSplitting_isSome_iff I k M).mpr (toricRankCheck_complete I hres hmac)

end Projective.VerifiedAlgorithm
