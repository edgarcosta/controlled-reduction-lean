import PoleReduction.Algorithm.ComputedToricComplements
import PoleReduction.Algorithm.ToricMonomialDecomposition
import PoleReduction.Toric.TorusControlledPrecision
import PoleReduction.Projective.WittCharacteristicZero
import Mathlib.Data.List.NodupEquivFin

/-!
# Finite Laurent reduction matrices

The degree-N+1 splitting supplies the CHK component maps. Macaulay vanishing
makes their remainder zero. The stored matrix keeps the integer pole multiplier;
coefficient truncation precedes any division by that multiplier.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
attribute [local instance 100] Projective.DifferentialForms.formsScalarModule
  Projective.DifferentialForms.formsScalarTower Projective.DifferentialForms.formsTower

namespace Projective.VerifiedAlgorithm

open Projective.Toric Projective.ToricChart Projective.DifferentialForms
open scoped BigOperators

variable {C : CoefficientInput} (I : ToricInput C)

abbrev ToricWindow (m : Nat) := (laurentMonomials I m).toFinset

/-- The ordered list supplies both directions of the coordinate indexing. -/
def toricWindowIndex (m : Nat) :
    Fin (laurentMonomials I m).length ≃ ToricWindow I m :=
  ((laurentMonomials_nodup I m).getEquiv _).trans
    (Equiv.subtypeEquivProp (by funext u; simp [ToricWindow]))

@[simp] theorem toricWindowIndex_val (m : Nat)
    (j : Fin (laurentMonomials I m).length) :
    (toricWindowIndex I m j).val = (laurentMonomials I m).get j := rfl

variable {R : Type} [CommRing R]

set_option maxHeartbeats 800000 in
-- Elaborating the component maps unfolds the terminal support indices.
/-- A block of the computed right inverse, in the CHK support coordinates. -/
def toricSplittingComponent
    (S : Matrix (Fin ((I.N + 1) * (laurentMonomials I I.N).length))
      (Fin (laurentMonomials I (I.N + 1)).length) R)
    (a : Option (Fin I.N)) :
    (ToricWindow I (I.N + 1) -> R) →ₗ[R] (ToricWindow I I.N -> R) where
  toFun h u := S.mulVec (fun j => h (toricWindowIndex I (I.N + 1) j))
    (toricGeneratorColumnIndex I (I.N + 1)
      (a, Fin.cast (by simp) ((toricWindowIndex I I.N).symm u)))
  map_add' h g := by ext u; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' r h := by ext u; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

def exactToricSplittingComponent (a : Option (Fin I.N)) :=
  toricSplittingComponent I
    (computedRelationCoefficients C (toricRelationMatrix I (toricLift I) (I.N + 1))) a

def finiteToricSplittingComponent (M : Nat) (a : Option (Fin I.N)) :=
  toricSplittingComponent I (computedToricSplitting I (I.N + 1) M).1 a

private theorem laurent_window (m : Nat) (h : ToricWindow I m -> R) :
    AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
      (supportedSynthesis I R m (fun j => h (toricWindowIndex I m j))).val := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro u
  by_cases hu : u ∈ ToricWindow I m
  · let v : ToricWindow I m := ⟨u, hu⟩
    obtain ⟨j, hj⟩ := (toricWindowIndex I m).surjective v
    have he : (laurentMonomials I m).get j = u := congrArg Subtype.val hj
    rw [← he]
    change CHK.laurent h (toricWindowIndex I m j).val = _
    rw [CHK.laurent_at]
    exact (supportedSynthesis_coeff I R m
      (fun j => h (toricWindowIndex I m j)) j).symm
  · have hz : (supportedSynthesis I R m
        (fun j => h (toricWindowIndex I m j))).val.coeff u = 0 := by
      by_contra hne
      exact hu ((List.mem_toFinset).mpr ((laurentMonomials_complete I m u).mpr
        ((supportedSynthesis I R m _).property (Finsupp.mem_support_iff.mpr hne))))
    have hu' : u ∉ laurentMonomials I m := by simpa [ToricWindow] using hu
    simp [CHK.laurent, ToricWindow, hu', hz]

/-- The computed terminal splitting has no remainder on any supported input. -/
theorem exactToricSplittingComponent_spec (hcheck : toricRankCheck I = true)
    (h : ToricWindow I (I.N + 1) -> WittVector C.p C.k) :
    AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
      AddMonoidAlgebra.ofCoeff (CHK.laurent (exactToricSplittingComponent I none h)) *
        toricLift I + ∑ i,
          AddMonoidAlgebra.ofCoeff
            (CHK.laurent (exactToricSplittingComponent I (some i) h)) *
              logDeriv i (toricLift I) := by
  let b := supportedSynthesis I (WittVector C.p C.k) (I.N + 1)
    (fun j => h (toricWindowIndex I (I.N + 1) j))
  have hz : (computedToricRemainder I (I.N + 1) b).val = 0 := by
    exact (Submodule.mem_bot (R := WittVector C.p C.k)).mp
      ((computedToricTerminalRemainder_zero I hcheck).1 ▸
        (computedToricRemainder I (I.N + 1) b).property)
  have hcoeff (a : Option (Fin I.N)) :
      AddMonoidAlgebra.ofCoeff (CHK.laurent (exactToricSplittingComponent I a h)) =
        (computedToricDivisionCoefficients I (I.N + 1) b a).val := by
    rw [laurent_window]
    change (supportedCoordinates I (WittVector C.p C.k) I.N
      (fun j => exactToricSplittingComponent I a h (toricWindowIndex I I.N j))).val = _
    unfold computedToricDivisionCoefficients
    change (supportedSynthesis I (WittVector C.p C.k) I.N _).val = _
    congr 2
    funext j
    change _ = (computedRelationCoefficients C _).mulVec
      ((supportedCoordinates I (WittVector C.p C.k) (I.N + 1)).symm
        (supportedCoordinates I (WittVector C.p C.k) (I.N + 1)
          (fun j => h (toricWindowIndex I (I.N + 1) j)))) _
    rw [LinearEquiv.symm_apply_apply]
    simp only [exactToricSplittingComponent, toricSplittingComponent,
      LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Fin.cast_eq_self]
  rw [laurent_window, hcoeff]
  simp_rw [hcoeff]
  have he := computedToricDecomposition I (I.N + 1) (by omega) b
  have hn := I.dimension_pos
  simpa only [hz, ZeroMemClass.coe_zero, zero_add,
    show I.N + 1 ≠ 1 by omega, ite_false, mul_comm] using he

/-- The exact stored rows retain the pole index as an integral multiplier. -/
def exactToricReductionMap (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) :
    Matrix (Fin (laurentMonomials I I.N).length)
      (Fin (laurentMonomials I I.N).length) (WittVector C.p C.k) :=
  fun i j => CHK.storedRow (k : WittVector C.p C.k) w v (normalMonomialDecomposition_fits I hv)
    (exactToricSplittingComponent I none)
    (fun a => exactToricSplittingComponent I (some a))
    (toricWindowIndex I I.N i) (Pi.single (toricWindowIndex I I.N j) 1)

/-- The finite stored matrix uses the same ordered splitting modulo p^M. -/
def finiteToricReductionMap (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (M : Nat) :
    Matrix (Fin (laurentMonomials I I.N).length)
      (Fin (laurentMonomials I I.N).length) (A C M) :=
  fun i j => CHK.storedRow (k : A C M) w v (normalMonomialDecomposition_fits I hv)
    (finiteToricSplittingComponent I M none)
    (fun a => finiteToricSplittingComponent I M (some a))
    (toricWindowIndex I I.N i) (Pi.single (toricWindowIndex I I.N j) 1)

theorem toricSplittingComponent_map {S : Type} [CommRing S] (phi : R →+* S)
    (B : Matrix (Fin ((I.N + 1) * (laurentMonomials I I.N).length))
      (Fin (laurentMonomials I (I.N + 1)).length) R)
    (a : Option (Fin I.N)) (h : ToricWindow I (I.N + 1) -> R) :
    toricSplittingComponent I (B.map phi) a (fun u => phi (h u)) =
      fun u => phi (toricSplittingComponent I B a h u) := by
  funext u
  exact (RingHom.map_mulVec phi B
    (fun j => h (toricWindowIndex I (I.N + 1) j)) _).symm

theorem finiteToricSplittingComponent_truncate (M : Nat) (a : Option (Fin I.N))
    (h : ToricWindow I (I.N + 1) -> WittVector C.p C.k) :
    finiteToricSplittingComponent I M a (fun u => WittVector.truncate M (h u)) =
      fun u => WittVector.truncate M (exactToricSplittingComponent I a h u) := by
  unfold finiteToricSplittingComponent
  rw [computedToricSplitting_eq_truncate]
  exact toricSplittingComponent_map I _ _ a h

private theorem laurent_window_map {S : Type} [CommRing S] (phi : R →+* S)
    (m : Nat) (h : ToricWindow I m -> R) :
    AddMonoidAlgebra.mapRingHom _ phi (AddMonoidAlgebra.ofCoeff (CHK.laurent h)) =
      AddMonoidAlgebra.ofCoeff (CHK.laurent (fun u => phi (h u))) := by
  ext u
  simp only [AddMonoidAlgebra.coeff_mapRingHom,
    CHK.laurent, Finsupp.onFinset_apply]
  split <;> simp

/-- The full splitting equation holds for every finite input, also modulo p^0. -/
theorem finiteToricSplittingComponent_spec (hcheck : toricRankCheck I = true)
    (M : Nat) (h : ToricWindow I (I.N + 1) -> A C M) :
    let f := AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I)
    AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
      AddMonoidAlgebra.ofCoeff (CHK.laurent (finiteToricSplittingComponent I M none h)) *
        f + ∑ i,
          AddMonoidAlgebra.ofCoeff
            (CHK.laurent (finiteToricSplittingComponent I M (some i) h)) * logDeriv i f := by
  let lift := fun u => representative C (h u)
  have he := congrArg (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M))
    (exactToricSplittingComponent_spec I hcheck lift)
  have hc (a : Option (Fin I.N)) := finiteToricSplittingComponent_truncate I M a lift
  simp only [lift, representative_spec] at hc
  have hd (i : Fin I.N) :
      AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (logDeriv i (toricLift I)) =
        logDeriv i (AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I)) := by
    ext u
    simp [logDeriv, CHKToricRow.weighted]
  simpa only [map_add, map_mul, map_sum, laurent_window_map, lift,
    representative_spec, ← hc, hd] using he

private theorem storedRow_map {S : Type} [CommRing S] (phi : R →+* S)
    (k : R) (w v : Fin I.N -> Int) (hv : v ∈ laurentMonomials I 1)
    (B : Matrix (Fin ((I.N + 1) * (laurentMonomials I I.N).length))
      (Fin (laurentMonomials I (I.N + 1)).length) R)
    (u : ToricWindow I I.N) (g : ToricWindow I I.N -> R) :
    CHK.storedRow (phi k) w v (normalMonomialDecomposition_fits I hv)
        (toricSplittingComponent I (B.map phi) none)
        (fun a => toricSplittingComponent I (B.map phi) (some a)) u
        (fun z => phi (g z)) =
      phi (CHK.storedRow k w v (normalMonomialDecomposition_fits I hv)
        (toricSplittingComponent I B none)
        (fun a => toricSplittingComponent I B (some a)) u g) := by
  have hs : CHK.shiftInto _ _ v (normalMonomialDecomposition_fits I hv) (fun z => phi (g z)) =
      fun z => phi (CHK.shiftInto _ _ v (normalMonomialDecomposition_fits I hv) g z) := by
    funext z
    simp only [CHK.shiftInto, LinearMap.coe_mk, AddHom.coe_mk]
    split <;> simp
  simp only [CHK.storedRow, LinearMap.coe_mk, AddHom.coe_mk, CHK.numerator_coeff,
    CHK.component, LinearMap.comp_apply, hs, toricSplittingComponent_map,
    map_add, map_mul, map_sum, map_intCast]

/-- Truncation commutes with every stored entry, including at precision zero. -/
theorem finiteToricReductionMap_truncate (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (M : Nat) :
    finiteToricReductionMap I k w v hv M =
      (exactToricReductionMap I k w v hv).map (WittVector.truncate M) := by
  funext i j
  unfold finiteToricReductionMap finiteToricSplittingComponent
  rw [computedToricSplitting_eq_truncate]
  have hs : (Pi.single (toricWindowIndex I I.N j) (1 : A C M)) =
      fun u => WittVector.truncate M
        ((Pi.single (toricWindowIndex I I.N j) 1 :
          ToricWindow I I.N -> WittVector C.p C.k) u) := by
    funext u
    by_cases hu : u = toricWindowIndex I I.N j <;> simp [hu]
  rw [hs]
  simpa only [map_natCast, exactToricReductionMap, exactToricSplittingComponent,
    Matrix.map_apply] using
    storedRow_map I (WittVector.truncate M) (k : WittVector C.p C.k) w v hv
      (computedRelationCoefficients C (toricRelationMatrix I (toricLift I) (I.N + 1)))
      (toricWindowIndex I I.N i)
      (Pi.single (toricWindowIndex I I.N j) (1 : WittVector C.p C.k))

/-- The ordered matrix acts by the literal stored numerator coefficients. -/
theorem exactToricReductionMap_apply (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (g : ToricWindow I I.N -> WittVector C.p C.k)
    (i : Fin (laurentMonomials I I.N).length) :
    (exactToricReductionMap I k w v hv).mulVec
        (fun j => g (toricWindowIndex I I.N j)) i =
      CHK.numerator (k : WittVector C.p C.k) w v (normalMonomialDecomposition_fits I hv)
        (exactToricSplittingComponent I none)
        (fun a => exactToricSplittingComponent I (some a)) g
        (toricWindowIndex I I.N i) := by
  rw [show CHK.numerator _ _ _ _ _ _ g (toricWindowIndex I I.N i) =
      CHK.storedRow (k : WittVector C.p C.k) w v (normalMonomialDecomposition_fits I hv)
        (exactToricSplittingComponent I none)
        (fun a => exactToricSplittingComponent I (some a)) (toricWindowIndex I I.N i) g
      from rfl, CHK.row_as_sum]
  exact Fintype.sum_equiv (toricWindowIndex I I.N) _ _ (fun j => rfl)

theorem finiteToricReductionMap_apply (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (M : Nat)
    (g : ToricWindow I I.N -> WittVector C.p C.k)
    (i : Fin (laurentMonomials I I.N).length) :
    (finiteToricReductionMap I k w v hv M).mulVec
        (fun j => WittVector.truncate M (g (toricWindowIndex I I.N j))) i =
      WittVector.truncate M
        (CHK.numerator (k : WittVector C.p C.k) w v (normalMonomialDecomposition_fits I hv)
          (exactToricSplittingComponent I none)
          (fun a => exactToricSplittingComponent I (some a)) g
          (toricWindowIndex I I.N i)) := by
  rw [finiteToricReductionMap_truncate]
  rw [← exactToricReductionMap_apply I k w v hv g i]
  exact (RingHom.map_mulVec (WittVector.truncate M) _ _ i).symm

/-- The stored output remains in the fixed degree-N numerator window. -/
theorem toricStoredNumerator_supported (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (g : ToricWindow I I.N -> WittVector C.p C.k) :
    SupportedIn (newtonPolytope I.equation) I.N
      (AddMonoidAlgebra.ofCoeff (CHK.numerator (k : WittVector C.p C.k) w v
        (normalMonomialDecomposition_fits I hv) (exactToricSplittingComponent I none)
        (fun a => exactToricSplittingComponent I (some a)) g)) := by
  intro u hu
  apply (laurentMonomials_complete I I.N u).mp
  by_contra hn
  have hz : CHK.numerator (k : WittVector C.p C.k) w v
      (normalMonomialDecomposition_fits I hv) (exactToricSplittingComponent I none)
      (fun a => exactToricSplittingComponent I (some a)) g u = 0 := by
    simp [CHK.numerator, CHKToricRow.weighted, CHK.laurent, ToricWindow, hn]
  exact (Finsupp.mem_support_iff.mp hu) hz

/-- Synthesis of the exact matrix output recovers the whole stored Laurent numerator. -/
theorem exactToricReductionMap_numerator (k : Nat) (w v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (g : ToricWindow I I.N -> WittVector C.p C.k) :
    (supportedSynthesis I (WittVector C.p C.k) I.N
      ((exactToricReductionMap I k w v hv).mulVec
        (fun j => g (toricWindowIndex I I.N j)))).val =
      AddMonoidAlgebra.ofCoeff (CHK.numerator (k : WittVector C.p C.k) w v
        (normalMonomialDecomposition_fits I hv) (exactToricSplittingComponent I none)
        (fun a => exactToricSplittingComponent I (some a)) g) := by
  let b : supportedNumeratorSpace I (WittVector C.p C.k) I.N :=
    ⟨_, toricStoredNumerator_supported I k w v hv g⟩
  have he : (exactToricReductionMap I k w v hv).mulVec
      (fun j => g (toricWindowIndex I I.N j)) =
        (supportedCoordinates I (WittVector C.p C.k) I.N).symm b := by
    funext i
    exact exactToricReductionMap_apply I k w v hv g i
  rw [he]
  exact congrArg Subtype.val
    ((supportedCoordinates I (WittVector C.p C.k) I.N).apply_symm_apply b)

/-- Both translated windows follow from the ordered degree-one factors. -/
theorem toricReductionTranslated (v : Fin I.N -> Int)
    (hv : v ∈ laurentMonomials I 1) (L : List (Fin I.N -> Int))
    (hL : ∀ a ∈ L, a ∈ laurentMonomials I 1) :
    ∀ u ∈ ToricWindow I I.N,
      u + L.sum ∈ laurentMonomials I (I.N + L.length) ∧
        u + (L.sum + v) ∈ laurentMonomials I (I.N + L.length + 1) := by
  intro u hu
  have hlo := normalMonomialDecomposition_translate I I.N L hL u
    (List.mem_toFinset.mp hu)
  exact ⟨hlo, by simpa only [add_assoc] using laurentMonomials_add I hlo hv⟩

local notation "W" => WittVector C.p C.k
local notation "K" => FractionRing W

local instance : CharZero K :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

/-- The actual Laurent top class in the existing cleared torus presentation.
The pole inverse belongs to the original Laurent equation. -/
def laurentReductionClass {N : Nat} (hN : 0 < N)
    (f : AddMonoidAlgebra W (Fin N -> Int)) (k : Nat)
    (w : Fin N -> Int) (g : (Fin N -> Int) →₀ K) :
    LaurentTopCohomology K ((Nat.sub_add_cancel hN).symm ▸ f) :=
  let f' : AddMonoidAlgebra W (Fin (N - 1 + 1) -> Int) :=
    (Nat.sub_add_cancel hN).symm ▸ f
  let w' : Fin (N - 1 + 1) -> Int := (Nat.sub_add_cancel hN).symm ▸ w
  let g' : (Fin (N - 1 + 1) -> Int) →₀ K := (Nat.sub_add_cancel hN).symm ▸ g
  topDeRhamClass K (LaurentComplementPresentation W K f')
    (CHK.torusDenominator K (presentationEquation W K f')) (N - 1) (by simp)
    (logarithmicPoleForm K (LaurentComplementPresentation W K f')
      (CHK.torusCoordinateUnit K (presentationEquation W K f'))
      (laurentEquationInverse W K f')
      (CHK.monomial (LaurentComplementPresentation W K f')
        (CHK.torusCoordinateUnit K (presentationEquation W K f')) w' *
        CHK.eval K (LaurentComplementPresentation W K f')
          (CHK.torusCoordinateUnit K (presentationEquation W K f')) g') k)

/-- The evaluation in this class is the existing Laurent localization equivalence. -/
theorem laurentReductionClass_presentation {n : Nat}
    (f : AddMonoidAlgebra W (Fin (n + 1) -> Int))
    (g : AddMonoidAlgebra K (Fin (n + 1) -> Int)) :
    laurentComplementPresentationEquiv W K f
        (algebraMap (AddMonoidAlgebra K (Fin (n + 1) -> Int))
          (Localization.Away (laurentBaseChange W K f)) g) =
      CHK.eval K (LaurentComplementPresentation W K f)
        (CHK.torusCoordinateUnit K (presentationEquation W K f)) g.coeff := by
  rw [CHK.eval_eq_evalAlgHom]
  exact CHK.laurentComplementTorusEquiv_base K (laurentBaseChange W K f) g


set_option maxHeartbeats 800000 in
-- Comparing the actual class maps unfolds the dimension transport.
/-- Integral inputs give the existing Laurent pole class of the translated numerator. -/
theorem laurentReductionClass_integral {n : Nat}
    (f g : AddMonoidAlgebra W (Fin (n + 1) -> Int)) (k : Nat)
    (w : Fin (n + 1) -> Int) :
    laurentReductionClass (Nat.succ_pos n) f k w
        (CHK.laurentCoefficientMap W K g.coeff) =
      laurentPoleClass K f (AddMonoidAlgebra.single w 1 * g) k := by
  simp only [laurentReductionClass, CHK.eval_laurentCoefficientMap,
    laurentPoleClass, laurentPoleForm, integralLaurentEvaluation, map_mul]
  have hm : CHK.evalAlgHom W (LaurentComplementPresentation W K f)
      (CHK.torusCoordinateUnit K (presentationEquation W K f))
      (AddMonoidAlgebra.single w 1) =
        CHK.monomial (LaurentComplementPresentation W K f)
          (CHK.torusCoordinateUnit K (presentationEquation W K f)) w := by
    rw [← CHK.eval_eq_evalAlgHom]
    simp
  rw [hm, ← CHK.eval_eq_evalAlgHom]
  rfl

set_option maxHeartbeats 800000 in
-- Comparing the actual class maps unfolds the dimension transport.
private theorem laurentReductionClass_step {N : Nat} (hN : 0 < N)
    (f : AddMonoidAlgebra W (Fin N -> Int))
    {s t : Finset (Fin N -> Int)} (k : Nat) (w v : Fin N -> Int)
    (fits : ∀ u ∈ s, u + v ∈ t)
    (A0 : (t -> W) →ₗ[W] (s -> W))
    (As : Fin N -> (t -> W) →ₗ[W] (s -> W))
    (hsplit : ∀ h : t -> W,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A0 h)) * f + ∑ i,
          AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) * logDeriv i f)
    (g : s -> W) :
    k • laurentReductionClass hN f (k + 1) (w + v)
        (CHK.laurentCoefficientMap W K (CHK.laurent g)) =
      laurentReductionClass hN f k w
        (CHK.laurentCoefficientMap W K (CHK.numerator (k : W) w v fits A0 As g)) := by
  cases N with
  | zero => omega
  | succ n =>
      simp only [laurentReductionClass, CHK.eval_laurentCoefficientMap]
      convert
        storedCHK_deRham_reduction W K (LaurentComplementPresentation W K f)
          (CHK.torusDenominator K (presentationEquation W K f))
          (CHK.torusCoordinateUnit K (presentationEquation W K f))
          (fun i => CHK.torusCoordinateUnit_val K (presentationEquation W K f) i)
          f.coeff (laurentEquationInverse W K f) (by
            simpa only [CHK.eval_eq_evalAlgHom, AddMonoidAlgebra.ofCoeff_coeff,
              integralLaurentEvaluation] using laurentEquationInverse_spec W K f)
          k w v fits A0 As hsplit g using 1 <;> rfl

private theorem originalLaurentClass_smul {n : Nat}
    (f : AddMonoidAlgebra W (Fin (n + 1) -> Int))
    (a : LaurentComplementPresentation W K f) (c : K) (k : Nat) :
    topDeRhamClass K (LaurentComplementPresentation W K f)
        (CHK.torusDenominator K (presentationEquation W K f)) n (by simp)
        (logarithmicPoleForm K (LaurentComplementPresentation W K f)
          (CHK.torusCoordinateUnit K (presentationEquation W K f))
          (laurentEquationInverse W K f) (c • a) k) =
      c • topDeRhamClass K (LaurentComplementPresentation W K f)
        (CHK.torusDenominator K (presentationEquation W K f)) n (by simp)
        (logarithmicPoleForm K (LaurentComplementPresentation W K f)
          (CHK.torusCoordinateUnit K (presentationEquation W K f))
          (laurentEquationInverse W K f) a k) := by
  simp only [logarithmicPoleForm, smul_mul_assoc, smul_assoc]
  exact (topDeRhamClass K (LaurentComplementPresentation W K f)
    (CHK.torusDenominator K (presentationEquation W K f)) n (by simp)).map_smul c _

set_option maxHeartbeats 800000 in
-- Comparing the actual class maps unfolds the dimension transport.
private theorem laurentReductionClass_divided {N : Nat} (hN : 0 < N)
    (f : AddMonoidAlgebra W (Fin N -> Int))
    {s t : Finset (Fin N -> Int)} (k : Nat) (hk : k ≠ 0) (w v : Fin N -> Int)
    (fits : ∀ u ∈ s, u + v ∈ t)
    (A0 : (t -> W) →ₗ[W] (s -> W))
    (As : Fin N -> (t -> W) →ₗ[W] (s -> W))
    (hsplit : ∀ h : t -> W,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A0 h)) * f + ∑ i,
          AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) * logDeriv i f)
    (g : s -> W) :
    laurentReductionClass hN f (k + 1) (w + v)
        (CHK.laurentCoefficientMap W K (CHK.laurent g)) =
      laurentReductionClass hN f k w (CHK.dividedNumerator W K k w v fits A0 As g) := by
  cases N with
  | zero => omega
  | succ n =>
      have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have he := storedCHK_deRham_reduction_divided W K (LaurentComplementPresentation W K f)
        (CHK.torusDenominator K (presentationEquation W K f))
        (CHK.torusCoordinateUnit K (presentationEquation W K f))
        (fun i => CHK.torusCoordinateUnit_val K (presentationEquation W K f) i)
        f.coeff (laurentEquationInverse W K f) (by
            simpa only [CHK.eval_eq_evalAlgHom, AddMonoidAlgebra.ofCoeff_coeff,
              integralLaurentEvaluation] using laurentEquationInverse_spec W K f)
        k w v fits A0 As hsplit g (k : K)⁻¹ (inv_mul_cancel₀ hkK)
      simp only [laurentReductionClass, CHK.eval_laurentCoefficientMap,
        CHK.eval_dividedNumerator, mul_smul_comm]
      have hs := originalLaurentClass_smul f
        (CHK.monomial (LaurentComplementPresentation W K f)
          (CHK.torusCoordinateUnit K (presentationEquation W K f)) w *
            CHK.eval W (LaurentComplementPresentation W K f)
              (CHK.torusCoordinateUnit K (presentationEquation W K f))
              (CHK.numerator (k : W) w v fits A0 As g)) (k : K)⁻¹ k
      convert he.trans hs.symm using 1 <;> rfl

/-- The computed matrix has the full split and the integral and divided class relations.
The remaining ordered factors determine both translated Newton windows. -/
theorem finiteToricReductionMap_spec (hcheck : toricRankCheck I = true)
    (v : Fin I.N -> Int) (hv : v ∈ laurentMonomials I 1)
    (L : List (Fin I.N -> Int)) (hL : ∀ a ∈ L, a ∈ laurentMonomials I 1)
    (M : Nat) (g : ToricWindow I I.N -> W) :
    let k := I.N + L.length
    let w := L.sum
    let A0 := exactToricSplittingComponent I none
    let As := fun a => exactToricSplittingComponent I (some a)
    let fits := normalMonomialDecomposition_fits I hv
    let raw := CHK.numerator (k : W) w v fits A0 As g
    (∀ h : ToricWindow I (I.N + 1) -> W,
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (A0 h)) * toricLift I + ∑ i,
          AddMonoidAlgebra.ofCoeff (CHK.laurent (As i h)) * logDeriv i (toricLift I)) ∧
    (∀ h : ToricWindow I (I.N + 1) -> A C M,
      let f := AddMonoidAlgebra.mapRingHom _ (WittVector.truncate M) (toricLift I)
      AddMonoidAlgebra.ofCoeff (CHK.laurent h) =
        AddMonoidAlgebra.ofCoeff (CHK.laurent (finiteToricSplittingComponent I M none h)) *
          f + ∑ i,
            AddMonoidAlgebra.ofCoeff
              (CHK.laurent (finiteToricSplittingComponent I M (some i) h)) * logDeriv i f) ∧
    (∀ u ∈ ToricWindow I I.N, u + v ∈ ToricWindow I (I.N + 1)) ∧
    (∀ u ∈ ToricWindow I I.N,
      u + w ∈ laurentMonomials I k ∧ u + (w + v) ∈ laurentMonomials I (k + 1)) ∧
    (supportedSynthesis I W I.N ((exactToricReductionMap I k w v hv).mulVec
      (fun j => g (toricWindowIndex I I.N j)))).val = AddMonoidAlgebra.ofCoeff raw ∧
    (∀ i, (finiteToricReductionMap I k w v hv M).mulVec
      (fun j => WittVector.truncate M (g (toricWindowIndex I I.N j))) i =
        WittVector.truncate M (raw (toricWindowIndex I I.N i))) ∧
    k • laurentReductionClass I.dimension_pos (toricLift I) (k + 1) (w + v)
        (CHK.laurentCoefficientMap W K (CHK.laurent g)) =
      laurentReductionClass I.dimension_pos (toricLift I) k w
        (CHK.laurentCoefficientMap W K raw) ∧
    laurentReductionClass I.dimension_pos (toricLift I) (k + 1) (w + v)
        (CHK.laurentCoefficientMap W K (CHK.laurent g)) =
      laurentReductionClass I.dimension_pos (toricLift I) k w
        (CHK.dividedNumerator W K k w v fits A0 As g) := by
  dsimp only
  refine ⟨exactToricSplittingComponent_spec I hcheck,
    finiteToricSplittingComponent_spec I hcheck M, normalMonomialDecomposition_fits I hv,
    toricReductionTranslated I v hv L hL,
    exactToricReductionMap_numerator I _ _ v hv g,
    finiteToricReductionMap_apply I _ _ v hv M g, ?_, ?_⟩
  · exact laurentReductionClass_step I.dimension_pos (toricLift I) _ _ v
      (normalMonomialDecomposition_fits I hv) _ _ (exactToricSplittingComponent_spec I hcheck) g
  · exact laurentReductionClass_divided I.dimension_pos (toricLift I) _
      (by have := I.dimension_pos; omega) _ v (normalMonomialDecomposition_fits I hv) _ _
      (exactToricSplittingComponent_spec I hcheck) g

end Projective.VerifiedAlgorithm
