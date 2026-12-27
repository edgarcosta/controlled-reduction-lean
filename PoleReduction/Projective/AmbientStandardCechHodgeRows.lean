import PoleReduction.Projective.AmbientStandardCechZeroWeightRows
import PoleReduction.Projective.AmbientStandardCechZeroCocycleWeights
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
The supported Euler sequence shifts the cohomology of the horizontal Laurent rows.
Its middle rows are integrally acyclic in exterior degrees one through the projective dimension.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.Hypersurface.AmbientCechHodge

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

section SubmoduleRows
variable {V : Type u} [AddCommGroup V] [Module R V]
  (P : StandardIntersectionIndex n → Submodule R V)
  (hP : ∀ {I J}, I.val ⊆ J.val → P I ≤ P J)

abbrev submoduleCechRow (a : Nat) := (I : StandardCechIndex n a) → P I.val

def submoduleCochainValue (a : Nat) : submoduleCechRow R n P a →ₗ[R]
    FiniteOrderedCech.CommonCochains (ι := Fin (n + 1)) V a :=
  FiniteOrderedCech.map R _ _ (fun I => (P I).subtype) a

theorem submoduleCochainValue_injective (a : Nat) :
    Function.Injective (submoduleCochainValue R n P a) := by
  intro x y h
  funext I
  exact Subtype.ext (congrFun h I)

def submoduleCechDelta (a : Nat) : submoduleCechRow R n P a →ₗ[R] submoduleCechRow R n P (a + 1) :=
  FiniteOrderedCech.delta R _ (fun h => Submodule.inclusion (hP h)) a

theorem submoduleCochainValue_delta (a : Nat) (x : submoduleCechRow R n P a) :
    submoduleCochainValue R n P (a + 1) (submoduleCechDelta R n P hP a x) =
      FiniteOrderedCech.commonDelta R V a (submoduleCochainValue R n P a x) := by
  exact (LinearMap.congr_fun (FiniteOrderedCech.delta_map R _
    (fun h => Submodule.inclusion (hP h))
    (fun _ => V) (fun _ => LinearMap.id) (fun I => (P I).subtype)
    (fun _ _ => rfl) a) x).symm

theorem submoduleCechDelta_sq (a : Nat) (x : submoduleCechRow R n P a) :
    submoduleCechDelta R n P hP (a + 1) (submoduleCechDelta R n P hP a x) = 0 := by
  exact LinearMap.congr_fun (FiniteOrderedCech.delta_comp R _
    (fun h => Submodule.inclusion (hP h)) (fun _ _ => rfl) a) x

def submoduleCechComplex : CochainComplex (ModuleCat R) Nat :=
  linearCochainComplex R (submoduleCechRow R n P) (submoduleCechDelta R n P hP)
    (submoduleCechDelta_sq R n P hP)

theorem submoduleCechComplex_d (a : Nat) :
    (submoduleCechComplex R n P hP).d a (a + 1) = ModuleCat.ofHom (submoduleCechDelta R n P hP a) :=
  linearCochainComplex_d _ _ _ _ a

end SubmoduleRows

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

def supportedZeroWeightForms (q : Nat) (I : StandardIntersectionIndex n) :=
  standardLaurentZeroSupportedForms R n I.val q

def horizontalZeroWeightForms (q : Nat) (I : StandardIntersectionIndex n) :=
  standardLaurentZeroHorizontalForms R n I.val q

theorem supportedZeroWeightForms_mono (q : Nat) {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) : supportedZeroWeightForms R n q I ≤ supportedZeroWeightForms R n q J :=
  standardLaurentZeroSupportedForms_mono R n h q

theorem horizontalZeroWeightForms_mono (q : Nat) {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) :
    horizontalZeroWeightForms R n q I ≤ horizontalZeroWeightForms R n q J := by
  cases q with
  | zero => exact supportedZeroWeightForms_mono R n 0 h
  | succ q => exact fun _ hw => ⟨supportedZeroWeightForms_mono R n (q + 1) h hw.1, hw.2⟩

abbrev supportedZeroWeightComplex (q : Nat) :=
    submoduleCechComplex R n (supportedZeroWeightForms R n q) (supportedZeroWeightForms_mono R n q)
abbrev horizontalZeroWeightComplex (q : Nat) :=
    submoduleCechComplex R n (horizontalZeroWeightForms R n q)
    (horizontalZeroWeightForms_mono R n q)

def horizontalInclusion (q : Nat) :
    horizontalZeroWeightComplex R n (q + 1) ⟶ supportedZeroWeightComplex R n (q + 1) :=
  CochainComplex.ofHom (fun a => ModuleCat.ofHom
    (FiniteOrderedCech.map R (fun I => horizontalZeroWeightForms R n (q + 1) I)
      (fun I => supportedZeroWeightForms R n (q + 1) I)
        (fun _ => Submodule.inclusion inf_le_left) a))
    (fun a => by
      rw [submoduleCechComplex_d, submoduleCechComplex_d]
      apply ModuleCat.hom_ext
      exact (FiniteOrderedCech.delta_map R _
        (fun h => Submodule.inclusion (horizontalZeroWeightForms_mono R n (q + 1) h)) _
        (fun h => Submodule.inclusion (supportedZeroWeightForms_mono R n (q + 1) h))
        (fun _ => Submodule.inclusion inf_le_left) (fun _ _ => rfl) a))

set_option backward.isDefEq.respectTransparency false in
-- Restricting contraction must unfold the induced scalar actions.
def contractionMap (q : Nat) (I : StandardIntersectionIndex n) :
    supportedZeroWeightForms R n (q + 1) I →ₗ[R] horizontalZeroWeightForms R n q I :=
  (((contraction R L
      (eulerFunctional R L (intersectionMonomial R n Finset.univ)) q).restrictScalars R).comp
      (supportedZeroWeightForms R n (q + 1) I).subtype).codRestrict _
      (fun w => standardLaurentZeroSupportedForms_contraction_horizontal R n I.val q w.property)

def contractionHom (q : Nat) :
    supportedZeroWeightComplex R n (q + 1) ⟶ horizontalZeroWeightComplex R n q :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom
    (FiniteOrderedCech.map R _ _ (contractionMap R n q) _))
    (fun a => by
      rw [submoduleCechComplex_d, submoduleCechComplex_d]
      apply ModuleCat.hom_ext
      exact (FiniteOrderedCech.delta_map R _
        (fun h => Submodule.inclusion (supportedZeroWeightForms_mono R n (q + 1) h)) _
        (fun h => Submodule.inclusion (horizontalZeroWeightForms_mono R n q h))
        (contractionMap R n q) (fun _ _ => rfl) a))

def eulerSequence (q : Nat) : ShortComplex (CochainComplex (ModuleCat R) Nat) :=
  ShortComplex.mk (horizontalInclusion R n q) (contractionHom R n q) (by
    apply HomologicalComplex.Hom.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact Subtype.ext (x I).property.2)

theorem eulerSequence_shortExact (q : Nat) : (eulerSequence R n q).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro a
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro x
    constructor
    · intro hx
      refine ⟨fun I => ⟨(x I).val, (x I).property, ?_⟩, rfl⟩
      exact congrArg Subtype.val (congrFun hx I)
    · rintro ⟨y, rfl⟩
      funext I
      exact Subtype.ext (y I).property.2
  · intro x y h
    funext I
    exact Subtype.ext
      (congrArg (fun z : supportedZeroWeightForms R n (q + 1) I.val => z.val) (congrFun h I))
  · intro x
    choose y hy hyx using fun I : StandardCechIndex n a =>
      standardLaurentZeroHorizontalForms_anchor_lift R n I.val.val q
        (StandardIntersectionIndex.anchor I.val) (StandardIntersectionIndex.anchor_mem I.val)
        (x I).val (x I).property
    exact ⟨fun I => ⟨y I, hy I⟩, funext fun I => Subtype.ext (hyx I)⟩

set_option backward.isDefEq.respectTransparency false in
-- The Cech comparison must unfold the induced differential and submodule maps.
theorem supportedZeroWeightComplex_exact (q : Nat) (hq : 1 ≤ q) (hqn : q ≤ n) (a : Nat) :
    (supportedZeroWeightComplex R n q).ExactAt a := by
  cases a with
  | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)]
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      have hx' : submoduleCechDelta R n (supportedZeroWeightForms R n q)
        (supportedZeroWeightForms_mono R n q) 0 x = 0 := by
        change (supportedZeroWeightComplex R n q).d 0 1 x = 0 at hx
        rw [submoduleCechComplex_d] at hx
        exact hx
      have hv : submoduleCochainValue R n (supportedZeroWeightForms R n q) 0 x = 0 :=
        standardLaurentSupportedCommon_zero_closed_eq_zero R n q hq hqn _
          (fun I => (x I).property)
          (by rw [← submoduleCochainValue_delta R n _ (supportedZeroWeightForms_mono R n q), hx',
            map_zero])
      have hx0 : x = 0 := submoduleCochainValue_injective R n _ 0 (hv.trans (map_zero _).symm)
      exact ⟨0, by rw [map_zero, hx0]⟩
  | succ a =>
      rw [HomologicalComplex.exactAt_iff' _ a (a + 1) (a + 2) (by simp) (by simp)]
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      change (supportedZeroWeightComplex R n q).d (a + 1) (a + 2) x = 0 at hx
      rw [submoduleCechComplex_d] at hx
      obtain ⟨y, hy⟩ := standardLaurentSupportedCech_exact R n q hqn a x hx
      refine ⟨y, ?_⟩
      change (supportedZeroWeightComplex R n q).d a (a + 1) y = x
      rw [submoduleCechComplex_d]
      exact hy

def horizontalHomologyShiftIso (q : Nat) (hq : q + 1 ≤ n) (a : Nat) :
    (horizontalZeroWeightComplex R n q).homology a ≅ (horizontalZeroWeightComplex R n
      (q + 1)).homology (a + 1) :=
  (eulerSequence_shortExact R n q).δIso a (a + 1) (by simp)
    (supportedZeroWeightComplex_exact R n (q + 1) (by omega) hq a).isZero_homology
    (supportedZeroWeightComplex_exact R n (q + 1) (by omega) hq (a + 1)).isZero_homology

set_option backward.isDefEq.respectTransparency false in
-- The Cech comparison must unfold the induced differential and submodule maps.
theorem horizontalZeroWeightComplex_exactAt_zero (q : Nat) (hq : 1 ≤ q) (hqn : q ≤ n) :
    (horizontalZeroWeightComplex R n q).ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change (horizontalZeroWeightComplex R n q).d 0 1 x = 0 at hx
  rw [submoduleCechComplex_d] at hx
  change submoduleCechRow R n (horizontalZeroWeightForms R n q) 0 at x
  change submoduleCechDelta R n (horizontalZeroWeightForms R n q)
    (horizontalZeroWeightForms_mono R n q) 0 x = 0 at hx
  have hv : submoduleCochainValue R n (horizontalZeroWeightForms R n q) 0 x = 0 :=
    standardLaurentSupportedCommon_zero_closed_eq_zero R n q hq hqn _
      (fun I => ⟨standardLaurentZeroHorizontalForms_weight R n I.val.val q (x I).property,
        standardLaurentZeroHorizontalForms_supported R n I.val.val q (x I).property⟩)
      (by rw [← submoduleCochainValue_delta R n _ (horizontalZeroWeightForms_mono R n q), hx,
        map_zero])
  have hx0 : x = 0 := submoduleCochainValue_injective R n _ 0 (hv.trans (map_zero _).symm)
  exact ⟨0, by rw [map_zero, hx0]⟩

def emptyExterior : Set.powersetCard (Fin (n + 1)) 0 := ⟨∅, rfl⟩

theorem eq_emptyExterior (s : Set.powersetCard (Fin (n + 1)) 0) :
    s = emptyExterior n := Subtype.ext (Finset.card_eq_zero.mp s.property)

def constantForm (I : StandardIntersectionIndex n) : R →ₗ[R] horizontalZeroWeightForms R n 0 I :=
  LinearMap.toSpanSingleton R _ ⟨standardLaurentExteriorBasis R n 0 (emptyExterior n),
    standardLaurentExteriorBasis_mem_zeroSupported R n I.val 0 (emptyExterior n)
      (Finset.empty_subset _)⟩

theorem constantForm_bijective (I : StandardIntersectionIndex n) :
    Function.Bijective (constantForm R n I) := by
  constructor
  · intro c d h
    have he := congrArg (fun w : horizontalZeroWeightForms R n 0 I =>
      ((standardLaurentExteriorBasis R n 0).repr w.val (emptyExterior n)).coeff 0) h
    change ((standardLaurentExteriorBasis R n 0).repr
        ((algebraMap R L c) • standardLaurentExteriorBasis R n 0 (emptyExterior n))
          (emptyExterior n)).coeff 0 =
      ((standardLaurentExteriorBasis R n 0).repr
        ((algebraMap R L d) • standardLaurentExteriorBasis R n 0 (emptyExterior n))
          (emptyExterior n)).coeff 0 at he
    simpa using he
  · intro w
    refine ⟨((standardLaurentExteriorBasis R n 0).repr w.val (emptyExterior n)).coeff 0, ?_⟩
    apply Subtype.ext
    apply (standardLaurentExteriorBasis R n 0).repr.injective
    apply Finsupp.ext
    intro s
    rw [eq_emptyExterior n s]
    change (standardLaurentExteriorBasis R n 0).repr
      ((algebraMap R L _) • standardLaurentExteriorBasis R n 0 (emptyExterior n))
        (emptyExterior n) = _
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact (standardLaurentFormWeight_zero_coefficient R n 0 w.property.1 _).symm

def constantRow : R →ₗ[R] submoduleCechRow R n (horizontalZeroWeightForms R n 0) 0 :=
  LinearMap.pi (fun I => constantForm R n I.val)

set_option maxHeartbeats 800000 in
-- Comparing scalar actions on dependent cochains exceeds the default elaboration budget.
theorem constantRow_closed (c : R) :
    submoduleCechDelta R n (horizontalZeroWeightForms R n 0)
      (horizontalZeroWeightForms_mono R n 0) 0 (constantRow R n c) = 0 := by
  classical
  funext I
  obtain ⟨i, j, hij, hI⟩ := Finset.card_eq_two.mp I.property
  have pair_value (i j : Fin (n + 1)) (hij : i < j) :
      submoduleCechDelta R n (horizontalZeroWeightForms R n 0)
        (horizontalZeroWeightForms_mono R n 0) 0
        (constantRow R n c) (FiniteOrderedCech.Index.pair i j hij) = 0 := by
    rw [submoduleCechDelta, FiniteOrderedCech.delta_zero_pair]
    apply Subtype.ext
    exact sub_self _
  rcases lt_or_gt_of_ne hij with h | h
  · have he : I = FiniteOrderedCech.Index.pair i j h := Subtype.ext (Subtype.ext hI)
    exact he ▸ pair_value i j h
  · have he : I = FiniteOrderedCech.Index.pair j i h := by
      apply Subtype.ext
      apply Subtype.ext
      change I.val.val = {j, i}
      rw [hI, Finset.pair_comm]
    exact he ▸ pair_value j i h

def constantCycles : R →ₗ[R]
    LinearMap.ker (submoduleCechDelta R n (horizontalZeroWeightForms R n 0)
      (horizontalZeroWeightForms_mono R n 0) 0) :=
  (constantRow R n).codRestrict _ (constantRow_closed R n)

set_option maxHeartbeats 800000 in
-- Comparing the scalar actions on chart evaluations exceeds the default elaboration budget.
theorem constantCycles_bijective : Function.Bijective (constantCycles R n) := by
  constructor
  · intro c d h
    exact (constantForm_bijective R n (FiniteOrderedCech.Index.singleton 0).val).1
      (congrFun (congrArg Subtype.val h) (FiniteOrderedCech.Index.singleton 0))
  · intro x
    let I : StandardCechIndex n 0 := FiniteOrderedCech.Index.singleton 0
    obtain ⟨c, hc⟩ := (constantForm_bijective R n I.val).2 (x.val I)
    refine ⟨c, Subtype.ext ?_⟩
    funext J
    apply Subtype.ext
    have he := FiniteOrderedCech.embedded_zero_cocycle_values_eq R (Forms R L 0)
      (fun I => horizontalZeroWeightForms R n 0 I)
      (fun h => Submodule.inclusion (horizontalZeroWeightForms_mono R n 0 h))
      (fun I => (horizontalZeroWeightForms R n 0 I).subtype) (fun _ _ => rfl)
      x.val x.property I J
    exact (congrArg Subtype.val hc).trans he

def zeroHomologyIso (C : CochainComplex (ModuleCat R) Nat) :
    C.homology 0 ≅ ModuleCat.of R (LinearMap.ker (C.d 0 1).hom) :=
  C.homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    ((C.sc' 0 0 1).asIsoHomologyπ (by
      change C.d 0 0 = 0
      exact C.shape _ _ (by simp))).symm ≪≫
    (C.sc' 0 0 1).moduleCatCyclesIso

set_option maxHeartbeats 800000 in
-- Transport through categorical homology exceeds the default elaboration budget.
def horizontalZeroWeightHomology_zero_zero_equiv :
    R ≃ₗ[R] (horizontalZeroWeightComplex R n 0).homology 0 := by
  let e := LinearEquiv.ofBijective (constantCycles R n) (constantCycles_bijective R n)
  have hd : (horizontalZeroWeightComplex R n 0).d 0 1 = ModuleCat.ofHom
      (submoduleCechDelta R n (horizontalZeroWeightForms R n 0)
        (horizontalZeroWeightForms_mono R n 0) 0) := submoduleCechComplex_d _ _ _ _ 0
  have e' := zeroHomologyIso R (horizontalZeroWeightComplex R n 0)
  rw [hd] at e'
  exact e.trans e'.toLinearEquiv.symm

end Projective.Hypersurface.AmbientCechHodge
