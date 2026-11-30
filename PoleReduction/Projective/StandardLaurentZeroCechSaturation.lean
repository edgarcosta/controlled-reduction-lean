import PoleReduction.Projective.StandardLaurentZeroExteriorSequence
import PoleReduction.Projective.StandardLaurentSupportedCechExactness

/-!
# Saturation of the actual zero-weight horizontal Cech differential

The middle supported logarithmic rows are integrally acyclic. Euler
contraction and its integral anchor section therefore reduce scalar
saturation of the horizontal rows by one exterior degree.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- Common Cech cochains in the actual homogeneous Laurent exterior module. -/
abbrev StandardLaurentCommonCechForms (a q : Nat) :=
  FiniteOrderedCech.CommonCochains (ι := Fin (n + 1)) (Forms R L q) a

/-- The actual supported cochain inclusion into the common Laurent coefficient module. -/
def standardLaurentSupportedCechValue (a q : Nat) :
    StandardLaurentSupportedCechForms R n a q →ₗ[R] StandardLaurentCommonCechForms R n a q :=
  FiniteOrderedCech.map R _ _ (fun I =>
    (standardLaurentFormWeight R n q 0 ⊓ standardLaurentExteriorSupported R n I.val q).subtype) a

/-- Supported cochain inclusions are faithful. -/
theorem standardLaurentSupportedCechValue_injective (a q : Nat) :
    Function.Injective (standardLaurentSupportedCechValue R n a q) := by
  intro x y hxy
  funext I
  exact Subtype.ext (congrFun hxy I)

/-- The actual supported alternating restriction agrees with the common alternating sum. -/
theorem standardLaurentSupportedCechValue_delta (a q : Nat)
    (x : StandardLaurentSupportedCechForms R n a q) :
    FiniteOrderedCech.commonDelta R (Forms R L q) a
        (standardLaurentSupportedCechValue R n a q x) =
      standardLaurentSupportedCechValue R n (a + 1) q
        (standardLaurentSupportedCechDelta R n a q x) := by
  exact LinearMap.congr_fun (FiniteOrderedCech.delta_map R _
    (fun hIJ => standardLaurentSupportedRestriction R n q hIJ)
    (fun _ => Forms R L q) (fun _ => LinearMap.id)
    (fun I => (standardLaurentFormWeight R n q 0 ⊓
      standardLaurentExteriorSupported R n I.val q).subtype)
    (fun _ _ => rfl) a) x

/-- Positive-degree acyclicity expressed on the actual common Laurent values. -/
theorem standardLaurentSupportedCommon_exact (q : Nat) (hq : q ≤ n) (a : Nat)
    (x : StandardLaurentCommonCechForms R n (a + 1) q)
    (hm : ∀ I, x I ∈ standardLaurentZeroSupportedForms R n I.val.val q)
    (hx : FiniteOrderedCech.commonDelta R (Forms R L q) (a + 1) x = 0) :
    ∃ y : StandardLaurentCommonCechForms R n a q,
      (∀ I, y I ∈ standardLaurentZeroSupportedForms R n I.val.val q) ∧
        FiniteOrderedCech.commonDelta R (Forms R L q) a y = x := by
  let x' : StandardLaurentSupportedCechForms R n (a + 1) q := fun I => ⟨x I, hm I⟩
  have hx' : standardLaurentSupportedCechDelta R n (a + 1) q x' = 0 := by
    apply standardLaurentSupportedCechValue_injective R n (a + 2) q
    rw [map_zero, ← standardLaurentSupportedCechValue_delta]
    exact hx
  obtain ⟨y, hy⟩ := standardLaurentSupportedCech_exact R n q hq a x' hx'
  refine ⟨standardLaurentSupportedCechValue R n a q y, fun I => (y I).property, ?_⟩
  rw [standardLaurentSupportedCechValue_delta, hy]
  rfl

/-- Degree-zero acyclicity expressed on the actual common Laurent values. -/
theorem standardLaurentSupportedCommon_zero_closed_eq_zero
    (q : Nat) (hq : 1 ≤ q) (hqn : q ≤ n)
    (x : StandardLaurentCommonCechForms R n 0 q)
    (hm : ∀ I, x I ∈ standardLaurentZeroSupportedForms R n I.val.val q)
    (hx : FiniteOrderedCech.commonDelta R (Forms R L q) 0 x = 0) : x = 0 := by
  let x' : StandardLaurentSupportedCechForms R n 0 q := fun I => ⟨x I, hm I⟩
  have hx' : standardLaurentSupportedCechDelta R n 0 q x' = 0 := by
    apply standardLaurentSupportedCechValue_injective R n 1 q
    rw [map_zero, ← standardLaurentSupportedCechValue_delta]
    exact hx
  exact congrArg (standardLaurentSupportedCechValue R n 0 q)
    (standardLaurentSupportedCech_zero_closed_eq_zero R n q hq hqn x' hx')

/-- A constant linear map of the common coefficient module commutes with alternating restriction. -/
theorem standardLaurentCommonDelta_map {q r : Nat}
    (f : Forms R L q →ₗ[R] Forms R L r) (a : Nat)
    (x : StandardLaurentCommonCechForms R n a q) :
    FiniteOrderedCech.commonDelta R (Forms R L r) a (fun I => f (x I)) =
      fun I => f (FiniteOrderedCech.commonDelta R (Forms R L q) a x I) := by
  funext I
  simp only [FiniteOrderedCech.commonDelta, FiniteOrderedCech.delta_apply,
    LinearMap.id_apply, map_sum, map_smul]

/-- The common alternating sum squares to zero on the actual Laurent form coefficients. -/
theorem standardLaurentCommonDelta_square (q a : Nat)
    (x : StandardLaurentCommonCechForms R n a q) :
    FiniteOrderedCech.commonDelta R (Forms R L q) (a + 1)
      (FiniteOrderedCech.commonDelta R (Forms R L q) a x) = 0 := by
  exact LinearMap.congr_fun (FiniteOrderedCech.delta_comp R
    (fun _ : StandardIntersectionIndex n => Forms R L q) (fun _ => LinearMap.id)
    (fun _ _ => rfl) a) x

/-- Euler contraction applied independently to every actual common Cech component. -/
def standardLaurentCommonCechContraction (a q : Nat) :
    StandardLaurentCommonCechForms R n a (q + 1) →ₗ[R]
      StandardLaurentCommonCechForms R n a q :=
  FiniteOrderedCech.map R _ _ (fun _ =>
    (contraction R L
      (eulerFunctional R L (intersectionMonomial R n Finset.univ)) q).restrictScalars R) a

/-- Euler contraction preserves the actual alternating restriction signs. -/
theorem standardLaurentCommonCechContraction_delta (a q : Nat)
    (x : StandardLaurentCommonCechForms R n a (q + 1)) :
    FiniteOrderedCech.commonDelta R (Forms R L q) a
        (standardLaurentCommonCechContraction R n a q x) =
      standardLaurentCommonCechContraction R n (a + 1) q
        (FiniteOrderedCech.commonDelta R (Forms R L (q + 1)) a x) :=
  standardLaurentCommonDelta_map R n
    ((contraction R L
      (eulerFunctional R L (intersectionMonomial R n Finset.univ)) q).restrictScalars R) a x

/-- Enlarging the chart set preserves actual zero-weight exterior support. -/
theorem standardLaurentZeroSupportedForms_mono
    {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) (q : Nat) :
    standardLaurentZeroSupportedForms R n I q ≤ standardLaurentZeroSupportedForms R n J q := by
  intro w hw
  exact ⟨hw.1, fun s hs => hw.2 s (fun h => hs (h.trans hIJ))⟩

/-- The common alternating sum retains actual supported integral coefficients. -/
theorem standardLaurentCommonDelta_mem_supported (q a : Nat)
    (x : StandardLaurentCommonCechForms R n a q)
    (hx : ∀ I, x I ∈ standardLaurentZeroSupportedForms R n I.val.val q)
    (I : FiniteOrderedCech.Index (Fin (n + 1)) (a + 1)) :
    FiniteOrderedCech.commonDelta R (Forms R L q) a x I ∈
      standardLaurentZeroSupportedForms R n I.val.val q := by
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact standardLaurentZeroSupportedForms_mono R n (I.face_subset j) q (hx (I.face j))

section Domain
variable [IsDomain R]

/-- Constant logarithmic forms have no torsion by a nonzero base coefficient. -/
theorem standardLaurentFormWeight_zero_smul_eq_zero
    (q : Nat) (c : R) (hc : c ≠ 0) (w : Forms R L q)
    (hw : w ∈ standardLaurentFormWeight R n q 0) (h : c • w = 0) : w = 0 := by
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro s
  have he := congrArg (fun v : Forms R L q => (standardLaurentExteriorBasis R n q).repr v s) h
  have hwc := standardLaurentFormWeight_zero_coefficient R n q hw s
  let r := ((standardLaurentExteriorBasis R n q).repr w s).coeff 0
  have hcr : c * r = 0 := by
    have he' : algebraMap R L (c * r) = 0 := by
      calc
        _ = algebraMap R L c * (standardLaurentExteriorBasis R n q).repr w s := by
          rw [map_mul, hwc]
        _ = (standardLaurentExteriorBasis R n q).repr (c • w) s := by
          change _ = (standardLaurentExteriorBasis R n q).repr ((algebraMap R L c) • w) s
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        _ = 0 := he.trans (by simp)
    have hc' := congrArg (fun z : L => z.coeff 0) he'
    change (AddMonoidAlgebra.single 0 (c * r)).coeff 0 = (0 : L).coeff 0 at hc'
    simpa using hc'
  have hr : r = 0 := (mul_eq_zero.mp hcr).resolve_left hc
  rw [hwc, show ((standardLaurentExteriorBasis R n q).repr w s).coeff 0 = 0 from hr,
    map_zero, map_zero, Finsupp.zero_apply]


set_option maxHeartbeats 1000000 in
-- The induction retains literal cochains and dependent supported submodules.
/-- The alternating image on actual zero-weight horizontal rows is saturated over a domain. -/
theorem standardLaurentZeroHorizontalCommon_delta_saturated
    (q : Nat) (hq : q ≤ n) (a : Nat)
    (x : StandardLaurentCommonCechForms R n (a + 1) q)
    (hm : ∀ I, x I ∈ standardLaurentZeroHorizontalForms R n I.val.val q)
    (hx : FiniteOrderedCech.commonDelta R (Forms R L q) (a + 1) x = 0)
    (c : R) (hc : c ≠ 0)
    (y : StandardLaurentCommonCechForms R n a q)
    (hy : ∀ I, y I ∈ standardLaurentZeroHorizontalForms R n I.val.val q)
    (hxy : FiniteOrderedCech.commonDelta R (Forms R L q) a y = c • x) :
    ∃ z : StandardLaurentCommonCechForms R n a q,
      (∀ I, z I ∈ standardLaurentZeroHorizontalForms R n I.val.val q) ∧
        FiniteOrderedCech.commonDelta R (Forms R L q) a z = x := by
  induction q generalizing a with
  | zero =>
      obtain ⟨z, hz, hzx⟩ := standardLaurentSupportedCommon_exact R n 0 (Nat.zero_le n) a x hm hx
      exact ⟨z, hz, hzx⟩
  | succ q ih =>
      have hmK : ∀ I, x I ∈ standardLaurentZeroSupportedForms R n I.val.val (q + 1) :=
        fun I => (hm I).1
      have hyK : ∀ I, y I ∈ standardLaurentZeroSupportedForms R n I.val.val (q + 1) :=
        fun I => (hy I).1
      obtain ⟨u, hu, hux⟩ := standardLaurentSupportedCommon_exact R n (q + 1) hq a x hmK hx
      let v := standardLaurentCommonCechContraction R n a q u
      have hv : ∀ I, v I ∈ standardLaurentZeroHorizontalForms R n I.val.val q :=
        fun I => standardLaurentZeroSupportedForms_contraction_horizontal R n I.val.val q (hu I)
      have hvc : FiniteOrderedCech.commonDelta R (Forms R L q) a v = 0 := by
        rw [standardLaurentCommonCechContraction_delta, hux]
        funext I
        exact (hm I).2
      have hyc : standardLaurentCommonCechContraction R n a q y = 0 := by
        funext I
        exact (hy I).2
      have hcuK : ∀ I, (c • u - y) I ∈
          standardLaurentZeroSupportedForms R n I.val.val (q + 1) :=
        fun I => Submodule.sub_mem _ (Submodule.smul_mem _ c (hu I)) (hyK I)
      have hcuc : FiniteOrderedCech.commonDelta R (Forms R L (q + 1)) a (c • u - y) = 0 := by
        rw [map_sub, map_smul, hux, hxy, sub_self]
      cases a with
      | zero =>
          have hcu : c • u - y = 0 := standardLaurentSupportedCommon_zero_closed_eq_zero
            R n (q + 1) (by omega) hq (c • u - y) hcuK hcuc
          have hcv : c • v = 0 := by
            have h := congrArg (standardLaurentCommonCechContraction R n 0 q) hcu
            rw [map_sub, map_smul, hyc, sub_zero, map_zero] at h
            exact h
          have hv0 : v = 0 := by
            funext I
            exact standardLaurentFormWeight_zero_smul_eq_zero R n q c hc (v I)
              (standardLaurentZeroHorizontalForms_weight R n I.val.val q (hv I))
              (congrFun hcv I)
          refine ⟨u, ?_, hux⟩
          intro I
          exact ⟨hu I, congrFun hv0 I⟩
      | succ a =>
          obtain ⟨t, ht, htc⟩ := standardLaurentSupportedCommon_exact R n (q + 1) hq a
            (c • u - y) hcuK hcuc
          let b := standardLaurentCommonCechContraction R n a q t
          have hb : ∀ I, b I ∈ standardLaurentZeroHorizontalForms R n I.val.val q :=
            fun I => standardLaurentZeroSupportedForms_contraction_horizontal R n I.val.val q (ht I)
          have hbc : FiniteOrderedCech.commonDelta R (Forms R L q) a b = c • v := by
            rw [standardLaurentCommonCechContraction_delta, htc, map_sub, map_smul, hyc, sub_zero]
          obtain ⟨w, hw, hwv⟩ := ih (by omega) a v hv hvc b hb hbc
          choose l hl hlw using fun I : FiniteOrderedCech.Index (Fin (n + 1)) a =>
            standardLaurentZeroHorizontalForms_anchor_lift R n I.val.val q
              (StandardIntersectionIndex.anchor I.val)
              (StandardIntersectionIndex.anchor_mem I.val) (w I) (hw I)
          let dl := FiniteOrderedCech.commonDelta R (Forms R L (q + 1)) a l
          have hdl : ∀ I, dl I ∈ standardLaurentZeroSupportedForms R n I.val.val (q + 1) :=
            fun I => standardLaurentCommonDelta_mem_supported R n (q + 1) a l hl I
          have hlc : standardLaurentCommonCechContraction R n a q l = w := by
            funext I
            exact hlw I
          have hdlc : standardLaurentCommonCechContraction R n (a + 1) q dl = v := by
            rw [← standardLaurentCommonCechContraction_delta, hlc, hwv]
          refine ⟨u - dl, ?_, ?_⟩
          · intro I
            refine ⟨Submodule.sub_mem _ (hu I) (hdl I), ?_⟩
            change contraction R L (eulerFunctional R L (intersectionMonomial R n Finset.univ)) q
              (u I - dl I) = 0
            rw [map_sub]
            exact sub_eq_zero.mpr (congrFun hdlc I).symm
          · rw [map_sub, hux, standardLaurentCommonDelta_square, sub_zero]

end Domain
end Projective.Hypersurface
