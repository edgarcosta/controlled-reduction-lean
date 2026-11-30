import PoleReduction.Projective.StandardIntersectionLaurentSupport
import PoleReduction.Projective.StandardIntersectionLaurentHorizontal
import PoleReduction.Projective.StandardIntersectionLogarithmicRatioWedge
import PoleReduction.Projective.ExteriorHorizontalAnchor

/-!
# The actual weight-zero image on each standard intersection

The common model consists of the actual Laurent forms of weight zero whose
exterior coefficients are supported on the charts present, and whose Euler
contraction is zero. The original chart map is identified with this model
by wedges of its actual invertible coordinate ratios.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial KaehlerDifferential

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- Actual Laurent forms supported on exterior subsets of the indicated charts. -/
def standardLaurentExteriorSupported (I : Finset (Fin (n + 1))) (q : Nat) :
    Submodule R (Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) where
  carrier := {w | ∀ s : Set.powersetCard (Fin (n + 1)) q, ¬s.val ⊆ I →
    (standardLaurentExteriorBasis R n q).repr w s = 0}
  zero_mem' := by intro s _; simp
  add_mem' := by
    intro x y hx hy s hs
    simp only [map_add, Finsupp.add_apply, hx s hs, hy s hs, add_zero]
  smul_mem' := by
    intro c w hw s hs
    change (standardLaurentExteriorBasis R n q).repr
      ((algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) c) • w) s = 0
    rw [map_smul, Finsupp.smul_apply, hw s hs, smul_zero]

/-- The literal zero-weight Euler-kernel model inside the actual Laurent form module. -/
def standardLaurentZeroHorizontalForms (I : Finset (Fin (n + 1))) :
    (q : Nat) → Submodule R (Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
  | 0 => standardLaurentFormWeight R n 0 0 ⊓ standardLaurentExteriorSupported R n I 0
  | q + 1 =>
    (standardLaurentFormWeight R n (q + 1) 0 ⊓ standardLaurentExteriorSupported R n I (q + 1)) ⊓
      LinearMap.ker ((contraction R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q).restrictScalars R)

/-- The model's weight condition is the original coefficient projection condition. -/
theorem standardLaurentZeroHorizontalForms_weight (I : Finset (Fin (n + 1))) (q : Nat)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q}
    (hw : w ∈ standardLaurentZeroHorizontalForms R n I q) :
    w ∈ standardLaurentFormWeight R n q 0 := by
  cases q with
  | zero => exact hw.1
  | succ q => exact hw.1.1

/-- The model's support condition concerns the literal exterior coordinates. -/
theorem standardLaurentZeroHorizontalForms_supported (I : Finset (Fin (n + 1))) (q : Nat)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q}
    (hw : w ∈ standardLaurentZeroHorizontalForms R n I q) :
    w ∈ standardLaurentExteriorSupported R n I q := by
  cases q with
  | zero => exact hw.2
  | succ q => exact hw.1.2

/-- Every actual weight-zero intersection form has the model's support and Euler kernel. -/
theorem standardIntersectionFormWeight_zero_image (I : StandardIntersectionIndex n) (q : Nat)
    {w : Forms R (StandardIntersectionRing R n I.val) q}
    (hw : w ∈ standardIntersectionFormWeight R n I q 0) :
    standardIntersectionFormToLaurent R n I q w ∈
      standardLaurentZeroHorizontalForms R n I.val q := by
  have hs : standardIntersectionFormToLaurent R n I q w ∈
      standardLaurentExteriorSupported R n I.val q :=
    fun s hs => standardIntersectionFormWeight_zero_supported R n I q hw s hs
  cases q with
  | zero => exact ⟨hw, hs⟩
  | succ q => exact ⟨⟨hw, hs⟩, standardIntersectionFormToLaurent_horizontal R n I q w⟩

/-- An explicit original-intersection form built from the weight-zero exterior coefficients. -/
def standardIntersectionZeroWeightPreimage (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    Forms R (StandardIntersectionRing R n I.val) q :=
  ∑ s : Set.powersetCard (Fin (n + 1)) q,
    if hs : s.val ⊆ I.val then
      (((standardLaurentExteriorBasis R n q).repr w s).coeff 0) •
        standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
          (Set.powersetCard.ofFinEmbEquiv.symm s)
          (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k))
    else 0


/-- Off-anchor coefficients of an actual ratio wedge agree with its exterior basis vector. -/
theorem standardIntersectionLogarithmicRatioWedge_coefficient
    (I : StandardIntersectionIndex n) (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) (hs : s.val ⊆ I.val)
    (t : Set.powersetCard (Fin (n + 1)) q) (ht : I.anchor ∉ t.val) :
    (standardLaurentExteriorBasis R n q).repr
        (standardIntersectionFormToLaurent R n I q
          (standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
            (Set.powersetCard.ofFinEmbEquiv.symm s)
            (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k)))) t =
      Finsupp.single s 1 t := by
  rw [standardIntersectionLogarithmicRatioWedge_toLaurent]
  have hh := exteriorCoefficient_sub_anchor (CHK.LaurentRing (ι := Fin (n + 1)) R)
    (KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R))
    (standardLaurentLogarithmicBasis R n) q I.anchor t ht
    (fun k => standardLaurentLogarithmicBasis R n (Set.powersetCard.ofFinEmbEquiv.symm s k))
    (fun _ => 1)
  simp only [one_smul] at hh
  change (standardLaurentExteriorBasis R n q).repr _ t =
    (standardLaurentExteriorBasis R n q).repr _ t at hh
  rw [hh]
  have hb : exteriorPower.ιMulti (CHK.LaurentRing (ι := Fin (n + 1)) R) q
      (fun k => standardLaurentLogarithmicBasis R n (Set.powersetCard.ofFinEmbEquiv.symm s k)) =
        standardLaurentExteriorBasis R n q s := by
    rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  rw [hb, Module.Basis.repr_self]

/-- The explicit integral preimage matches every off-anchor coefficient of the zero-weight model. -/
theorem standardIntersectionZeroWeightPreimage_coefficient
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (hw : w ∈ standardLaurentZeroHorizontalForms R n I.val q)
    (t : Set.powersetCard (Fin (n + 1)) q) (ht : I.anchor ∉ t.val) :
    (standardLaurentExteriorBasis R n q).repr
      (standardIntersectionFormToLaurent R n I q
        (standardIntersectionZeroWeightPreimage R n I q w)) t =
      (standardLaurentExteriorBasis R n q).repr w t := by
  classical
  let c : Forms R (StandardIntersectionRing R n I.val) q →ₗ[R]
      CHK.LaurentRing (ι := Fin (n + 1)) R :=
    (((standardLaurentExteriorBasis R n q).coord t).restrictScalars R).comp
      (standardIntersectionFormToLaurent R n I q)
  have hc (s : Set.powersetCard (Fin (n + 1)) q) (hs : s.val ⊆ I.val) :
      c (standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
        (Set.powersetCard.ofFinEmbEquiv.symm s)
        (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k))) = Finsupp.single s 1 t :=
    standardIntersectionLogarithmicRatioWedge_coefficient R n I q s hs t ht
  change c (standardIntersectionZeroWeightPreimage R n I q w) = _
  rw [standardIntersectionZeroWeightPreimage, map_sum]
  have hsum : (∑ s : Set.powersetCard (Fin (n + 1)) q,
      c (if hs : s.val ⊆ I.val then
        (((standardLaurentExteriorBasis R n q).repr w s).coeff 0) •
          standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
            (Set.powersetCard.ofFinEmbEquiv.symm s)
            (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k)) else 0)) =
      c (if hs : t.val ⊆ I.val then
        (((standardLaurentExteriorBasis R n q).repr w t).coeff 0) •
          standardIntersectionLogarithmicRatioWedge R n I I.anchor I.anchor_mem q
            (Set.powersetCard.ofFinEmbEquiv.symm t)
            (fun k => hs (Finset.orderEmbOfFin_mem t.val t.property k)) else 0) := by
    apply Finset.sum_eq_single t
    · intro s _ hst
      by_cases hs : s.val ⊆ I.val
      · rw [dite_eq_left hs, map_smul, hc s hs]
        simp [hst]
      · rw [dite_eq_right hs, map_zero]
    · intro h
      exact (h (Finset.mem_univ t)).elim
  rw [hsum]
  by_cases hs : t.val ⊆ I.val
  · rw [dite_eq_left hs, map_smul, hc t hs, Finsupp.single_eq_same, Algebra.smul_def, mul_one]
    exact (standardLaurentFormWeight_zero_coefficient R n q
      (standardLaurentZeroHorizontalForms_weight R n I.val q hw) t).symm
  · rw [dite_eq_right hs, map_zero]
    exact (standardLaurentZeroHorizontalForms_supported R n I.val q hw t hs).symm

/-- Every actual zero-weight supported Euler-horizontal Laurent form lifts on the intersection. -/
theorem standardIntersectionZeroWeightPreimage_toLaurent
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (hw : w ∈ standardLaurentZeroHorizontalForms R n I.val q) :
    standardIntersectionFormToLaurent R n I q
      (standardIntersectionZeroWeightPreimage R n I q w) = w := by
  cases q with
  | zero =>
      apply (standardLaurentExteriorBasis R n 0).repr.injective
      apply Finsupp.ext
      intro t
      apply standardIntersectionZeroWeightPreimage_coefficient R n I 0 w hw t
      have he : t.val = ∅ := Finset.card_eq_zero.mp t.property
      simp [he]
  | succ q =>
      apply horizontal_ext_of_coefficients R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (standardLaurentLogarithmicBasis R n)
        (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q I.anchor
        (standardLaurentEulerFunctional_logarithmic R n I.anchor)
      · exact standardIntersectionFormToLaurent_horizontal R n I q _
      · exact hw.2
      · intro t ht
        exact standardIntersectionZeroWeightPreimage_coefficient R n I (q + 1) w hw t ht

/-- The zero-weight image characterization has no added descent or cohomology hypothesis. -/
theorem mem_range_standardIntersectionFormWeight_zero_iff
    (I : StandardIntersectionIndex n) (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    (∃ v : Forms R (StandardIntersectionRing R n I.val) q,
      v ∈ standardIntersectionFormWeight R n I q 0 ∧
        standardIntersectionFormToLaurent R n I q v = w) ↔
      w ∈ standardLaurentZeroHorizontalForms R n I.val q := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact standardIntersectionFormWeight_zero_image R n I q hv
  · intro hw
    refine ⟨standardIntersectionZeroWeightPreimage R n I q w, ?_,
      standardIntersectionZeroWeightPreimage_toLaurent R n I q w hw⟩
    change standardIntersectionFormToLaurent R n I q _ ∈ standardLaurentFormWeight R n q 0
    rw [standardIntersectionZeroWeightPreimage_toLaurent R n I q w hw]
    exact standardLaurentZeroHorizontalForms_weight R n I.val q hw

end Projective.Hypersurface
