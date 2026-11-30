import PoleReduction.Projective.StandardIntersectionZeroWeightImage
import PoleReduction.Projective.ExteriorSupportedCoefficients

/-!
# The actual supported zero-weight Euler sequence

Supported constant logarithmic exterior forms are spanned over the original
coefficient ring by their supported coordinate wedges. Euler contraction
preserves these actual modules, and exterior multiplication by any present
chart coordinate gives an integral local section onto its kernel.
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

/-- The supported constant logarithmic exterior module inside the actual Laurent forms. -/
def standardLaurentZeroSupportedForms (I : Finset (Fin (n + 1))) (q : Nat) :
    Submodule R (Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :=
  standardLaurentFormWeight R n q 0 ⊓ standardLaurentExteriorSupported R n I q

/-- Weight zero is equivalent to all actual logarithmic coefficients coming from the base ring. -/
theorem standardLaurentFormWeight_zero_iff (q : Nat)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q) :
    w ∈ standardLaurentFormWeight R n q 0 ↔
      ∀ s : Set.powersetCard (Fin (n + 1)) q, ∃ c : R,
        (standardLaurentExteriorBasis R n q).repr w s =
          algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) c := by
  constructor
  · intro hw s
    exact ⟨_, standardLaurentFormWeight_zero_coefficient R n q hw s⟩
  · intro hw
    refine ⟨w, ?_⟩
    apply (standardLaurentExteriorBasis R n q).repr.injective
    apply Finsupp.ext
    intro s
    rw [standardLaurentFormWeightProjection_repr, standardLaurentWeightProjection_apply]
    obtain ⟨c, hc⟩ := hw s
    rw [hc]
    change AddMonoidAlgebra.single 0 ((AddMonoidAlgebra.single 0 c).coeff 0) =
      AddMonoidAlgebra.single 0 c
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- Any supported wedge of actual logarithmic coordinate vectors belongs to the constant module. -/
theorem standardLaurentLogarithmicWedge_mem (I : Finset (Fin (n + 1))) (q : Nat)
    (v : Fin q → Fin (n + 1)) (hv : ∀ k, v k ∈ I) :
    exteriorPower.ιMulti (CHK.LaurentRing (ι := Fin (n + 1)) R) q
        (fun k => standardLaurentLogarithmicBasis R n (v k)) ∈
      standardLaurentZeroSupportedForms R n I q := by
  constructor
  · apply (standardLaurentFormWeight_zero_iff R n q _).mpr
    intro s
    exact exteriorCoefficient_basis_integral R (CHK.LaurentRing (ι := Fin (n + 1)) R)
      (KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R))
      (standardLaurentLogarithmicBasis R n) q v s
  · intro s hs
    exact exteriorCoefficient_basis_supported (CHK.LaurentRing (ι := Fin (n + 1)) R)
      (KaehlerDifferential R (CHK.LaurentRing (ι := Fin (n + 1)) R))
      (standardLaurentLogarithmicBasis R n) q I v hv s hs

/-- Each supported logarithmic exterior basis vector is an actual integral generator. -/
theorem standardLaurentExteriorBasis_mem_zeroSupported
    (I : Finset (Fin (n + 1))) (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) (hs : s.val ⊆ I) :
    standardLaurentExteriorBasis R n q s ∈ standardLaurentZeroSupportedForms R n I q := by
  rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact standardLaurentLogarithmicWedge_mem R n I q _
    (fun k => hs (Finset.orderEmbOfFin_mem s.val s.property k))

/-- The actual supported zero-weight module is the integral span of its supported basis wedges. -/
theorem standardLaurentZeroSupportedForms_eq_span (I : Finset (Fin (n + 1))) (q : Nat) :
    standardLaurentZeroSupportedForms R n I q =
      Submodule.span R {w | ∃ s : Set.powersetCard (Fin (n + 1)) q,
        s.val ⊆ I ∧ standardLaurentExteriorBasis R n q s = w} := by
  classical
  apply le_antisymm
  · intro w hw
    rw [← (standardLaurentExteriorBasis R n q).sum_repr w]
    apply Submodule.sum_mem
    intro s _
    by_cases hs : s.val ⊆ I
    · rw [standardLaurentFormWeight_zero_coefficient R n q hw.1 s,
        IsScalarTower.algebraMap_smul (CHK.LaurentRing (ι := Fin (n + 1)) R)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
    · rw [hw.2 s hs, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro w ⟨s, hs, rfl⟩
    exact standardLaurentExteriorBasis_mem_zeroSupported R n I q s hs

/-- Euler contraction of an actual supported constant wedge remains supported and constant. -/
theorem standardLaurentZeroSupportedForms_contraction
    (I : Finset (Fin (n + 1))) (q : Nat)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) (q + 1)}
    (hw : w ∈ standardLaurentZeroSupportedForms R n I (q + 1)) :
    contraction R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q w ∈
      standardLaurentZeroSupportedForms R n I q := by
  rw [standardLaurentZeroSupportedForms_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨s, hs, rfl⟩ := hw
      rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        contraction_ιMulti]
      simp only [Function.comp_apply, standardLaurentEulerFunctional_logarithmic, one_smul]
      apply Submodule.sum_mem
      intro k _
      apply (standardLaurentZeroSupportedForms R n I q).toAddSubgroup.zsmul_mem
      exact standardLaurentLogarithmicWedge_mem R n I q
        (fun l => Set.powersetCard.ofFinEmbEquiv.symm s (k.succAbove l))
        (fun l => hs (Finset.orderEmbOfFin_mem s.val s.property (k.succAbove l)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      change contraction R _ _ q ((algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) c) • x) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

/-- Multiplication by a logarithmic coordinate present on the intersection preserves the module. -/
theorem standardLaurentZeroSupportedForms_wedge
    (I : Finset (Fin (n + 1))) (q : Nat) (i : Fin (n + 1)) (hi : i ∈ I)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q}
    (hw : w ∈ standardLaurentZeroSupportedForms R n I q) :
    wedgeLeft R (CHK.LaurentRing (ι := Fin (n + 1)) R) q
        (standardLaurentLogarithmicBasis R n i) w ∈
      standardLaurentZeroSupportedForms R n I (q + 1) := by
  rw [standardLaurentZeroSupportedForms_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨s, hs, rfl⟩ := hw
      rw [standardLaurentExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        wedgeLeft_ιMulti]
      have he : Fin.cons (standardLaurentLogarithmicBasis R n i)
          (standardLaurentLogarithmicBasis R n ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
          (fun k => standardLaurentLogarithmicBasis R n
            ((Fin.cons i (fun l => Set.powersetCard.ofFinEmbEquiv.symm s l) :
              Fin (q + 1) → Fin (n + 1)) k)) := by
        funext k
        exact Fin.cases rfl (fun _ => rfl) k
      rw [he]
      exact standardLaurentLogarithmicWedge_mem R n I (q + 1) _
        (fun k => Fin.cases hi (fun l => hs (Finset.orderEmbOfFin_mem s.val s.property l)) k)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      change wedgeLeft R _ q (standardLaurentLogarithmicBasis R n i)
        ((algebraMap R (CHK.LaurentRing (ι := Fin (n + 1)) R) c) • x) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

/-- Euler contraction lands in the actual supported zero-weight Euler kernel. -/
theorem standardLaurentZeroSupportedForms_contraction_horizontal
    (I : Finset (Fin (n + 1))) (q : Nat)
    {w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) (q + 1)}
    (hw : w ∈ standardLaurentZeroSupportedForms R n I (q + 1)) :
    contraction R (CHK.LaurentRing (ι := Fin (n + 1)) R)
        (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q w ∈
      standardLaurentZeroHorizontalForms R n I q := by
  cases q with
  | zero => exact standardLaurentZeroSupportedForms_contraction R n I 0 hw
  | succ q => exact ⟨standardLaurentZeroSupportedForms_contraction R n I (q + 1) hw,
      contraction_contraction R _ _ q w⟩


/-- Wedging an actual Euler-horizontal form by a present anchor gives an integral Euler lift. -/
theorem standardLaurentZeroHorizontalForms_anchor_lift
    (I : Finset (Fin (n + 1))) (q : Nat) (i : Fin (n + 1)) (hi : i ∈ I)
    (w : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) q)
    (hw : w ∈ standardLaurentZeroHorizontalForms R n I q) :
    ∃ v : Forms R (CHK.LaurentRing (ι := Fin (n + 1)) R) (q + 1),
      v ∈ standardLaurentZeroSupportedForms R n I (q + 1) ∧
        contraction R (CHK.LaurentRing (ι := Fin (n + 1)) R)
          (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q v = w := by
  refine ⟨wedgeLeft R _ q (standardLaurentLogarithmicBasis R n i) w,
    standardLaurentZeroSupportedForms_wedge R n I q i hi
      ⟨standardLaurentZeroHorizontalForms_weight R n I q hw,
        standardLaurentZeroHorizontalForms_supported R n I q hw⟩, ?_⟩
  cases q with
  | zero =>
      rw [contraction_wedgeLeft_zero, standardLaurentEulerFunctional_logarithmic, one_smul]
  | succ q =>
      rw [contraction_wedgeLeft_add, standardLaurentEulerFunctional_logarithmic, one_smul,
        show contraction R (CHK.LaurentRing (ι := Fin (n + 1)) R)
          (eulerFunctional R _ (intersectionMonomial R n Finset.univ)) q w = 0 from hw.2,
        map_zero, sub_zero]

end Projective.Hypersurface
