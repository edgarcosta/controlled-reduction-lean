import PoleReduction.Projective.StandardIntersectionChartEquivalences

/-!
# Pole bounds agree on a chart and its singleton intersection

The uniform singleton uses the actual original open, so its ordinary pole
submodule reflects the original polynomial-chart pole bound as well as
preserving it. The proof transports the regular numerator through the
proved ambient algebra equivalence.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.LocalizedFormRestriction

open DifferentialForms
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

universe u v
variable (R : Type u) (P A Q B : Type v)
  [CommRing R] [CommRing P] [CommRing A] [CommRing Q] [CommRing B]
  [Algebra R P] [Algebra R A] [Algebra R Q] [Algebra R B]
  [Algebra P A] [IsScalarTower R P A] [Algebra Q B] [IsScalarTower R Q B]

/-- A commuting pair of actual algebra equivalences preserves and reflects a fixed pole bound. -/
theorem formMapOfHom_mem_localizedPoleForms_iff
    (eP : P ≃ₐ[R] Q) (eA : A ≃ₐ[R] B)
    (hcomm : ∀ p : P, eA (algebraMap P A p) = algebraMap Q B (eP p))
    (t : P) [IsLocalization.Away t A] [IsLocalization.Away (eP t) B]
    (q m : Nat) (w : Forms R A q) :
    formMapOfHom R A B eA.toAlgHom q w ∈ localizedPoleForms R Q B (eP t) q m ↔
      w ∈ localizedPoleForms R P A t q m := by
  let : IsLocalization.Away (eP.toAlgHom t) B := by
    change IsLocalization.Away (eP t) B
    infer_instance
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨z, rfl⟩ := (formsEquivOfAlgEquiv R P Q eP q).surjective v
    refine ⟨z, (formsEquivOfAlgEquiv R A B eA q).injective ?_⟩
    exact (formMapOfHom_localizedPoleFormMap R P A Q B eP.toAlgHom eA.toAlgHom
      hcomm t q m z).trans hv
  · exact formMapOfHom_mem_localizedPoleForms R P A Q B eP.toAlgHom eA.toAlgHom
      hcomm t q m w

end Projective.LocalizedFormRestriction

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

/-- The anchor of a singleton is its unique chart. -/
theorem standardSingletonIndex_anchor (i : Fin (n + 1)) :
    (standardSingletonIndex n i).anchor = i :=
  Finset.mem_singleton.mp (standardSingletonIndex n i).anchor_mem

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

set_option maxHeartbeats 1600000 in
-- Compare the coefficient actions through the actual localization presentations.
/-- The actual chart restriction reflects its fixed ordinary pole bound on the singleton. -/
theorem complementChartToStandardIntersection_singleton_mem_pole_iff
    (i : Fin (n + 2)) (q m : Nat)
    (w : Forms R (ComplementChartRing R (n + 1) f hf i) q) :
    formMapOfHom R _ _ (complementChartToStandardIntersection R (n + 1) f hf
      (standardSingletonIndex (n + 1) i) i (by simp)) q w ∈
      localizedPoleForms R
        (StandardIntersectionRing R (n + 1) (standardSingletonIndex (n + 1) i).val)
        (StandardComplementIntersectionRing R (n + 1) f hf (standardSingletonIndex (n + 1) i))
        (standardIntersectionEquation R (n + 1) f hf (standardSingletonIndex (n + 1) i)) q m ↔
      w ∈ complementChartPoleForms R f hf i q m := by
  let eP := (chartAlgEquivFin R (n + 1) i).symm.trans
    (standardSingletonChartEquiv R (n + 1) i)
  let eA := standardSingletonComplementEquiv R (n + 1) f hf i
  have heq : eP (DifferentialForms.dehomogenize R i f) =
      standardIntersectionEquation R (n + 1) f hf (standardSingletonIndex (n + 1) i) := by
    change chartToStandardIntersection R (n + 1) {i} i (by simp)
      ((chartAlgEquivFin R (n + 1) i).symm (DifferentialForms.dehomogenize R i f)) = _
    rw [← chartAlgEquivFin_equation R n f hf i, AlgEquiv.symm_apply_apply]
    unfold standardIntersectionEquation
    congr 1
  have hcomm : ∀ a : MvPolynomial (Fin (n + 1)) R,
      eA (algebraMap _ (ComplementChartRing R (n + 1) f hf i) a) =
        algebraMap (StandardIntersectionRing R (n + 1) {i})
          (StandardComplementIntersectionRing R (n + 1) f hf (standardSingletonIndex (n + 1) i))
          (eP a) := by
    intro a
    exact complementChartToStandardIntersection_map R (n + 1) f hf
      (standardSingletonIndex (n + 1) i) i (by simp) ((chartAlgEquivFin R (n + 1) i).symm a)
  let : IsLocalization.Away (eP (DifferentialForms.dehomogenize R i f))
      (StandardComplementIntersectionRing R (n + 1) f hf (standardSingletonIndex (n + 1) i)) := by
    rw [heq]
    infer_instance
  have h := LocalizedFormRestriction.formMapOfHom_mem_localizedPoleForms_iff R
    (MvPolynomial (Fin (n + 1)) R) (ComplementChartRing R (n + 1) f hf i)
    (StandardIntersectionRing R (n + 1) {i})
    (StandardComplementIntersectionRing R (n + 1) f hf (standardSingletonIndex (n + 1) i))
    eP eA hcomm (DifferentialForms.dehomogenize R i f) q m w
  simpa only [heq, eA, standardSingletonComplementEquiv_toAlgHom] using h

end Projective.Hypersurface
