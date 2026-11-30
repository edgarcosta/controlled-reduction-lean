import PoleReduction.Projective.StandardIntersectionChartComposition
import PoleReduction.Projective.StandardIntersectionRestriction
import PoleReduction.DifferentialForms.ComplementGlobalForms
import PoleReduction.DifferentialForms.ComplementGlobalDeRham
import PoleReduction.Projective.ComplementGeometricPoleFiltration

/-!
# Actual global forms on the uniform standard intersections

The global complement ring restricts through any selected original chart.
The result is independent of that choice and commutes with every inclusion
of standard intersections. These are the actual ring and form maps needed
to augment the alternating Cech complex by global differential forms.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms

universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

/-- Two selected charts give the same map from the actual global complement
ring, by the already proved original pair compatibility. -/
theorem complementGlobalToStandardIntersection_chart_independent
    (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i j : Fin (n + 1)) (hi : i ∈ I.val) (hj : j ∈ I.val) :
    (complementChartToStandardIntersection R n f hf I i hi).comp
        (complementRestriction R n f hf i) =
      (complementChartToStandardIntersection R n f hf I j hj).comp
        (complementRestriction R n f hf j) := by
  by_cases hij : i = j
  · subst j
    rfl
  · have h := congrArg
      (fun g => (complementOverlapToStandardIntersection R n f hf I i j hi hj hij).comp g)
      (complementRestriction_overlap R n f hf hd i j)
    simpa only [← AlgHom.comp_assoc, complementOverlapToStandardIntersection_left,
      complementOverlapToStandardIntersection_right] using h

/-- Actual global restriction, with a canonical anchor only for its definition. -/
def complementGlobalToStandardIntersection (I : StandardIntersectionIndex n) :
    ComplementRing R n f →ₐ[R] StandardComplementIntersectionRing R n f hf I :=
  (complementChartToStandardIntersection R n f hf I I.anchor I.anchor_mem).comp
    (complementRestriction R n f hf I.anchor)

/-- Global restriction may be computed using every chart present in the intersection. -/
theorem complementGlobalToStandardIntersection_eq_chart
    (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) :
    complementGlobalToStandardIntersection R n f hf I =
      (complementChartToStandardIntersection R n f hf I i hi).comp
        (complementRestriction R n f hf i) :=
  complementGlobalToStandardIntersection_chart_independent R n f hf hd I
    I.anchor i I.anchor_mem hi

/-- Restriction from the actual global complement commutes with each coface. -/
theorem complementGlobalToStandardIntersection_natural
    (hd : 0 < d) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    (standardComplementIntersectionMap R n f hf hIJ).comp
        (complementGlobalToStandardIntersection R n f hf I) =
      complementGlobalToStandardIntersection R n f hf J := by
  rw [complementGlobalToStandardIntersection_eq_chart R n f hf hd J
    I.anchor (hIJ I.anchor_mem)]
  change (standardComplementIntersectionMap R n f hf hIJ).comp
      ((complementChartToStandardIntersection R n f hf I I.anchor I.anchor_mem).comp
        (complementRestriction R n f hf I.anchor)) = _
  rw [← AlgHom.comp_assoc, standardComplementIntersectionMap_chartTo]

/-- Restriction of actual global forms to any standard intersection. -/
def standardGlobalFormRestriction (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (ComplementRing R n f) q →ₗ[R]
      Forms R (StandardComplementIntersectionRing R n f hf I) q :=
  formMapOfHom R _ _ (complementGlobalToStandardIntersection R n f hf I) q

/-- Global form restrictions commute with the actual inclusion maps. -/
theorem standardGlobalFormRestriction_natural
    (hd : 0 < d) {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val)
    (q : Nat) (w : Forms R (ComplementRing R n f) q) :
    formMapOfHom R _ _ (standardComplementIntersectionMap R n f hf hIJ) q
        (standardGlobalFormRestriction R n f hf I q w) =
      standardGlobalFormRestriction R n f hf J q w := by
  have h := LinearMap.congr_fun
    (formMapOfHom_comp_general R (ComplementRing R n f)
      (StandardComplementIntersectionRing R n f hf I)
      (StandardComplementIntersectionRing R n f hf J)
      (complementGlobalToStandardIntersection R n f hf I)
      (standardComplementIntersectionMap R n f hf hIJ) q) w
  rw [complementGlobalToStandardIntersection_natural R n f hf hd hIJ] at h
  exact h

/-- The global form restriction is the composite of the original chart form
restriction and its actual restriction to the intersection. -/
theorem standardGlobalFormRestriction_eq_chart
    (hd : 0 < d) (I : StandardIntersectionIndex n)
    (i : Fin (n + 1)) (hi : i ∈ I.val) (q : Nat)
    (w : Forms R (ComplementRing R n f) q) :
    standardGlobalFormRestriction R n f hf I q w =
      formMapOfHom R _ _ (complementChartToStandardIntersection R n f hf I i hi) q
        (formMapOfHom R _ _ (complementRestriction R n f hf i) q w) := by
  unfold standardGlobalFormRestriction
  rw [complementGlobalToStandardIntersection_eq_chart R n f hf hd I i hi]
  exact (LinearMap.congr_fun
    (formMapOfHom_comp_general R (ComplementRing R n f)
      (ComplementChartRing R n f hf i)
      (StandardComplementIntersectionRing R n f hf I)
      (complementRestriction R n f hf i)
      (complementChartToStandardIntersection R n f hf I i hi) q) w).symm

end Projective.Hypersurface

namespace Projective.Hypersurface

open DifferentialForms LogarithmicLocalizedForms

universe u
variable (R : Type u) [CommRing R] {n d : Nat}
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

variable (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)

/-- The original polynomial chart pole bound restricts to the same bound on
the actual ambient intersection, without a denominator from a coordinate unit. -/
theorem complementAnchorChartToStandardIntersection_mem_pole
    (I : StandardIntersectionIndex (n + 1)) (q m : Nat)
    (w : Forms R (ComplementChartRing R (n + 1) f hf I.anchor) q)
    (hw : w ∈ complementChartPoleForms R f hf I.anchor q m) :
    formMapOfHom R _ _
        (complementChartToStandardIntersection R (n + 1) f hf I I.anchor I.anchor_mem) q w ∈
      localizedPoleForms R (StandardIntersectionRing R (n + 1) I.val)
        (StandardComplementIntersectionRing R (n + 1) f hf I)
        (standardIntersectionEquation R (n + 1) f hf I) q m := by
  let hP : MvPolynomial (Fin (n + 1)) R →ₐ[R]
      StandardIntersectionRing R (n + 1) I.val :=
    (chartToStandardIntersection R (n + 1) I.val I.anchor I.anchor_mem).comp
      (chartAlgEquivFin R (n + 1) I.anchor).symm.toAlgHom
  let hA := complementChartToStandardIntersection R (n + 1) f hf I I.anchor I.anchor_mem
  have heq : hP (DifferentialForms.dehomogenize R I.anchor f) =
      standardIntersectionEquation R (n + 1) f hf I := by
    change chartToStandardIntersection R (n + 1) I.val I.anchor I.anchor_mem
      ((chartAlgEquivFin R (n + 1) I.anchor).symm
        (DifferentialForms.dehomogenize R I.anchor f)) = _
    rw [← chartAlgEquivFin_equation R n f hf I.anchor, AlgEquiv.symm_apply_apply]
  have hcomm : ∀ a : MvPolynomial (Fin (n + 1)) R,
      hA (algebraMap _ (ComplementChartRing R (n + 1) f hf I.anchor) a) =
        algebraMap (StandardIntersectionRing R (n + 1) I.val)
          (StandardComplementIntersectionRing R (n + 1) f hf I) (hP a) := by
    intro a
    exact complementChartToStandardIntersection_map R (n + 1) f hf I I.anchor I.anchor_mem
      ((chartAlgEquivFin R (n + 1) I.anchor).symm a)
  have : IsLocalization.Away (hP (DifferentialForms.dehomogenize R I.anchor f))
      (StandardComplementIntersectionRing R (n + 1) f hf I) := by
    rw [heq]
    infer_instance
  have h := LocalizedFormRestriction.formMapOfHom_mem_localizedPoleForms R
    (MvPolynomial (Fin (n + 1)) R) (ComplementChartRing R (n + 1) f hf I.anchor)
    (StandardIntersectionRing R (n + 1) I.val)
    (StandardComplementIntersectionRing R (n + 1) f hf I)
    hP hA hcomm (DifferentialForms.dehomogenize R I.anchor f) q m w hw
  simpa only [heq] using h

/-- An integral global form of geometric pole at most m keeps that pole bound
on every actual nonempty standard intersection. -/
theorem standardGlobalFormRestriction_mem_pole
    (hd : 0 < d) (I : StandardIntersectionIndex (n + 1)) (q m : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q)
    (hw : w ∈ complementGeometricPoleForms R f hf q m) :
    standardGlobalFormRestriction R (n + 1) f hf I q w ∈
      localizedPoleForms R (StandardIntersectionRing R (n + 1) I.val)
        (StandardComplementIntersectionRing R (n + 1) f hf I)
        (standardIntersectionEquation R (n + 1) f hf I) q m := by
  rw [standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd I I.anchor I.anchor_mem]
  exact complementAnchorChartToStandardIntersection_mem_pole R f hf I q m _
    ((mem_complementGeometricPoleForms_iff R f hf q m w).mp hw I.anchor)

/-- The actual global differential restricts to the actual exterior
differential on every intersection, in every degree. -/
theorem standardGlobalFormRestriction_derivative
    (hd : 0 < d) (I : StandardIntersectionIndex (n + 1)) (q : Nat)
    (w : Forms R (ComplementRing R (n + 1) f) q) :
    standardGlobalFormRestriction R (n + 1) f hf I (q + 1)
        (complementGlobalDerivative R f hf hd q w) =
      exteriorDerivative R (StandardComplementIntersectionRing R (n + 1) f hf I)
        (standardComplementIntersectionPolynomial R (n + 1) f hf I) q
        (standardGlobalFormRestriction R (n + 1) f hf I q w) := by
  let h := complementChartToStandardIntersection R (n + 1) f hf I I.anchor I.anchor_mem
  let r := complementRestriction R (n + 1) f hf I.anchor
  calc
    _ = formMapOfHom R _ _ h (q + 1)
        (formMapOfHom R _ _ r (q + 1) (complementGlobalDerivative R f hf hd q w)) :=
      standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd I I.anchor I.anchor_mem
        (q + 1) (complementGlobalDerivative R f hf hd q w)
    _ = formMapOfHom R _ _ h (q + 1)
        (exteriorDerivative R (ComplementChartRing R (n + 1) f hf I.anchor)
          (DifferentialForms.dehomogenize R I.anchor f) q (formMapOfHom R _ _ r q w)) :=
      congrArg (formMapOfHom R _ _ h (q + 1))
        (complementGlobalDerivative_restrict R f hf hd q w I.anchor)
    _ = exteriorDerivative R (StandardComplementIntersectionRing R (n + 1) f hf I)
        (standardComplementIntersectionPolynomial R (n + 1) f hf I) q
        (formMapOfHom R _ _ h q (formMapOfHom R _ _ r q w)) :=
      formMapOfHom_exteriorDerivative R
        (ComplementChartRing R (n + 1) f hf I.anchor)
        (StandardComplementIntersectionRing R (n + 1) f hf I)
        (DifferentialForms.dehomogenize R I.anchor f)
        (standardComplementIntersectionPolynomial R (n + 1) f hf I) h q _
    _ = _ := congrArg
      (exteriorDerivative R (StandardComplementIntersectionRing R (n + 1) f hf I)
        (standardComplementIntersectionPolynomial R (n + 1) f hf I) q)
      (standardGlobalFormRestriction_eq_chart R (n + 1) f hf hd I I.anchor I.anchor_mem q w).symm

end Projective.Hypersurface
