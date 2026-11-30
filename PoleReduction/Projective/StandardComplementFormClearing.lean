import PoleReduction.Projective.StandardComplementPrincipalCover
import PoleReduction.Projective.StandardComplementRestrictionForms

/-!
# Actual form denominators clear by a global affine chart element

The principal-localization presentation supplies an integral numerator on
the smaller intersection. The proved divisibility by a power of `x_j^d/f`
then gives clearing by a power of the original global cover element.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module
attribute [local instance 2100] deRhamStandardIntersectionCoefficientSMul
  standardAnchorChartCoefficientSMul

variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

set_option maxHeartbeats 1000000 in
-- Compare the actual ring and form actions through the original localization map.
/-- Every form on the intersection with one additional chart becomes the
restriction of a form on the original intersection after multiplication
by a power of that original global chart element. -/
theorem standardComplementIntersectionForm_clear_chartElement
    (hd : 0 < d) (I : StandardIntersectionIndex n) (j : Fin (n + 1)) (hj : j ∉ I.val)
    (q : Nat)
    (w : Forms R (StandardComplementIntersectionRing R n f hf
      ⟨insert j I.val, Finset.insert_nonempty j I.val⟩) q) :
    ∃ k : Nat, ∃ v : Forms R (StandardComplementIntersectionRing R n f hf I) q,
      formMapOfHom R _ _
          (standardComplementIntersectionMap R n f hf (Finset.subset_insert j I.val)) q v =
        complementGlobalToStandardIntersection R n f hf
            ⟨insert j I.val, Finset.insert_nonempty j I.val⟩
              (complementChartElement R n f hf j) ^ k • w := by
  let J : StandardIntersectionIndex n := ⟨insert j I.val, Finset.insert_nonempty j I.val⟩
  let AI := StandardComplementIntersectionRing R n f hf I
  let AJ := StandardComplementIntersectionRing R n f hf J
  let g := standardComplementIntersectionMap R n f hf
    (show I.val ⊆ J.val from Finset.subset_insert j I.val)
  let u := algebraMap (StandardIntersectionRing R n I.val) AI
    (standardIntersectionRestrictionDenominator R n I J)
  let si := complementGlobalToStandardIntersection R n f hf I
    (complementChartElement R n f hf j)
  let sj := complementGlobalToStandardIntersection R n f hf J
    (complementChartElement R n f hf j)
  let : Algebra AI AJ := g.toAlgebra
  let : IsScalarTower R AI AJ := IsScalarTower.of_algHom g
  let : Module AI (Forms R AJ q) := formsScalarModule R AJ AI q
  have : IsLocalizedModule (.powers u) (formMapAlgebraLinear R AI AJ q) :=
    standardComplementIntersectionFormMap_isLocalizedModule R n f hf
      (show I.val ⊆ J.val from Finset.subset_insert j I.val) q
  obtain ⟨⟨v, ⟨_, k, rfl⟩⟩, hv⟩ :=
    IsLocalizedModule.surj (.powers u) (formMapAlgebraLinear R AI AJ q) w
  change g (u ^ k) • w = formMapOfHom R AI AJ g q v at hv
  obtain ⟨z, hz⟩ :=
    standardComplementRestrictionDenominator_dvd_chartElement_power R n f hf hd I j hj
  change si ^ I.val.card = u * z at hz
  have hs : g si = sj :=
    AlgHom.congr_fun (complementGlobalToStandardIntersection_natural R n f hf hd
      (show I.val ⊆ J.val from Finset.subset_insert j I.val))
      (complementChartElement R n f hf j)
  refine ⟨I.val.card * k, z ^ k • v, ?_⟩
  change formMapOfHom R AI AJ g q (z ^ k • v) = sj ^ (I.val.card * k) • w
  calc
    formMapOfHom R AI AJ g q (z ^ k • v) = g (z ^ k) • formMapOfHom R AI AJ g q v :=
      formMapOfHom_smul R AI AJ g q (z ^ k) v
    _ = g (z ^ k) • (g (u ^ k) • w) := by rw [hv]
    _ = g ((u * z) ^ k) • w := by
      have hcoeff : g (z ^ k) * g (u ^ k) = g ((u * z) ^ k) := by
        rw [← map_mul, ← mul_pow, mul_comm z u]
      exact (mul_smul (g (z ^ k)) (g (u ^ k)) w).symm.trans
        (congrArg (fun c : AJ => c • w) hcoeff)
    _ = g ((si ^ I.val.card) ^ k) • w :=
      congrArg (fun c : AI => g (c ^ k) • w) hz.symm
    _ = sj ^ (I.val.card * k) • w := by
      have hcoeff : g ((si ^ I.val.card) ^ k) = sj ^ (I.val.card * k) := by
        rw [← pow_mul, map_pow, hs]
      exact congrArg (fun c : AJ => c • w) hcoeff

end Projective.Hypersurface
