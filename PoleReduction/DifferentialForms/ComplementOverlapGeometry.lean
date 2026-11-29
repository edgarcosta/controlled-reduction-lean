import PoleReduction.DifferentialForms.ComplementOverlapAlgebra
import PoleReduction.DifferentialForms.ComplementChartGeometry

/-! # The common overlap ring represents the geometric chart intersection

The square is obtained from localization base change and the already proved
projective chart pullback. The explicit ring restrictions are the projections.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace Projective.Hypersurface

universe u
variable (R : Type u) [CommRing R] (n : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Localizing the projective overlap is the base change of the left chart localization. -/
theorem complementOverlap_localization_isPullback {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (OverlapRing R n i j)
        (ComplementOverlapRing R n f hf i j))))
      (Spec.map (CommRingCat.ofHom (complementOverlapLeft R n f hf i j).toRingHom))
      (Spec.map (CommRingCat.ofHom (overlapLeft R n i j)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ChartRing R n i)
        (ComplementChartRing R n f hf i)))) := by
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization (overlapLeft R n i j)
    (complementOverlapLeft R n f hf i j).toRingHom _
    (Submonoid.powers (chartEquation R n f hf i))
  ext a
  exact complementOverlapLeft_map R n f hf i j a

/-- Restricting on the left commutes with the original chart inclusions. -/
theorem complementOverlapLeft_spec {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (complementOverlapLeft R n f hf i j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartRing R n i)
          (ComplementChartRing R n f hf i))) =
      Spec.map (CommRingCat.ofHom (algebraMap (OverlapRing R n i j)
        (ComplementOverlapRing R n f hf i j))) ≫
        Spec.map (CommRingCat.ofHom (overlapLeft R n i j)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact complementOverlapLeft_map R n f hf i j a

/-- Restricting on the right commutes with the original chart inclusions. -/
theorem complementOverlapRight_spec {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (i j : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (complementOverlapRight R n f hf i j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartRing R n j)
          (ComplementChartRing R n f hf j))) =
      Spec.map (CommRingCat.ofHom (algebraMap (OverlapRing R n i j)
        (ComplementOverlapRing R n f hf i j))) ≫
        Spec.map (CommRingCat.ofHom (overlapRight R n i j)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact complementOverlapRight_map R n f hf i j a

set_option maxHeartbeats 800000 in
-- The original scheme inclusions and explicit localization projections are elaborated together.
/-- The actual complement overlap is the fiber product of the two original complement charts. -/
theorem complementOverlap_isPullback {d : ℕ} (f : Coordinates R n)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (i j : Fin (n + 1)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (complementOverlapLeft R n f hf i j).toRingHom))
      (Spec.map (CommRingCat.ofHom (complementOverlapRight R n f hf i j).toRingHom))
      (complementChartMap R n f hf hd i) (complementChartMap R n f hf hd j) := by
  let l := Spec.map (CommRingCat.ofHom (complementOverlapLeft R n f hf i j).toRingHom)
  let r := Spec.map (CommRingCat.ofHom (complementOverlapRight R n f hf i j).toRingHom)
  let u := Spec.map (CommRingCat.ofHom (algebraMap (OverlapRing R n i j)
    (ComplementOverlapRing R n f hf i j)))
  let xi := Spec.map (CommRingCat.ofHom (algebraMap (ChartRing R n i)
    (ComplementChartRing R n f hf i)))
  let xj := Spec.map (CommRingCat.ofHom (algebraMap (ChartRing R n j)
    (ComplementChartRing R n f hf j)))
  let oi := Spec.map (CommRingCat.ofHom (overlapLeft R n i j))
  let oj := Spec.map (CommRingCat.ofHom (overlapRight R n i j))
  let pi := Proj.awayι (grading R n) (X i) (isHomogeneous_X R i) (by decide)
  let pj := Proj.awayι (grading R n) (X j) (isHomogeneous_X R j) (by decide)
  have hL : l ≫ xi = u ≫ oi := complementOverlapLeft_spec R n f hf i j
  have hR : r ≫ xj = u ≫ oj := complementOverlapRight_spec R n f hf i j
  have ho : IsPullback oi oj pi pj := overlap_isPullback R n i j
  have hp : IsPullback l (u ≫ oj) (xi ≫ pi) pj :=
    (complementOverlap_localization_isPullback R n f hf i j).flip.paste_vert ho
  have hw : l ≫ complementChartMap R n f hf hd i =
      r ≫ complementChartMap R n f hf hd j := by
    apply (cancel_mono (complementOpen R n f).ι).mp
    simp only [Category.assoc, complementChartMap_ι]
    change l ≫ (xi ≫ pi) = r ≫ (xj ≫ pj)
    rw [← Category.assoc, hL, Category.assoc, ho.w, ← Category.assoc, ← hR, Category.assoc]
  refine IsPullback.mk' hw ?_ ?_
  · intro T a b hab hab'
    apply hp.hom_ext hab
    rw [← hR, ← Category.assoc, ← Category.assoc, hab']
  · intro T a b hab
    have habP := congrArg (fun z => z ≫ (complementOpen R n f).ι) hab
    simp only [Category.assoc, complementChartMap_ι] at habP
    have hc : a ≫ (xi ≫ pi) = (b ≫ xj) ≫ pj := by
      simpa only [complementChartι, xi, xj, pi, pj, Category.assoc] using habP
    obtain ⟨c, hc₁, hc₂⟩ := hp.exists_lift a (b ≫ xj) hc
    refine ⟨c, hc₁, ?_⟩
    apply (cancel_mono xj).mp
    rw [Category.assoc, hR, hc₂]

end Projective.Hypersurface
