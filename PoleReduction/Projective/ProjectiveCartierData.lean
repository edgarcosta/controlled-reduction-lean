import PoleReduction.Projective.ProjectiveSheafComparison
import PoleReduction.DifferentialForms.SheafCartierData

/-! # The Cartier ideal of the projective hypersurface on the standard cover -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite
open MvPolynomial HomogeneousLocalization
open Projective.Hypersurface Projective.IdealGlue Projective.DifferentialForms

namespace Projective.GeometricCohomology

section ImageSections

variable {Y : Scheme} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (pY : Y ⟶ Spec (.of R)) (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i]
  (hi : i ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap R A)))

local instance (priority := 100) imageSectionModule (M : Y.Modules) (V : Y.Opens) :
    Module (Y.presheaf.obj (op V)) (M.val.obj (op V)) := (M.val.obj (op V)).isModule

attribute [local instance 2000] Submodule.module
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

private def specImageRingEquiv : A ≃+* Y.presheaf.obj (op (i ''ᵁ ⊤)) :=
  ((Scheme.ΓSpecIso (.of A)).symm ≪≫ (i.appIso ⊤).symm).commRingCatIsoToRingEquiv

private def omegaImageSections (q : Nat) : Forms R A q ≃ₗ[R] SecR pY (omega pY q) (i ''ᵁ ⊤) :=
  (omegaChartSections pY i hi q).symm.trans
    ((((baseLinear pY).obj (omega pY q)).obj.mapIso
      (eqToIso i.image_top_eq_opensRange).op).toLinearEquiv)

set_option maxHeartbeats 1600000 in
-- Transporting the affine section generator involves both top-section ring identifications.
private theorem omegaImageSections_generator (q : Nat) (a : A) (t : Fin q → A) :
    let z := exteriorPower.ιMulti A q (fun l => KaehlerDifferential.D R A (t l))
    omegaImageSections pY i hi q (a • z) = specImageRingEquiv i a •
      (show (omega pY q).val.obj (op (i ''ᵁ ⊤)) from omegaImageSections pY i hi q z) := by
  let M := omega pY q
  let u := (eqToHom i.image_top_eq_opensRange).op
  let z := exteriorPower.ιMulti A q (fun l => KaehlerDifferential.D R A (t l))
  let w := M.val.map u (sheafExteriorSection (cotangentSheaf pY) q (op i.opensRange)
    (fun l => (cotangentDerivation pY).d
      ((IsOpenImmersion.ΓIsoTop i).hom ((Scheme.ΓSpecIso _).inv (t l)))))
  have h (b : A) : omegaImageSections pY i hi q (b • z) = specImageRingEquiv i b • w := by
    change M.val.map u ((omegaChartSections pY i hi q).symm (b • z)) = _
    dsimp only [z]
    rw [omegaChartSections_symm_generator]
    simp only [projectiveTopAlgebraMap]
    erw [(M.val.map u).hom.map_smul]
    have hb : Y.presheaf.map u ((IsOpenImmersion.ΓIsoTop i).hom
        ((Scheme.ΓSpecIso _).inv b)) = specImageRingEquiv i b := by
      let F := Y.presheaf
      have hu : F.map (eqToHom i.image_top_eq_opensRange.symm).op ≫ F.map u = 𝟙 _ := by
        dsimp only [u]
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          CategoryTheory.Functor.map_id]
      exact ConcreteCategory.congr_hom hu ((i.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv b))
    change Y.presheaf.map u ((IsOpenImmersion.ΓIsoTop i).hom ((Scheme.ΓSpecIso _).inv b)) • w = _
    rw [hb]
  have h1 := h 1
  simp only [one_smul, map_one] at h1
  exact (h a).trans (congrArg (fun x => specImageRingEquiv i a • x) h1.symm)

set_option maxHeartbeats 1600000 in
-- Keep the two scalar actions distinct while inducting on the span of exact wedges.
private theorem omegaImageSections_smul (q : Nat) (a : A) (w : Forms R A q) :
    omegaImageSections pY i hi q (a • w) = specImageRingEquiv i a •
      (show (omega pY q).val.obj (op (i ''ᵁ ⊤)) from omegaImageSections pY i hi q w) := by
  let e := omegaImageSections pY i hi q
  have hw : w ∈ Submodule.span A
      (Set.range (fun t : Fin q → A => exteriorPower.ιMulti A q
        (fun l => KaehlerDifferential.D R A (t l)))) :=
    (span_exactWedges R A q).symm ▸ Submodule.mem_top
  suffices ∀ b : A, e (a • (b • w)) = specImageRingEquiv i a •
      (show (omega pY q).val.obj (op (i ''ᵁ ⊤)) from e (b • w)) by
    simpa only [one_smul] using this 1
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t, rfl⟩ := hw
    intro b
    rw [smul_smul]
    dsimp only [e]
    rw [omegaImageSections_generator, omegaImageSections_generator, map_mul, mul_smul]
  | zero => intro b; simp only [smul_zero, map_zero]
  | add x y _ _ hx hy => intro b; simp only [smul_add, map_add, hx, hy]
  | smul c x _ hx => intro b; simpa only [smul_smul] using hx (b * c)

end ImageSections

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] (n : Nat)
variable {d : Nat} (f : Coordinates R n) (hf : f.IsHomogeneous d)

theorem equationIdeal_comap_intersection (I : StandardIntersectionIndex n) :
    (equationIdeal R n f hf).comap (projectiveAffineInclusion R n I) =
      specIdeal (A := .of (StandardIntersectionRing R n I.val))
        (Ideal.span {standardIntersectionEquation R n f hf I}) := by
  rw [projectiveAffineInclusion, projectiveIntersectionIso_inv_ι,
    ← chartToStandardIntersection_awayι R n I I.anchor I.anchor_mem,
    Scheme.IdealSheafData.comap_comp, equationIdeal_comap_chart,
    chartIdeal, comap_specIdeal, Ideal.map_span, Set.image_singleton]
  rfl

abbrev projectiveCartierOpen (I : StandardIntersectionIndex n) : (space R n).affineOpens :=
  ⟨(projectiveAffineInclusion R n I) ''ᵁ ⊤,
    (isAffineOpen_top _).image_of_isOpenImmersion _⟩

def projectiveCartierRingEquiv (I : StandardIntersectionIndex n) :
    StandardIntersectionRing R n I.val ≃+*
      (space R n).presheaf.obj (op (projectiveCartierOpen R n I).val) :=
  specImageRingEquiv (projectiveAffineInclusion R n I)

theorem equationIdeal_on_intersection (I : StandardIntersectionIndex n) :
    (equationIdeal R n f hf).ideal (projectiveCartierOpen R n I) =
      Ideal.span {projectiveCartierRingEquiv R n I (standardIntersectionEquation R n f hf I)} := by
  let j := projectiveAffineInclusion R n I
  let U := (⟨⊤, isAffineOpen_top (Spec (.of (StandardIntersectionRing R n I.val)))⟩ :
    (Spec (.of (StandardIntersectionRing R n I.val))).affineOpens)
  have h := congrArg (fun E => Scheme.IdealSheafData.ideal E U)
    (equationIdeal_comap_intersection R n f hf I)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h
  have hm := congrArg (Ideal.map (j.appIso ⊤).inv.hom) h
  change Ideal.map (j.appIso ⊤).inv.hom
    (Ideal.comap (j.appIso ⊤).inv.hom ((equationIdeal R n f hf).ideal
      (projectiveCartierOpen R n I))) = _ at hm
  rw [Ideal.map_comap_of_surjective (j.appIso ⊤).inv.hom
    (ConcreteCategory.bijective_of_isIso (j.appIso ⊤).inv).surjective] at hm
  simp only [specIdeal, U, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_span, Set.image_singleton, homOfLE_refl, op_id] at hm
  exact hm

theorem projectiveCartierOpen_eq (I : StandardIntersectionIndex n) :
    (projectiveCartierOpen R n I).val = projectiveIntersection R n I :=
  (projectiveAffineInclusion R n I).image_top_eq_opensRange.trans
    (projectiveAffineInclusion_range R n I)

theorem projectiveCartierOpen_le {I J : StandardIntersectionIndex n} (h : I.val ⊆ J.val) :
    (projectiveCartierOpen R n J).val ≤ (projectiveCartierOpen R n I).val := by
  rw [projectiveCartierOpen_eq, projectiveCartierOpen_eq]
  exact projectiveIntersection_antitone R n h

theorem projectiveCartierRingEquiv_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (a : StandardIntersectionRing R n I.val) :
    (space R n).presheaf.map (homOfLE (projectiveCartierOpen_le R n h)).op
        (projectiveCartierRingEquiv R n I a) =
      projectiveCartierRingEquiv R n J (standardIntersectionMap R n h a) := by
  let i := projectiveAffineInclusion R n I
  let j := projectiveAffineInclusion R n J
  let φ := CommRingCat.ofHom (standardIntersectionMap R n h).toRingHom
  have he : (space R n).presheaf.map (homOfLE (projectiveCartierOpen_le R n h)).op ≫
      (j.appIso ⊤).hom = (i.appIso ⊤).hom ≫ (Spec.map φ).appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    change j.appLE _ _ _ = i.appLE _ _ _ ≫ (Spec.map φ).app ⊤
    have hk : Spec.map φ ≫ i = j := projectiveAffineInclusion_restrict R n h
    have htop : (Spec.map φ).app ⊤ = (Spec.map φ).appLE ⊤ ⊤ (by simp) := by
      simp [Scheme.Hom.appLE]
    rw [htop, Scheme.Hom.appLE_comp_appLE]
    simp only [← hk, Scheme.Hom.preimage_top]
  apply (j.appIso ⊤).commRingCatIsoToRingEquiv.injective
  change (j.appIso ⊤).hom
      ((space R n).presheaf.map (homOfLE (projectiveCartierOpen_le R n h)).op
        ((i.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv a))) =
    (j.appIso ⊤).hom ((j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (φ a)))
  rw [Iso.inv_hom_id_apply]
  calc
    _ = (Spec.map φ).appTop ((i.appIso ⊤).hom ((i.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv a))) :=
      ConcreteCategory.congr_hom he ((i.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv a))
    _ = _ := by
      rw [Iso.inv_hom_id_apply]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ).symm a

section Forms


local instance cartierChartSectionModule (M : (space R n).Modules) (V : (space R n).Opens) :
    Module ((space R n).presheaf.obj (op V)) (M.val.obj (op V)) := (M.val.obj (op V)).isModule

/-- Regular forms as sheaf sections on the affine image of a standard intersection. -/
def projectiveCartierForms (I : StandardIntersectionIndex n) (q : Nat) :
    Forms R (StandardIntersectionRing R n I.val) q ≃ₗ[R]
      SecR (toBase R n) (omega (toBase R n) q) (projectiveCartierOpen R n I).val :=
  omegaImageSections (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I) q

set_option maxHeartbeats 1600000 in
-- The two open identifications carry the restriction map between the base-ring section modules.
theorem projectiveCartierForms_restrict {I J : StandardIntersectionIndex n}
    (h : I.val ⊆ J.val) (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    (omega (toBase R n) q).val.map (homOfLE (projectiveCartierOpen_le R n h)).op
      (projectiveCartierForms R n I q w) =
      projectiveCartierForms R n J q (ambientStandardCechRestriction R n q h w) := by
  let F := ((baseLinear (toBase R n)).obj (omega (toBase R n) q)).obj
  let hi := (projectiveAffineInclusion R n I).image_top_eq_opensRange.symm
  let hj := (projectiveAffineInclusion R n J).image_top_eq_opensRange.symm
  let h' := omegaChartRange_le (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion R n J) _ (projectiveAffineInclusion_restrict R n h)
  exact (projectiveSectionTransportInverseRestriction R F hi hj h'
    (projectiveCartierOpen_le R n h) ((projectiveChartSections R n I q).symm w)).trans
    (congrArg (F.mapIso (eqToIso hj).op).toLinearEquiv.symm
      (projectiveChartSections_inv_restrict R n h q w))

set_option maxHeartbeats 1600000 in
-- The generic affine scalar law specializes to the graded localization at this intersection.
theorem projectiveCartierForms_smul (I : StandardIntersectionIndex n) (q : Nat)
    (a : StandardIntersectionRing R n I.val) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveCartierForms R n I q (a • w) = projectiveCartierRingEquiv R n I a •
      (show (omega (toBase R n) q).val.obj (op (projectiveCartierOpen R n I).val)
        from projectiveCartierForms R n I q w) :=
  omegaImageSections_smul (toBase R n) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I) q a w

end Forms

variable [IsDomain R]

theorem projectiveCartierEquation_regular (hf0 : f ≠ 0) (I : StandardIntersectionIndex n) :
    Function.Injective
      (fun a =>
        projectiveCartierRingEquiv R n I (standardIntersectionEquation R n f hf I) * a) := by
  let e := projectiveCartierRingEquiv R n I
  intro a b h
  change e _ * a = e _ * b at h
  apply e.symm.injective
  apply standardIntersectionEquation_mul_injective R n f hf hf0 I
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm h

/-- The Cartier ideal has the scheme structure of the original homogeneous equation. -/
def projectiveCartierData (hf0 : f ≠ 0) : EffectiveCartierData (space R n) :=
  ⟨equationIdeal R n f hf, fun x => by
    have hx : x ∈ (⨆ i, projectiveCover R n i) := by
      rw [projectiveCover_iSup]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    let I : StandardIntersectionIndex n := ⟨{i}, Finset.singleton_nonempty i⟩
    refine ⟨projectiveCartierOpen R n I, ?_,
      projectiveCartierRingEquiv R n I (standardIntersectionEquation R n f hf I),
      equationIdeal_on_intersection R n f hf I, projectiveCartierEquation_regular R n f hf hf0 I⟩
    change x ∈ (projectiveAffineInclusion R n I) ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange, projectiveAffineInclusion_range]
    simpa [I, projectiveIntersection] using hi⟩

end Projective.GeometricCohomology
