import PoleReduction.Toric.ToricChartGluing
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Toric schemes from smooth fans

The Laurent overlap equivalences give the transitions in `Scheme.GlueData`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MvPolynomial
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

private def sectionMap {Y : Scheme} {A : Type} [CommRing A]
    (g : Y ⟶ Spec (CommRingCat.of A)) : A →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop).hom

private def sectionMorphism {Y : Scheme} {A : Type} [CommRing A]
    (g : A →+* Γ(Y, ⊤)) : Y ⟶ Spec (CommRingCat.of A) :=
  Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g)

private lemma sectionMap_injective {Y : Scheme} {A : Type} [CommRing A] :
    Function.Injective (sectionMap (Y := Y) (A := A)) := by
  intro g h he
  apply ext_to_Spec
  exact ConcreteCategory.hom_injective he

@[simp] private lemma sectionMap_sectionMorphism {Y : Scheme} {A : Type} [CommRing A]
    (g : A →+* Γ(Y, ⊤)) : sectionMap (sectionMorphism g) = g := by
  simp [sectionMorphism, sectionMap, ← Category.assoc]

@[simp] private lemma sectionMap_comp_spec {Y : Scheme} {A B : Type} [CommRing A]
    [CommRing B] (g : Y ⟶ Spec (CommRingCat.of B)) (h : A →+* B) :
    sectionMap (g ≫ Spec.map (CommRingCat.ofHom h)) = (sectionMap g).comp h := by
  simp only [sectionMap, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_assoc]
  rfl

variable {R : Type} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

private abbrev chartScheme : Scheme := Spec (CommRingCat.of (MvPolynomial σ R))

private abbrev overlapScheme (c d : F.Cone) : Scheme :=
  Spec (CommRingCat.of (Localization.Away (F.overlapElement c d)))

private def overlapInclusion (c d : F.Cone) : F.overlapScheme c d ⟶ chartScheme (R := R) (σ := σ) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

private instance (c d : F.Cone) : IsOpenImmersion (F.overlapInclusion c d) := by
  unfold overlapInclusion
  infer_instance

private def overlapTransition (c d : F.Cone) : F.overlapScheme c d ⟶ F.overlapScheme d c :=
  Spec.map (CommRingCat.ofHom (F.overlapEquiv c d).toRingHom)

@[simp] private lemma sectionMap_inclusion {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) :
    sectionMap (g ≫ F.overlapInclusion c d) =
      (sectionMap g).comp (algebraMap _ _) := by
  exact sectionMap_comp_spec g _

@[simp] private lemma sectionMap_transition {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) :
    sectionMap (g ≫ F.overlapTransition c d) =
      (sectionMap g).comp (F.overlapHom c d).toRingHom := by
  exact sectionMap_comp_spec g _

private lemma overlapElement_self (c : F.Cone) : F.overlapElement c c = 1 := by
  have hr : F.commonRays c c = Finset.univ := by
    ext i
    simp [F.mem_commonRays, show ∃ j, F.basis c j = F.basis c i from ⟨i, rfl⟩]
  simp [overlapElement, hr]

private instance (c : F.Cone) : IsIso (F.overlapInclusion c c) := by
  have hu : IsUnit (F.overlapElement c c) := by rw [F.overlapElement_self]; exact isUnit_one
  let e := IsLocalization.atUnit (MvPolynomial σ R)
    (Localization.Away (F.overlapElement c c)) (F.overlapElement c c) hu
  have he : CommRingCat.ofHom (algebraMap (MvPolynomial σ R)
      (Localization.Away (F.overlapElement c c))) = (e.toRingEquiv.toCommRingCatIso).hom := rfl
  unfold overlapInclusion
  rw [he]
  infer_instance

private lemma overlapTransition_self (c : F.Cone) : F.overlapTransition c c = 𝟙 _ := by
  apply Spec.map_eq_id.mpr
  apply CommRingCat.hom_ext
  change (F.overlapHom c c).toRingHom = RingHom.id _
  apply IsLocalization.ringHom_ext (Submonoid.powers (F.overlapElement c c))
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (F.overlapHom c c).commutes r
  · intro j
    simp [RingHom.comp_apply, F.overlapHom_X, F.transitionPoint_self]

private lemma inclusion_coordinate_isUnit {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) (i : σ) (hi : i ∉ F.commonRays c d) :
    IsUnit (sectionMap (g ≫ F.overlapInclusion c d) (X i)) := by
  rw [F.sectionMap_inclusion]
  exact (F.isUnit_overlapPoint c d i hi).map (sectionMap g)

private lemma transition_coordinate {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) (i : σ) :
    sectionMap (g ≫ F.overlapTransition c d ≫ F.overlapInclusion d c) (X i) =
      F.transitionPoint c d (fun j => sectionMap (g ≫ F.overlapInclusion c d) (X j)) i := by
  rw [← Category.assoc, sectionMap_inclusion, sectionMap_transition]
  change (sectionMap g) (F.overlapHom c d (algebraMap _ _ (X i))) = _
  rw [F.overlapHom_X, F.map_transitionPoint (sectionMap g) c d _ (F.isUnit_overlapPoint c d)]
  simp only [F.sectionMap_inclusion]
  rfl

private lemma transition_constant {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) (r : R) :
    sectionMap (g ≫ F.overlapTransition c d ≫ F.overlapInclusion d c) (C r) =
      sectionMap (g ≫ F.overlapInclusion c d) (C r) := by
  rw [← Category.assoc, sectionMap_inclusion, sectionMap_transition, sectionMap_inclusion]
  exact congrArg (sectionMap g) ((F.overlapHom c d).commutes r)

omit [DecidableEq σ] in
private lemma transition_coordinate_isUnit {A : Type} [CommRing A]
    (c d e : F.Cone) (x : σ → A)
    (hcd : ∀ i ∉ F.commonRays c d, IsUnit (x i))
    (hce : ∀ i ∉ F.commonRays c e, IsUnit (x i)) :
    ∀ i ∉ F.commonRays d e, IsUnit (F.transitionPoint c d x i) := by
  classical
  intro i hi
  by_cases hic : i ∈ F.commonRays d c
  · obtain ⟨j, hj⟩ := F.mem_commonRays.mp hic
    obtain ⟨v, hv⟩ := F.transitionPoint_common c d x hcd j i hj.symm
    rw [hv]
    apply v.isUnit.mul
    apply hce j
    intro hje
    obtain ⟨k, hk⟩ := F.mem_commonRays.mp hje
    exact hi (F.mem_commonRays.mpr ⟨k, hk.trans hj⟩)
  · exact F.isUnit_transitionPoint c d x hcd i hic

private def overlapLift {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ chartScheme (R := R) (σ := σ))
    (h : IsUnit (sectionMap g (F.overlapElement c d))) : Y ⟶ F.overlapScheme c d :=
  sectionMorphism (IsLocalization.Away.lift (F.overlapElement c d) h)

@[reassoc (attr := simp)] private lemma overlapLift_inclusion {Y : Scheme} (c d : F.Cone)
    (g : Y ⟶ chartScheme (R := R) (σ := σ))
    (h : IsUnit (sectionMap g (F.overlapElement c d))) :
    F.overlapLift c d g h ≫ F.overlapInclusion c d = g := by
  apply sectionMap_injective
  simp [overlapLift]

private lemma triple_overlap_isUnit {Y : Scheme} (c d e : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) (h : Y ⟶ F.overlapScheme c e)
    (he : g ≫ F.overlapInclusion c d = h ≫ F.overlapInclusion c e) :
    IsUnit (sectionMap (g ≫ F.overlapTransition c d ≫ F.overlapInclusion d c)
      (F.overlapElement d e)) := by
  rw [overlapElement, map_prod]
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [F.transition_coordinate]
  apply F.transition_coordinate_isUnit c d e _
    (F.inclusion_coordinate_isUnit c d g) _ i (Finset.mem_compl.mp hi)
  intro j hj
  rw [he]
  exact F.inclusion_coordinate_isUnit c e h j hj

private lemma transition_triangle {Y : Scheme} (c d e : F.Cone)
    (g : Y ⟶ F.overlapScheme c d) (h : Y ⟶ F.overlapScheme c e)
    (k : Y ⟶ F.overlapScheme d e)
    (he : g ≫ F.overlapInclusion c d = h ≫ F.overlapInclusion c e)
    (hk : k ≫ F.overlapInclusion d e =
      g ≫ F.overlapTransition c d ≫ F.overlapInclusion d c) :
    k ≫ F.overlapTransition d e ≫ F.overlapInclusion e d =
      h ≫ F.overlapTransition c e ≫ F.overlapInclusion e c := by
  apply sectionMap_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [F.transition_constant, F.transition_constant, hk, F.transition_constant, he]
  · intro i
    rw [F.transition_coordinate, F.transition_coordinate, hk]
    simp_rw [F.transition_coordinate]
    rw [F.transitionPoint_trans]
    · rw [he]
    · intro j hj
      rcases hj with hj | hj
      · exact F.inclusion_coordinate_isUnit c d g j hj
      · rw [he]
        exact F.inclusion_coordinate_isUnit c e h j hj

@[reassoc (attr := simp)] private lemma overlapTransition_comp (c d : F.Cone) :
    F.overlapTransition c d ≫ F.overlapTransition d c = 𝟙 _ := by
  unfold overlapTransition
  rw [← Spec.map_comp]
  apply Spec.map_eq_id.mpr
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (F.overlapHom_comp_overlapHom d c)

private def tripleTransition (c d e : F.Cone) :
    pullback (F.overlapInclusion c d) (F.overlapInclusion c e) ⟶
      pullback (F.overlapInclusion d e) (F.overlapInclusion d c) :=
  pullback.lift
    (F.overlapLift d e
      (pullback.fst _ _ ≫ F.overlapTransition c d ≫ F.overlapInclusion d c)
      (F.triple_overlap_isUnit c d e (pullback.fst _ _) (pullback.snd _ _) pullback.condition))
    (pullback.fst _ _ ≫ F.overlapTransition c d)
    (by simp)

@[reassoc (attr := simp)] private lemma tripleTransition_snd (c d e : F.Cone) :
    F.tripleTransition c d e ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ F.overlapTransition c d := by
  exact pullback.lift_snd _ _ _

@[reassoc (attr := simp)] private lemma tripleTransition_fst_inclusion (c d e : F.Cone) :
    F.tripleTransition c d e ≫ pullback.fst _ _ ≫ F.overlapInclusion d e =
      pullback.fst _ _ ≫ F.overlapTransition c d ≫ F.overlapInclusion d c := by
  simp only [tripleTransition, pullback.lift_fst_assoc, overlapLift_inclusion]

@[reassoc (attr := simp)] private lemma tripleTransition_fst_transition (c d e : F.Cone) :
    F.tripleTransition c d e ≫ pullback.fst _ _ ≫
        F.overlapTransition d e ≫ F.overlapInclusion e d =
      pullback.snd _ _ ≫ F.overlapTransition c e ≫ F.overlapInclusion e c := by
  simpa only [Category.assoc] using
    F.transition_triangle c d e (pullback.fst _ _) (pullback.snd _ _)
      (F.tripleTransition c d e ≫ pullback.fst _ _) pullback.condition
      (by simpa only [Category.assoc] using F.tripleTransition_fst_inclusion c d e)

private lemma tripleTransition_cocycle (c d e : F.Cone) :
    F.tripleTransition c d e ≫ F.tripleTransition d e c ≫ F.tripleTransition e c d = 𝟙 _ := by
  rw [← cancel_mono (pullback.snd (F.overlapInclusion c d) (F.overlapInclusion c e)),
    ← cancel_mono (F.overlapInclusion c e)]
  simp only [Category.assoc, tripleTransition_snd, Category.id_comp,
    tripleTransition_fst_transition, tripleTransition_snd_assoc, overlapTransition_comp_assoc]
  exact pullback.condition

/-- Gluing data for the affine cone charts and their Laurent changes of coordinates. -/
def schemeGlueData : Scheme.GlueData where
  J := F.Cone
  U _ := chartScheme (R := R) (σ := σ)
  V p := F.overlapScheme p.1 p.2
  f := F.overlapInclusion
  t := F.overlapTransition
  t_id := F.overlapTransition_self
  t' := F.tripleTransition
  t_fac := F.tripleTransition_snd
  cocycle := F.tripleTransition_cocycle
  f_open _ _ := inferInstance

end Projective.ToricChart.SmoothFan

namespace Projective.ToricChart.SmoothFan

open Projective.ToricChart

variable {R : Type} [CommRing R] {sigma : Type} [Fintype sigma] [DecidableEq sigma]
  {f : AddMonoidAlgebra R (sigma -> Int)} (F : SmoothFan f)

theorem exists_scheme_affine_cover_with_overlap_isomorphisms :
    ∃ X : Scheme, ∃ U : F.Cone -> Scheme,
      ∃ j : (c : F.Cone) -> (U c ⟶ X),
        (∀ c, Nonempty (U c ≅
          Scheme.Spec.obj (Opposite.op (CommRingCat.of (MvPolynomial sigma R))))) ∧
        (∀ c, IsOpenImmersion (j c)) ∧
        (∀ x : X, ∃ c y, j c y = x) ∧
        (∀ c c', Nonempty
          (CategoryTheory.Limits.pullback (j c) (j c') ≅
            Scheme.Spec.obj (Opposite.op
              (CommRingCat.of (Localization.Away (F.overlapElement c c')))))) := by
  let D := F.schemeGlueData
  refine ⟨D.glued, D.U, D.ι, ?_, ?_, ?_, ?_⟩
  · intro c
    exact ⟨Iso.refl _⟩
  · intro c
    exact D.ι_isOpenImmersion c
  · exact D.ι_jointly_surjective
  · intro c d
    exact ⟨(pullback.isLimit (D.ι c) (D.ι d)).conePointUniqueUpToIso
      (D.vPullbackConeIsLimit c d)⟩

end Projective.ToricChart.SmoothFan
