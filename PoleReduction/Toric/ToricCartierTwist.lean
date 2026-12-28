import PoleReduction.Toric.ToricDivisorScheme
import PoleReduction.DifferentialForms.SheafCartierData
import PoleReduction.DifferentialForms.SheafCartierTwist
import PoleReduction.Toric.ToricLineSheaf

-- File-local erasure restores the instance used by the accepted prefix.
attribute [-instance] Projective.ToricChart.SmoothFan.lineChart_isOpenImmersion

/-!
# Cartier input for the toric hypersurface closure

The chart equations generate the kernel-closure ideal and are regular.
Transport to the section rings of their affine images gives the Cartier input
used by the toric-sections corollary.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

def toricTwistChart (c : F.Cone) : F.schemeGlueData.glued.affineOpens :=
  Subtype.mk ((F.schemeGlueData.ι c).opensFunctor.obj Top.top)
    ((isAffineOpen_top (Spec (CommRingCat.of (MvPolynomial s R)))).image_of_isOpenImmersion
      (F.schemeGlueData.ι c))

def toricTwistChartEquiv (c : F.Cone) :
    MvPolynomial s R ≃+* F.schemeGlueData.glued.presheaf.obj
      (Opposite.op (F.toricTwistChart c).val) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).symm.trans
    ((F.schemeGlueData.ι c).appIso Top.top).symm).commRingCatIsoToRingEquiv

private theorem toricCartier_chart_ideal (c : F.Cone) :
    F.toricCartier.val.ideal (F.toricTwistChart c) =
      Ideal.span {F.toricTwistChartEquiv c (F.equation c)} := by
  have h := congrArg (fun I => I.ideal
    (Subtype.mk Top.top (isAffineOpen_top (Spec (CommRingCat.of (MvPolynomial s R))))))
      (F.toricCartier.property.2 c).1
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h
  have hh := congrArg (Ideal.map ((F.schemeGlueData.ι c).appIso Top.top).inv.hom) h
  rw [Ideal.map_comap_of_surjective ((F.schemeGlueData.ι c).appIso Top.top).inv.hom
    ((F.schemeGlueData.ι c).appIso Top.top).symm.commRingCatIsoToRingEquiv.surjective] at hh
  simp only [Projective.IdealGlue.specIdeal, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_span, Set.image_singleton] at hh
  exact hh

private theorem toricCartier_chart_regular (c : F.Cone) :
    Function.Injective (fun a => F.toricTwistChartEquiv c (F.equation c) * a) := by
  intro a b h
  apply (F.toricTwistChartEquiv c).symm.injective
  apply (F.equation_regular c).left
  simpa only [map_mul, RingEquiv.symm_apply_apply] using
    congrArg (F.toricTwistChartEquiv c).symm h

def toricTwistData : EffectiveCartierData F.schemeGlueData.glued :=
  Subtype.mk F.toricCartier.val fun x => by
    obtain ⟨c, y, rfl⟩ := F.schemeGlueData.ι_jointly_surjective x
    refine Exists.intro (F.toricTwistChart c)
      (And.intro ?_ (Exists.intro (F.toricTwistChartEquiv c (F.equation c))
        (And.intro (F.toricCartier_chart_ideal c) (F.toricCartier_chart_regular c))))
    exact ⟨y, trivial, rfl⟩

@[simp]
theorem toricTwistData_val : F.toricTwistData.val = F.toricCartier.val := rfl

theorem toricTwistData_on_chart (c : F.Cone) :
    F.toricTwistData.val.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {F.equation c}) :=
  (F.toricCartier.property.2 c).1

theorem toricTwistData_chart_ideal (c : F.Cone) :
    F.toricTwistData.val.ideal (F.toricTwistChart c) =
      Ideal.span {F.toricTwistChartEquiv c (F.equation c)} :=
  F.toricCartier_chart_ideal c

theorem toricTwistData_chart_regular (c : F.Cone) :
    Function.Injective (fun a => F.toricTwistChartEquiv c (F.equation c) * a) :=
  F.toricCartier_chart_regular c

end Projective.ToricChart.SmoothFan

/-! ## Reciprocal numerators and descent to the Newton line sheaf -/

open CategoryTheory AlgebraicGeometry Opposite Projective.GeometricCohomology

local instance (X : Scheme) (U : X.Opens) :
    CommRing ((SheafOfModules.unit X.ringCatSheaf).val.obj (op U)) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

section AffineFrameTransition

open CategoryTheory AlgebraicGeometry Opposite Projective.GeometricCohomology

variable {X : Scheme}

local instance (M : X.Modules) (W : X.Opens) :
    Module (X.presheaf.obj (op W)) (M.val.obj (op W)) :=
  (M.val.obj (op W)).isModule

/-- The generic transition formula on every subopen, without an extension hypothesis
on the section.  It follows from the accepted transition formula applied to the
single generator with numerator `1`, and linearity. -/
private theorem poleTwistAffineFrame_transition_onOpen
    (D : EffectiveCartierData X) (U V : X.affineOpens)
    (h : V.val ≤ U.val) (t : X.presheaf.obj (op U.val))
    (t' : X.presheaf.obj (op V.val)) (v : Units (X.presheaf.obj (op V.val)))
    (ht : D.val.ideal U = Ideal.span {t})
    (ht' : D.val.ideal V = Ideal.span {t'})
    (hr : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a))
    (hr' : Function.Injective (fun a : X.presheaf.obj (op V.val) => t' * a))
    (hv : X.presheaf.map (homOfLE h).op t = v.val * t')
    (m : Nat) (W : X.Opens) (hW : W ≤ V.val)
    (z : (cartierTwist D m).val.obj (op W)) :
    (cartierTwist_affine D V t' ht' hr' m).hom.val.app
        (op (Over.mk (homOfLE hW))) z =
      (X.presheaf.map (homOfLE hW).op v.inv) ^ m *
        (show X.presheaf.obj (op W) from
          (cartierTwist_affine D U t ht hr m).hom.val.app
            (op (Over.mk (homOfLE (hW.trans h)))) z) := by
  let eU := cartierTwist_affine D U t ht hr m
  let eV := cartierTwist_affine D V t' ht' hr' m
  let BU : Over U.val := Over.mk (𝟙 U.val)
  let BV : Over V.val := Over.mk (𝟙 V.val)
  let BUV : Over U.val := Over.mk (homOfLE h)
  let BUW : Over U.val := Over.mk (homOfLE (hW.trans h))
  let BVW : Over V.val := Over.mk (homOfLE hW)
  let jUV : BUV ⟶ BU := Over.homMk (homOfLE h) (Subsingleton.elim _ _)
  let jUW : BUW ⟶ BUV := Over.homMk (homOfLE hW) (Subsingleton.elim _ _)
  let jVW : BVW ⟶ BV := Over.homMk (homOfLE hW) (Subsingleton.elim _ _)
  have hU : (cartierTwist D m).val.map (homOfLE h).op
      (eU.inv.val.app (op BU) (1 : X.presheaf.obj (op U.val))) =
      eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val)) := by
    have hn := (PresheafOfModules.naturality_apply eU.inv.val jUV.op
      (1 : X.presheaf.obj (op U.val))).symm
    change (cartierTwist D m).val.map (homOfLE h).op
      (eU.inv.val.app (op BU) (1 : X.presheaf.obj (op U.val))) =
      eU.inv.val.app (op BUV)
        (X.presheaf.map (homOfLE h).op (1 : X.presheaf.obj (op U.val))) at hn
    simpa only [map_one] using hn
  have hbase : eV.hom.val.app (op BV)
      (eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val))) = v.inv ^ m := by
    have hbase := cartierTwist_affine_transition D U V h t t' v ht ht' hr hr' hv m 1
    change eV.hom.val.app (op BV)
      ((cartierTwist D m).val.map (homOfLE h).op
        (eU.inv.val.app (op BU) (1 : X.presheaf.obj (op U.val)))) =
      v.inv ^ m * X.presheaf.map (homOfLE h).op 1 at hbase
    simpa only [hU, map_one, mul_one] using hbase
  have hUW : (cartierTwist D m).val.map (homOfLE hW).op
      (eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val))) =
      eU.inv.val.app (op BUW) (1 : X.presheaf.obj (op W)) := by
    have hn := (PresheafOfModules.naturality_apply eU.inv.val jUW.op
      (1 : X.presheaf.obj (op V.val))).symm
    change (cartierTwist D m).val.map (homOfLE hW).op
      (eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val))) =
      eU.inv.val.app (op BUW)
        (X.presheaf.map (homOfLE hW).op (1 : X.presheaf.obj (op V.val))) at hn
    simpa only [map_one] using hn
  have hgen : eV.hom.val.app (op BVW)
      (eU.inv.val.app (op BUW) (1 : X.presheaf.obj (op W))) =
      (X.presheaf.map (homOfLE hW).op v.inv) ^ m := by
    have hn := (PresheafOfModules.naturality_apply eV.hom.val jVW.op
      (eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val)))).symm
    change X.presheaf.map (homOfLE hW).op
      (eV.hom.val.app (op BV)
        (eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val)))) =
      eV.hom.val.app (op BVW)
        ((cartierTwist D m).val.map (homOfLE hW).op
          (eU.inv.val.app (op BUV) (1 : X.presheaf.obj (op V.val)))) at hn
    rw [hbase, hUW, map_pow] at hn
    exact hn.symm
  let b : X.presheaf.obj (op W) := eU.hom.val.app (op BUW) z
  have hz : eU.inv.val.app (op BUW) b = z :=
    congrArg (fun k => k.val.app (op BUW) z) eU.hom_inv_id
  have hb : eU.inv.val.app (op BUW) b =
      b • eU.inv.val.app (op BUW) (1 : X.presheaf.obj (op W)) := by
    simpa only [smul_eq_mul, mul_one] using
      (eU.inv.val.app (op BUW)).hom.map_smul b (1 : X.presheaf.obj (op W))
  change eV.hom.val.app (op BVW) z =
    (X.presheaf.map (homOfLE hW).op v.inv) ^ m * b
  calc
    eV.hom.val.app (op BVW) z =
        eV.hom.val.app (op BVW)
          (b • eU.inv.val.app (op BUW) (1 : X.presheaf.obj (op W))) := by
      rw [← hb, hz]
    _ = b • eV.hom.val.app (op BVW)
        (eU.inv.val.app (op BUW) (1 : X.presheaf.obj (op W))) :=
      (eV.hom.val.app (op BVW)).hom.map_smul _ _
    _ = b * (X.presheaf.map (homOfLE hW).op v.inv) ^ m := by
      rw [hgen]
      rfl
    _ = (X.presheaf.map (homOfLE hW).op v.inv) ^ m * b := mul_comm _ _

/-- Comparison of the accepted reciprocal frames over an affine common open. -/
private theorem poleTwistAffineFrames_overlap
    (D : EffectiveCartierData X) (U U' V : X.affineOpens)
    (h : V.val ≤ U.val) (h' : V.val ≤ U'.val)
    (t : X.presheaf.obj (op U.val)) (t' : X.presheaf.obj (op U'.val))
    (ht : D.val.ideal U = Ideal.span {t})
    (ht' : D.val.ideal U' = Ideal.span {t'})
    (hr : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a))
    (hr' : Function.Injective (fun a : X.presheaf.obj (op U'.val) => t' * a))
    (e : X.presheaf.obj (op V.val)) (he : IsUnit e)
    (heq : X.presheaf.map (homOfLE h').op t' =
      e * X.presheaf.map (homOfLE h).op t)
    (m : Nat) (W : X.Opens) (hW : W ≤ V.val)
    (z : (cartierTwist D m).val.obj (op W)) :
    (cartierTwist_affine D U' t' ht' hr' m).hom.val.app
        (op (Over.mk (homOfLE (hW.trans h')))) z =
      (X.presheaf.map (homOfLE hW).op e) ^ m *
        (show X.presheaf.obj (op W) from
          (cartierTwist_affine D U t ht hr m).hom.val.app
            (op (Over.mk (homOfLE (hW.trans h)))) z) := by
  let tV := X.presheaf.map (homOfLE h).op t
  have hV := cartierIdealEquation_restrict D U V h t ht hr
  let eV := cartierTwist_affine D V tV hV.1 hV.2 m
  let bc : X.presheaf.obj (op W) := (cartierTwist_affine D U t ht hr m).hom.val.app
    (op (Over.mk (homOfLE (hW.trans h)))) z
  let bd : X.presheaf.obj (op W) := (cartierTwist_affine D U' t' ht' hr' m).hom.val.app
    (op (Over.mk (homOfLE (hW.trans h')))) z
  let bV : X.presheaf.obj (op W) := eV.hom.val.app (op (Over.mk (homOfLE hW))) z
  have hc : bV = bc := by
    have htrans := poleTwistAffineFrame_transition_onOpen D U V h t tV 1 ht hV.1
      hr hV.2 (by simp only [Units.val_one, one_mul, tV]) m W hW z
    simpa only [Units.inv_eq_val_inv, inv_one, Units.val_one, map_one, one_pow,
      one_mul] using htrans
  obtain ⟨v, hv⟩ := he
  have hrel : X.presheaf.map (homOfLE h').op t' = v.val * tV := by
    rw [hv]
    exact heq
  let r := (X.presheaf.map (homOfLE hW).op).hom
  have hd : bV = r v.inv ^ m * bd :=
    poleTwistAffineFrame_transition_onOpen D U' V h' t' tV v ht' hV.1 hr' hV.2
      hrel m W hW z
  have hu : r v.val ^ m * r v.inv ^ m = 1 := by
    rw [← mul_pow, ← map_mul, v.val_inv, map_one, one_pow]
  change bd = r e ^ m * bc
  rw [← hv]
  calc
    bd = (r v.val ^ m * r v.inv ^ m) * bd := by rw [hu, one_mul]
    _ = r v.val ^ m * bV := by rw [mul_assoc, ← hd]
    _ = r v.val ^ m * bc := by rw [hc]

/-- Pulling a section through an image isomorphism commutes with a factorization
of the open immersion. -/
private theorem poleTwist_appIso_pull {Y Z : Scheme}
    (g : Y ⟶ Z) (i : Z ⟶ X) (k : Y ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion k] (hk : g ≫ i = k)
    (A : Z.Opens) (B : Y.Opens) (hB : B ≤ g ⁻¹ᵁ A)
    (h : k ''ᵁ B ≤ i ''ᵁ A) (b : Z.presheaf.obj (op A)) :
    (k.appIso B).hom
        (X.presheaf.map (homOfLE h).op ((i.appIso A).inv b)) =
      g.appLE A B hB b := by
  subst k
  have he : X.presheaf.map (homOfLE h).op ≫ ((g ≫ i).appIso B).hom =
      (i.appIso A).hom ≫ g.appLE A B hB := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE]
  calc
    ((g ≫ i).appIso B).hom
        (X.presheaf.map (homOfLE h).op ((i.appIso A).inv b)) =
        g.appLE A B hB ((i.appIso A).hom ((i.appIso A).inv b)) :=
      ConcreteCategory.congr_hom he ((i.appIso A).inv b)
    _ = g.appLE A B hB b := by rw [Iso.inv_hom_id_apply]

private theorem poleTwist_specImage_res {A B : Type} [CommRing A] [CommRing B]
    (i : Spec (CommRingCat.of A) ⟶ X) (k : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion k] (r : A →+* B)
    (hk : Spec.map (CommRingCat.ofHom r) ≫ i = k)
    (h : k ''ᵁ ⊤ ≤ i ''ᵁ ⊤) (a : A) :
    X.presheaf.map (homOfLE h).op
        ((i.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (k.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (r a)) := by
  apply (k.appIso ⊤).commRingCatIsoToRingEquiv.injective
  change (k.appIso ⊤).hom
      (X.presheaf.map (homOfLE h).op
        ((i.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))) =
    (k.appIso ⊤).hom ((k.appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (r a)))
  rw [Iso.inv_hom_id_apply,
    poleTwist_appIso_pull (Spec.map (CommRingCat.ofHom r)) i k hk ⊤ ⊤ le_rfl h]
  change (((Spec.map (CommRingCat.ofHom r)).appTop ≫
    (Spec (CommRingCat.of B)).presheaf.map (𝟙 (op ⊤))).hom)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom r)).symm a

end AffineFrameTransition


private theorem poleTwist_appIso_factor
    {X Y Z : Scheme} (j : Y ⟶ X) [IsOpenImmersion j]
    (k : Z ⟶ Y) (l : Z ⟶ X) [IsOpenImmersion l]
    (hl : k ≫ j = l) (B : Y.Opens) (A : Z.Opens)
    (h : A ≤ k ⁻¹ᵁ B) (hi : l ''ᵁ A ≤ j ''ᵁ B) :
    (j.appIso B).hom ≫ k.appLE B A h =
      X.presheaf.map (homOfLE hi).op ≫ (l.appIso A).hom := by
  subst l
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]

private theorem poleTwist_frame_naturality
    {X : Scheme} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.val)) (ht : D.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a)) (m : Nat)
    (W V : X.Opens) (hW : W ≤ U.val) (hV : V ≤ U.val) (h : V ≤ W)
    (z : (cartierTwist D m).val.obj (op W)) :
    X.presheaf.map (homOfLE h).op
        ((cartierTwist_affine D U t ht hr m).hom.val.app
          (op (Over.mk (homOfLE hW))) z) =
      (cartierTwist_affine D U t ht hr m).hom.val.app (op (Over.mk (homOfLE hV)))
        ((cartierTwist D m).val.map (homOfLE h).op z) := by
  let i : (Over.mk (homOfLE hV) : Over U.val) ⟶ Over.mk (homOfLE hW) :=
    Over.homMk (homOfLE h) (Subsingleton.elim _ _)
  exact (PresheafOfModules.naturality_apply
    (cartierTwist_affine D U t ht hr m).hom.val i.op z).symm

private theorem poleTwist_frame_pull
    {X Y Z : Scheme} (D : EffectiveCartierData X) (U : X.affineOpens)
    (t : X.presheaf.obj (op U.val)) (ht : D.val.ideal U = Ideal.span {t})
    (hr : Function.Injective (fun a : X.presheaf.obj (op U.val) => t * a)) (m : Nat)
    (j : Y ⟶ X) [IsOpenImmersion j] (k : Z ⟶ Y)
    (l : Z ⟶ X) [IsOpenImmersion l] (hl : k ≫ j = l)
    (W : X.Opens) (A : Z.Opens) (hA : A ≤ l ⁻¹ᵁ W)
    (hj : j ''ᵁ (j ⁻¹ᵁ W) ≤ U.val) (hi : l ''ᵁ A ≤ U.val)
    (z : (cartierTwist D m).val.obj (op W)) :
    (k.appLE (j ⁻¹ᵁ W) A
        (by change A ≤ (k ≫ j) ⁻¹ᵁ W; rw [hl]; exact hA)).hom
      ((j.appIso (j ⁻¹ᵁ W)).hom
        ((cartierTwist_affine D U t ht hr m).hom.val.app
          (op (Over.mk (homOfLE hj)))
          ((cartierTwist D m).val.map (homOfLE (j.image_preimage_le W)).op z))) =
    (l.appIso A).hom
      ((cartierTwist_affine D U t ht hr m).hom.val.app (op (Over.mk (homOfLE hi)))
        ((cartierTwist D m).val.map
          (homOfLE ((l.image_mono hA).trans (l.image_preimage_le W))).op z)) := by
  let M := cartierTwist D m
  let e := cartierTwist_affine D U t ht hr m
  have hA' : A ≤ k ⁻¹ᵁ (j ⁻¹ᵁ W) := by
    change A ≤ (k ≫ j) ⁻¹ᵁ W
    rw [hl]
    exact hA
  have hB : l ''ᵁ A ≤ j ''ᵁ (j ⁻¹ᵁ W) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨k y, ?_, ?_⟩
    · change (k ≫ j) y ∈ W
      rw [hl]
      exact hA hy
    · change (k ≫ j) y = l y
      rw [hl]
  have hf := poleTwist_appIso_factor j k l hl (j ⁻¹ᵁ W) A hA' hB
  have hn := poleTwist_frame_naturality D U t ht hr m
    (j ''ᵁ (j ⁻¹ᵁ W)) (l ''ᵁ A) hj hi hB
    (M.val.map (homOfLE (j.image_preimage_le W)).op z)
  have hcomp : M.val.map (homOfLE hB).op
      (M.val.map (homOfLE (j.image_preimage_le W)).op z) =
      M.val.map (homOfLE ((l.image_mono hA).trans (l.image_preimage_le W))).op z := by
    rw [← M.val.map_comp_apply]
    rfl
  change (((j.appIso (j ⁻¹ᵁ W)).hom ≫
    k.appLE (j ⁻¹ᵁ W) A hA').hom
    (e.hom.val.app (op (Over.mk (homOfLE hj)))
      (M.val.map (homOfLE (j.image_preimage_le W)).op z))) = _
  rw [hf]
  change (l.appIso A).hom
    (X.presheaf.map (homOfLE hB).op
      (e.hom.val.app (op (Over.mk (homOfLE hj)))
        (M.val.map (homOfLE (j.image_preimage_le W)).op z))) = _
  rw [hn, hcomp]

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → Int)} (F : SmoothFan f)

/-- The reciprocal chart frame is literally the accepted affine Cartier frame. -/
def poleTwistChartFrame (m : Nat) (c : F.Cone) :
    (cartierTwist F.toricTwistData m).over (F.toricTwistChart c).val ≅
      SheafOfModules.unit
        (F.schemeGlueData.glued.ringCatSheaf.over (F.toricTwistChart c).val) :=
  cartierTwist_affine F.toricTwistData (F.toricTwistChart c)
    (F.toricTwistChartEquiv c (F.equation c)) (F.toricTwistData_chart_ideal c)
    (F.toricTwistData_chart_regular c) m

/-- Every open image of chart `c` lies in the accepted affine chart image. -/
theorem toricTwistChart_image_le (c : F.Cone)
    (V : (F.schemeGlueData.U c).Opens) :
    F.schemeGlueData.ι c ''ᵁ V ≤ (F.toricTwistChart c).val :=
  (F.schemeGlueData.ι c).image_mono le_top

private def poleTwistChartImageOver (c : F.Cone)
    (V : (F.schemeGlueData.U c).Opens) : Over (F.toricTwistChart c).val :=
  Over.mk (homOfLE (F.toricTwistChart_image_le c V))

/-- The affine numerator, before transporting scalars to the chart. -/
private def poleTwistChartFrameRestriction (m : Nat) (c : F.Cone) :
    (cartierTwist F.toricTwistData m).restrict (F.schemeGlueData.ι c) ⟶
      (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).obj
        (SheafOfModules.unit F.schemeGlueData.glued.ringCatSheaf) where
  val.app V :=
    (ModuleCat.restrictScalars (((F.schemeGlueData.ι c).appIso V.unop).inv.hom)).map
      ((F.poleTwistChartFrame m c).hom.val.app
        (op (F.poleTwistChartImageOver c V.unop)))
  val.naturality {V W} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let k : F.poleTwistChartImageOver c W.unop ⟶
        F.poleTwistChartImageOver c V.unop :=
      Over.homMk ((F.schemeGlueData.ι c).opensFunctor.map i.unop)
        (Subsingleton.elim _ _)
    exact PresheafOfModules.naturality_apply (F.poleTwistChartFrame m c).hom.val k.op x

private instance poleTwistChartFrameRestriction_isIso (m : Nat) (c : F.Cone) :
    IsIso (F.poleTwistChartFrameRestriction m c) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  let E := (PresheafOfModules.evaluation _
    (op (F.poleTwistChartImageOver c V))).mapIso
      ((SheafOfModules.forget _).mapIso (F.poleTwistChartFrame m c))
  change IsIso ((forget₂ _ AddCommGrpCat).map
    ((ModuleCat.restrictScalars (((F.schemeGlueData.ι c).appIso V).inv.hom)).map E.hom))
  infer_instance

/-- The accepted affine numerator, transported to the section ring of chart `c`. -/
def poleTwistChartCoefficient (m : Nat) (c : F.Cone) :
    (cartierTwist F.toricTwistData m).restrict (F.schemeGlueData.ι c) ⟶
      SheafOfModules.unit (F.schemeGlueData.U c).ringCatSheaf :=
  F.poleTwistChartFrameRestriction m c ≫
    (Scheme.Modules.restrictUnitIso (F.schemeGlueData.ι c)).hom

/-- On every chart open, the coefficient is the accepted affine-frame numerator. -/
theorem poleTwistChartCoefficient_app (m : Nat) (c : F.Cone)
    (V : (F.schemeGlueData.U c).Opens)
    (x : (cartierTwist F.toricTwistData m).val.obj
      (op (F.schemeGlueData.ι c ''ᵁ V))) :
    (F.poleTwistChartCoefficient m c).val.app (op V) x =
      ((F.schemeGlueData.ι c).appIso V).hom
        ((F.poleTwistChartFrame m c).hom.val.app
          (op (Over.mk (homOfLE (F.toricTwistChart_image_le c V)))) x) := rfl

/-- The chart coefficient is invertible because the affine frame and `appIso` are. -/
instance isIso_poleTwistChartCoefficient (m : Nat) (c : F.Cone) :
    IsIso (F.poleTwistChartCoefficient m c) := by
  unfold poleTwistChartCoefficient
  infer_instance

private def poleTwistChartBasis
    (b : Σ c : F.Cone, (F.schemeGlueData.U c).Opens) :
    F.schemeGlueData.glued.Opens := F.schemeGlueData.ι b.1 ''ᵁ b.2

private theorem poleTwistChartBasis_isBasis :
    TopologicalSpace.Opens.IsBasis (Set.range F.poleTwistChartBasis) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨c, y, rfl⟩ := F.schemeGlueData.ι_jointly_surjective x
  refine ⟨F.schemeGlueData.ι c ''ᵁ (F.schemeGlueData.ι c ⁻¹ᵁ W),
    ⟨⟨c, F.schemeGlueData.ι c ⁻¹ᵁ W⟩, rfl⟩, ?_, ?_⟩
  · exact ⟨y, hx, rfl⟩
  · exact (F.schemeGlueData.ι c).image_preimage_le W


private theorem poleTwist_laurentMonomial_nat_mul {A : Type} [CommRing A]
    (x : s → A) (e : s → Int)
    (hx : ∀ i, e i ≠ 0 → IsUnit (x i)) (m : Nat) :
    laurentMonomial x (fun i => (m : Int) * e i) = laurentMonomial x e ^ m := by
  induction m with
  | zero => simp [laurentMonomial]
  | succ m ih =>
    have he : (fun i => ((m + 1 : Nat) : Int) * e i) =
        (fun i => (m : Int) * e i) + e := by
      funext i
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Pi.add_apply]
    rw [he, laurentMonomial_add, ih, pow_succ]
    intro i hi
    apply hx i
    intro hi0
    simp only [hi0, mul_zero, lt_self_iff_false, or_self] at hi

/-- Newton coefficient transitions are the inverse powers of the equation transitions. -/
theorem newtonOverlapCharacter_mul_pow (m : Nat) (c d : F.Cone) :
    F.lineOverlapCharacter (F.newtonSupportData m) c d *
      F.equationCharacter c d (F.overlapPoint c d) ^ m = 1 := by
  let x := F.overlapPoint c d
  let e : s → Int := fun i => dotProduct (F.vertex d - F.vertex c) (F.basis c i)
  have hx : ∀ i, e i ≠ 0 → IsUnit (x i) := by
    intro i hi
    apply F.isUnit_overlapPoint c d i
    intro hcommon
    obtain ⟨j, hj⟩ := F.mem_commonRays.mp hcommon
    have hz := F.dotProduct_vertex_sub_common c d i j hj
    apply hi
    dsimp only [e]
    simp only [sub_dotProduct] at hz ⊢
    omega
  have hexp : (fun i => dotProduct
      ((F.newtonSupportData m).q d - (F.newtonSupportData m).q c) (F.basis c i)) =
      fun i => (m : Int) * e i := by
    have hq : (F.newtonSupportData m).q d - (F.newtonSupportData m).q c =
        (m : Int) • (F.vertex d - F.vertex c) := by
      funext i
      simp only [Pi.sub_apply, newtonSupportData_q, Pi.smul_apply,
        smul_eq_mul, mul_sub]
    funext i
    rw [hq, smul_dotProduct, smul_eq_mul]
  have heq : F.equationCharacter c d x = laurentMonomial x (-e) := by
    unfold equationCharacter
    congr 1
    funext i
    simp only [Pi.neg_apply, e, sub_dotProduct]
    omega
  have hinv : laurentMonomial x e * laurentMonomial x (-e) = 1 := by
    rw [← laurentMonomial_add]
    · simpa only [add_neg_cancel] using laurentMonomial_zero x
    · intro i hi
      apply hx i
      intro hi0
      simpa only [Pi.neg_apply, hi0, neg_zero, lt_self_iff_false, or_self] using hi
  change laurentMonomial x
      (fun i => dotProduct
        ((F.newtonSupportData m).q d - (F.newtonSupportData m).q c) (F.basis c i)) *
        F.equationCharacter c d x ^ m = 1
  rw [hexp, poleTwist_laurentMonomial_nat_mul x e hx, heq,
    ← mul_pow, hinv, one_pow]

private instance poleTwistOverlap_isOpenImmersion (c d : F.Cone) :
    IsOpenImmersion (F.lineOverlapMap c d) := by
  unfold lineOverlapMap
  infer_instance

/-- The affine image of the actual pairwise overlap in the glued scheme. -/
def poleTwistOverlapOpen (c d : F.Cone) : F.schemeGlueData.glued.affineOpens :=
  ⟨F.lineOverlapMap c d ''ᵁ ⊤,
    (isAffineOpen_top (Spec (CommRingCat.of
      (Localization.Away (F.overlapElement c d))))).image_of_isOpenImmersion
      (F.lineOverlapMap c d)⟩

/-- The overlap localization ring is the section ring of its affine image. -/
def poleTwistOverlapRingEquiv (c d : F.Cone) :
    Localization.Away (F.overlapElement c d) ≃+*
      F.schemeGlueData.glued.presheaf.obj (op (F.poleTwistOverlapOpen c d).val) :=
  ((Scheme.ΓSpecIso
      (CommRingCat.of (Localization.Away (F.overlapElement c d)))).symm.trans
    ((F.lineOverlapMap c d).appIso ⊤).symm).commRingCatIsoToRingEquiv

/-- The common affine image is contained in its first chart. -/
theorem poleTwistOverlapOpen_le_left (c d : F.Cone) :
    (F.poleTwistOverlapOpen c d).val ≤ (F.toricTwistChart c).val := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨F.schemeGlueData.f c d z, trivial, rfl⟩

/-- The common affine image is also contained in its second chart. -/
theorem poleTwistOverlapOpen_le_right (c d : F.Cone) :
    (F.poleTwistOverlapOpen c d).val ≤ (F.toricTwistChart d).val := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  refine ⟨(F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) z, trivial, ?_⟩
  change (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c ≫
    F.schemeGlueData.ι d) z = (F.lineOverlapMap c d) z
  exact congrArg
    (fun k : F.schemeGlueData.V (c, d) ⟶ F.schemeGlueData.glued => k z)
    (F.schemeGlueData.glue_condition c d)

private theorem poleTwistOverlap_left_section (c d : F.Cone) (p : MvPolynomial s R) :
    F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.poleTwistOverlapOpen_le_left c d)).op
        (F.toricTwistChartEquiv c p) =
      F.poleTwistOverlapRingEquiv c d
        (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d)) p) :=
  poleTwist_specImage_res (F.schemeGlueData.ι c) (F.lineOverlapMap c d)
    (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d)))
    rfl (F.poleTwistOverlapOpen_le_left c d) p

private theorem poleTwistOverlap_right_section (c d : F.Cone) (p : MvPolynomial s R) :
    F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.poleTwistOverlapOpen_le_right c d)).op
        (F.toricTwistChartEquiv d p) =
      F.poleTwistOverlapRingEquiv c d
        (F.overlapHom c d
          (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement d c)) p)) := by
  let r := (F.overlapHom c d).toRingHom.comp
    (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement d c)))
  have hk : Spec.map (CommRingCat.ofHom r) ≫ F.schemeGlueData.ι d =
      F.lineOverlapMap c d := by
    change Spec.map
      (CommRingCat.ofHom (algebraMap (MvPolynomial s R)
          (Localization.Away (F.overlapElement d c))) ≫
        CommRingCat.ofHom (F.overlapHom c d).toRingHom) ≫ F.schemeGlueData.ι d = _
    rw [Spec.map_comp, Category.assoc]
    exact F.schemeGlueData.glue_condition c d
  exact poleTwist_specImage_res (F.schemeGlueData.ι d) (F.lineOverlapMap c d) r hk
    (F.poleTwistOverlapOpen_le_right c d) p

/-- The actual chart equations differ by the transported equation character. -/
theorem poleTwistOverlap_equation (c d : F.Cone) :
    F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.poleTwistOverlapOpen_le_right c d)).op
        (F.toricTwistChartEquiv d (F.equation d)) =
      F.poleTwistOverlapRingEquiv c d
          (F.equationCharacter c d (F.overlapPoint c d)) *
        F.schemeGlueData.glued.presheaf.map
          (homOfLE (F.poleTwistOverlapOpen_le_left c d)).op
          (F.toricTwistChartEquiv c (F.equation c)) := by
  rw [F.poleTwistOverlap_left_section, F.poleTwistOverlap_right_section,
    F.overlapHom_equation, map_mul]

/-- On every subopen of the actual overlap, the reciprocal numerators transform
by the positive equation-character power from the first frame to the second. -/
theorem poleTwistChartNumerator_overlap (m : Nat) (c d : F.Cone)
    (W : F.schemeGlueData.glued.Opens)
    (hW : W ≤ (F.poleTwistOverlapOpen c d).val)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.poleTwistChartFrame m d).hom.val.app
        (op (Over.mk (homOfLE (hW.trans (F.poleTwistOverlapOpen_le_right c d))))) z =
      (F.schemeGlueData.glued.presheaf.map (homOfLE hW).op
        (F.poleTwistOverlapRingEquiv c d
          (F.equationCharacter c d (F.overlapPoint c d)))) ^ m *
        (show F.schemeGlueData.glued.presheaf.obj (op W) from
          (F.poleTwistChartFrame m c).hom.val.app
            (op (Over.mk (homOfLE (hW.trans (F.poleTwistOverlapOpen_le_left c d))))) z) :=
  poleTwistAffineFrames_overlap F.toricTwistData
    (F.toricTwistChart c) (F.toricTwistChart d) (F.poleTwistOverlapOpen c d)
    (F.poleTwistOverlapOpen_le_left c d) (F.poleTwistOverlapOpen_le_right c d)
    (F.toricTwistChartEquiv c (F.equation c))
    (F.toricTwistChartEquiv d (F.equation d))
    (F.toricTwistData_chart_ideal c) (F.toricTwistData_chart_ideal d)
    (F.toricTwistData_chart_regular c) (F.toricTwistData_chart_regular d)
    (F.poleTwistOverlapRingEquiv c d (F.equationCharacter c d (F.overlapPoint c d)))
    ((F.isUnit_equationCharacter c d _ (F.isUnit_overlapPoint c d)).map
      (F.poleTwistOverlapRingEquiv c d).toRingHom)
    (F.poleTwistOverlap_equation c d) m W hW z


/-! Descent of the reciprocal chart numerators. -/

private def poleTwistCoefficient (m : Nat) (c : F.Cone) :
    cartierTwist F.toricTwistData m ⟶ F.lineCoefficientSheaf c :=
  (Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _
    (F.poleTwistChartCoefficient m c)

private theorem poleTwistCoefficient_app (m : Nat) (c : F.Cone)
    (W : F.schemeGlueData.glued.Opens)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.poleTwistCoefficient m c).app W z =
      ((F.schemeGlueData.ι c).appIso (F.schemeGlueData.ι c ⁻¹ᵁ W)).hom
        ((F.poleTwistChartFrame m c).hom.val.app
          (op (Over.mk (homOfLE
            (F.toricTwistChart_image_le c (F.schemeGlueData.ι c ⁻¹ᵁ W)))))
          ((cartierTwist F.toricTwistData m).val.map
            (homOfLE ((F.schemeGlueData.ι c).image_preimage_le W)).op z)) := by
  change (F.poleTwistChartCoefficient m c).val.app
      (op (F.schemeGlueData.ι c ⁻¹ᵁ W))
      ((cartierTwist F.toricTwistData m).val.map
        (homOfLE ((F.schemeGlueData.ι c).image_preimage_le W)).op z) = _
  exact F.poleTwistChartCoefficient_app m c _ _

private theorem poleTwistCoefficient_pull (m : Nat) (c : F.Cone)
    {Y : Scheme} (j : Y ⟶ F.schemeGlueData.glued) [IsOpenImmersion j]
    (k : Y ⟶ F.schemeGlueData.U c)
    (hk : k ≫ F.schemeGlueData.ι c = j)
    (W : F.schemeGlueData.glued.Opens) (V : Y.Opens) (hV : V ≤ j ⁻¹ᵁ W)
    (hi : j ''ᵁ V ≤ (F.toricTwistChart c).val)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (k.appLE (F.schemeGlueData.ι c ⁻¹ᵁ W) V
      (by change V ≤ (k ≫ F.schemeGlueData.ι c) ⁻¹ᵁ W; rw [hk]; exact hV)).hom
        ((F.poleTwistCoefficient m c).app W z) =
      (j.appIso V).hom
        ((F.poleTwistChartFrame m c).hom.val.app (op (Over.mk (homOfLE hi)))
          ((cartierTwist F.toricTwistData m).val.map
            (homOfLE ((j.image_mono hV).trans (j.image_preimage_le W))).op z)) := by
  rw [F.poleTwistCoefficient_app]
  exact poleTwist_frame_pull F.toricTwistData (F.toricTwistChart c)
    (F.toricTwistChartEquiv c (F.equation c)) (F.toricTwistData_chart_ideal c)
    (F.toricTwistData_chart_regular c) m
    (F.schemeGlueData.ι c) k j hk W V hV
    (F.toricTwistChart_image_le c _) hi z

private theorem poleTwistOverlapRingEquiv_restrict (c d : F.Cone)
    (V : (F.schemeGlueData.V (c, d)).Opens)
    (r : Localization.Away (F.overlapElement c d)) :
    ((F.lineOverlapMap c d).appIso V).hom
        (F.schemeGlueData.glued.presheaf.map
          (homOfLE ((F.lineOverlapMap c d).image_mono (show V ≤ ⊤ from le_top))).op
          (F.poleTwistOverlapRingEquiv c d r)) =
      (F.schemeGlueData.V (c, d)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso
          (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv r) := by
  have h := ConcreteCategory.congr_hom
    ((F.lineOverlapMap c d).appIso_hom_naturality
      (homOfLE (show V ≤ ⊤ from le_top)).op)
    (F.poleTwistOverlapRingEquiv c d r)
  change ((F.lineOverlapMap c d).appIso V).hom
      (F.schemeGlueData.glued.presheaf.map
        (homOfLE ((F.lineOverlapMap c d).image_mono (show V ≤ ⊤ from le_top))).op
        (F.poleTwistOverlapRingEquiv c d r)) =
    (F.schemeGlueData.V (c, d)).presheaf.map (homOfLE le_top).op
      (((F.lineOverlapMap c d).appIso ⊤).hom
        (F.poleTwistOverlapRingEquiv c d r)) at h
  refine h.trans (congrArg
    ((F.schemeGlueData.V (c, d)).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op) ?_)
  change ((F.lineOverlapMap c d).appIso ⊤).hom
    (((F.lineOverlapMap c d).appIso ⊤).inv
      ((Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv r)) = _
  exact ConcreteCategory.congr_hom ((F.lineOverlapMap c d).appIso ⊤).inv_hom_id _

private theorem poleTwistCoefficient_compatible (m : Nat) (c d : F.Cone) :
    F.poleTwistCoefficient m c ≫ F.lineLeftRestriction c d =
      F.poleTwistCoefficient m d ≫ F.lineRightRestriction c d ≫
        F.lineOverlapScalar (F.newtonSupportData m) c d := by
  apply Scheme.Modules.hom_ext
  intro W
  ext z
  let j := F.lineOverlapMap c d
  let V := j ⁻¹ᵁ W
  let I := j ''ᵁ V
  have hI : I ≤ (F.poleTwistOverlapOpen c d).val := j.image_mono le_top
  have hIc := hI.trans (F.poleTwistOverlapOpen_le_left c d)
  have hId := hI.trans (F.poleTwistOverlapOpen_le_right c d)
  let zI := (cartierTwist F.toricTwistData m).val.map
    (homOfLE (j.image_preimage_le W)).op z
  let bc : F.schemeGlueData.glued.presheaf.obj (op I) :=
    (F.poleTwistChartFrame m c).hom.val.app (op (Over.mk (homOfLE hIc))) zI
  let bd : F.schemeGlueData.glued.presheaf.obj (op I) :=
    (F.poleTwistChartFrame m d).hom.val.app (op (Over.mk (homOfLE hId))) zI
  let e : (F.schemeGlueData.V (c, d)).presheaf.obj (op V) :=
    (F.schemeGlueData.V (c, d)).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
        (F.equationCharacter c d (F.overlapPoint c d)))
  let a : (F.schemeGlueData.V (c, d)).presheaf.obj (op V) :=
    (F.schemeGlueData.V (c, d)).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv
        (F.lineOverlapCharacter (F.newtonSupportData m) c d))
  have hc : (F.schemeGlueData.f c d).app (F.schemeGlueData.ι c ⁻¹ᵁ W)
      ((F.poleTwistCoefficient m c).app W z) = (j.appIso V).hom bc := by
    have h := F.poleTwistCoefficient_pull m c j (F.schemeGlueData.f c d)
      rfl W V le_rfl hIc z
    change ((F.schemeGlueData.f c d).appLE (F.schemeGlueData.ι c ⁻¹ᵁ W)
      ((F.schemeGlueData.f c d) ⁻¹ᵁ (F.schemeGlueData.ι c ⁻¹ᵁ W)) le_rfl).hom
      ((F.poleTwistCoefficient m c).app W z) = (j.appIso V).hom bc at h
    simpa only [Scheme.Hom.appLE_eq_app] using h
  have hk : (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) ≫
      F.schemeGlueData.ι d = j := by
    simpa only [Category.assoc, j, lineOverlapMap] using F.schemeGlueData.glue_condition c d
  have hd := F.poleTwistCoefficient_pull m d j
    (F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) hk W V le_rfl hId z
  have hn : (j.appIso V).hom bd = e ^ m * (j.appIso V).hom bc := by
    have h := congrArg (j.appIso V).hom
      (F.poleTwistChartNumerator_overlap m c d I hI zI)
    change (j.appIso V).hom bd = (j.appIso V).hom
      ((F.schemeGlueData.glued.presheaf.map (homOfLE hI).op
        (F.poleTwistOverlapRingEquiv c d
          (F.equationCharacter c d (F.overlapPoint c d)))) ^ m * bc) at h
    erw [map_mul, map_pow, F.poleTwistOverlapRingEquiv_restrict c d V
      (F.equationCharacter c d (F.overlapPoint c d))] at h
    exact h
  have ha : a * e ^ m = 1 := by
    have h := congrArg (fun r : Localization.Away (F.overlapElement c d) =>
      (F.schemeGlueData.V (c, d)).presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op
        ((Scheme.ΓSpecIso
          (CommRingCat.of (Localization.Away (F.overlapElement c d)))).inv r))
      (F.newtonOverlapCharacter_mul_pow m c d)
    simpa only [map_mul, map_pow, map_one] using h
  change (F.lineLeftRestriction c d).app W ((F.poleTwistCoefficient m c).app W z) =
    (F.lineOverlapScalar (F.newtonSupportData m) c d).app W
      ((F.lineRightRestriction c d).app W ((F.poleTwistCoefficient m d).app W z))
  rw [F.lineLeftRestriction_app, F.lineOverlapScalar_app, F.lineRightRestriction_app, hc, hd]
  change (j.appIso V).hom bc = (j.appIso V).hom bd * a
  rw [hn]
  calc
    (j.appIso V).hom bc = (j.appIso V).hom bc * 1 := (mul_one _).symm
    _ = (j.appIso V).hom bc * (a * e ^ m) := by rw [ha]
    _ = (e ^ m * (j.appIso V).hom bc) * a := by ring

private def poleTwistComparisonHom (m : Nat) :
    cartierTwist F.toricTwistData m ⟶ F.lineSheaf (F.newtonSupportData m) :=
  F.lineSheafLift (F.newtonSupportData m) (F.poleTwistCoefficient m)
    (F.poleTwistCoefficient_compatible m)

private theorem poleTwistComparisonHom_projection (m : Nat) (c : F.Cone) :
    F.poleTwistComparisonHom m ≫ F.lineCoefficientProjection (F.newtonSupportData m) c =
      F.poleTwistCoefficient m c :=
  F.lineSheafLift_projection (F.newtonSupportData m) (F.poleTwistCoefficient m)
    (F.poleTwistCoefficient_compatible m) c

private theorem poleTwistComparisonHom_chart (m : Nat) (c : F.Cone) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.poleTwistComparisonHom m) ≫
      (F.lineChartTrivialization (F.newtonSupportData m) c).hom =
        F.poleTwistChartCoefficient m c := by
  apply ((Scheme.Modules.restrictAdjunction (F.schemeGlueData.ι c)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, F.lineChartTrivialization_projection,
    F.poleTwistComparisonHom_projection]
  rfl

private instance poleTwistComparisonHom_isIso (m : Nat) :
    IsIso (F.poleTwistComparisonHom m) := by
  let S := SheafOfModules.toSheaf F.schemeGlueData.glued.ringCatSheaf
  let : S.ReflectsIsomorphisms :=
    inferInstanceAs
      (SheafOfModules.toSheaf F.schemeGlueData.glued.ringCatSheaf).ReflectsIsomorphisms
  have hS : IsIso (S.map (F.poleTwistComparisonHom m)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis F.poleTwistChartBasis_isBasis
    intro b
    have h : IsIso ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι b.1)).map
        (F.poleTwistComparisonHom m) ≫
          (F.lineChartTrivialization (F.newtonSupportData m) b.1).hom) := by
      rw [F.poleTwistComparisonHom_chart]
      infer_instance
    have hlocal : IsIso ((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι b.1)).map
        (F.poleTwistComparisonHom m)) :=
      IsIso.of_isIso_comp_right _
        (F.lineChartTrivialization (F.newtonSupportData m) b.1).hom
    change IsIso (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι b.1)).map
      (F.poleTwistComparisonHom m)).app b.2)
    infer_instance
  exact isIso_of_reflects_iso (F.poleTwistComparisonHom m) S

/-- The reciprocal Cartier twist is the Newton character line sheaf, for every
natural pole order, including zero. -/
def poleTwistToNewtonLine (m : Nat) :
    cartierTwist F.toricTwistData m ≅ F.lineSheaf (F.newtonSupportData m) :=
  asIso (F.poleTwistComparisonHom m)

/-- The chart coefficient of the image is the numerator in the accepted reciprocal
frame, on the image of the inverse image of an arbitrary open. -/
theorem poleTwistToNewtonLine_coefficient (m : Nat) (c : F.Cone)
    (W : F.schemeGlueData.glued.Opens)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.lineCoefficientProjection (F.newtonSupportData m) c).app W
        ((F.poleTwistToNewtonLine m).hom.app W z) =
      ((F.schemeGlueData.ι c).appIso (F.schemeGlueData.ι c ⁻¹ᵁ W)).hom
        ((F.poleTwistChartFrame m c).hom.val.app
          (op (Over.mk (homOfLE
            (F.toricTwistChart_image_le c (F.schemeGlueData.ι c ⁻¹ᵁ W)))))
          ((cartierTwist F.toricTwistData m).val.map
            (homOfLE ((F.schemeGlueData.ι c).image_preimage_le W)).op z)) := by
  have h := congrArg
    (fun g : cartierTwist F.toricTwistData m ⟶ F.lineCoefficientSheaf c =>
      g.val.app (op W) z)
    (F.poleTwistComparisonHom_projection m c)
  exact h.trans (F.poleTwistCoefficient_app m c W z)

/-- The comparison square with the accepted affine frame commutes. -/
theorem poleTwistToNewtonLine_chart (m : Nat) (c : F.Cone) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.poleTwistToNewtonLine m).hom ≫
      (F.lineChartTrivialization (F.newtonSupportData m) c).hom =
        F.poleTwistChartCoefficient m c :=
  F.poleTwistComparisonHom_chart m c

/-- A section with numerator `b` in the reciprocal frame has coefficient `b` in
the character frame on the same chart. -/
theorem poleTwistToNewtonLine_reciprocalFrame (m : Nat) (c : F.Cone)
    (V : (F.schemeGlueData.U c).Opens)
    (b : (F.schemeGlueData.U c).presheaf.obj (op V)) :
    (F.lineChartTrivialization (F.newtonSupportData m) c).hom.val.app (op V)
        (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
          (F.poleTwistToNewtonLine m).hom).val.app (op V)
          ((F.poleTwistChartFrame m c).inv.val.app
            (op (Over.mk (homOfLE (F.toricTwistChart_image_le c V))))
            (((F.schemeGlueData.ι c).appIso V).inv b))) = b := by
  let B : Over (F.toricTwistChart c).val :=
    Over.mk (homOfLE (F.toricTwistChart_image_le c V))
  let x := (F.poleTwistChartFrame m c).inv.val.app (op B)
    (((F.schemeGlueData.ι c).appIso V).inv b)
  have h := congrArg (fun g => g.val.app (op V) x)
    (F.poleTwistToNewtonLine_chart m c)
  change (F.lineChartTrivialization (F.newtonSupportData m) c).hom.val.app (op V)
      (((Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.poleTwistToNewtonLine m).hom).val.app (op V) x) =
    (F.poleTwistChartCoefficient m c).val.app (op V) x at h
  rw [F.poleTwistChartCoefficient_app] at h
  have hf := congrArg (fun g => g.val.app (op B)
      (((F.schemeGlueData.ι c).appIso V).inv b))
    (F.poleTwistChartFrame m c).inv_hom_id
  exact h.trans ((congrArg ((F.schemeGlueData.ι c).appIso V).hom hf).trans
    (ConcreteCategory.congr_hom ((F.schemeGlueData.ι c).appIso V).inv_hom_id b))

/-- The comparison commutes with restriction to every smaller open. -/
theorem poleTwistToNewtonLine_restrict (m : Nat)
    {W W' : F.schemeGlueData.glued.Opens} (h : W' ≤ W)
    (z : (cartierTwist F.toricTwistData m).val.obj (op W)) :
    (F.poleTwistToNewtonLine m).hom.app W'
        ((cartierTwist F.toricTwistData m).val.map (homOfLE h).op z) =
      (F.lineSheaf (F.newtonSupportData m)).val.map (homOfLE h).op
        ((F.poleTwistToNewtonLine m).hom.app W z) :=
  PresheafOfModules.naturality_apply (F.poleTwistToNewtonLine m).hom.val (homOfLE h).op z

private theorem poleTwistChartEquiv_appIso (c : F.Cone) (p : MvPolynomial s R) :
    ((F.schemeGlueData.ι c).appIso ⊤).hom (F.toricTwistChartEquiv c p) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv p := by
  change ((F.schemeGlueData.ι c).appIso ⊤).hom
    (((F.schemeGlueData.ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv p)) = _
  exact ConcreteCategory.congr_hom ((F.schemeGlueData.ι c).appIso ⊤).inv_hom_id _

private theorem poleTwistSection_chart_numerator (m : Nat) (c : F.Cone)
    (W : F.schemeGlueData.glued.Opens) (hW : W ≤ (F.toricTwistChart c).val) :
    (F.poleTwistChartFrame m c).hom.val.app (op (Over.mk (homOfLE hW)))
        ((cartierTwistSection F.toricTwistData m).val.app (op W)
          (1 : F.schemeGlueData.glued.presheaf.obj (op W))) =
      (F.schemeGlueData.glued.presheaf.map (homOfLE hW).op
        (F.toricTwistChartEquiv c (F.equation c))) ^ m := by
  have hs := PresheafOfModules.naturality_apply
    (cartierTwistSection F.toricTwistData m).val (homOfLE hW).op
    (1 : F.schemeGlueData.glued.presheaf.obj (op (F.toricTwistChart c).val))
  change (cartierTwistSection F.toricTwistData m).val.app (op W)
      (F.schemeGlueData.glued.presheaf.map (homOfLE hW).op 1) =
    (cartierTwist F.toricTwistData m).val.map (homOfLE hW).op
      ((cartierTwistSection F.toricTwistData m).val.app
        (op (F.toricTwistChart c).val) 1) at hs
  rw [map_one] at hs
  have hn := poleTwist_frame_naturality F.toricTwistData (F.toricTwistChart c)
    (F.toricTwistChartEquiv c (F.equation c)) (F.toricTwistData_chart_ideal c)
    (F.toricTwistData_chart_regular c) m
    (F.toricTwistChart c).val W le_rfl hW hW
    ((cartierTwistSection F.toricTwistData m).val.app
      (op (F.toricTwistChart c).val) 1)
  have ht := cartierTwistSection_affine F.toricTwistData (F.toricTwistChart c)
    (F.toricTwistChartEquiv c (F.equation c)) (F.toricTwistData_chart_ideal c)
    (F.toricTwistData_chart_regular c) m 1
  have ht' : (F.poleTwistChartFrame m c).hom.val.app
      (op (Over.mk (homOfLE (show (F.toricTwistChart c).val ≤
        (F.toricTwistChart c).val from le_rfl))))
      ((cartierTwistSection F.toricTwistData m).val.app
        (op (F.toricTwistChart c).val)
        (1 : F.schemeGlueData.glued.presheaf.obj (op (F.toricTwistChart c).val))) =
    (F.toricTwistChartEquiv c (F.equation c)) ^ m * 1 := ht
  dsimp only [poleTwistChartFrame] at ht'
  rw [ht', mul_one, map_pow, ← hs] at hn
  exact hn.symm

/-- The image of the accepted iterated section `1` has coefficient `s_c^m`. -/
theorem poleTwistToNewtonLine_section_one (m : Nat) (c : F.Cone) :
    (F.lineCoefficientProjection (F.newtonSupportData m) c).app Top.top
        ((F.poleTwistToNewtonLine m).hom.app Top.top
          ((cartierTwistSection F.toricTwistData m).val.app (op Top.top)
            (1 : F.schemeGlueData.glued.presheaf.obj (op Top.top)))) =
      (F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.equation c ^ m)) := by
  rw [F.poleTwistToNewtonLine_coefficient]
  let V := F.schemeGlueData.ι c ⁻¹ᵁ (⊤ : F.schemeGlueData.glued.Opens)
  let I := F.schemeGlueData.ι c ''ᵁ V
  have hs := PresheafOfModules.naturality_apply
    (cartierTwistSection F.toricTwistData m).val
    (homOfLE ((F.schemeGlueData.ι c).image_preimage_le ⊤)).op
    (1 : F.schemeGlueData.glued.presheaf.obj (op ⊤))
  change (cartierTwistSection F.toricTwistData m).val.app (op I)
      (F.schemeGlueData.glued.presheaf.map
        (homOfLE ((F.schemeGlueData.ι c).image_preimage_le ⊤)).op 1) =
    (cartierTwist F.toricTwistData m).val.map
      (homOfLE ((F.schemeGlueData.ι c).image_preimage_le ⊤)).op
      ((cartierTwistSection F.toricTwistData m).val.app (op ⊤) 1) at hs
  rw [map_one] at hs
  rw [← hs, F.poleTwistSection_chart_numerator]
  have hn := ConcreteCategory.congr_hom
    ((F.schemeGlueData.ι c).appIso_hom_naturality
      (homOfLE (show V ≤ ⊤ from le_top)).op)
    ((F.toricTwistChartEquiv c (F.equation c)) ^ m)
  have hmap : F.schemeGlueData.glued.presheaf.map
      (((F.schemeGlueData.ι c).opensFunctor.map
        (homOfLE (show V ≤ ⊤ from le_top))).op) =
      F.schemeGlueData.glued.presheaf.map
        (homOfLE ((F.schemeGlueData.ι c).image_mono
          (show V ≤ ⊤ from le_top))).op := by
    congr 1
  calc
    _ = (F.schemeGlueData.U c).presheaf.map (homOfLE le_top).op
        (((F.schemeGlueData.ι c).appIso ⊤).hom
          ((F.toricTwistChartEquiv c (F.equation c)) ^ m)) := by
      simp only [CommRingCat.comp_apply, Quiver.Hom.unop_op, hmap, map_pow, V] at hn ⊢
      exact hn
    _ = _ := by simp only [map_pow, F.poleTwistChartEquiv_appIso]

/-! The actual torus complement and its reciprocal frame. -/

/-- The principal open `D(f)` of the actual torus, followed by the torus immersion. -/
def torusComplement :
    Spec (CommRingCat.of (Localization.Away f)) ⟶ F.schemeGlueData.glued :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f))) ≫
      F.torusImmersion

instance isOpenImmersion_torusComplement : IsOpenImmersion F.torusComplement := by
  unfold torusComplement
  infer_instance

/-- The principal open of the torus viewed in the affine chart `c`. -/
def torusComplementChart (c : F.Cone) :
    Spec (CommRingCat.of (Localization.Away f)) ⟶ F.schemeGlueData.U c :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f))) ≫
      F.torusChart c

instance isOpenImmersion_torusComplementChart (c : F.Cone) :
    IsOpenImmersion (F.torusComplementChart c) := by
  unfold torusComplementChart
  infer_instance

/-- The chart description uses the same morphism into the glued scheme. -/
theorem torusComplement_eq_chart (c : F.Cone) :
    F.torusComplement = F.torusComplementChart c ≫ F.schemeGlueData.ι c := by
  rw [torusComplement, torusComplementChart, F.torusImmersion_eq_chart c,
    Category.assoc]

/-- The affine open image of `Spec R[M][1/f]` in the toric scheme. -/
def torusComplementOpen : F.schemeGlueData.glued.affineOpens :=
  Subtype.mk (F.torusComplement ''ᵁ Top.top)
    ((isAffineOpen_top (Spec (CommRingCat.of (Localization.Away f)))).image_of_isOpenImmersion
      F.torusComplement)

/-- The actual torus complement lies in the image of every cone chart. -/
theorem torusComplementOpen_le_chart (c : F.Cone) :
    F.torusComplementOpen.val ≤ (F.toricTwistChart c).val := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨F.torusComplementChart c y, trivial, ?_⟩
  change (F.torusComplementChart c ≫ F.schemeGlueData.ι c) y = F.torusComplement y
  rw [← F.torusComplement_eq_chart c]

/-- Every point of the localization lies over the torus-complement open. -/
theorem torusComplementChart_preimage (c : F.Cone) :
    Top.top ≤ F.torusComplementChart c ⁻¹ᵁ
      (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) := by
  intro x hx
  change (F.torusComplementChart c ≫ F.schemeGlueData.ι c) x ∈
    F.torusComplementOpen.val
  rw [← F.torusComplement_eq_chart c]
  exact ⟨x, trivial, rfl⟩

private theorem torusComplement_equation_isUnit (c : F.Cone) :
    IsUnit (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
      (F.chartToLaurent c (F.equation c))) := by
  rw [F.chartToLaurent_equation, map_mul]
  exact ((CHK.latticeUnit R (-F.vertex c)).isUnit.map
    (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f))).mul
      (IsLocalization.Away.algebraMap_isUnit f)

private theorem poleTwist_specIdeal_top {A : Type} [CommRing A] :
    Projective.IdealGlue.specIdeal (A := CommRingCat.of A) Top.top = Top.top := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [Projective.IdealGlue.specIdeal, Ideal.map_top]

/-- Pulling the actual closure ideal to the torus complement gives the unit ideal. -/
theorem toricTwistData_torusComplement_comap :
    F.toricTwistData.val.comap F.torusComplement = Top.top := by
  classical
  let c : F.Cone := (F.complete 0).choose
  rw [F.torusComplement_eq_chart c, Scheme.IdealSheafData.comap_comp,
    F.toricTwistData_on_chart, torusComplementChart,
    Scheme.IdealSheafData.comap_comp, torusChart,
    Projective.IdealGlue.comap_specIdeal, Projective.IdealGlue.comap_specIdeal,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  change Projective.IdealGlue.specIdeal (A := CommRingCat.of (Localization.Away f))
    (Ideal.span {algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
      (F.chartToLaurent c (F.equation c))}) = Top.top
  rw [Ideal.span_singleton_eq_top.mpr (F.torusComplement_equation_isUnit c)]
  exact poleTwist_specIdeal_top (A := Localization.Away f)

/-- The closure ideal on the affine open image of the torus complement is `(1)`. -/
theorem toricTwistData_torusComplement_ideal :
    F.toricTwistData.val.ideal F.torusComplementOpen = Ideal.span {1} := by
  have h := congrArg (fun I => I.ideal
    (Subtype.mk Top.top (isAffineOpen_top
      (Spec (CommRingCat.of (Localization.Away f))))))
    F.toricTwistData_torusComplement_comap
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h
  have hh := congrArg (Ideal.map (F.torusComplement.appIso Top.top).inv.hom) h
  rw [Ideal.map_comap_of_surjective (F.torusComplement.appIso Top.top).inv.hom
    (F.torusComplement.appIso Top.top).symm.commRingCatIsoToRingEquiv.surjective] at hh
  simpa [torusComplementOpen, Ideal.map_top] using hh

/-- The accepted reciprocal frame on the torus complement, with equation `1`. -/
def poleTwistTorusFrame (m : Nat) :
    (cartierTwist F.toricTwistData m).over F.torusComplementOpen.val ≅
      SheafOfModules.unit
        (F.schemeGlueData.glued.ringCatSheaf.over F.torusComplementOpen.val) :=
  cartierTwist_affine F.toricTwistData F.torusComplementOpen 1
    F.toricTwistData_torusComplement_ideal
    (fun a b h => by simpa only [one_mul] using h) m

/-- The chart numerator of the canonical section has Laurent value `f^m`. -/
theorem chartToLaurent_equation_pow_mul (m : Nat) (c : F.Cone) :
    F.chartToLaurent c (F.equation c ^ m) *
      AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1 = f ^ m := by
  have hchar : AddMonoidAlgebra.single ((m : Int) • F.vertex c) (1 : R) =
      AddMonoidAlgebra.single (F.vertex c) 1 ^ m := by
    rw [LocalAlgebraHelpers.character_pow]
    rfl
  rw [map_pow, hchar, ← mul_pow, F.chartToLaurent_equation]
  congr 1
  calc
    (AddMonoidAlgebra.single (-F.vertex c) 1 * f) *
        AddMonoidAlgebra.single (F.vertex c) 1 =
      (AddMonoidAlgebra.single (-F.vertex c) 1 *
        AddMonoidAlgebra.single (F.vertex c) 1) * f := by ring
    _ = f := by simp [AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]

private def poleTwistTorusSectionEquiv :
    F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) ≃+*
      Localization.Away f :=
  ((F.torusComplement.appIso Top.top).trans
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f)))).commRingCatIsoToRingEquiv

private theorem torusComplementChart_eq_specMap (c : F.Cone) :
    F.torusComplementChart c = Spec.map (CommRingCat.ofHom
      ((algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)).comp
        (F.chartToLaurent c).toRingHom)) := by
  rw [torusComplementChart, torusChart, ← Spec.map_comp]
  rfl

private theorem poleTwistTorus_equation (c : F.Cone) :
    F.poleTwistTorusSectionEquiv
      (F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.torusComplementOpen_le_chart c)).op
        (F.toricTwistChartEquiv c (F.equation c))) =
      algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
        (F.chartToLaurent c (F.equation c)) := by
  have hcomp : ((F.schemeGlueData.ι c).appIso Top.top).hom ≫
        (F.torusComplementChart c).appTop =
      F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.torusComplementOpen_le_chart c)).op ≫
          (F.torusComplement.appIso Top.top).hom := by
    dsimp only [torusComplementOpen, toricTwistChart]
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]
    congr 1
    exact (F.torusComplement_eq_chart c).symm
  have ht : ((F.schemeGlueData.ι c).appIso Top.top).hom
      (F.toricTwistChartEquiv c (F.equation c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.equation c) := by
    change ((F.schemeGlueData.ι c).appIso Top.top).hom
      (((F.schemeGlueData.ι c).appIso Top.top).inv
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.equation c))) = _
    exact ConcreteCategory.congr_hom ((F.schemeGlueData.ι c).appIso Top.top).inv_hom_id _
  have hΓ : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv ≫
        (F.torusComplementChart c).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom =
      CommRingCat.ofHom
        ((algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)).comp
          (F.chartToLaurent c).toRingHom) := by
    rw [F.torusComplementChart_eq_specMap, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
    ((F.torusComplement.appIso Top.top).hom
      (F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.torusComplementOpen_le_chart c)).op
        (F.toricTwistChartEquiv c (F.equation c)))) = _
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (F.equation c))) := by
      have hh := ConcreteCategory.congr_hom hcomp
        (F.toricTwistChartEquiv c (F.equation c))
      simp only [CommRingCat.comp_apply, ht] at hh
      exact congrArg (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom hh.symm
    _ = _ := by
      have hΓ' := ConcreteCategory.congr_hom hΓ (F.equation c)
      exact hΓ'

private theorem poleTwistTorus_coefficient (m : Nat) (c : F.Cone)
    (x : (cartierTwist F.toricTwistData m).val.obj (op F.torusComplementOpen.val)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
            F.torusComplementOpen.val
            ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val x))) =
      F.poleTwistTorusSectionEquiv
        ((F.poleTwistChartFrame m c).hom.val.app
          (op (Over.mk (homOfLE (F.torusComplementOpen_le_chart c)))) x) := by
  have hA : Top.top ≤ F.torusComplement ⁻¹ᵁ F.torusComplementOpen.val := by
    intro y hy
    exact ⟨y, trivial, rfl⟩
  have h := poleTwist_frame_pull F.toricTwistData (F.toricTwistChart c)
    (F.toricTwistChartEquiv c (F.equation c)) (F.toricTwistData_chart_ideal c)
    (F.toricTwistData_chart_regular c) m
    (F.schemeGlueData.ι c) (F.torusComplementChart c) F.torusComplement
    (F.torusComplement_eq_chart c).symm F.torusComplementOpen.val Top.top hA
    (F.toricTwistChart_image_le c _) (F.torusComplementOpen_le_chart c) x
  have hid : (homOfLE ((F.torusComplement.image_mono hA).trans
      (F.torusComplement.image_preimage_le F.torusComplementOpen.val))).op =
      𝟙 (op F.torusComplementOpen.val) := Subsingleton.elim _ _
  rw [hid, PresheafOfModules.map_id] at h
  rw [F.poleTwistToNewtonLine_coefficient]
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom h

private theorem poleTwistTorus_numerator (m : Nat) (c : F.Cone)
    (x : (cartierTwist F.toricTwistData m).val.obj (op F.torusComplementOpen.val)) :
    (show F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) from
      (F.poleTwistChartFrame m c).hom.val.app
        (op (Over.mk (homOfLE (F.torusComplementOpen_le_chart c)))) x) =
      (F.schemeGlueData.glued.presheaf.map
        (homOfLE (F.torusComplementOpen_le_chart c)).op
        (F.toricTwistChartEquiv c (F.equation c))) ^ m *
        (show F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) from
          (F.poleTwistTorusFrame m).hom.val.app
            (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x) := by
  let t := F.schemeGlueData.glued.presheaf.map
    (homOfLE (F.torusComplementOpen_le_chart c)).op
    (F.toricTwistChartEquiv c (F.equation c))
  have ht : IsUnit t := by
    have hu := (F.torusComplement_equation_isUnit c).map
      F.poleTwistTorusSectionEquiv.symm.toMonoidHom
    rw [← F.poleTwistTorus_equation c] at hu
    change IsUnit (F.poleTwistTorusSectionEquiv.symm
      (F.poleTwistTorusSectionEquiv t)) at hu
    simpa only [RingEquiv.symm_apply_apply] using hu
  obtain ⟨u, hu⟩ := ht
  have hv : t = u.val * 1 := hu.symm.trans (mul_one u.val).symm
  have hn := poleTwistAffineFrame_transition_onOpen F.toricTwistData
    (F.toricTwistChart c) F.torusComplementOpen (F.torusComplementOpen_le_chart c)
    (F.toricTwistChartEquiv c (F.equation c)) 1 u
    (F.toricTwistData_chart_ideal c) F.toricTwistData_torusComplement_ideal
    (F.toricTwistData_chart_regular c) (fun a b h => by simpa only [one_mul] using h)
    hv m F.torusComplementOpen.val le_rfl x
  have hid : (homOfLE (le_rfl : F.torusComplementOpen.val ≤ F.torusComplementOpen.val)).op =
      𝟙 (op F.torusComplementOpen.val) := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id] at hn
  change (show F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) from
      (F.poleTwistTorusFrame m).hom.val.app
        (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x) =
    u.inv ^ m * (show F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) from
      (F.poleTwistChartFrame m c).hom.val.app
        (op (Over.mk (homOfLE (F.torusComplementOpen_le_chart c)))) x) at hn
  change _ = t ^ m * _
  rw [← hu, hn, ← mul_assoc, ← mul_pow, u.val_inv, one_pow, one_mul]

/-- On the actual torus complement, the identification multiplies the Laurent
function represented in the equation-`1` frame by `f^m`. -/
theorem poleTwistToNewtonLine_torusComplement (m : Nat) (c : F.Cone)
    (x : (cartierTwist F.toricTwistData m).val.obj (op F.torusComplementOpen.val)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
            F.torusComplementOpen.val
            ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val x))) *
      algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
        (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) =
    algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f) (f ^ m) *
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplement.appIso Top.top).hom
          ((F.poleTwistTorusFrame m).hom.val.app
            (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x)) := by
  have hn := F.poleTwistTorus_numerator m c x
  dsimp only at hn
  erw [F.poleTwistTorus_coefficient m c x, hn,
    map_mul, map_pow, F.poleTwistTorus_equation c]
  simp only [map_pow]
  have hp := congrArg
    (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f))
    (F.chartToLaurent_equation_pow_mul m c)
  simp only [map_mul, map_pow] at hp
  change
    (algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
      (F.chartToLaurent c (F.equation c))) ^ m *
        F.poleTwistTorusSectionEquiv
          ((F.poleTwistTorusFrame m).hom.val.app
            (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x) *
        algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
          (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) = _
  calc
    _ = ((algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
          (F.chartToLaurent c (F.equation c))) ^ m *
        algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
          (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1)) *
        F.poleTwistTorusSectionEquiv
          ((F.poleTwistTorusFrame m).hom.val.app
            (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x) := by ring
    _ = _ := congrArg (fun a : Localization.Away f =>
      a * F.poleTwistTorusSectionEquiv
        ((F.poleTwistTorusFrame m).hom.val.app
          (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val))) x)) hp

/-- The canonical section has numerator `1` in the torus-complement frame. -/
theorem poleTwistTorusFrame_section_one (m : Nat) :
    (show F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val) from
      (F.poleTwistTorusFrame m).hom.val.app
        (op (Over.mk (CategoryStruct.id F.torusComplementOpen.val)))
        ((cartierTwistSection F.toricTwistData m).val.app (op F.torusComplementOpen.val)
          (1 : F.schemeGlueData.glued.presheaf.obj (op F.torusComplementOpen.val)))) = 1 := by
  simpa only [poleTwistTorusFrame, one_pow, one_mul] using
    cartierTwistSection_affine F.toricTwistData F.torusComplementOpen 1
      F.toricTwistData_torusComplement_ideal
      (fun a b h => by simpa only [one_mul] using h) m 1

/-- The Laurent value of the image of the canonical section on `D(f)` is `f^m`. -/
theorem poleTwistToNewtonLine_section_one_torusComplement (m : Nat) (c : F.Cone) :
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).hom
        ((F.torusComplementChart c).appLE
          (F.schemeGlueData.ι c ⁻¹ᵁ F.torusComplementOpen.val) Top.top
          (F.torusComplementChart_preimage c)
          ((F.lineCoefficientProjection (F.newtonSupportData m) c).app
            F.torusComplementOpen.val
            ((F.poleTwistToNewtonLine m).hom.app F.torusComplementOpen.val
              ((cartierTwistSection F.toricTwistData m).val.app
                (op F.torusComplementOpen.val)
                (1 : F.schemeGlueData.glued.presheaf.obj
                  (op F.torusComplementOpen.val)))))) *
      algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f)
        (AddMonoidAlgebra.single ((m : Int) • F.vertex c) 1) =
    algebraMap (AddMonoidAlgebra R (s → Int)) (Localization.Away f) (f ^ m) := by
  have hs := F.poleTwistTorusFrame_section_one m
  dsimp only at hs
  erw [F.poleTwistToNewtonLine_torusComplement, hs,
    map_one, map_one, mul_one]

end Projective.ToricChart.SmoothFan
