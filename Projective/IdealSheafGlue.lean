import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Restriction and gluing of ideal sheaves

Finite intersections commute with restriction to an open subscheme. Pushforward
and restriction satisfy the open-base-change identity used to glue the
hypersurface chart ideals. The affine constructions retain the full ideals,
including nonreduced structure.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Projective.IdealGlue
universe u
variable {X Y Z V : Scheme.{u}}

theorem comap_iInf_open {ι : Type*} [Finite ι] (I : ι → Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] :
    (⨅ i, I i).comap f = ⨅ i, (I i).comap f := by
  ext U : 2
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.comap_iInf]

theorem comap_ker_of_isPullback_open (f : X ⟶ Y) (f' : Z ⟶ V)
    (iX : Z ⟶ X) (iY : V ⟶ Y) [IsOpenImmersion iY] [QuasiCompact f]
    (H : IsPullback f' iX iY f) : f.ker.comap iY = f'.ker := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' iX iY H]

theorem comap_map_of_isPullback_open (I : Y.IdealSheafData)
    (iX : X ⟶ Z) (iY : Y ⟶ Z) (pX : V ⟶ X) (pY : V ⟶ Y)
    [IsOpenImmersion iX] [QuasiCompact iY]
    (H : IsPullback pX pY iX iY) :
    (I.map iY).comap iX = (I.comap pY).map pX := by
  have h := (IsPullback.of_hasPullback pY I.subschemeι).flip.paste_vert H.flip
  have h' := comap_ker_of_isPullback_open (I.subschemeι ≫ iY)
    (pullback.fst pY I.subschemeι ≫ pX) (pullback.snd pY I.subschemeι) iX h.flip
  exact h'.trans (Scheme.Hom.ker_comp _ _)

theorem comap_map_open (I : X.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] : (I.map f).comap f = I := by
  have h : IsPullback (𝟙 X) (𝟙 X) f f :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  simpa using comap_map_of_isPullback_open I f f (𝟙 X) (𝟙 X) h

set_option backward.isDefEq.respectTransparency false in
theorem ideal_map_top (I : X.IdealSheafData) (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] :
    (I.map f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).comap f.appTop.hom := by
  simpa only [Scheme.Hom.appTop, TopologicalSpace.Opens.map_top] using
    Scheme.IdealSheafData.ideal_map_of_isAffineHom I f ⟨⊤, isAffineOpen_top Y⟩

theorem ofIdealTop_le_iff [IsAffine X] (I : Ideal Γ(X, ⊤)) (J : X.IdealSheafData) :
    Scheme.IdealSheafData.ofIdealTop I ≤ J ↔ I ≤ J.ideal ⟨⊤, isAffineOpen_top X⟩ := by
  constructor
  · intro h
    simpa using h ⟨⊤, isAffineOpen_top X⟩
  · intro h
    apply Scheme.IdealSheafData.le_of_isAffine
    simpa using h

theorem comap_ofIdealTop (I : Ideal Γ(Y, ⊤)) (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] :
    (Scheme.IdealSheafData.ofIdealTop I).comap f =
      Scheme.IdealSheafData.ofIdealTop (I.map f.appTop.hom) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ofIdealTop_le_iff,
    ideal_map_top, ofIdealTop_le_iff, Ideal.map_le_iff_le_comap]

def specIdeal {A : CommRingCat.{u}} (I : Ideal A) : (Spec A).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)

theorem comap_specIdeal {A B : CommRingCat.{u}} (I : Ideal A) (φ : A ⟶ B) :
    (specIdeal I).comap (Spec.map φ) = specIdeal (I.map φ.hom) := by
  rw [specIdeal, comap_ofIdealTop, specIdeal, Ideal.map_map, Ideal.map_map]
  congr 2
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality φ).symm

theorem ker_SpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Spec.map φ).ker = specIdeal (RingHom.ker φ.hom) := by
  rw [Scheme.ker_of_isAffine, specIdeal]
  congr 1
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom, ← CommRingCat.hom_comp,
    Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, ← RingHom.comap_ker]
  exact (Ideal.map_comap_of_equiv (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv).symm

theorem ker_SpecQuotient {A : Type u} [CommRing A] (I : Ideal A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      specIdeal (A := .of A) I := by
  rw [ker_SpecMap]
  congr 1
  exact Ideal.mk_ker

theorem finite_support_iInf {X : Scheme} {ι : Type*} [Finite ι] [Nonempty ι]
    (I : ι → X.IdealSheafData) :
    ((⨅ i, I i).support : Set X) = ⋃ i, (I i).support := by
  suffices ∀ U : X.affineOpens,
      ((⨅ i, I i).support : Set X) ∩ U = (⋃ i, ((I i).support : Set X)) ∩ U by
    ext x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    simpa [hxU] using congr(x ∈ $(this ⟨U, hU⟩))
  intro U
  simp only [Set.iUnion_inter, Scheme.IdealSheafData.coe_support_inter,
    Scheme.IdealSheafData.ideal_iInf, iInf_apply, Scheme.zeroLocus_iInf_of_nonempty]

end Projective.IdealGlue
