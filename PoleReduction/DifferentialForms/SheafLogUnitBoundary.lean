import PoleReduction.DifferentialForms.SheafLogForms

/-! # Comparison with ordinary forms when the Cartier boundary is empty -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace Projective.GeometricCohomology

universe v

variable {R : Type} [CommRing R] {X : Scheme} (pX : X ⟶ Spec (CommRingCat.of R))
  (B : LabelledCartierBoundary.{0, v} X) (hB : ∀ j, (B.component j).val = ⊤)

private def unitFrame {U : X.Opens} (f : LogFrame B U) : (X.presheaf.obj (op U))ˣ :=
  Units.map (X.presheaf.map (homOfLE f.contains).op).hom.toMonoidHom
    ((Ideal.span_singleton_eq_top.mp (f.ideal.symm.trans (hB _ ▸ rfl)) : IsUnit f.equation).unit)

private theorem unitFrame_val {U : X.Opens} (f : LogFrame B U) :
    (unitFrame B hB f : X.presheaf.obj (op U)) = f.value := by
  simp [unitFrame, LogFrame.value]

private def ordinaryUnitLog (U : X.Opensᵒᵖ) (u : (X.presheaf.obj U)ˣ) :
    (cotangentSheaf pX).val.obj U :=
  (↑u⁻¹ : X.presheaf.obj U) • (cotangentDerivation pX).d (u : X.presheaf.obj U)

private theorem ordinaryUnitLog_mul (U : X.Opensᵒᵖ) (u v : (X.presheaf.obj U)ˣ) :
    ordinaryUnitLog pX U (u * v) = ordinaryUnitLog pX U v + ordinaryUnitLog pX U u := by
  have hu : (↑(u * v)⁻¹ : X.presheaf.obj U) * ↑u = ↑v⁻¹ := by
    change ((↑v⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑u = ↑v⁻¹
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hv : (↑(u * v)⁻¹ : X.presheaf.obj U) * ↑v = ↑u⁻¹ := by
    change ((↑v⁻¹ : X.presheaf.obj U) * ↑u⁻¹) * ↑v = ↑u⁻¹
    rw [mul_comm (↑v⁻¹ : X.presheaf.obj U), mul_assoc, Units.inv_mul, mul_one]
  simp only [ordinaryUnitLog, Units.val_mul, (cotangentDerivation pX).d_mul,
    smul_add, smul_smul, hu, hv]

private def unitBoundaryDerivation : LogDerivation pX B (cotangentSheaf pX) where
  ordinary := cotangentDerivation pX
  logValue U f := ordinaryUnitLog pX U (unitFrame B hB f)
  natural {U V} i f := by
    have hu : unitFrame B hB (f.restrict (leOfHom i.unop)) =
        Units.map (X.presheaf.map i).hom.toMonoidHom (unitFrame B hB f) := by
      apply Units.ext
      rw [unitFrame_val, Units.coe_map, unitFrame_val, LogFrame.value_restrict]
      rfl
    rw [hu]
    unfold ordinaryUnitLog
    erw [PresheafOfModules.map_smul]
    exact congrArg (fun w => X.presheaf.map i
      (↑(unitFrame B hB f)⁻¹ : X.presheaf.obj U) • w)
      ((cotangentDerivation pX).d_map i (unitFrame B hB f)).symm
  boundary U f := by
    unfold ordinaryUnitLog
    rw [← unitFrame_val B hB f, smul_smul, Units.mul_inv, one_smul]
  unitChange U f g _ u h := by
    have hu : unitFrame B hB f = u * unitFrame B hB g := by
      apply Units.ext
      simpa only [unitFrame_val, Units.val_mul] using h
    rw [hu, ordinaryUnitLog_mul]
    rfl

/-- The ordinary cotangent map to logarithmic differentials. -/
def cotangentToLog (B : LabelledCartierBoundary.{0, v} X) :
    cotangentSheaf pX ⟶ logCotangentSheaf pX B :=
  (cotangentHomEquiv pX _).symm (logCotangentDerivation pX B).ordinary

theorem cotangentToLog_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (cotangentToLog pX B).val.app U ((cotangentDerivation pX).d a) =
      logCotangentD pX B U a := by
  have h := PresheafOfModulesOfCommRing.Derivation.congr_d
    ((cotangentHomEquiv pX _).apply_symm_apply (logCotangentDerivation pX B).ordinary) a
  rw [cotangentHomEquiv_apply] at h
  exact h

/-- If every boundary ideal is the unit ideal, logarithmic forms are ordinary forms. -/
def logCotangentUnitBoundaryIso : logCotangentSheaf pX B ≅ cotangentSheaf pX where
  hom := logCotangentDesc (unitBoundaryDerivation pX B hB)
  inv := cotangentToLog pX B
  hom_inv_id := by
    apply logCotangent_hom_ext pX B
    · intro U a
      change (cotangentToLog pX B).val.app U
        ((logCotangentDesc (unitBoundaryDerivation pX B hB)).val.app U (logCotangentD pX B U a)) =
          logCotangentD pX B U a
      rw [logCotangentDesc_d]
      exact cotangentToLog_d pX B U a
    · intro U f
      change (cotangentToLog pX B).val.app U
        ((logCotangentDesc (unitBoundaryDerivation pX B hB)).val.app U
          (logCotangentDlog pX B U f)) = logCotangentDlog pX B U f
      rw [logCotangentDesc_dlog]
      change (cotangentToLog pX B).val.app U (ordinaryUnitLog pX U (unitFrame B hB f)) = _
      rw [ordinaryUnitLog, map_smul, cotangentToLog_d, unitFrame_val]
      have hf := (logCotangentDerivation pX B).boundary U f
      change f.value • logCotangentDlog pX B U f = logCotangentD pX B U f.value at hf
      rw [← hf, smul_smul, ← unitFrame_val B hB f, Units.inv_mul, one_smul]
  inv_hom_id := by
    apply (cotangentHomEquiv pX _).injective
    ext U a
    simp only [cotangentHomEquiv_apply]
    change (logCotangentDesc (unitBoundaryDerivation pX B hB)).val.app U
      ((cotangentToLog pX B).val.app U ((cotangentDerivation pX).d a)) =
        (cotangentDerivation pX).d a
    rw [cotangentToLog_d, logCotangentDesc_d]
    rfl

theorem cotangentToLog_open {Y : Scheme} (i : Y ⟶ X) [IsOpenImmersion i] :
    (Scheme.Modules.restrictFunctor i).map (cotangentToLog pX B) ≫
      (logCotangentRestrictIso pX B i).hom =
      (cotangentRestrictIso pX i).hom ≫
        cotangentToLog (i ≫ pX) (flatPullbackBoundary B i) := by
  apply (cancel_epi (cotangentRestrictIso pX i).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply (cotangentHomEquiv (i ≫ pX) _).injective
  ext U a
  simp only [cotangentHomEquiv_apply]
  change (logCotangentRestrictIso pX B i).hom.val.app U
    ((cotangentToLog pX B).val.app (op (i ''ᵁ U.unop))
      ((cotangentRestrictIso pX i).inv.val.app U ((cotangentDerivation (i ≫ pX)).d a))) = _
  rw [cotangentRestrictIso_inv_d, cotangentToLog_d, logCotangentRestrictIso_hom_d,
    cotangentToLog_d]
  congr 1
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id (i.appIso U.unop)) a

/-- The cotangent comparison becomes invertible where all the restricted ideals are units. -/
theorem restrict_cotangentToLog_isIso {Y : Scheme} (i : Y ⟶ X) [IsOpenImmersion i]
    (h : ∀ j, ((flatPullbackBoundary B i).component j).val = ⊤) :
    IsIso ((Scheme.Modules.restrictFunctor i).map (cotangentToLog pX B)) := by
  let f := (Scheme.Modules.restrictFunctor i).map (cotangentToLog pX B)
  let e := logCotangentRestrictIso pX B i
  have he := cotangentToLog_open pX B i
  let e' := logCotangentUnitBoundaryIso (i ≫ pX) (flatPullbackBoundary B i) h
  have hh : f = (cotangentRestrictIso pX i).hom ≫ e'.inv ≫ e.inv := by
    calc
      f = (f ≫ e.hom) ≫ e.inv := by simp
      _ = _ := by rw [he, Category.assoc]; rfl
  change IsIso f
  rw [hh]
  infer_instance

/-- The comparison on ordinary exterior forms is invertible on the same opens. -/
theorem restrict_exteriorCotangentToLog_isIso {Y : Scheme} (i : Y ⟶ X) [IsOpenImmersion i]
    (h : ∀ j, ((flatPullbackBoundary B i).component j).val = ⊤) (q : Nat) :
    IsIso ((Scheme.Modules.restrictFunctor i).map (sheafExteriorMap (cotangentToLog pX B) q)) := by
  let f := (Scheme.Modules.restrictFunctor i).map (cotangentToLog pX B)
  let e := sheafExteriorRestrictIso i (logCotangentSheaf pX B) q
  let e' := sheafExteriorRestrictIso i (cotangentSheaf pX) q
  let g := (Scheme.Modules.restrictFunctor i).map (sheafExteriorMap (cotangentToLog pX B) q)
  let : IsIso f := restrict_cotangentToLog_isIso pX B i h
  have hg : g = e'.hom ≫ (sheafExteriorMapIso (asIso f) q).hom ≫ e.inv := by
    calc
      g = (g ≫ e.hom) ≫ e.inv := by simp
      _ = _ := by rw [sheafExteriorRestrictIso_natural, Category.assoc]; rfl
  change IsIso g
  rw [hg]
  infer_instance

end Projective.GeometricCohomology
