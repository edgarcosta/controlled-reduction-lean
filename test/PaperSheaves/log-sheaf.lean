import PoleReduction.Toric.ToricLogSheaf
import PoleReduction.DifferentialForms.SheafLogForms

/-! Public checks for the actual ray components, their chart restrictions, and empty boundaries. -/

noncomputable section

open AlgebraicGeometry MvPolynomial CategoryTheory

namespace Projective.ToricChart.SmoothFan.LogSheafTest

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

theorem containing_chart (c : F.Cone) (i : s) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap (F.schemeGlueData.ι c)) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {X i}) :=
  F.toricLogBoundary_on_chart c i

theorem absent_chart (c : F.Cone) (r : F.Ray)
    (h : forall i, F.basis c i ≠ r.val) :
    ((F.toricLogBoundary.component r).val.comap (F.schemeGlueData.ι c)) = Top.top :=
  F.toricLogBoundary_on_absent_chart c r h

theorem repeated_ray (c d : F.Cone) (i j : s) (h : F.basis c i = F.basis d j) :
    F.toricLogBoundary.component (F.rayOf c i) =
      F.toricLogBoundary.component (F.rayOf d j) := by
  rw [F.rayOf_eq_iff.mpr h]

theorem labels_are_actual (r : F.toricLogBoundary.J) :
    ∃ c i, F.rayOf c i = r := by
  obtain ⟨⟨c, i⟩, h⟩ := r.property
  exact ⟨c, i, Subtype.ext h⟩

theorem component_regular (r : F.toricLogBoundary.J) :
    IsEffectiveCartierIdeal F.schemeGlueData.glued (F.toricLogBoundary.component r).val :=
  (F.toricLogBoundary.component r).property

theorem containing_overlap (c d : F.Cone) (i : s) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap
      (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c)) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of
        (Localization.Away (F.overlapElement c d)))
        (Ideal.span {algebraMap (MvPolynomial s R) _ (X i)}) := by
  rw [Scheme.IdealSheafData.comap_comp, F.toricLogBoundary_on_chart]
  change (Projective.IdealGlue.specIdeal _).comap (Spec.map _) = _
  rw [Projective.IdealGlue.comap_specIdeal, Ideal.map_span, Set.image_singleton]
  rfl

theorem absent_overlap (c d : F.Cone) (i : s)
    (h : forall j, F.basis d j ≠ F.basis c i) :
    ((F.toricLogBoundary.component (F.rayOf c i)).val.comap
      (F.schemeGlueData.f c d ≫ F.schemeGlueData.ι c)) = Top.top := by
  rw [← F.schemeGlueData.glue_condition c d, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, F.toricLogBoundary_on_absent_chart d _ h,
    Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]

theorem actual_support :
    (⋃ r, ((F.toricLogBoundary.component r).val.support : Set F.schemeGlueData.glued)) =
      F.toricBoundary.support := F.toricLogBoundary_support

theorem empty_labels [IsEmpty s] : IsEmpty F.toricLogBoundary.J :=
  F.toricLogBoundary_isEmpty

theorem empty_support [IsEmpty s] :
    (F.toricBoundary.support : Set F.schemeGlueData.glued) = ∅ :=
  F.toricBoundary_support_empty

open Projective.GeometricCohomology Projective.CommonResidue

private instance chart_open (c : F.Cone) : IsOpenImmersion (F.schemeGlueData.ι c) :=
  Scheme.GlueData.ι_isOpenImmersion F.schemeGlueData c

def affine_presentation (c : F.Cone) (q : Nat) :
    (omegaLog F.schemeBase F.toricLogBoundary q).restrict (F.schemeGlueData.ι c) ≅
      tilde (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q)) :=
  F.toricLogAffineIso c q

end Projective.ToricChart.SmoothFan.LogSheafTest

namespace Projective.ToricChart.SmoothFan.LogSheafTest

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Projective.GeometricCohomology
open scoped TensorProduct

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → Int)} (F : SmoothFan f)

example (q : Nat) : F.schemeGlueData.glued.Modules :=
  characterExteriorSource F q

example (q : Nat) (N : F.schemeGlueData.glued.Modules) :
    (characterExteriorSource F q ⟶ N) ≃
      (characterExteriorModule (R := R) (s := s) q ⟶
        (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
          ((Scheme.Modules.pushforward F.schemeBase).obj N)) :=
  characterExteriorSourceHomEquiv F q N

example (c : F.Cone) (q : Nat) :
    (characterExteriorSource F q).restrict
        (F.schemeGlueData.ι c) ≅
      tilde (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          ((MvPolynomial s R) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) :=
  characterExteriorSourceOnChartIso F c q

example (c : F.Cone) (i : s) :
    (F.characterRayFrame c (F.rayOf c i)).value =
      ((F.schemeGlueData.ι c).appIso ⊤).inv
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).inv (X i)) :=
  F.characterRayFrame_present_value c i

example (c : F.Cone) (r : F.Ray)
    (h : ∀ i, F.basis c i ≠ r.val) :
    (F.characterRayFrame c r).value = 1 :=
  F.characterRayFrame_absent_value c r h

example [IsEmpty s] (c : F.Cone) (u : s → ℤ) :
    F.characterChartSection c u = 0 :=
  F.characterChartSection_empty c u

example (c d : F.Cone) :
    (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement d c)))).inv ≫
      (F.schemeGlueData.t c d).appTop ≫
      (Scheme.ΓSpecIso
        (CommRingCat.of (Localization.Away (F.overlapElement c d)))).hom =
      CommRingCat.ofHom (F.overlapHom c d).toRingHom :=
  F.overlapHom_actual_appTop c d

end

end Projective.ToricChart.SmoothFan.LogSheafTest

/-
ADDITIVE PUBLIC ENDPOINT SOURCE CLAIM — NOT COMPILED OR KERNEL CHECKED.

Append after the unchanged original endpoint and its original namespace end.
The original endpoint imports remain exactly:
  import PoleReduction.Toric.ToricLogSheaf
  import PoleReduction.DifferentialForms.SheafLogForms

These examples refer to the actual new global constructions.  They do not
execute a build, an audit, the held runtime recipe, or a preservation guard.
They do not assert release or acceptance.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MvPolynomial
open Projective.GeometricCohomology Projective.CommonResidue
open scoped TensorProduct BigOperators

namespace Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

private local instance endpointSectionModule
    {X : Scheme} (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

section Global

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (q : Nat) : F.characterExteriorSource q =
    (Scheme.Modules.pullback F.schemeBase).obj
      (tilde (R := CommRingCat.of R)
        (ModuleCat.of R (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) := rfl

example (q : Nat) : F.characterExteriorSource q ⟶
    omegaLog F.schemeBase (toricLogBoundary F) q := F.characterLogMap q

example (q : Nat) : F.characterExteriorSource q ≅
    omegaLog F.schemeBase (toricLogBoundary F) q := F.characterLogIso q

example (q : Nat) : IsIso (F.characterLogMap q) := F.characterLogMap_isIso q

example : IsIso (F.characterLogMap 0) := F.characterLogMap_isIso 0

example : IsIso (F.characterLogMap 1) := F.characterLogMap_isIso 1

example (k : Nat) : IsIso (F.characterLogMap (Fintype.card s + k + 1)) :=
  F.characterLogMap_isIso (Fintype.card s + k + 1)

example [IsEmpty s] (q : Nat) : IsIso (F.characterLogMap q) :=
  F.characterLogMap_isIso q

example [IsEmpty s] (u : s → ℤ) : F.characterGlobalSection u = 0 := by
  exact F.characterGlobalSection_empty u

example [CharP R 2] (q : Nat) : IsIso (F.characterLogMap q) :=
  F.characterLogMap_isIso q

example (u : s → ℤ) :
    ∃! z : (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.obj (op ⊤),
      ∀ c : F.Cone,
        (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
          (homOfLE (le_top : (F.characterChartOpen c).1 ≤ ⊤)).op z =
            F.characterChartSection c u :=
  F.existsUnique_globalCharacterSection u

example (A : Type) [CommRing A] [Algebra R A]
    (j : Spec (CommRingCat.of A) ⟶ F.schemeGlueData.glued) [IsOpenImmersion j]
    (hp : j ≫ F.schemeBase = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (m : characterExteriorModule (R := R) (s := s) q) :
    (F.characterExteriorSourceAffineChartIso A j hp q).hom.val.app (op ⊤)
      ((F.characterExteriorSource q).val.map
        (homOfLE (show j ''ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) ≤
          (⊤ : F.schemeGlueData.glued.Opens) from le_top)).op
            (F.characterExteriorSourceGenerator q m)) =
      (tilde.isoTop (R := CommRingCat.of A)
        (ModuleCat.of A (A ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
          ((1 : A) ⊗ₜ[R] m) :=
  F.characterExteriorSourceAffineChartIso_generator A j hp q m

example (c : F.Cone) (q : Nat)
    (m : characterExteriorModule (R := R) (s := s) q) :
    (F.characterExteriorSourceOnChartIso c q).hom.val.app (op ⊤)
      ((F.characterExteriorSource q).val.map
        (homOfLE (show (F.schemeGlueData.ι c) ''ᵁ
          (⊤ : (F.schemeGlueData.U c).Opens) ≤
            (⊤ : F.schemeGlueData.glued.Opens) from le_top)).op
              (F.characterExteriorSourceGenerator q m)) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          ((MvPolynomial s R) ⊗[R] (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).hom
          ((1 : MvPolynomial s R) ⊗ₜ[R] m) :=
  F.characterExteriorSourceOnChartIso_generator c q m

example (q : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin q → s → ℤ) :
    (F.characterLogMap q).val.app U
      (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
        b • F.characterWedge q U u :=
  F.characterLogMap_decomposable q U b u

example (c : F.Cone) (q : Nat) (u : Fin q → s → ℤ) :
    (F.toricLogAffineIso c q).hom.val.app (op ⊤) (F.characterChartWedge c q u) =
      (tilde.isoTop (R := CommRingCat.of (MvPolynomial s R))
        (ModuleCat.of (MvPolynomial s R)
          (LogForms R (MvPolynomial s R) (fun i : s => X i) q))).hom
            (exteriorPower.ιMulti (MvPolynomial s R) q
              (fun k => F.characterChartAlgebraic c (u k))) :=
  F.toricLogAffineIso_characterChartWedge c q u

example (c d : F.Cone) (u : s → ℤ) :
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
      (homOfLE (inf_le_left :
        (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
          (F.characterChartOpen c).1)).op (F.characterChartSection c u) =
    (logCotangentSheaf F.schemeBase F.toricLogBoundary).val.map
      (homOfLE (inf_le_right :
        (F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1 ≤
          (F.characterChartOpen d).1)).op (F.characterChartSection d u) :=
  F.characterChartSection_overlap c d u

example (q : Nat) :
    F.characterLogMap q ≫ (omegaLog_exterior F.schemeBase F.toricLogBoundary q).hom =
      F.characterExteriorSourceExterior q ≫ sheafExteriorMap (F.characterLogMap 1) q :=
  F.characterLogMap_exterior q

example (q : Nat) :
    F.characterExteriorSource q ≅ sheafExterior (F.characterExteriorSource 1) q :=
  F.characterExteriorSourceExteriorIso q

example :
    F.characterLogMap 0 ≫ (omegaLog_zero F.schemeBase F.toricLogBoundary).hom =
      F.characterExteriorSourceZeroHom := F.characterLogMap_zero

example :
    F.characterLogMap 1 ≫ (omegaLogOneIso F.schemeBase F.toricLogBoundary).hom =
      F.characterExteriorSourceOneIso.hom ≫ F.characterLatticeDlogMap :=
  F.characterLogMap_one

example (u : s → ℤ) :
    F.characterLatticeDlogMap.val.app (op ⊤)
      (F.characterLatticeSourceGenerator ((1 : R) ⊗ₜ[ℤ] u)) =
      F.characterGlobalSection u := F.characterLatticeDlogMap_generator u

example (q : Nat) (u : Fin q → s → ℤ) :
    (F.characterLogMap q ≫ F.characterTorusFormsPushforward q).val.app (op ⊤)
      (F.characterExteriorSourceGenerator q
        ((1 : R) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ q u)) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op ⊤)
        (fun i => (↑(F.characterTorusUnit (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op ⊤)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnit (u i) : F.toricTorus.presheaf.obj (op ⊤))) :=
  F.characterLogMap_torus_generator q u

example (U : F.toricTorus.Opens) (q : Nat) (u : Fin q → s → ℤ) :
    (omega F.torusBase q).val.map (homOfLE (le_top : U ≤ ⊤)).op
      ((F.characterTorusFormsPushforward q).val.app (op ⊤) (F.characterGlobalWedge q u)) =
      sheafExteriorSection (cotangentSheaf F.torusBase) q (op U)
        (fun i => (↑(F.characterTorusUnitOnOpen U (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op U)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnitOnOpen U (u i) : F.toricTorus.presheaf.obj (op U))) :=
  F.characterGlobalWedge_torus_ordinary_restrict U q u

end Global

section OrderedCoordinates

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (c : F.Cone) (q : Nat) :
    (Scheme.Modules.restrictFunctor (F.schemeGlueData.ι c)).map
        (F.characterLogMap q) ≫ (F.toricLogAffineIso c q).hom =
      (F.characterExteriorSourceOnChartIso c q).hom ≫
        tilde.map (R := CommRingCat.of (MvPolynomial s R))
          (characterPolynomialCoefficientEquiv (R := R) (F.basis c) q).toModuleIso.hom :=
  F.characterLogMap_chart_square c q

example (c d : F.Cone) (q : Nat)
    (m : LogForms R (Localization.Away (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c)) q) :
    F.characterOverlapFormsTransport c d q m =
      logPullback
        (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
        (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
        (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) q m :=
  F.characterOverlapFormsTransport_eq c d q m

example (c d : F.Cone) (q : Nat) (S : Set.powersetCard s q) :
    (characterFormsEquiv (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
      (F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      Finsupp.single S 1) ∧
    (characterFormsEquiv (F.commonRays d c) (F.overlapElement d c)
      (F.isUnit_overlapPoint d c) (F.basis d) q
      (F.characterOverlapFormsCoordinates d c q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      Finsupp.single S 1) :=
  F.characterGlobalWedge_overlap_basis_vectors c d q S

example (c d : F.Cone) (q : Nat) (S : Set.powersetCard s q) :
    F.characterOverlapFormsTransport c d q
      (F.characterOverlapFormsCoordinates d c q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1))) =
      F.characterOverlapFormsCoordinates c d q ⊤ (by intro x hx; trivial)
        (F.characterGlobalWedge q
          (fun i => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S i) 1)) :=
  F.characterGlobalWedge_overlap_basis_transport c d q S

end OrderedCoordinates

section ActualOpenRestriction

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  {Y : Scheme} (j : Y ⟶ F.schemeGlueData.glued) [IsOpenImmersion j]

example (q : Nat) :
    (Scheme.Modules.pullback (j ≫ F.schemeBase)).obj
      (tilde (R := CommRingCat.of R)
        (ModuleCat.of R (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ))))) ⟶
      omegaLog (j ≫ F.schemeBase) (flatPullbackBoundary F.toricLogBoundary j) q :=
  F.characterLogMapOnOpen j q

example (q : Nat) :
    (Scheme.Modules.restrictFunctor j).map (F.characterLogMap q) ≫
        (omegaLogRestrictIso F.schemeBase F.toricLogBoundary j q).hom =
      (F.characterExteriorSourceRestrictIso j q).hom ≫ F.characterLogMapOnOpen j q :=
  F.characterLogMap_open_square j q

example (q : Nat) (U : Y.Opens) (b : Y.presheaf.obj (op U))
    (u : Fin q → s → ℤ) :
    (F.characterLogMapOnOpen j q).val.app (op U)
      (b • F.characterExteriorSectionOnOpen j q U (exteriorPower.ιMulti ℤ q u)) =
        b • F.characterWedgeOnOpen j q U u :=
  F.characterLogMapOnOpen_decomposable j q U b u

example (q : Nat) : IsIso (F.characterLogMapOnOpen j q) :=
  F.characterLogMapOnOpen_isIso j q

example (c : F.Cone) (u : s → ℤ) (V : Y.affineOpens)
    (hV : V.1 ≤ j ⁻¹ᵁ (F.characterChartOpen c).1) :
    F.characterSectionOnOpen j V.1 u =
      ∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog (j ≫ F.schemeBase)
          (flatPullbackBoundary F.toricLogBoundary j) (op V.1)
          (((F.characterRayFrame c (F.rayOf c i)).restrict
            (F.characterOpen_image_subchart j c V.1 hV)).pullbackAffine
              F.schemeBase j F.toricLogBoundary (fun a => (effectiveCartierData_flatPullback
                (F.toricLogBoundary.component a) j).property)
              V (j.preimage_image_eq V.1).ge) :=
  F.characterSectionOnOpen_on_chart j c u V hV

end ActualOpenRestriction

section SignedFrameCorrection

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (c : F.Cone) (u : s → ℤ)
    {V : F.schemeGlueData.glued.Opens} (hV : V ≤ (F.characterChartOpen c).1)
    (g : s → LogFrame F.toricLogBoundary V)
    (w : s → (F.schemeGlueData.glued.presheaf.obj (op V))ˣ)
    (hl : ∀ i, (g i).label = (Finite.equivFin F.Ray) (F.rayOf c i))
    (hv : ∀ i, (g i).value =
      (w i : F.schemeGlueData.glued.presheaf.obj (op V)) *
        ((F.characterRayFrame c (F.rayOf c i)).restrict hV).value) :
    F.characterSection (op V) u =
      (∑ i, dotProduct u (F.basis c i) •
        logCotangentDlog F.schemeBase F.toricLogBoundary (op V) (g i)) -
      (↑(∏ i, w i ^ dotProduct u (F.basis c i))⁻¹ :
        F.schemeGlueData.glued.presheaf.obj (op V)) •
          logCotangentD F.schemeBase F.toricLogBoundary (op V)
            (↑(∏ i, w i ^ dotProduct u (F.basis c i)) :
              F.schemeGlueData.glued.presheaf.obj (op V)) :=
  F.characterSection_unitChange c u hV g w hl hv

example (c : F.Cone) (q : Nat) (u : Fin q → s → ℤ)
    {V : F.schemeGlueData.glued.Opens} (hV : V ≤ (F.characterChartOpen c).1)
    (g : s → LogFrame F.toricLogBoundary V)
    (w : s → (F.schemeGlueData.glued.presheaf.obj (op V))ˣ)
    (hl : ∀ i, (g i).label = (Finite.equivFin F.Ray) (F.rayOf c i))
    (hv : ∀ i, (g i).value =
      (w i : F.schemeGlueData.glued.presheaf.obj (op V)) *
        ((F.characterRayFrame c (F.rayOf c i)).restrict hV).value) :
    F.characterWedge q (op V) u =
      sheafExteriorSection (logCotangentSheaf F.schemeBase F.toricLogBoundary) q (op V)
        (fun k => (∑ i, dotProduct (u k) (F.basis c i) •
            logCotangentDlog F.schemeBase F.toricLogBoundary (op V) (g i)) -
          (↑(∏ i, w i ^ dotProduct (u k) (F.basis c i))⁻¹ :
            F.schemeGlueData.glued.presheaf.obj (op V)) •
              logCotangentD F.schemeBase F.toricLogBoundary (op V)
                (↑(∏ i, w i ^ dotProduct (u k) (F.basis c i)) :
                  F.schemeGlueData.glued.presheaf.obj (op V))) :=
  F.characterWedge_unitChange c q u hV g w hl hv

end SignedFrameCorrection

section BaseChange

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

local notation "fS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pr" => pullback.fst F.schemeBase fS
local notation "ps" => pullback.snd F.schemeBase fS
local notation "BS" => flatPullbackBoundary F.toricLogBoundary pr

example (q : Nat) : (Scheme.Modules.pullback pr).obj (F.characterExteriorSource q) ⟶
    omegaLog ps BS q := F.characterLogBaseChangeMap S q

example (q : Nat) :
    (Scheme.Modules.pullback pr).map (F.characterLogMap q) ≫
        (omegaLog_flatBaseChange F.schemeBase F.toricLogBoundary S q).hom =
      F.characterLogBaseChangeMap S q := F.characterLogBaseChangeMap_square S q

example (q : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin q → s → ℤ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction pr).homEquiv _ _
      (F.characterLogBaseChangeMap S q)).val.app U
        (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
      (pr).app U.unop b •
        sheafExteriorSection (logCotangentSheaf ps BS) q (op (pr ⁻¹ᵁ U.unop))
          (fun k => F.characterBaseChangeSection S U (u k)) :=
  F.characterLogBaseChangeMap_decomposable S q U b u

example (q : Nat) : IsIso (F.characterLogBaseChangeMap S q) :=
  F.characterLogBaseChangeMap_isIso S q

end BaseChange

section GenericFibre

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

example (q : Nat) :
    F.characterLogFractionFieldMap K q =
      (Scheme.Modules.pullback
        (pullback.fst F.schemeBase
          (Spec.map (CommRingCat.ofHom (algebraMap R K))))).map
            (F.characterLogMap q) ≫
        (omegaLog_fractionFieldBaseChange F.schemeBase F.toricLogBoundary K q).hom :=
  F.characterLogFractionFieldMap_square K q

example (q : Nat) : IsIso (F.characterLogFractionFieldMap K q) :=
  F.characterLogFractionFieldMap_isIso K q

end GenericFibre

end Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

namespace Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

section ChartBaseChange

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
  (c : F.Cone)

local notation "j" => F.schemeGlueData.ι c
local notation "fS" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "prX" => pullback.fst F.schemeBase fS
local notation "psX" => pullback.snd F.schemeBase fS
local notation "prY" => pullback.fst (j ≫ F.schemeBase) fS
local notation "psY" => pullback.snd (j ≫ F.schemeBase) fS
local notation "jS" => F.characterBaseChangeOpenMap S j
local notation "C" => flatPullbackBoundary F.toricLogBoundary j
local notation "BS" => flatPullbackBoundary F.toricLogBoundary prX
local notation "CS" => flatPullbackBoundary C prY

example : IsPullback jS prY prX j :=
  F.characterBaseChangeOpenMap_isPullback S j

example : IsOpenImmersion jS := inferInstance

example (q : Nat) :
    (Scheme.Modules.pullback (jS ≫ prX)).map (F.characterLogMap q) ≫
      (Scheme.Modules.pullbackComp jS prX).inv.app
        (omegaLog F.schemeBase F.toricLogBoundary q) ≫
        (Scheme.Modules.pullback jS).map
          (omegaLogBaseChangeHom F.schemeBase F.toricLogBoundary S q) ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction jS).homEquiv _ _).symm
            (omegaLogPushforwardTo psX BS jS psY
              (F.characterBaseChangeOpenMap_snd S j) CS id
              (F.characterBaseChangeOpenMap_boundary S j) q) =
    (Scheme.Modules.pullback (jS ≫ prX)).map (F.characterLogMap q) ≫
      (Scheme.Modules.pullbackCongr
          (F.characterBaseChangeOpenMap_fst S j)).hom.app
            (omegaLog F.schemeBase F.toricLogBoundary q) ≫
        (Scheme.Modules.pullbackComp prY j).inv.app
          (omegaLog F.schemeBase F.toricLogBoundary q) ≫
          (Scheme.Modules.pullback prY).map
            (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
              (omegaLogPushforwardTo F.schemeBase F.toricLogBoundary
                j (j ≫ F.schemeBase) rfl C id (fun _ => rfl) q)) ≫
            omegaLogBaseChangeHom (j ≫ F.schemeBase) C S q :=
  F.characterLogBaseChangeMap_open_square S j q

example :
    F.characterLogBaseChangeMap S 0 ≫ (omegaLog_zero psX BS).hom =
      (Scheme.Modules.pullback prX).map F.characterExteriorSourceZeroHom ≫
        (sheafUnitPullbackIso prX).hom :=
  F.characterLogBaseChangeMap_zero S

end ChartBaseChange

end Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

namespace Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

section LocalizedOverlapMap

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (c d : F.Cone) (q : Nat) :
    (Scheme.Modules.restrictFunctor (F.characterOverlapInclusion c d)).map
        (F.characterLogMap q) ≫ (F.characterOverlapAffineIso c d q).hom =
      (F.characterExteriorSourceOnOverlapIso c d q).hom ≫
        tilde.map (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
          (Projective.ToricChart.characterCoefficientEquiv
            (F.commonRays c d) (F.overlapElement c d)
            (F.isUnit_overlapPoint c d) (F.basis c) q).toModuleIso.hom :=
  F.characterLogMap_overlap_square c d q

example (c d : F.Cone) (q : Nat) (S : Set.powersetCard s q) :
    Projective.ToricChart.characterSourceCoordinates
      R (Localization.Away (F.overlapElement c d)) q
      ((tilde.isoTop (R := CommRingCat.of (Localization.Away (F.overlapElement c d)))
        (ModuleCat.of (Localization.Away (F.overlapElement c d))
          ((Localization.Away (F.overlapElement c d)) ⊗[R]
            (R ⊗[ℤ] (⋀[ℤ]^q (s → ℤ)))))).inv
        ((F.characterExteriorSourceOnOverlapIso c d q).hom.val.app (op ⊤)
          ((F.characterExteriorSource q).val.map
            (homOfLE (le_top : (F.characterOverlapInclusion c d) ''ᵁ
              (⊤ : (F.schemeGlueData.V (c, d)).Opens) ≤ ⊤)).op
            (F.characterExteriorSourceGenerator q
              ((1 : R) ⊗ₜ[ℤ] ((Pi.basisFun ℤ s).exteriorPower q S)))))) =
      Finsupp.single S 1 :=
  F.characterExteriorSource_overlap_basis_coordinates c d q S

end LocalizedOverlapMap

end Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

namespace Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

section ActualOverlapSection

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [LinearOrder s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (c d : F.Cone) (q : Nat)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj
      (op ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1))) :
    Projective.CommonResidue.logPullback
      (Projective.ToricChart.chartBoundary (F.commonRays d c) (F.overlapElement d c))
      (Projective.ToricChart.chartBoundary (F.commonRays c d) (F.overlapElement c d))
      (F.overlapHom c d) (F.overlapHom_boundaryMultiple c d) q
        (F.characterOverlapFormsCoordinates d c q
          ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1)
          (by simpa only [inf_comm] using F.characterOverlap_preimage_intersection d c) m) =
      F.characterOverlapFormsCoordinates c d q
        ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1)
        (F.characterOverlap_preimage_intersection c d) m :=
  F.characterOverlapFormsCoordinates_logPullback c d q _ _ _ m

example (c d : F.Cone) (q : Nat)
    (m : (omegaLog F.schemeBase F.toricLogBoundary q).val.obj
      (op ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1))) :
    Projective.ToricChart.characterFormsEquiv
      (F.commonRays c d) (F.overlapElement c d)
      (F.isUnit_overlapPoint c d) (F.basis c) q
        (F.characterOverlapFormsCoordinates c d q
          ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1)
          (F.characterOverlap_preimage_intersection c d) m) =
      Finsupp.mapRange (F.overlapHom c d) (map_zero (F.overlapHom c d))
        (Projective.ToricChart.characterFormsEquiv
          (F.commonRays d c) (F.overlapElement d c)
          (F.isUnit_overlapPoint d c) (F.basis d) q
            (F.characterOverlapFormsCoordinates d c q
              ((F.characterChartOpen c).1 ⊓ (F.characterChartOpen d).1)
              (by simpa only [inf_comm] using F.characterOverlap_preimage_intersection d c) m)) :=
  F.characterOverlapFormsCoordinates_intersection c d q m

end ActualOverlapSection

end Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

namespace Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

section OrdinaryTorusOnEveryOpen

-- Use the source theorem's exact section-module instance; the scalar action is unchanged.
attribute [local instance] Projective.ToricChart.SmoothFan.characterTorusOpenSectionModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

example (q : Nat) :
    F.characterExteriorSourceOnOpen F.torusImmersion q ⟶ omega F.torusBase q :=
  F.characterLogMapOnTorus q

example (q : Nat) :
    (Scheme.Modules.restrictFunctor F.torusImmersion).map (F.characterLogMap q) ≫
        (F.characterTorusRestrictionIso q).hom =
      (F.characterExteriorSourceRestrictIso F.torusImmersion q).hom ≫
        F.characterLogMapOnTorus q :=
  F.characterLogMapOnTorus_square q

-- Unchecked: this statement should now synthesize the source theorem's exact section-module instance.
example (q : Nat) (U : F.toricTorus.Opens)
    (b : F.toricTorus.presheaf.obj (op U)) (u : Fin q → s → ℤ) :
    (F.characterLogMapOnTorus q).val.app (op U)
      (b • F.characterExteriorSectionOnOpen F.torusImmersion q U
        (exteriorPower.ιMulti ℤ q u)) =
      b • sheafExteriorSection (cotangentSheaf F.torusBase) q (op U)
        (fun i => (↑(F.characterTorusUnitOnOpen U (u i))⁻¹ :
            F.toricTorus.presheaf.obj (op U)) •
          (cotangentDerivation F.torusBase).d
            (F.characterTorusUnitOnOpen U (u i) : F.toricTorus.presheaf.obj (op U))) :=
  F.characterLogMapOnTorus_decomposable q U b u

example (q : Nat) : IsIso (F.characterLogMapOnTorus q) :=
  F.characterLogMapOnTorus_isIso q

end OrdinaryTorusOnEveryOpen

end Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

namespace Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

section GenericFibreGenerators

attribute [local instance] endpointSectionModule

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

example (q : Nat) (U : F.schemeGlueData.glued.Opensᵒᵖ)
    (b : F.schemeGlueData.glued.presheaf.obj U) (u : Fin q → s → ℤ) :
    haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    let prK := pullback.fst F.schemeBase
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    let psK := pullback.snd F.schemeBase
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    let BK := flatPullbackBoundary F.toricLogBoundary prK
    ((Scheme.Modules.pullbackPushforwardAdjunction prK).homEquiv _ _
      (F.characterLogFractionFieldMap K q)).val.app U
        (b • F.characterExteriorSection q U (exteriorPower.ιMulti ℤ q u)) =
      prK.app U.unop b •
        sheafExteriorSection (logCotangentSheaf psK BK) q (op (prK ⁻¹ᵁ U.unop))
          (fun k => F.characterBaseChangeSection K U (u k)) :=
  F.characterLogFractionFieldMap_decomposable K q U b u

end GenericFibreGenerators

end Projective.ToricChart.SmoothFan.GlobalCharacterFollowupTest

/-! Axiom audit for the pinned targets and public compatibility endpoints. -/

#print axioms Projective.ToricChart.SmoothFan.Ray
#print axioms Projective.ToricChart.SmoothFan.characterBaseChangeOpenMap
#print axioms Projective.ToricChart.SmoothFan.characterBaseChangeOpenMap_boundary
#print axioms Projective.ToricChart.SmoothFan.characterBaseChangeOpenMap_fst
#print axioms Projective.ToricChart.SmoothFan.characterBaseChangeOpenMap_isPullback
#print axioms Projective.ToricChart.SmoothFan.characterBaseChangeOpenMap_snd
#print axioms Projective.ToricChart.SmoothFan.characterBaseChangeSection
#print axioms Projective.ToricChart.SmoothFan.characterChartAlgebraic
#print axioms Projective.ToricChart.SmoothFan.characterChartOpen
#print axioms Projective.ToricChart.SmoothFan.characterChartSection
#print axioms Projective.ToricChart.SmoothFan.characterChartSection_affine_hom
#print axioms Projective.ToricChart.SmoothFan.characterChartSection_affine_inv
#print axioms Projective.ToricChart.SmoothFan.characterChartSection_empty
#print axioms Projective.ToricChart.SmoothFan.characterChartSection_overlap
#print axioms Projective.ToricChart.SmoothFan.characterChartWedge
#print axioms Projective.ToricChart.SmoothFan.characterChartWedge_affine_full
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSection
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSectionOnOpen
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSource
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceAffineChartIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceAffineChartIso_generator
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceExterior
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceExteriorIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceExterior_isIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceGenerator
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceHomEquiv
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceOnChartIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceOnChartIso_generator
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceOnOpen
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceOnOverlapIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceOneIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceRestrictIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceZeroHom
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSourceZeroIso
#print axioms Projective.ToricChart.SmoothFan.characterExteriorSource_overlap_basis_coordinates
#print axioms Projective.ToricChart.SmoothFan.characterGlobalSection
#print axioms Projective.ToricChart.SmoothFan.characterGlobalSection_empty
#print axioms Projective.ToricChart.SmoothFan.characterGlobalWedge
#print axioms Projective.ToricChart.SmoothFan.characterGlobalWedge_overlap_basis_transport
#print axioms Projective.ToricChart.SmoothFan.characterGlobalWedge_overlap_basis_vectors
#print axioms Projective.ToricChart.SmoothFan.characterGlobalWedge_torus_ordinary_restrict
#print axioms Projective.ToricChart.SmoothFan.characterLatticeDlogMap
#print axioms Projective.ToricChart.SmoothFan.characterLatticeDlogMap_generator
#print axioms Projective.ToricChart.SmoothFan.characterLatticeSourceGenerator
#print axioms Projective.ToricChart.SmoothFan.characterLogBaseChangeMap
#print axioms Projective.ToricChart.SmoothFan.characterLogBaseChangeMap_decomposable
#print axioms Projective.ToricChart.SmoothFan.characterLogBaseChangeMap_isIso
#print axioms Projective.ToricChart.SmoothFan.characterLogBaseChangeMap_open_square
#print axioms Projective.ToricChart.SmoothFan.characterLogBaseChangeMap_square
#print axioms Projective.ToricChart.SmoothFan.characterLogBaseChangeMap_zero
#print axioms Projective.ToricChart.SmoothFan.characterLogFractionFieldMap
#print axioms Projective.ToricChart.SmoothFan.characterLogFractionFieldMap_decomposable
#print axioms Projective.ToricChart.SmoothFan.characterLogFractionFieldMap_isIso
#print axioms Projective.ToricChart.SmoothFan.characterLogFractionFieldMap_square
#print axioms Projective.ToricChart.SmoothFan.characterLogIso
#print axioms Projective.ToricChart.SmoothFan.characterLogIso_hom
#print axioms Projective.ToricChart.SmoothFan.characterLogMap
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnOpen
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnOpen_decomposable
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnOpen_isIso
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnTorus
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnTorus_decomposable
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnTorus_isIso
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnTorus_square
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_chart_square
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_decomposable
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_exterior
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_isIso
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_onChart_isIso
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_onOverlap_decomposable
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_onOverlap_generator
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_one
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_open_square
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_overlap_square
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_torus_generator
#print axioms Projective.ToricChart.SmoothFan.characterLogMap_zero
#print axioms Projective.GeometricCohomology.characterOmegaLogAffineChart_global
#print axioms Projective.ToricChart.SmoothFan.characterOpen_image_subchart
#print axioms Projective.ToricChart.SmoothFan.characterOverlapAffineIso
#print axioms Projective.ToricChart.SmoothFan.characterOverlapAffineIso_global
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_character
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_intersection
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_logPullback
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_transport
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsTransport
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsTransport_eq
#print axioms Projective.ToricChart.SmoothFan.characterOverlapInclusion
#print axioms Projective.ToricChart.SmoothFan.characterOverlap_range
#print axioms Projective.ToricChart.SmoothFan.characterOverlap_preimage_intersection
#print axioms Projective.ToricChart.SmoothFan.characterRayAffineChart_inv_dlog
#print axioms Projective.ToricChart.SmoothFan.characterRayFrame
#print axioms Projective.ToricChart.SmoothFan.characterRayFrame_absent_value
#print axioms Projective.ToricChart.SmoothFan.characterRayFrame_present_value
#print axioms Projective.ToricChart.SmoothFan.characterSection
#print axioms Projective.ToricChart.SmoothFan.characterSectionOnOpen
#print axioms Projective.ToricChart.SmoothFan.characterSectionOnOpen_on_chart
#print axioms Projective.ToricChart.SmoothFan.characterSection_unitChange
#print axioms Projective.ToricChart.SmoothFan.characterTorusFormsPushforward
#print axioms Projective.ToricChart.SmoothFan.characterTorusFormsPushforward_adjoint
#print axioms Projective.ToricChart.SmoothFan.characterTorusRestrictionIso
#print axioms Projective.ToricChart.SmoothFan.characterTorusRestrictionIso_global
#print axioms Projective.ToricChart.SmoothFan.characterTorusUnit
#print axioms Projective.ToricChart.SmoothFan.characterTorusUnitOnOpen
#print axioms Projective.ToricChart.SmoothFan.characterWedge
#print axioms Projective.ToricChart.SmoothFan.characterWedgeOnOpen
#print axioms Projective.ToricChart.SmoothFan.characterWedge_torus_ordinary
#print axioms Projective.ToricChart.SmoothFan.characterWedge_unitChange
#print axioms Projective.ToricChart.SmoothFan.existsUnique_globalCharacterSection
#print axioms Projective.GeometricCohomology.logCotangentAffineChart_inv_top_dlog
#print axioms Projective.GeometricCohomology.omegaLog_affineChart_top_generator
#print axioms Projective.ToricChart.SmoothFan.overlapHom_actual_appTop
#print axioms Projective.ToricChart.SmoothFan.overlapHom_boundaryMultiple
#print axioms Projective.ToricChart.SmoothFan.rayOf
#print axioms Projective.ToricChart.SmoothFan.rayOf_eq_iff
#print axioms Projective.ToricChart.SmoothFan.toricBoundary_support_empty
#print axioms Projective.ToricChart.SmoothFan.toricLogAffineIso
#print axioms Projective.ToricChart.SmoothFan.toricLogAffineIso_characterChartWedge
#print axioms Projective.ToricChart.SmoothFan.toricLogAffineIso_unitChange
#print axioms Projective.ToricChart.SmoothFan.toricLogBoundary
#print axioms Projective.ToricChart.SmoothFan.toricLogBoundary_isEmpty
#print axioms Projective.ToricChart.SmoothFan.toricLogBoundary_on_absent_chart
#print axioms Projective.ToricChart.SmoothFan.toricLogBoundary_on_chart
#print axioms Projective.ToricChart.SmoothFan.toricLogBoundary_support

/-! Full elaborated types of the pinned targets, including their section parameters. -/

#check @Projective.GeometricCohomology.logCotangentAffineChart_inv_top_dlog
#check @Projective.GeometricCohomology.omegaLog_affineChart_top_generator
#check @Projective.ToricChart.SmoothFan.characterRayAffineChart_inv_dlog
#check @Projective.ToricChart.SmoothFan.characterChartSection_affine_inv
#check @Projective.ToricChart.SmoothFan.characterChartSection_affine_hom
#check @Projective.ToricChart.SmoothFan.characterChartWedge_affine_full
#check @Projective.ToricChart.SmoothFan.toricLogAffineIso_characterChartWedge
#check @Projective.ToricChart.SmoothFan.toricLogAffineIso_unitChange
#check @Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_transport
#check @Projective.ToricChart.SmoothFan.characterLogMap_chart_square
#check @Projective.ToricChart.SmoothFan.characterLogMap_onChart_isIso
#check @Projective.ToricChart.SmoothFan.characterTorusFormsPushforward_adjoint
#check @Projective.ToricChart.SmoothFan.characterGlobalWedge_torus_ordinary_restrict
#check @Projective.ToricChart.SmoothFan.characterTorusRestrictionIso_global
#check @Projective.ToricChart.SmoothFan.characterWedge_torus_ordinary
#check @Projective.ToricChart.SmoothFan.characterLogMapOnTorus_decomposable
#check @Projective.GeometricCohomology.characterOmegaLogAffineChart_global
#check @Projective.ToricChart.SmoothFan.characterOverlapAffineIso_global
#check @Projective.ToricChart.SmoothFan.characterLogMap_onOverlap_generator
#check @Projective.ToricChart.SmoothFan.characterLogMap_overlap_square
#check @Projective.ToricChart.SmoothFan.characterLogMap_onOverlap_decomposable
#check @Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_logPullback
#check @Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_character
#check @Projective.ToricChart.SmoothFan.characterOverlapFormsCoordinates_intersection
#check @Projective.ToricChart.SmoothFan.characterLogMap_isIso
#check @Projective.ToricChart.SmoothFan.characterLogIso
#check @Projective.ToricChart.SmoothFan.characterLogIso_hom
#check @Projective.ToricChart.SmoothFan.characterExteriorSourceExterior_isIso
#check @Projective.ToricChart.SmoothFan.characterExteriorSourceExteriorIso
#check @Projective.ToricChart.SmoothFan.characterExteriorSourceZeroIso
#check @Projective.ToricChart.SmoothFan.characterLogMapOnOpen_isIso
#check @Projective.ToricChart.SmoothFan.characterLogBaseChangeMap_isIso
#check @Projective.ToricChart.SmoothFan.characterLogFractionFieldMap_isIso
#check @Projective.ToricChart.SmoothFan.characterLogMapOnTorus_isIso

#print axioms Projective.ToricLogOverlapRange.range_overlap

#print axioms Projective.GeometricCohomology.characterLogCotangentAffineChart_inv

#print axioms Projective.GeometricCohomology.characterOmegaLogAffineChart_hom

#print axioms Projective.ToricLogIsoProjections.trans_three_inv

#print axioms Projective.ToricLogIsoProjections.trans_three_hom

#print axioms Projective.ToricLogIsoProjections.inv_of_eq_trans_three

#print axioms Projective.ToricLogIsoProjections.hom_of_eq_trans_three

#print axioms Projective.ToricLogIsoEndpointTransport.hom_heq

#print axioms Projective.ToricLogIsoEndpointTransport.inv_heq

#print axioms Projective.ToricLogIsoEndpointTransport.comp_heq

#print axioms Projective.ToricLogAffineDlogTransport.affineChart_inv_dlog_transport

#print axioms Projective.ToricLogAffineGeneratorTransport.affine_top_generator

#print axioms Projective.ToricLogAffineGeneratorTransport.affineChart_generator_transport
#print axioms Projective.ToricLogAffineGlobalTransport.affineChart_global_transport
#print axioms Projective.ToricLogIsoProjections.hom_of_eq_trans_mapIso
#print axioms Projective.ToricLogSchemeIsoTransport.iso_hom_heq
#print axioms Projective.ToricLogSchemeIsoTransport.comp_heq
#print axioms Projective.ToricChart.SmoothFan.characterToricLogAffineIso_hom
#print axioms Projective.ToricLogModuleIsoTransport.tilde_isoTop_hom_apply_heq
#print axioms Projective.ToricLogModuleIsoTransport.tilde_isoTop_logCotangent_hom_apply_heq
#print axioms Projective.ToricLogModuleIsoTransport.tilde_isoTop_logCotangent_dlog_hom_apply_heq

/- Axiom audit for the torus adjunction normalization. -/
#print axioms Projective.ToricLogTorusAdjunctionTransport.hom_of_eq_trans_three_middle
#print axioms Projective.ToricLogTorusAdjunctionTransport.pushforward_adjoint
#print axioms Projective.ToricLogTorusAdjunctionTransport.eqToHom_heq
#print axioms Projective.ToricLogTorusAdjunctionTransport.pushforwardTo_boundary_heq
#print axioms Projective.ToricLogTorusAdjunctionTransport.pullback_homEquiv_heq
#print axioms Projective.ToricChart.SmoothFan.characterTorusRestrictionIso_hom

/- Axiom audit for the scoped identity-type normalization and its overlap application. -/
#print axioms Projective.ToricLogIdentityTypeTc.elabNormalizeIdentityTypes
#print axioms Projective.ToricChart.SmoothFan.characterOverlapIntrinsicTransport
#print axioms Projective.ToricChart.SmoothFan.characterOverlapIntrinsicTransport_eq
#print axioms Projective.ToricChart.SmoothFan.characterOverlapIntrinsicTransport_d
#print axioms Projective.ToricChart.SmoothFan.characterOverlapCoordinateTransport
#print axioms Projective.ToricChart.SmoothFan.characterOverlapCoordinateTransport_d

/- Axiom audit for the intrinsic all-degree overlap transport. -/
#print axioms Projective.ToricChart.SmoothFan.characterOverlapCoordinateTransport_eq
#print axioms Projective.ToricChart.SmoothFan.characterOverlapIntrinsicFormsTransport
#print axioms Projective.ToricChart.SmoothFan.characterOverlapIntrinsicFormsTransport_ιMulti
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsTransport_ιMulti
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsTransport_coordinates
#print axioms Projective.ToricChart.SmoothFan.characterOverlapFormsTransport_basis_vector

/- Axiom audit for the arbitrary-open torus section comparison. -/
#print axioms Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq
#print axioms Projective.ToricLogSectionEndpointTransport.comp_app_apply_heq
#print axioms Projective.ToricLogSectionEndpointTransport.hom_app_apply_heq_scheme
#print axioms Projective.ToricChart.SmoothFan.characterLogMapOnTorus_generator

/- Axiom audit for integer combinations of the actual ray symbols. -/
#print axioms Projective.ToricLogRestrictedSums.sum_zsmul
#print axioms Projective.ToricLogRestrictedSums.sum_zsmul_heq
#print axioms Projective.ToricLogAffineCombinationTransport.inverse_combination
#print axioms Projective.ToricLogAffineCombinationTransport.inverse_combination_on_image
#print axioms Projective.ToricLogAffineCombinationTransport.inverse_combination_reindex

/- Axiom audit for character families in the common exterior presentation. -/
#print axioms Projective.ToricLogCharacterWedgeTransport.wedge_family
#print axioms Projective.ToricLogCharacterWedgeTransport.tilde_isoTop_logForms_generator_hom_apply_heq

#print axioms Projective.ToricLogOverlapGlobalTransport.coordinates_of_factorization

#print axioms Projective.ToricLogOverlapGlobalTransport.coordinates_logForms_of_factorization

#print axioms Projective.ToricLogAffineCoordinateFactorization.factorization_global

#print axioms Projective.ToricLogAffineCoordinateFactorization.factorization_global_of_restriction

#print axioms Projective.ToricLogIsoSectionTransport.iso_hom_app_apply_heq_scheme

/- Axiom audit for the actual chart and overlap square specializations. -/
#print axioms Projective.ToricLogModuleEvaluationTransport.hom_apply_heq
#print axioms Projective.ToricLogSourceInverseTransport.iso_inv_app_apply_heq_scheme
#print axioms Projective.ToricLogSourceInverseTransport.tilde_isoTop_character_generator_hom_apply_heq
