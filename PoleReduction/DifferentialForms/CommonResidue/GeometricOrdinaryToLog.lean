import PoleReduction.DifferentialForms.CommonResidue.GeometricBoundedComplex
import PoleReduction.DifferentialForms.SheafLogUnitBoundary

/-! # The ordinary de Rham complex inside the augmented logarithmic complex -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite
open Projective.GeometricCohomology

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private abbrev logCotangent := logCotangentSheaf G.toBase (pairAugmentedBoundary G)

local instance (F : G.X.Modules) (U : G.X.Opens) :
    Module (G.X.presheaf.obj (op U)) (F.val.obj (op U)) :=
  (F.val.obj (op U)).isModule

local instance (U : G.X.affineOpens) : Algebra R (AffineSections G.X U) :=
  (baseOn (beta G) U).toAlgebra

def ordinaryToAugmentedLogSheaf (q : Nat) : omega G.toBase q ⟶ L G q :=
  sheafExteriorMap ((cotangentToLog G.toBase (pairAugmentedBoundary G))) q

private def logOrdinaryWedge (U : G.X.Opens) (q : Nat)
    (a : G.X.presheaf.obj (op U)) (b : Fin q → G.X.presheaf.obj (op U)) : LS G U q :=
  show (L G q).val.obj (op U) from
    a • sheafExteriorSection (logCotangent G) q (op U)
      (fun i => logCotangentD G.toBase (pairAugmentedBoundary G) (op U) (b i))

private theorem ordinaryToAugmentedLog_generator (U : G.X.Opens) (q : Nat)
    (a : G.X.presheaf.obj (op U)) (b : Fin q → G.X.presheaf.obj (op U)) :
    (ordinaryToAugmentedLogSheaf G q).val.app (op U)
      (a • sheafExteriorSection (cotangentSheaf G.toBase) q (op U)
        (fun i => (cotangentDerivation G.toBase).d (b i))) = logOrdinaryWedge G U q a b := by
  change (ordinaryToAugmentedLogSheaf G q).val.app (op U) _ =
    a • sheafExteriorSection (logCotangent G) q (op U) _
  rw [map_smul]
  have hm := sheafExteriorMap_section ((cotangentToLog G.toBase (pairAugmentedBoundary G))) q (op U)
    (fun i => (cotangentDerivation G.toBase).d (b i))
  rw [show (ordinaryToAugmentedLogSheaf G q).val.app (op U) _ = _ from hm]
  congr 2
  funext i
  exact cotangentToLog_d G.toBase (pairAugmentedBoundary G) (op U) (b i)

set_option maxHeartbeats 1000000 in
-- The chart and sheaf sides use different bundled scalar structures.
private theorem chart_logOrdinaryWedge (U : G.X.affineOpens) (C : AdaptedChartOn G U)
    (q : Nat) (a : AffineSections G.X U) (b : Fin q → AffineSections G.X U) :
    chartLMap G U C q (augmentedLogFormsEquiv G U C q
      (weightedLogWedge R (AffineSections G.X U)
        (LogResidueOne.boundary (AffineSections G.X U) C.y C.t) q a (Sum.inl ∘ b))) =
      logOrdinaryWedge G U.val q a b := by
  let y := LogResidueOne.boundary (AffineSections G.X U) C.y C.t
  let v := fun i => LogCotangent.d R (AffineSections G.X U) y (b i)
  let z := wedgeFin q v
  let e := augmentedLogFormsEquiv G U C q
  have h₁ : e (weightedLogWedge R (AffineSections G.X U) y q a (Sum.inl ∘ b)) =
      a • e z := e.map_smul a z
  have h₂ := chartLMap_smul G U C q a (e z)
  have h₃ := chartLMap_augmented_wedge G U C q v
  have h₄ : (fun i => augmentedLogCotangentSection G U C (v i)) =
      fun i => logCotangentD G.toBase (pairAugmentedBoundary G) (op U.val) (b i) := by
    funext i
    exact augmentedLogCotangentSection_d G U C (b i)
  rw [h₄] at h₃
  exact (congrArg (chartLMap G U C q) h₁).trans
    (h₂.trans (congrArg (fun x : (L G q).val.obj (op U.val) => a • x) h₃))

private theorem logOrdinaryWedge_restrict {U V : G.X.Opens} (h : V ≤ U) (q : Nat)
    (a : G.X.presheaf.obj (op U)) (b : Fin q → G.X.presheaf.obj (op U)) :
    sectionRestrict G (L G q) h (logOrdinaryWedge G U q a b) =
      logOrdinaryWedge G V q (G.X.presheaf.map (homOfLE h).op a)
        (fun i => G.X.presheaf.map (homOfLE h).op (b i)) := by
  change (L G q).val.map (homOfLE h).op _ = _
  unfold logOrdinaryWedge
  erw [PresheafOfModules.map_smul, sheafExteriorSection_restrict]
  congr 2
  funext i
  exact ((logCotangentDerivation G.toBase (pairAugmentedBoundary G)).ordinary.d_map
    (homOfLE h).op (b i)).symm

set_option maxHeartbeats 6000000 in
-- Reducing the transported restrictions requires the chart and sheaf scalar identifications.
private theorem logOrdinaryWedge_d (U : G.X.Opens) (q : Nat)
    (a : G.X.presheaf.obj (op U)) (b : Fin q → G.X.presheaf.obj (op U)) :
    dL G U q (logOrdinaryWedge G U q a b) =
      logOrdinaryWedge G U (q + 1) 1 (Fin.cons a b) := by
  apply adaptedSections_ext G
  intro c hc
  let V := c.U
  let C := c.chart
  let f := G.X.presheaf.map (homOfLE hc).op
  let u : AffineSections G.X V := f a
  let v : Fin q → AffineSections G.X V := fun i => f (b i)
  let y := LogResidueOne.boundary (AffineSections G.X V) C.y C.t
  let e := augmentedLogFormsEquiv G V C
  let w := weightedLogWedge R (AffineSections G.X V) y q u (Sum.inl ∘ v)
  have ha := dL_restrict_open G hc q (logOrdinaryWedge G U q a b)
  have hb := congrArg (dL G V.val q) (logOrdinaryWedge_restrict G hc q a b)
  have hchart := chart_logOrdinaryWedge G V C q u v
  have h₁ := chartL_d G V C q (e q w)
  have h₂ := congrArg (chartLMap G V C (q + 1)) (augmentedLogFormsEquiv_d G V C q w)
  let j : AffineSections G.X V → Sum (AffineSections G.X V) (Option (Fin C.r)) := Sum.inl
  have hv : Fin.cons (j u) (j ∘ v) = j ∘ Fin.cons u v := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have h₃ := congrArg (fun z => chartLMap G V C (q + 1) (e (q + 1) z))
    (Intrinsic.dP_generator R (AffineSections G.X V) y q u (Sum.inl ∘ v))
  change _ = chartLMap G V C (q + 1) (e (q + 1)
    (weightedLogWedge R (AffineSections G.X V) y (q + 1) 1 (Fin.cons (j u) (j ∘ v)))) at h₃
  rw [hv] at h₃
  have h₄ := chart_logOrdinaryWedge G V C (q + 1) 1 (Fin.cons u v)
  have hf : (fun k => f ((Fin.cons a b : Fin (q + 1) →
      G.X.presheaf.obj (op U)) k)) = Fin.cons u v := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have h₅ := logOrdinaryWedge_restrict G hc (q + 1) 1 (Fin.cons a b)
  change _ = logOrdinaryWedge G V.val (q + 1) (f 1) _ at h₅
  rw [map_one, hf] at h₅
  exact ha.trans (hb.trans ((congrArg (dL G V.val q) hchart).symm.trans
    (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅.symm))))))

theorem ordinaryToAugmentedLog_chain (q : Nat) :
    (baseLinear G.toBase).map (ordinaryToAugmentedLogSheaf G q) ≫ dLSheaf G q =
      omegaDifferential G.toBase q ≫
        (baseLinear G.toBase).map (ordinaryToAugmentedLogSheaf G (q + 1)) := by
  apply omegaRLinear_hom_ext G.toBase q
  intro U a b
  let w : Sec G (omega G.toBase q) U :=
    a • sheafExteriorSection (cotangentSheaf G.toBase) q (op U)
      (fun i => (cotangentDerivation G.toBase).d (b i))
  change dL G U q ((ordinaryToAugmentedLogSheaf G q).val.app (op U) w) =
    (ordinaryToAugmentedLogSheaf G (q + 1)).val.app (op U)
      ((omegaDifferential G.toBase q).hom.app (op U) w)
  unfold w
  rw [ordinaryToAugmentedLog_generator, logOrdinaryWedge_d, omegaDifferential_generator,
    ← one_smul (G.X.presheaf.obj (op U))
      (sheafExteriorSection (cotangentSheaf G.toBase) (q + 1) (op U) _),
    ordinaryToAugmentedLog_generator]

/-- Ordinary regular forms include into the logarithmic complex of the pair. -/
def ordinaryToAugmentedLog : deRham G.toBase ⟶ logarithmicDeRham G :=
  CochainComplex.ofHom (fun q => (baseLinear G.toBase).map (ordinaryToAugmentedLogSheaf G q))
    (fun q => by
      rw [deRham_d]
      simpa only [logarithmicDeRham, CochainComplex.of_d] using ordinaryToAugmentedLog_chain G q)

end Projective.CommonResidue.GeometricSNC
