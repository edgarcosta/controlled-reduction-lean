import PoleReduction.Toric.ToricNefVanishing
import Mathlib.Data.ZMod.Basic

/-! Public applications of nef vanishing and the actual cohomology comparison. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Projective Projective.GeometricCohomology
open Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : ToricChart.SmoothFan f)
  {Q : Finset (s -> Int)} (a : F.CartierSupportData Q)

example (r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) r) :=
  F.toric_line_vanishing a r hr

example (x : SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) 2) : x = 0 := by
  have := F.toric_line_vanishing a 2 (by decide)
  exact Subsingleton.elim _ _

example (r : Nat) : SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) r =
    HyperH (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) r := rfl

private def zeroSupportData : F.CartierSupportData {0} where
  q := fun _ => 0
  q_mem := fun _ => Finset.mem_singleton_self _
  q_le := by
    intro c u hu i
    have hu' : u = 0 := Finset.mem_singleton.mp hu
    simp [hu']

example [LinearOrder F.Cone] : AcyclicOn F.toricCechCover
    (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf (zeroSupportData F)))) := by
  let L := F.lineSheaf (zeroSupportData F)
  let M := (baseLinear F.schemeBase).obj L
  let K : RSheafComplex R (TopCat.of F.schemeGlueData.glued) :=
    CochainComplex.of (fun (_ : Nat) => M) (fun _ => 0) (by intro n; exact zero_comp)
  have hc := acyclicOn_of_affine_quasicoherent F.schemeBase F.toricCechCover K
    (fun _ => L) (fun _ => rfl) (fun _ => inferInstance)
    (by
      intro d J
      change AlgebraicGeometry.IsAffine (F.toricIntersection J.val)
      infer_instance)
  intro q d J n hn
  by_cases hq : q = 0
  case pos =>
    subst q
    simpa [degreeZero, K, M, L] using hc 0 d J n hn
  case neg =>
    let V := GeometricCohomology.inter F.toricCechCover J
    let N : RSheaf R (TopCat.of V) := (V.sheafRestrict (C := ModuleCat R)).obj
      ((degreeZero M).X q)
    have hz : IsZero N := (V.sheafRestrict (C := ModuleCat R)).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)
    have hh : IsZero (((sectionResolutionFunctor R (TopCat.of V)).obj N).homology n) :=
      (Functor.comp (sectionResolutionFunctor R (TopCat.of V))
        (HomologicalComplex.homologyFunctor _ _ n)).map_isZero hz
    exact ModuleCat.isZero_iff_subsingleton.mp
      (hh.of_iso (HomologicalComplex.homologyMapIso (Godement.degreeZeroTotalIso N) n))

example : Subsingleton
    (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf (zeroSupportData F))) 1) :=
  F.toric_line_vanishing (zeroSupportData F) 1 (by decide)

example (r : Nat) (hr : 0 < r) :
    let : LinearOrder F.Cone := LinearOrder.lift' (Fintype.equivFin F.Cone)
      (Fintype.equivFin F.Cone).injective
    IsZero ((cech F.toricCechCover
      (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))).homology r) := by
  classical
  let : LinearOrder F.Cone := LinearOrder.lift' (Fintype.equivFin F.Cone)
    (Fintype.equivFin F.Cone).injective
  exact (F.numeratorCech_homology_isZero a r hr).of_iso
    (HomologicalComplex.homologyMapIso (F.toricNumeratorCechIso a) r).symm

example (r : Nat) (hr : 0 < r) :
    let : LinearOrder F.Cone := LinearOrder.lift' (Fintype.equivFin F.Cone)
      (Fintype.equivFin F.Cone).injective
    IsZero ((cech F.toricCechCover (degreeZero ((baseLinear F.schemeBase).obj
      (F.lineSheaf (zeroSupportData F))))).homology r) := by
  classical
  let : LinearOrder F.Cone := LinearOrder.lift' (Fintype.equivFin F.Cone)
    (Fintype.equivFin F.Cone).injective
  exact (F.numeratorCech_homology_isZero (zeroSupportData F) r hr).of_iso
    (HomologicalComplex.homologyMapIso (F.toricNumeratorCechIso (zeroSupportData F)) r).symm

example {f : AddMonoidAlgebra (ZMod 6) (s -> Int)} (F : ToricChart.SmoothFan f)
    (a : F.CartierSupportData Q) (r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) r) :=
  F.toric_line_vanishing a r hr

example {f : AddMonoidAlgebra (ZMod 1) (Empty -> Int)} (F : ToricChart.SmoothFan f)
    (r : Nat) (hr : 0 < r) : Subsingleton
      (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf (zeroSupportData F))) r) :=
  F.toric_line_vanishing (zeroSupportData F) r hr

example {f : AddMonoidAlgebra R (Empty -> Int)} (F : ToricChart.SmoothFan f)
    {Q : Finset (Empty -> Int)} (a : F.CartierSupportData Q) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) 1) :=
  F.toric_line_vanishing a 1 (by decide)

section Comparison

attribute [local instance] godementRestriction_isQIso

variable {T : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (K : RSheafComplex R T) (h : AcyclicOn U K) (n : Nat)

example : Iso ((cech U K).homology n) (HyperH K n) := cechComparison U K h n

example : (cechComparison U K h n).hom = CategoryStruct.comp
    (HomologicalComplex.homologyMap (cechUnit U K) n)
    (inv (HomologicalComplex.homologyMap (godementRestriction U K) n)) :=
  cechComparison_hom U K h n

example : (cechComparison U K h n).inv = (by
    let := cechUnit_isQIso U K h
    exact CategoryStruct.comp (HomologicalComplex.homologyMap (godementRestriction U K) n)
      (inv (HomologicalComplex.homologyMap (cechUnit U K) n))) :=
  cechComparison_inv U K h n

example : CategoryStruct.comp (cechComparison U K h n).hom (cechComparison U K h n).inv =
    CategoryStruct.id _ := (cechComparison U K h n).hom_inv_id

example : CategoryStruct.comp (cechComparison U K h n).inv (cechComparison U K h n).hom =
    CategoryStruct.id _ := (cechComparison U K h n).inv_hom_id

example (c : R) (x : (cech U K).homology n) :
    (cechComparison U K h n).hom (SMul.smul c x) =
      SMul.smul c ((cechComparison U K h n).hom x) :=
  map_smul (cechComparison U K h n).hom.hom c x

example (c : R) (x : HyperH K n) :
    (cechComparison U K h n).inv (SMul.smul c x) =
      SMul.smul c ((cechComparison U K h n).inv x) :=
  map_smul (cechComparison U K h n).inv.hom c x

example (c : R) (x : (cech U K).homology n) :
    HomologicalComplex.homologyMap (cechUnit U K) n (SMul.smul c x) =
      SMul.smul c (HomologicalComplex.homologyMap (cechUnit U K) n x) := map_smul _ _ _

example : Iso ((RGamma K).homology n) ((cechGodement U K).homology n) := by
  let := godementRestriction_isQIso U K
  exact asIso (HomologicalComplex.homologyMap (godementRestriction U K) n)

example (hz : IsZero ((cech U K).homology n)) : Subsingleton (HyperH K n) :=
  ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso (cechComparison U K h n).symm)

end Comparison

#print axioms Projective.ToricChart.SmoothFan.toric_line_vanishing
