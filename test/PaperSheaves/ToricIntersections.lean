import PoleReduction.Toric.ToricIntersectionSchemes

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Projective.ToricChart.SmoothFan

local infixr:80 " >> " => CategoryTheory.CategoryStruct.comp
local infix:10 " ~= " => CategoryTheory.Iso
local notation:50 x " IN " s:50 => Membership.mem s x

variable {R : Type} [CommRing R] {sigma : Type} [Fintype sigma] [DecidableEq sigma]
  {f : AddMonoidAlgebra R (sigma -> Int)} (F : Projective.ToricChart.SmoothFan f)
  (I J : Projective.FiniteOrderedCech.NonemptySet F.Cone) (h : I.val <= J.val)
  (c d : F.Cone) (hc : c IN I.val) (hd : d IN J.val)

#check (F.toricIntersectionIso I c hc : F.toricIntersection I ~=
  Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c))))

#check (F.toricIntersectionProjection_inclusion J d hd :
  F.toricIntersectionProjection J d hd >> F.schemeGlueData.openCover.f d =
    F.toricIntersectionInclusion J)

#check (F.toricIntersectionRestriction_coordinates h c d hc hd :
  (F.toricIntersectionIso J d hd).inv >> F.toricIntersectionRestriction h >>
    (F.toricIntersectionIso I c hc).hom =
      Spec.map (CommRingCat.ofHom (F.toricIntersectionRingMap h c d hc).toRingHom))

example (_hI : 3 <= I.val.card) :
    Nonempty (F.toricIntersection I ~=
      Spec (CommRingCat.of (Localization.Away (F.maximalInterElement I c)))) := by
  exact Nonempty.intro (F.toricIntersectionIso I c hc)

#check (F.toricCover c : F.schemeGlueData.glued.Opens)

example : IsAffine (F.toricIntersection I) := inferInstance

#print axioms Projective.ToricChart.SmoothFan.toricCover
#print axioms Projective.ToricChart.SmoothFan.toricCover_eq_top
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionOpen
#print axioms Projective.ToricChart.SmoothFan.toricIntersection
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionInclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionInclusion_isOpenImmersion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionInclusion_range
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionOpen_le
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionOpen_antitone
#print axioms Projective.ToricChart.SmoothFan.chart_preimage_toricIntersection
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionChartMap
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionChartMap_isOpenImmersion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionMap
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionMap_isOpenImmersion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionMap_opensRange
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionIso
#print axioms Projective.ToricChart.SmoothFan.toricIntersection_isAffine
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionIso_hom_inclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionIso_inv_inclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionProjection
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionProjection_inclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionProjection_eq
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_inclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_projection
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionCoordinateMap
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionCoordinateMap_X
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionCoordinateMap_inclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionProjection_coordinates
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_algebraMap
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_X
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_inclusion
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_naturality
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_coordinates
#print axioms Projective.ToricChart.SmoothFan.toricIntersection_anchor_change
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_refl
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_trans
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_comp
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_refl
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_laurent
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_eq_existing
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionIso_hom_inclusion_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionIso_inv_inclusion_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionProjection_inclusion_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_inclusion_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_projection_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionCoordinateMap_inclusion_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRingMap_inclusion_assoc
#print axioms Projective.ToricChart.SmoothFan.toricIntersectionRestriction_trans_assoc
