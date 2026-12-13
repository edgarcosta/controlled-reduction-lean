import PoleReduction.Toric.ToricSheafVanishing
import Mathlib.Data.ZMod.Basic

/-! Public section maps and integral higher cohomology of compatible toric line sheaves. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Projective Projective.GeometricCohomology
open Projective.FiniteOrderedCech Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : ToricChart.SmoothFan f)
  {Q : Finset (s -> Int)} (a : F.CartierSupportData Q)

example (r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) r) :=
  F.toric_line_vanishing a r hr

example (c : R) (x : SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) 3) :
    SMul.smul c x = 0 := by
  have := F.toric_line_vanishing a 3 (by decide)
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

example (r : Nat) (hr : 0 < r) : Subsingleton
    (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf (zeroSupportData F))) r) :=
  F.toric_line_vanishing (zeroSupportData F) r hr

example {f : AddMonoidAlgebra (ZMod 6) (s -> Int)} (F : ToricChart.SmoothFan f)
    (a : F.CartierSupportData Q) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) 1) :=
  F.toric_line_vanishing a 1 (by decide)

example {f : AddMonoidAlgebra (ZMod 1) (Empty -> Int)} (F : ToricChart.SmoothFan f) :
    Subsingleton
      (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf (zeroSupportData F))) 1) :=
  F.toric_line_vanishing (zeroSupportData F) 1 (by decide)

section Ordered

variable [LinearOrder F.Cone]

example : Iso (F.numeratorCech a) (cech F.toricCechCover
    (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))) :=
  F.toricNumeratorCechIso a

example (n : Nat) (J : Index F.Cone n) :
    inter F.toricCechCover J = F.toricIntersectionOpen J.val := rfl

example (n : Nat) :
    (F.toricNumeratorCechIso a).hom.f n =
      CategoryStruct.comp (ModuleCat.ofHom (LinearEquiv.piCongrRight
        (fun J : Index F.Cone n => (F.toricSectionEquiv a J.val).symm)).toLinearMap)
        (cechInject F.toricCechCover
          (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a))) n 0 n
          (Nat.add_zero n)) := F.toricNumeratorCechIso_hom_f a n

example : CategoryStruct.comp (F.toricNumeratorCechIso a).hom
    (F.toricNumeratorCechIso a).inv = CategoryStruct.id _ :=
  (F.toricNumeratorCechIso a).hom_inv_id

example : CategoryStruct.comp (F.toricNumeratorCechIso a).inv
    (F.toricNumeratorCechIso a).hom = CategoryStruct.id _ :=
  (F.toricNumeratorCechIso a).inv_hom_id

example (i j : Nat) : CategoryStruct.comp ((F.toricNumeratorCechIso a).hom.f i)
    ((cech F.toricCechCover
      (degreeZero ((baseLinear F.schemeBase).obj (F.lineSheaf a)))).d i j) =
    CategoryStruct.comp ((F.numeratorCech a).d i j) ((F.toricNumeratorCechIso a).hom.f j) :=
  (F.toricNumeratorCechIso a).hom.comm i j

example (n : Nat) (c : R) (x : (F.numeratorCech a).X n) :
    (F.toricNumeratorCechIso a).hom.f n (SMul.smul c x) =
      SMul.smul c ((F.toricNumeratorCechIso a).hom.f n x) := map_smul _ _ _

example {A B : NonemptySet F.Cone} (h : A.val <= B.val) (g : F.Numerators a A) :
    F.toricSectionRestriction a h ((F.toricSectionEquiv a A).symm g) =
      (F.toricSectionEquiv a B).symm (F.numeratorRestriction a h g) := by
  apply (F.toricSectionEquiv a B).injective
  change ((F.toricSectionMap a B).comp (F.toricSectionRestriction a h))
      ((F.toricSectionEquiv a A).symm g) = _
  rw [F.toricSectionMap_restriction a h]
  change F.numeratorRestriction a h
      ((F.toricSectionEquiv a A) ((F.toricSectionEquiv a A).symm g)) =
    (F.toricSectionEquiv a B) ((F.toricSectionEquiv a B).symm _)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

example (I : NonemptySet F.Cone) (c : F.Cone) (hc : Membership.mem I.val c)
    (g : F.Numerators a I) :
    F.toricSectionEquivAt a I c hc ((F.toricSectionEquiv a I).symm g) = g := by
  change (F.toricSectionEquivAt a I c hc).toLinearMap
    ((F.toricSectionEquiv a I).symm g) = _
  rw [Eq.symm (F.toricSectionMap_eq_anchor a I c hc)]
  exact (F.toricSectionEquiv a I).apply_symm_apply g

end Ordered

#print axioms Projective.ToricChart.SmoothFan.toricNumeratorCechIso
#print axioms Projective.ToricChart.SmoothFan.toricNumeratorCechIso_hom_f
#print axioms Projective.ToricChart.SmoothFan.toric_line_vanishing
