import PoleReduction.DifferentialForms.CommonResidue.BoundedDescent
import PoleReduction.DifferentialForms.SheafCech.RowExactness
import PoleReduction.DifferentialForms.SheafFormsAffine.Comparisons
import PoleReduction.DifferentialForms.SheafDeRham

/-! # Bounded descent for complexes of sheaves -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Projective.CommonResidue Projective.CommonResidue.CechTotal

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]

namespace OrderedSections

variable (U : FinOpenCover T I) (C : RSheafComplex R T)

/-- The coefficients are sections of the complex on the indexed intersection. -/
abbrev complexCoefficients (q : Nat) (J : FiniteOrderedCech.NonemptySet I) :=
  coefficients U (C.X q) J

/-- The restriction in the recursive total is the sheaf restriction. -/
abbrev complexRestriction {J L : FiniteOrderedCech.NonemptySet I}
    (h : J.val ⊆ L.val) (q : Nat) :
    complexCoefficients U C q J →ₗ[R] complexCoefficients U C q L :=
  restrict U (C.X q) h

/-- The vertical map in the recursive total is the differential on sections. -/
abbrev complexDerivative (J : FiniteOrderedCech.NonemptySet I) (q : Nat) :
    complexCoefficients U C q J →ₗ[R] complexCoefficients U C (q + 1) J :=
  ((C.d q (q + 1)).hom.app (op (J.val.inf U.opens))).hom

/-- The total differential on the recursive diagonal. -/
abbrev totalDifferential (a q : Nat) :=
  CechTotal.differential R (complexCoefficients U C) (complexRestriction U C)
    (complexDerivative U C) a q

private theorem complexDerivative_restrict {J L : FiniteOrderedCech.NonemptySet I}
    (h : J.val ⊆ L.val) (q : Nat) (x : complexCoefficients U C q J) :
    complexDerivative U C L q (complexRestriction U C h q x) =
      complexRestriction U C h (q + 1) (complexDerivative U C J q x) :=
  ConcreteCategory.congr_hom
    ((C.d q (q + 1)).hom.naturality (homOfLE (inter_le U h)).op) x

private theorem complexDerivative_sq (J : FiniteOrderedCech.NonemptySet I) (q : Nat)
    (x : complexCoefficients U C q J) :
    complexDerivative U C J (q + 1) (complexDerivative U C J q x) = 0 := by
  have h := congrArg (fun f => f.hom.app (op (J.val.inf U.opens))) (C.d_comp_d q (q + 1) (q + 2))
  exact ConcreteCategory.congr_hom h x

private theorem exists_delta_preimage_of_acyclicOn (hU : AcyclicOn U C)
    (a q : Nat) (hC : Subsingleton (SheafH (C.X q) (a + 1)))
    (z : Cochain (complexCoefficients U C) (a + 1) q)
    (hz : CechTotal.delta R (complexCoefficients U C) (complexRestriction U C) (a + 1) q z = 0) :
    ∃ y : Cochain (complexCoefficients U C) a q,
      CechTotal.delta R (complexCoefficients U C) (complexRestriction U C) a q y = z :=
  exists_preimage_delta U (C.X q)
    (acyclicOn_degreeZero U (C.X q) (hU q)) a hC z hz

private theorem boundedTop (a q : Nat) (z : Total (complexCoefficients U C) a q) :
    Bounded R (complexCoefficients U C) (fun _ _ => ⊤) a q z := by
  induction q generalizing a with
  | zero => exact fun _ => Submodule.mem_top
  | succ q ih => exact ⟨fun _ => Submodule.mem_top, ih (a + 1) z.2⟩

/-- A cocycle in a complex with acyclic terms is cohomologous to one global section.
For total degree `q + 1`, the global vanishing is needed only through exterior degree `q`. -/
theorem exists_global_representative (hU : AcyclicOn U C) (q : Nat)
    (hC : ∀ i < q + 1, ∀ a > 0, Subsingleton (SheafH (C.X i) a))
    (z : Total (complexCoefficients U C) 0 (q + 1))
    (hz : totalDifferential U C 0 (q + 1) z = 0) :
    ∃ eta : sections (C.X (q + 1)) ⊤, ∃ nu : Total (complexCoefficients U C) 0 q,
      z = head R (complexCoefficients U C) 0 (q + 1) (augment U (C.X (q + 1)) eta) +
        totalDifferential U C 0 q nu := by
  obtain ⟨s, nu, _, hs, _, hz'⟩ :=
    bounded_elimination_of_rows_below R (complexCoefficients U C) (fun _ _ => ⊤)
      (complexRestriction U C) (complexDerivative U C)
      (fun h k i => restrict_comp U (C.X i) h k) (complexDerivative_restrict U C)
      (complexDerivative_sq U C) (fun _ _ _ _ => Submodule.mem_top) 0 (q + 1)
      (fun a i hi z' _ hδ => by
        obtain ⟨y, hy⟩ := exists_delta_preimage_of_acyclicOn U C hU a i
          (hC i hi (a + 1) (Nat.succ_pos a)) z' hδ
        exact ⟨y, fun _ => Submodule.mem_top, hy⟩)
      z (boundedTop U C 0 (q + 1) z) (congrArg Prod.snd hz)
  obtain ⟨eta, heta⟩ := exists_augment_preimage U (C.X (q + 1)) s hs
  exact ⟨eta, nu, by rw [heta]; exact hz'⟩

/-- If the head of a global section is a total boundary, degree-zero gluing gives one
global primitive whenever the sheaf terms are acyclic globally and on the cover. -/
theorem exists_global_primitive_of_head_boundary (hU : AcyclicOn U C)
    (hC : ∀ i a : Nat, 0 < a → Subsingleton (SheafH (C.X i) a)) (q : Nat)
    (w : sections (C.X (q + 1)) ⊤) (tau : Total (complexCoefficients U C) 0 q)
    (htau : totalDifferential U C 0 q tau =
      head R (complexCoefficients U C) 0 (q + 1) (augment U (C.X (q + 1)) w)) :
    ∃ xi : sections (C.X q) ⊤, (rSections R T).map (C.d q (q + 1)) xi = w := by
  obtain ⟨s, hs, hd⟩ :=
    head_boundary_has_compatible_primitive R (complexCoefficients U C)
      (complexRestriction U C) (complexDerivative U C)
      (fun h k i => restrict_comp U (C.X i) h k) (complexDerivative_restrict U C)
      (complexDerivative_sq U C) (fun a i => exists_delta_preimage_of_acyclicOn U C hU a i
        (hC i (a + 1) (Nat.succ_pos a))) q (augment U (C.X (q + 1)) w) tau htau
  obtain ⟨xi, hxi⟩ := exists_augment_preimage U (C.X q) s hs
  refine ⟨xi, GodementCover.rawAugment_injective U.opens U.covers (C.X (q + 1)) ?_⟩
  change augment U (C.X (q + 1)) ((rSections R T).map (C.d q (q + 1)) xi) =
    augment U (C.X (q + 1)) w
  have hn := ConcreteCategory.congr_hom (augment_naturality U (C.d q (q + 1))) xi
  change augment U (C.X (q + 1)) ((rSections R T).map (C.d q (q + 1)) xi) =
    map U (C.d q (q + 1)) 0 (augment U (C.X q) xi) at hn
  rw [hn, hxi]
  exact hd

end OrderedSections

section AffineDeRham

variable {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of R))

set_option backward.isDefEq.respectTransparency true in
private theorem spec_forms_acyclic (A : Type) [CommRing A] [Algebra R A] (q r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{0}
      ((moduleSheafToAbelian (Spec (CommRingCat.of A))).obj
        (omega (Spec.map (CommRingCat.ofHom (algebraMap R A))) q)) r) := by
  have hv := affine_tilde_acyclic.{0,0} (CommRingCat.of A)
    (Projective.DifferentialForms.Forms R A q) r hr
  let e := (moduleSheafToAbelian (Spec (CommRingCat.of A))).mapIso (omega_affine_iso R A q)
  obtain ⟨eqv, _⟩ := sheafHCongr.{0,0} (T := TopCat.of (Spec (CommRingCat.of A))) e r
  exact ⟨fun x y => eqv.injective (hv.allEq _ _)⟩

set_option backward.isDefEq.respectTransparency true in
private theorem spec_omega_acyclic {A : CommRingCat.{0}} (p : Spec A ⟶ Spec (CommRingCat.of R))
    (q r : Nat) (hr : 0 < r) :
    Subsingleton (Sheaf.H.{0}
      ((moduleSheafToAbelian (Spec A)).obj (omega p q)) r) := by
  cases A with
  | of A =>
    obtain ⟨φ, rfl⟩ := Spec.map_surjective p
    let : Algebra R A := φ.hom.toAlgebra
    exact spec_forms_acyclic A q r hr

/-- Ordinary de Rham terms are acyclic on every affine intersection. -/
theorem deRham_acyclicOn_affine (U : FinOpenCover (TopCat.of Y) I)
    (hU : ∀ a (J : FiniteOrderedCech.Index I a), IsAffineOpen (inter U J)) :
    AcyclicOn U (deRham pY) := by
  intro q a J r hr
  let V : Y.Opens := inter U J
  let hV : IsAffineOpen V := hU a J
  let A := Γ(Y, V)
  let e := omegaRestrictIso pY hV.fromSpec q
  have := spec_omega_acyclic (hV.fromSpec ≫ pY) q r hr
  let F := (V.sheafRestrict (C := ModuleCat R)).obj ((baseLinear pY).obj (omega pY q))
  let E := (godementSheafHComparison (R := R) (T := TopCat.of V) F r).trans
    ((sheafHCongr (moduleSheafOpenRestrictIso V (omega pY q)).symm r).trans
      ((affineOpenSpectrumCohomologyEquiv V hV (omega pY q) r).trans
        (sheafHCongr ((moduleSheafToAbelian (Spec A)).mapIso e) r)))
  exact E.injective.subsingleton

/-- Ordinary de Rham terms on an affine scheme have zero higher sheaf cohomology. -/
theorem affine_deRham_row_acyclic [IsAffine Y] (q r : Nat) (hr : 0 < r) :
    Subsingleton (SheafH ((deRham pY).X q) r) := by
  let e := Y.isoSpec
  let A := Γ(Y, ⊤)
  let M := omega pY q
  let e' := omegaRestrictIso pY e.inv q
  have := spec_omega_acyclic (e.inv ≫ pY) q r hr
  let E := (godementSheafHComparison (R := R) (T := TopCat.of Y) ((deRham pY).X q) r).trans
    ((sheafHCohomologyIso (Scheme.forgetToTop.mapIso e) ((moduleSheafToAbelian Y).obj M) r).trans
      ((sheafHCongr (moduleSheafIsoRestrictPushforward e M).symm r).trans
        (sheafHCongr ((moduleSheafToAbelian (Spec A)).mapIso e') r)))
  exact E.injective.subsingleton

/-- On an affine scheme, a regular form whose head is a total boundary has a global
regular primitive. -/
theorem affine_deRham_exists_global_primitive [IsAffine Y] (U : FinOpenCover (TopCat.of Y) I)
    (hU : ∀ a (J : FiniteOrderedCech.Index I a), IsAffineOpen (inter U J))
    (q : Nat) (w : SecR pY (omega pY (q + 1)) ⊤)
    (tau : Total (OrderedSections.complexCoefficients U (deRham pY)) 0 q)
    (htau : OrderedSections.totalDifferential U (deRham pY) 0 q tau =
      head R (OrderedSections.complexCoefficients U (deRham pY)) 0 (q + 1)
        (OrderedSections.augment U ((deRham pY).X (q + 1)) w)) :
    ∃ xi : SecR pY (omega pY q) ⊤,
      ((omegaDifferential pY q).hom.app (op ⊤)) xi = w := by
  obtain ⟨xi, hxi⟩ := OrderedSections.exists_global_primitive_of_head_boundary U (deRham pY)
    (deRham_acyclicOn_affine pY U hU) (affine_deRham_row_acyclic pY) q w tau htau
  refine ⟨xi, ?_⟩
  rw [deRham_d] at hxi
  exact hxi

end AffineDeRham

end Projective.GeometricCohomology
