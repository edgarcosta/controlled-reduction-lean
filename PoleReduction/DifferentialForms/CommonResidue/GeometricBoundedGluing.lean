import PoleReduction.DifferentialForms.CommonResidue.GeometricComplementRestriction
import Mathlib.Algebra.Homology.ConcreteCategory

/-! # Bounded gluing and a regular primitive for a relative strict SNC pair -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Projective.GeometricCohomology
open Projective.GeometricCohomology.ProjectiveCoefficientCech

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)
  (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]

/-- Pullback of an actual global bounded section to the generic complement. -/
def boundedComplementSection (q : Nat) (eta : PS G ⊤ q q) :
    SecR (genericComplementToBase G K) (omega (genericComplementToBase G K) q) ⊤ :=
  let f := (boundedToGenericComplement G K).f q
  (Godement.pushforwardSectionsIso (genericComplementProjection G K).base _).hom
    ((rSections R (TopCat.of G.X)).map f eta)

namespace BoundedGluing

variable (A : FiniteAdaptedAtlas G)

private abbrev integralCover := orderedAffineCover G A.toFiniteAffineCover

private abbrev complementComplex := deRham (genericComplementToBase G K)

abbrev cechComplement := cech (genericComplementCover G K A) (complementComplex G K)

abbrev cechLogarithmic := cech (integralCover G A) (logarithmicDeRham G)

def complementHead (q : Nat) :
    SecR (genericComplementToBase G K) (omega (genericComplementToBase G K) q) ⊤ →ₗ[K]
      (cechComplement G K A).X q :=
  ((cechInject (genericComplementCover G K A) (complementComplex G K) 0 q q
    (by simp)).hom).comp
      (OrderedSections.augment (genericComplementCover G K A) ((complementComplex G K).X q)).hom

private def restrictBoundedCech :
    cech (integralCover G A) (boundedDeRham G) ⟶
      (CechCoefficients.resComplex (algebraMap R K)).obj (cechComplement G K A) :=
  coefficientCechComplex (algebraMap R K) (integralCover G A)
    (genericComplementProjection G K).base (boundedToGenericComplement G K)

/-- Restrict a logarithmic Cech cocycle through the bounded complex. -/
def restrictLogarithmicCech :
    cechLogarithmic G A ⟶
      (CechCoefficients.resComplex (algebraMap R K)).obj (cechComplement G K A) :=
  cechMap (integralCover G A) (logarithmicToBounded G) ≫ restrictBoundedCech G K A

set_option maxHeartbeats 1500000 in
-- The restriction and scalar-change isomorphisms have different bundled carriers.
private theorem restrictBoundedCech_head (q : Nat) (eta : PS G ⊤ q q) :
    (restrictBoundedCech G K A).f q
      (cechInject (integralCover G A) (boundedDeRham G) 0 q q (by simp)
        (OrderedSections.augment (integralCover G A) ((boundedDeRham G).X q) eta)) =
      complementHead G K A q (boundedComplementSection G K q eta) := by
  let U := integralCover G A
  let V := genericComplementCover G K A
  let g := (genericComplementProjection G K).base
  let alpha := boundedToGenericComplement G K
  let C := complementComplex G K
  let rho := algebraMap R K
  have h₁ := cechPullback_inject U g alpha 0 q q (by simp)
  have h₂ := CechCoefficients.cechIso_inject rho V C 0 q q (by simp)
  have hh := augment_pullback_generic U g (alpha.f q)
  have he := CechCoefficients.augmentCoefficient rho V (C.X q)
  let S := OrderedSections.augment U ((boundedDeRham G).X q)
  let e := (CechCoefficients.cechIso rho V C).hom.f q
  have hinj : cechInject U (boundedDeRham G) 0 q q (by simp) ≫
      (restrictBoundedCech G K A).f q =
      pullbackTerm U g (alpha.f q) 0 ≫
        (CechCoefficients.orderedTermIso rho V (C.X q) 0).hom ≫
        (ModuleCat.restrictScalars rho).map (cechInject V C 0 q q (by simp)) := by
    change cechInject U (boundedDeRham G) 0 q q _ ≫
      ((cechPullback U g alpha).f q ≫ e) = _
    rw [← Category.assoc, h₁, Category.assoc]
    exact congrArg (fun k => pullbackTerm U g (alpha.f q) 0 ≫ k) h₂
  have hp := ConcreteCategory.congr_hom hinj (S eta)
  have ha := ConcreteCategory.congr_hom hh eta
  have hb := ConcreteCategory.congr_hom he (boundedComplementSection G K q eta)
  change OrderedSections.augment V _ (boundedComplementSection G K q eta) =
    pullbackTerm U g (alpha.f q) 0 (S eta) at ha
  change (CechCoefficients.orderedTermIso rho V (C.X q) 0).hom
      (OrderedSections.augment V _ (boundedComplementSection G K q eta)) =
    OrderedSections.augment V (C.X q) (boundedComplementSection G K q eta) at hb
  refine hp.trans ?_
  change cechInject V C 0 q q _ ((CechCoefficients.orderedTermIso rho V (C.X q) 0).hom
    (pullbackTerm U g (alpha.f q) 0 (S eta))) =
    cechInject V C 0 q q _ (OrderedSections.augment V (C.X q) (boundedComplementSection G K q eta))
  exact congrArg (cechInject V C 0 q q _)
    ((congrArg (CechCoefficients.orderedTermIso rho V (C.X q) 0).hom ha.symm).trans hb)

/-- The actual de Rham cocycle obtained by restricting a logarithmic cocycle. -/
def restrictLogarithmicCycle (q : Nat) (l : (cechLogarithmic G A).cycles q) :
    (cechComplement G K A).cycles q := by
  let S := cechLogarithmic G A
  let C := cechComplement G K A
  let f := restrictLogarithmicCech G K A
  refine C.cyclesMk (f.f q (S.iCycles q l)) (q + 1) (by simp) ?_
  have h := ConcreteCategory.congr_hom (f.comm q (q + 1)) (S.iCycles q l)
  change C.d q (q + 1) (f.f q (S.iCycles q l)) =
    f.f (q + 1) (S.d q (q + 1) (S.iCycles q l)) at h
  have hl : S.d q (q + 1) (S.iCycles q l) = 0 :=
    ConcreteCategory.congr_hom (S.iCycles_d q (q + 1)) l
  rw [hl, map_zero] at h
  exact h

theorem restrictLogarithmicCycle_iCycles (q : Nat) (l : (cechLogarithmic G A).cycles q) :
    (cechComplement G K A).iCycles q (restrictLogarithmicCycle G K A q l) =
      (restrictLogarithmicCech G K A).f q ((cechLogarithmic G A).iCycles q l) := by
  let T := cechComplement G K A
  change ((forget₂ (ModuleCat K) Ab).map (T.iCycles q)) _ = _
  unfold restrictLogarithmicCycle
  exact T.i_cyclesMk _ (q + 1) _ _

/-- The de Rham class of a cocycle on the restricted affine atlas. -/
def deRhamClass {q : Nat} (z : (cechComplement G K A).cycles q) :
    HyperH (complementComplex G K) q :=
  let V := genericComplementCover G K A
  let C := complementComplex G K
  (cechComparison V C
    (deRham_acyclicOn_affine (genericComplementToBase G K) V (genericComplementCover_affine G K A))
    q).hom ((cechComplement G K A).homologyπ q z)

end BoundedGluing

open BoundedGluing

variable {q : Nat} (H : RelativeStrictSNCPair R (q + 1))
  (A : FiniteAdaptedAtlas H)

/-- A global top form gives a Cech cocycle on the generic complement. -/
def topFormCycle (w : SecR (genericComplementToBase H K)
    (omega (genericComplementToBase H K) (q + 1)) ⊤) :
    (cechComplement H K A).cycles (q + 1) := by
  let V := genericComplementCover H K A
  let C := complementComplex H K
  let T := cechComplement H K A
  let m := q + 1
  refine T.cyclesMk (complementHead H K A m w) (m + 1) (by simp [m]) ?_
  have hd : ((rSections K (TopCat.of (genericComplement H K).toScheme)).map
      (C.d m (m + 1))) w = 0 := by
    exact (complement_forms_above_dimension (genericPair H K)).allEq _ _
  have hk : OrderedSections.map V (C.d m (m + 1)) 0
      (OrderedSections.augment V (C.X m) w) = 0 := by
    have h := ConcreteCategory.congr_hom
      (OrderedSections.augment_naturality V (C.d m (m + 1))) w
    change OrderedSections.augment V (C.X (m + 1))
      (((rSections K (TopCat.of (genericComplement H K).toScheme)).map
        (C.d m (m + 1))) w) = _ at h
    rw [hd, map_zero] at h
    exact h.symm
  have hdelta : OrderedSections.delta V (C.X m) 0
      (OrderedSections.augment V (C.X m) w) = 0 :=
    ConcreteCategory.congr_hom (OrderedSections.augment_delta V (C.X m)) w
  have hD := cechInject_d V C 0 m m (by simp)
  rw [pow_zero, one_smul] at hD
  have h := ConcreteCategory.congr_hom hD (OrderedSections.augment V (C.X m) w)
  change T.d m (m + 1) (complementHead H K A m w) =
    cechInject V C 1 m (m + 1) (by omega)
      (OrderedSections.delta V (C.X m) 0 (OrderedSections.augment V (C.X m) w)) +
    cechInject V C 0 (m + 1) (m + 1) (by simp)
      (OrderedSections.map V (C.d m (m + 1)) 0 (OrderedSections.augment V (C.X m) w)) at h
  rw [hdelta, hk, map_zero, map_zero, add_zero] at h
  exact h

theorem topFormCycle_iCycles (w : SecR (genericComplementToBase H K)
    (omega (genericComplementToBase H K) (q + 1)) ⊤) :
    (cechComplement H K A).iCycles (q + 1) (topFormCycle K H A w) =
      complementHead H K A (q + 1) w := by
  let T := cechComplement H K A
  change ((forget₂ (ModuleCat K) Ab).map (T.iCycles (q + 1))) _ = _
  unfold topFormCycle
  exact T.i_cyclesMk _ (q + 2) _ _

set_option maxHeartbeats 3000000 in
-- The total maps compare R-linear morphisms with the underlying K-linear differentials.
private theorem bounded_gluing_of_cycle [IsAffine (genericComplement H K).toScheme]
    (hC : ∀ b ≤ q + 1, ∀ a > 0, Subsingleton (SheafH ((boundedDeRham H).X b) a))
    (l : (cechLogarithmic H A).cycles (q + 1))
    (w : SecR (genericComplementToBase H K) (omega (genericComplementToBase H K) (q + 1)) ⊤)
    (z : (cechComplement H K A).cycles (q + 1))
    (hz : (cechComplement H K A).iCycles (q + 1) z = complementHead H K A (q + 1) w)
    (p e : Nat)
    (hclass : deRhamClass H K A (restrictLogarithmicCycle H K A (q + 1) l) =
      (p : K) ^ e • deRhamClass H K A z) :
    ∃ eta : PS H ⊤ (q + 1) (q + 1),
      ∃ xi : SecR (genericComplementToBase H K) (omega (genericComplementToBase H K) q) ⊤,
        (p : K) ^ e • w = boundedComplementSection H K (q + 1) eta +
          ((omegaDifferential (genericComplementToBase H K) q).hom.app (op ⊤)) xi := by
  let U := integralCover H A
  let V := genericComplementCover H K A
  let S := cechLogarithmic H A
  let C := cechComplement H K A
  let f := restrictBoundedCech H K A
  let c := (p : K) ^ e
  have hAff (a : Nat) (J : FiniteOrderedCech.Index (Fin A.card) a) :
      IsAffineOpen (GeometricCohomology.inter U J) := by
    rw [orderedAffineCover_inter]
    exact (inter H A.toFiniteAffineCover J.val).property
  obtain ⟨eta, nu, hnu⟩ := exists_bounded_representative H U hAff q
    (fun b hb a ha => hC b (Nat.le_of_lt hb) a ha)
    (S.iCycles (q + 1) l) (ConcreteCategory.congr_hom (S.iCycles_d (q + 1) (q + 2)) l)
  let lK := restrictLogarithmicCycle H K A (q + 1) l
  have hlK : C.iCycles (q + 1) lK =
      complementHead H K A (q + 1) (boundedComplementSection H K (q + 1) eta) +
        C.d q (q + 1) (f.f q nu) := by
    rw [restrictLogarithmicCycle_iCycles]
    change f.f (q + 1)
      ((cechMap U (logarithmicToBounded H)).f (q + 1) (S.iCycles (q + 1) l)) = _
    rw [hnu, map_add, restrictBoundedCech_head]
    congr 1
    exact (ConcreteCategory.congr_hom (f.comm q (q + 1)) nu).symm
  let diff := c • w - boundedComplementSection H K (q + 1) eta
  let b := C.toCycles q (q + 1) (f.f q nu)
  let zDiff := c • z - lK + b
  have hb : C.iCycles (q + 1) b = C.d q (q + 1) (f.f q nu) :=
    ConcreteCategory.congr_hom (C.toCycles_i q (q + 1)) (f.f q nu)
  have hzDiff : C.iCycles (q + 1) zDiff = complementHead H K A (q + 1) diff := by
    dsimp only [zDiff, diff]
    rw [map_add, map_sub, map_smul, hz, hlK, hb, map_sub, map_smul]
    abel
  have hπ : C.homologyπ (q + 1) lK = c • C.homologyπ (q + 1) z := by
    let comparison := cechComparison V (complementComplex H K)
      (deRham_acyclicOn_affine (genericComplementToBase H K) V
        (genericComplementCover_affine H K A)) (q + 1)
    let E := comparison.toLinearEquiv
    change E (C.homologyπ (q + 1) lK) = c • E (C.homologyπ (q + 1) z) at hclass
    apply E.injective
    exact hclass.trans (E.map_smul c _).symm
  have hbπ : C.homologyπ (q + 1) b = 0 :=
    ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ q (q + 1)) (f.f q nu)
  have hDiff : deRhamClass H K A zDiff = 0 := by
    have h : C.homologyπ (q + 1) zDiff = 0 := by
      dsimp only [zDiff]
      rw [map_add, map_sub, map_smul, hπ, hbπ, sub_self, add_zero]
    unfold deRhamClass
    rw [h, map_zero]
  obtain ⟨xi, hxi⟩ := affine_deRham_exists_global_primitive_of_class_zero
    (genericComplementToBase H K) V (genericComplementCover_affine H K A) q diff zDiff hzDiff hDiff
  refine ⟨eta, xi, ?_⟩
  exact (sub_eq_iff_eq_add.mp hxi.symm).trans (add_comm _ _)

/-- Lemma 3.2. An integral logarithmic cocycle with the class of a scaled top form on the
affine generic complement gives a bounded integral representative and a regular primitive. -/
theorem bounded_gluing [IsAffine (genericComplement H K).toScheme]
    (hC : ∀ b ≤ q + 1, ∀ a > 0, Subsingleton (SheafH ((boundedDeRham H).X b) a))
    (l : (cechLogarithmic H A).cycles (q + 1))
    (w : SecR (genericComplementToBase H K) (omega (genericComplementToBase H K) (q + 1)) ⊤)
    (p e : Nat)
    (hclass : deRhamClass H K A (restrictLogarithmicCycle H K A (q + 1) l) =
      (p : K) ^ e • deRhamClass H K A (topFormCycle K H A w)) :
    ∃ eta : PS H ⊤ (q + 1) (q + 1),
      ∃ xi : SecR (genericComplementToBase H K) (omega (genericComplementToBase H K) q) ⊤,
        (p : K) ^ e • w = boundedComplementSection H K (q + 1) eta +
          ((omegaDifferential (genericComplementToBase H K) q).hom.app (op ⊤)) xi :=
  bounded_gluing_of_cycle K H A hC l w (topFormCycle K H A w)
    (topFormCycle_iCycles K H A w) p e hclass

end Projective.CommonResidue.GeometricSNC
