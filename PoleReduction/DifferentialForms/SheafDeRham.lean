import PoleReduction.DifferentialForms.GeneralExteriorDerivative
import PoleReduction.DifferentialForms.SheafFormsPullback

/-! Relative differentiation descends from affine charts to R-module sheaves. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective.DifferentialForms
namespace Projective.GeometricCohomology
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : Scheme}

private def chartDerivative {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    SecR pX (omega pX q) i.opensRange ⟶ SecR pX (omega pX (q + 1)) i.opensRange :=
  (omegaChartSections pX i hi q).toModuleIso.hom ≫
    ModuleCat.ofHom (X := ModuleCat.of R (Forms R A q))
      (Y := ModuleCat.of R (Forms R A (q + 1))) (generalExteriorDerivative R A q) ≫
        (omegaChartSections pX i hi (q + 1)).toModuleIso.inv

set_option backward.isDefEq.respectTransparency true in
private theorem chartDerivative_apply {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat)
    (s : SecR pX (omega pX q) i.opensRange) :
    chartDerivative pX i hi q s = (omegaChartSections pX i hi (q + 1)).symm
      (generalExteriorDerivative R A q (omegaChartSections pX i hi q s)) := rfl

set_option backward.isDefEq.respectTransparency true in
private theorem chartDerivative_coordinates {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat)
    (s : SecR pX (omega pX q) i.opensRange) :
    omegaChartSections pX i hi (q + 1) (chartDerivative pX i hi q s) =
      generalExteriorDerivative R A q (omegaChartSections pX i hi q s) := by
  exact ((omegaChartSections pX i hi (q + 1)).eq_symm_apply
    (x := generalExteriorDerivative R A q (omegaChartSections pX i hi q s))
    (y := chartDerivative pX i hi q s)).mp (chartDerivative_apply pX i hi q s)

set_option backward.isDefEq.respectTransparency true in
private theorem chartDerivative_natural_ofHom {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (phi : A →ₐ[R] B)
    (hphi : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ i = j) (q : Nat)
    (s : SecR pX (omega pX q) i.opensRange) :
    (((baseLinear pX).obj (omega pX (q + 1))).obj.map (homOfLE (omegaChartRange_le i j _ hphi)).op)
        (chartDerivative pX i hi q s) =
      chartDerivative pX j hj q
        ((((baseLinear pX).obj (omega pX q)).obj.map
          (homOfLE (omegaChartRange_le i j _ hphi)).op) s) := by
  have hn := omegaChartSections_natural R A B pX i j hi hj phi hphi (q + 1)
    (chartDerivative pX i hi q s)
  have hq := omegaChartSections_natural R A B pX i j hi hj phi hphi q s
  have hc := chartDerivative_coordinates pX i hi q s
  have hd := generalExteriorDerivative_natural R A B phi q (omegaChartSections pX i hi q s)
  have hr := chartDerivative_coordinates pX j hj q
    ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE (omegaChartRange_le i j _ hphi)).op) s)
  have h1 := hn.trans (congrArg (formMapOfHom R A B phi (q + 1)) hc)
  have h2 := h1.trans hd
  have h3 := h2.trans (congrArg (generalExteriorDerivative R B q) hq).symm
  have h4 := h3.trans hr.symm
  exact (omegaChartSections pX j hj (q + 1)).injective h4

set_option backward.isDefEq.respectTransparency true in
private theorem chartDerivative_natural {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hji : j.opensRange ≤ i.opensRange) (q : Nat) (s : SecR pX (omega pX q) i.opensRange) :
    (((baseLinear pX).obj (omega pX (q + 1))).obj.map (homOfLE hji).op)
        (chartDerivative pX i hi q s) =
      chartDerivative pX j hj q
        ((((baseLinear pX).obj (omega pX q)).obj.map (homOfLE hji).op) s) := by
  let k := IsOpenImmersion.lift i j hji
  have hk : k ≫ i = j := IsOpenImmersion.lift_fac i j hji
  have hp : k ≫ Spec.algebraMap R A = Spec.algebraMap R B := by
    change k ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    rw [← hi, ← Category.assoc, hk, hj]
  let phi : A →ₐ[R] B :=
    { (Spec.preimage k).hom with
      commutes' := fun r => by
        have hh := congrArg (fun f => (Spec.preimage f).hom) hp
        simp only [Spec.algebraMap, Spec.preimage_comp, Spec.preimage_map,
          CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hh
        exact RingHom.congr_fun hh r }
  have hphi : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ i = j := by
    change Spec.map (Spec.preimage k) ≫ i = j
    rw [Spec.map_preimage, hk]
  have he : (homOfLE hji : j.opensRange ⟶ i.opensRange) =
      homOfLE (omegaChartRange_le i j _ hphi) := Subsingleton.elim _ _
  rw [he]
  exact chartDerivative_natural_ofHom pX i j hi hj phi hphi q s



set_option backward.isDefEq.respectTransparency true in
private theorem sectionSquare (pX : X ⟶ Spec (CommRingCat.of R))
    (M N : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (du : SecR pX M U ⟶ SecR pX N U) (dv : SecR pX M V ⟶ SecR pX N V)
    (hn : ∀ s : SecR pX M U,
      (((baseLinear pX).obj N).obj.map (homOfLE h).op) (du s) =
        dv ((((baseLinear pX).obj M).obj.map (homOfLE h).op) s)) :
    ((baseLinear pX).obj M).obj.map (homOfLE h).op ≫ dv =
      du ≫ ((baseLinear pX).obj N).obj.map (homOfLE h).op := by
  apply ConcreteCategory.hom_ext
  intro s
  exact (ConcreteCategory.comp_apply _ _ s).trans
    ((hn s).symm.trans (ConcreteCategory.comp_apply _ _ s).symm)

set_option backward.isDefEq.respectTransparency true in
private theorem chartSquare {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (j : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion j]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hj : j ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hji : j.opensRange ≤ i.opensRange) (q : Nat) :
    ((baseLinear pX).obj (omega pX q)).obj.map (homOfLE hji).op ≫
      chartDerivative pX j hj q = chartDerivative pX i hi q ≫
        ((baseLinear pX).obj (omega pX (q + 1))).obj.map (homOfLE hji).op := by
  exact sectionSquare pX (omega pX q) (omega pX (q + 1)) hji
    (chartDerivative pX i hi q) (chartDerivative pX j hj q)
    (chartDerivative_natural pX i j hi hj hji q)

private structure DifferentialChart (pX : X ⟶ Spec (CommRingCat.of R)) where
  ring : CommRingCat
  algebra : Algebra R ring
  inclusion : Spec ring ⟶ X
  isOpen : IsOpenImmersion inclusion
  over : letI := algebra
    inclusion ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R ring))

attribute [local instance] DifferentialChart.algebra DifferentialChart.isOpen

private abbrev affineChartBasis (pX : X ⟶ Spec (CommRingCat.of R))
    (c : DifferentialChart pX) : X.Opens := c.inclusion.opensRange

private theorem affineChartBasis_isBasis (pX : X ⟶ Spec (CommRingCat.of R)) :
    Opens.IsBasis (Set.range (affineChartBasis pX)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨A, i, hi, hxi, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let c : DifferentialChart pX :=
    { ring := A
      algebra := (Spec.preimage (i ≫ pX)).hom.toAlgebra
      inclusion := i
      isOpen := hi
      over := (Spec.map_preimage _).symm }
  exact ⟨i.opensRange, ⟨c, rfl⟩, hxi, hsub⟩


set_option backward.isDefEq.respectTransparency true in
private def basisTransformation (pX : X ⟶ Spec (CommRingCat.of R))
    (M N : X.Modules) {I : Type*} (B : I → X.Opens)
    (d : ∀ c, SecR pX M (B c) ⟶ SecR pX N (B c))
    (hn : ∀ c e (h : B e ≤ B c),
      ((baseLinear pX).obj M).obj.map (homOfLE h).op ≫ d e =
        d c ≫ ((baseLinear pX).obj N).obj.map (homOfLE h).op) :
    (inducedFunctor B).op ⋙ ((baseLinear pX).obj M).obj ⟶
      (inducedFunctor B).op ⋙ ((baseLinear pX).obj N).obj where
  app c := d c.unop
  naturality c e f := by
    change ((baseLinear pX).obj M).obj.map f.unop.hom.op ≫ d e.unop =
      d c.unop ≫ ((baseLinear pX).obj N).obj.map f.unop.hom.op
    have hf : f.unop.hom = homOfLE f.unop.hom.le := Subsingleton.elim _ _
    rw [hf]
    exact hn c.unop e.unop f.unop.hom.le

set_option backward.isDefEq.respectTransparency true in
private def affineDerivative (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (inducedFunctor (affineChartBasis pX)).op ⋙ ((baseLinear pX).obj (omega pX q)).obj ⟶
      (inducedFunctor (affineChartBasis pX)).op ⋙ ((baseLinear pX).obj (omega pX (q + 1))).obj :=
  basisTransformation (I := DifferentialChart pX) pX (omega pX q) (omega pX (q + 1))
    (affineChartBasis pX)
    (fun c => chartDerivative pX c.inclusion c.over q)
    (fun c e h => chartSquare pX c.inclusion e.inclusion c.over e.over h q)


set_option backward.isDefEq.respectTransparency true in
def omegaDifferential (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (baseLinear pX).obj (omega pX q) ⟶ (baseLinear pX).obj (omega pX (q + 1)) :=
  ⟨TopCat.Sheaf.restrictHomEquivHom
    (((baseLinear pX).obj (omega pX q)).obj)
    ((baseLinear pX).obj (omega pX (q + 1)))
    (affineChartBasis_isBasis pX) (affineDerivative pX q)⟩


set_option backward.isDefEq.respectTransparency true in
private theorem omegaDifferential_chartDerivative {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    (omegaDifferential pX q).hom.app (op i.opensRange) =
      chartDerivative pX i hi q := by
  let c : DifferentialChart pX := ⟨CommRingCat.of A, inferInstance, i, inferInstance, hi⟩
  dsimp only [omegaDifferential]
  simpa only [affineDerivative, basisTransformation] using TopCat.Sheaf.extend_hom_app
    (((baseLinear pX).obj (omega pX q)).obj)
    ((baseLinear pX).obj (omega pX (q + 1)))
    (affineChartBasis_isBasis pX) (affineDerivative pX q) c


set_option backward.isDefEq.respectTransparency true in
private theorem chartDerivative_conjugate {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    chartDerivative pX i hi q =
      (omegaChartSections pX i hi q).toModuleIso.hom ≫
        ModuleCat.ofHom (generalExteriorDerivative R A q) ≫
          (omegaChartSections pX i hi (q + 1)).toModuleIso.inv := rfl

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_affine_map {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    (omegaDifferential pX q).hom.app (op i.opensRange) ≫
      (omegaChartSections pX i hi (q + 1)).toModuleIso.hom =
    (omegaChartSections pX i hi q).toModuleIso.hom ≫
      ModuleCat.ofHom (generalExteriorDerivative R A q) := by
  rw [omegaDifferential_chartDerivative pX i hi q, chartDerivative_conjugate pX i hi q]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency true in
private theorem affineHom_ext (pX : X ⟶ Spec (CommRingCat.of R))
    (M N : X.Modules) {f g : (baseLinear pX).obj M ⟶ (baseLinear pX).obj N}
    (h : ∀ c : DifferentialChart pX,
      f.hom.app (op c.inclusion.opensRange) = g.hom.app (op c.inclusion.opensRange)) :
    f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  exact TopCat.Sheaf.hom_ext _ _ (affineChartBasis_isBasis pX) h

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_unique (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    (d : (baseLinear pX).obj (omega pX q) ⟶ (baseLinear pX).obj (omega pX (q + 1)))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A]
      (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
      (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))),
      d.hom.app (op i.opensRange) ≫ (omegaChartSections pX i hi (q + 1)).toModuleIso.hom =
        (omegaChartSections pX i hi q).toModuleIso.hom ≫
          ModuleCat.ofHom (generalExteriorDerivative R A q)) :
    d = omegaDifferential pX q := by
  apply affineHom_ext pX (omega pX q) (omega pX (q + 1))
  intro c
  apply (cancel_mono (omegaChartSections pX c.inclusion c.over (q + 1)).toModuleIso.hom).mp
  exact (h c.ring c.inclusion c.over).trans
    (omegaDifferential_affine_map pX c.inclusion c.over q).symm

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_restrict (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    {U V : X.Opens} (f : U ⟶ V) :
    ((baseLinear pX).obj (omega pX q)).obj.map f.op ≫
      (omegaDifferential pX q).hom.app (op U) =
    (omegaDifferential pX q).hom.app (op V) ≫
      ((baseLinear pX).obj (omega pX (q + 1))).obj.map f.op :=
  (omegaDifferential pX q).hom.naturality f.op

private theorem algebraDifferential_sq (A : Type) [CommRing A] [Algebra R A] (q : Nat) :
    ModuleCat.ofHom (generalExteriorDerivative R A q) ≫
      ModuleCat.ofHom (generalExteriorDerivative R A (q + 1)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro w
  change generalExteriorDerivative R A (q + 1) (generalExteriorDerivative R A q w) = 0
  exact generalExteriorDerivative_sq R A q w

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_sq (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    omegaDifferential pX q ≫ omegaDifferential pX (q + 1) = 0 := by
  apply affineHom_ext pX (omega pX q) (omega pX (q + 1+1))
  intro c
  change (omegaDifferential pX q).hom.app (op c.inclusion.opensRange) ≫
    (omegaDifferential pX (q + 1)).hom.app (op c.inclusion.opensRange) = 0
  rw [omegaDifferential_chartDerivative pX c.inclusion c.over q,
    omegaDifferential_chartDerivative pX c.inclusion c.over (q + 1)]
  simp only [chartDerivative_conjugate, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom (generalExteriorDerivative R c.ring q)),
    algebraDifferential_sq c.ring q, zero_comp, comp_zero]

/-- The relative de Rham complex has the glued R-linear differential. -/
def deRham (pX : X ⟶ Spec (CommRingCat.of R)) : RSheafComplex R (TopCat.of X) :=
  CochainComplex.of (fun q => (baseLinear pX).obj (omega pX q))
    (omegaDifferential pX) (omegaDifferential_sq pX)

@[simp] theorem deRham_X (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (deRham pX).X q = (baseLinear pX).obj (omega pX q) := rfl

@[simp] theorem deRham_d (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) :
    (deRham pX).d q (q + 1) = omegaDifferential pX q :=
  CochainComplex.of_d (fun i => (baseLinear pX).obj (omega pX i))
    (omegaDifferential pX) q

set_option backward.isDefEq.respectTransparency true in
private theorem zeroIso_generator (pX : X ⟶ Spec (CommRingCat.of R))
    (U : X.Opensᵒᵖ) (a : X.ringCatSheaf.obj.obj U)
    (v : Fin 0 → (cotangentSheaf pX).val.obj U) :
    ((omegaZeroIso pX).hom.val.app U).hom
      (a • sheafExteriorSection (cotangentSheaf pX) 0 U v) = a := by
  have hs := ((omegaZeroIso pX).hom.val.app U).hom.map_smul a
    (sheafExteriorSection (cotangentSheaf pX) 0 U v)
  have hz := sheafExteriorZeroIso_section (cotangentSheaf pX) U v
  have hh := congrArg (fun x : (SheafOfModules.unit X.ringCatSheaf).val.obj U => a • x) hz
  have ht := hs.trans hh
  change _ = a * 1 at ht
  exact ht.trans (mul_one a)


attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

set_option backward.isDefEq.respectTransparency true in
private theorem degreeZero_chart {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    (omegaChartSections pX i hi 0).toModuleIso.inv ≫
      (((baseLinear pX).map (omegaZeroIso pX).hom ≫
        omegaUniversalDifferential pX).hom.app (op i.opensRange)) =
      ModuleCat.ofHom (X := ModuleCat.of R (Forms R A 0))
        (Y := ModuleCat.of R (Forms R A 1)) (generalExteriorDerivative R A 0) ≫
          (omegaChartSections pX i hi 1).toModuleIso.inv := by
  apply ModuleCat.hom_ext
  apply forms_linearMap_ext_general R A 0
  intro a t
  change (omegaDerivation pX).d
    (((omegaZeroIso pX).hom.val.app (op i.opensRange)).hom
      ((omegaChartSections pX i hi 0).symm
        (a • exteriorPower.ιMulti A 0 (fun j => KaehlerDifferential.D R A (t j))))) =
    (omegaChartSections pX i hi 1).symm
      (generalExteriorDerivative R A 0
        (a • exteriorPower.ιMulti A 0 (fun j => KaehlerDifferential.D R A (t j))))
  rw [omegaChartSections_symm_generator pX i hi 0 a t]
  erw [zeroIso_generator pX]
  rw [generalExteriorDerivative_generator]
  have hu : (fun k : Fin 1 => KaehlerDifferential.D R A ((Fin.cons a t : Fin 1 → A) k)) =
      (fun _ : Fin 1 => KaehlerDifferential.D R A a) := by
    funext k
    fin_cases k
    rfl
  have hv := congrArg (exteriorPower.ιMulti A 1) hu
  have hh := congrArg (omegaChartSections pX i hi 1).symm hv
  have hg := omegaChartSections_symm_generator pX i hi 1 1 (fun _ => a)
  simp only [map_one, one_smul] at hg
  have hd := omegaDerivation_eq_wedge pX (op i.opensRange)
    ((IsOpenImmersion.ΓIsoTop i).hom
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) a))
  exact hd.trans (hg.symm.trans hh.symm)

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_zero (pX : X ⟶ Spec (CommRingCat.of R)) :
    omegaDifferential pX 0 =
      (baseLinear pX).map (omegaZeroIso pX).hom ≫ omegaUniversalDifferential pX := by
  apply affineHom_ext pX (omega pX 0) (omega pX 1)
  intro c
  apply (cancel_epi (omegaChartSections pX c.inclusion c.over 0).toModuleIso.inv).mp
  rw [omegaDifferential_chartDerivative pX c.inclusion c.over 0,
    chartDerivative_conjugate pX c.inclusion c.over 0]
  simp only [Iso.inv_hom_id_assoc]
  exact (degreeZero_chart pX c.inclusion c.over).symm

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_affine_generator {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (q : Nat) (a : A) (t : Fin q → A) :
    ((omegaChartSections pX i hi q).toModuleIso.inv ≫
      (omegaDifferential pX q).hom.app (op i.opensRange)).hom
        (a • exteriorPower.ιMulti A q (fun k => KaehlerDifferential.D R A (t k))) =
    (omegaChartSections pX i hi (q + 1)).symm
      (exteriorPower.ιMulti A (q + 1)
        (fun k => KaehlerDifferential.D R A ((Fin.cons a t : Fin (q + 1) → A) k))) := by
  have hm : (omegaChartSections pX i hi q).toModuleIso.inv ≫
      (omegaDifferential pX q).hom.app (op i.opensRange) =
      ModuleCat.ofHom (X := ModuleCat.of R (Forms R A q))
        (Y := ModuleCat.of R (Forms R A (q + 1))) (generalExteriorDerivative R A q) ≫
          (omegaChartSections pX i hi (q + 1)).toModuleIso.inv := by
    rw [omegaDifferential_chartDerivative pX i hi q,
      chartDerivative_conjugate pX i hi q]
    simp only [Iso.inv_hom_id_assoc]
  rewrite [hm]
  change (omegaChartSections pX i hi (q + 1)).symm
    (generalExteriorDerivative R A q
      (a • exteriorPower.ιMulti A q (fun k => KaehlerDifferential.D R A (t k)))) = _
  rewrite [generalExteriorDerivative_generator]
  rfl

end Projective.GeometricCohomology
