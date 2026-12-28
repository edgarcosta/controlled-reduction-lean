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

set_option backward.isDefEq.respectTransparency true in
private theorem affineSections_ext (pX : X ⟶ Spec (CommRingCat.of R))
    (M : X.Modules) (U : X.Opens) (s t : SecR pX M U)
    (h : ∀ (c : DifferentialChart pX) (hc : c.inclusion.opensRange ≤ U),
      (((baseLinear pX).obj M).obj.map (homOfLE hc).op).hom s =
        (((baseLinear pX).obj M).obj.map (homOfLE hc).op).hom t) : s = t := by
  have hloc : ∀ x : U, ∃ c : DifferentialChart pX,
      (x : X) ∈ c.inclusion.opensRange ∧ c.inclusion.opensRange ≤ U := by
    intro x
    obtain ⟨A, i, hi, hx, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset x.property
    let c : DifferentialChart pX :=
      { ring := A
        algebra := (Spec.preimage (i ≫ pX)).hom.toAlgebra
        inclusion := i
        isOpen := hi
        over := (Spec.map_preimage _).symm }
    exact ⟨c, hx, hsub⟩
  choose c hx hsub using hloc
  refine ((baseLinear pX).obj M).eq_of_locally_eq'
    (U := fun x : U => (c x).inclusion.opensRange) U
    (fun x => homOfLE (hsub x)) ?_ s t ?_
  · intro x hxU
    exact Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩
  · intro x
    exact h (c x) (hsub x)

set_option backward.isDefEq.respectTransparency true in
private theorem chartGenerator (pX : X ⟶ Spec (CommRingCat.of R))
    {A : Type} [CommRing A] [Algebra R A]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat)
    (a : X.ringCatSheaf.obj.obj (op i.opensRange))
    (t : Fin q → X.ringCatSheaf.obj.obj (op i.opensRange)) :
    ((omegaDifferential pX q).hom.app (op i.opensRange)).hom
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (op i.opensRange) from
        a • sheafExteriorSection (cotangentSheaf pX) q (op i.opensRange)
          (fun k => (cotangentDerivation pX).d (t k))) =
    sheafExteriorSection (cotangentSheaf pX) (q+1) (op i.opensRange)
      (fun k => (cotangentDerivation pX).d ((Fin.cons a t : Fin (q+1) → _) k)) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ IsOpenImmersion.ΓIsoTop i
  let bar : A → X.presheaf.obj (op i.opensRange) := fun b =>
    (IsOpenImmersion.ΓIsoTop i).hom
      (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) b)
  have he (b : X.presheaf.obj (op i.opensRange)) : bar (e.inv b) = b :=
    CommRingCat.hom_inv_apply e b
  let aa : A := e.inv a
  let tt : Fin q → A := fun k => e.inv (t k)
  have ha : bar aa = a := he a
  have ht : (fun k => bar (tt k)) = t := funext fun k => he (t k)
  have hin := omegaChartSections_symm_generator pX i hi q aa tt
  have hout := omegaChartSections_symm_generator pX i hi (q+1) 1 (Fin.cons aa tt)
  simp only [map_one, one_smul] at hout
  have hd := omegaDifferential_affine_generator pX i hi q aa tt
  change ((omegaDifferential pX q).hom.app (op i.opensRange)).hom
    ((omegaChartSections pX i hi q).symm _) = _ at hd
  have hh := congrArg (((omegaDifferential pX q).hom.app (op i.opensRange)).hom) hin
  have hall := hh.symm.trans (hd.trans hout)
  have hc : (fun k : Fin (q+1) => bar ((Fin.cons aa tt : Fin (q+1) → A) k)) =
      (Fin.cons a t : Fin (q+1) → _) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact ha
    · exact congrFun ht j
  change ((omegaDifferential pX q).hom.app (op i.opensRange)).hom
    (show (sheafExterior (cotangentSheaf pX) q).val.obj (op i.opensRange) from
      (show X.ringCatSheaf.obj.obj (op i.opensRange) from bar aa) •
        sheafExteriorSection (cotangentSheaf pX) q (op i.opensRange)
          (fun k => (cotangentDerivation pX).d (bar (tt k)))) =
    sheafExteriorSection (cotangentSheaf pX) (q+1) (op i.opensRange)
      (fun k => (cotangentDerivation pX).d (bar ((Fin.cons aa tt : Fin (q+1) → A) k)))
    at hall
  have htD : (fun k => (cotangentDerivation pX).d (bar (tt k))) =
      (fun k => (cotangentDerivation pX).d (t k)) :=
    funext fun k => congrArg (cotangentDerivation pX).d (congrFun ht k)
  have hcD : (fun k : Fin (q+1) =>
      (cotangentDerivation pX).d (bar ((Fin.cons aa tt : Fin (q+1) → A) k))) =
      (fun k : Fin (q+1) => (cotangentDerivation pX).d
        ((Fin.cons a t : Fin (q+1) → _) k)) :=
    funext fun k => congrArg (cotangentDerivation pX).d (congrFun hc k)
  rw [ha, htD, hcD] at hall
  exact hall

set_option backward.isDefEq.respectTransparency true in
private theorem generator_restrict (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    {U V : X.Opens} (f : V ⟶ U)
    (a : X.ringCatSheaf.obj.obj (op U))
    (t : Fin q → X.ringCatSheaf.obj.obj (op U)) :
    (((baseLinear pX).obj (omega pX q)).obj.map f.op).hom
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pX) q (op U)
          (fun k => (cotangentDerivation pX).d (t k))) =
    (show (sheafExterior (cotangentSheaf pX) q).val.obj (op V) from
      X.ringCatSheaf.obj.map f.op a •
        sheafExteriorSection (cotangentSheaf pX) q (op V)
          (fun k => (cotangentDerivation pX).d (X.ringCatSheaf.obj.map f.op (t k)))) := by
  change (omega pX q).val.map f.op _ = _
  erw [((omega pX q).val.map f.op).hom.map_smul, sheafExteriorSection_restrict]
  congr 2
  funext k
  exact ((cotangentDerivation pX).d_map f.op (t k)).symm

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_generator (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat) (U : X.Opens)
    (a : X.ringCatSheaf.obj.obj (Opposite.op U))
    (t : Fin q → X.ringCatSheaf.obj.obj (Opposite.op U)) :
    ((omegaDifferential pX q).hom.app (Opposite.op U)).hom
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (Opposite.op U) from
        a • sheafExteriorSection (cotangentSheaf pX) q (Opposite.op U)
          (fun k => (cotangentDerivation pX).d (t k))) =
    sheafExteriorSection (cotangentSheaf pX) (q+1) (Opposite.op U)
      (fun k => (cotangentDerivation pX).d ((Fin.cons a t : Fin (q+1) → _) k)) :=
by
  let w : SecR pX (omega pX q) U :=
    show (sheafExterior (cotangentSheaf pX) q).val.obj (op U) from
      a • sheafExteriorSection (cotangentSheaf pX) q (op U)
        (fun k => (cotangentDerivation pX).d (t k))
  let v : SecR pX (omega pX (q+1)) U :=
    sheafExteriorSection (cotangentSheaf pX) (q+1) (op U)
      (fun k => (cotangentDerivation pX).d ((Fin.cons a t : Fin (q+1) → _) k))
  change ((omegaDifferential pX q).hom.app (op U)).hom w = v
  apply affineSections_ext pX (omega pX (q+1)) U
  intro c hc
  let f : c.inclusion.opensRange ⟶ U := homOfLE hc
  let phi := X.ringCatSheaf.obj.map f.op
  have hn := omegaDifferential_restrict pX q f
  have hn' := congrArg
    (fun m : SecR pX (omega pX q) U ⟶
      SecR pX (omega pX (q+1)) c.inclusion.opensRange => m.hom w) hn
  change ((omegaDifferential pX q).hom.app (op c.inclusion.opensRange)).hom
      ((((baseLinear pX).obj (omega pX q)).obj.map f.op).hom w) =
    (((baseLinear pX).obj (omega pX (q+1))).obj.map f.op).hom
      (((omegaDifferential pX q).hom.app (op U)).hom w) at hn'
  have hr := generator_restrict pX q f a t
  have hp := congrArg (((omegaDifferential pX q).hom.app
    (op c.inclusion.opensRange)).hom) hr
  have hd := chartGenerator pX c.inclusion c.over q (phi a) (fun k => phi (t k))
  have hall := hn'.symm.trans (hp.trans hd)
  have hs := generator_restrict pX (q+1) f 1 (Fin.cons a t)
  simp only [map_one, one_smul] at hs
  have hf : (fun k : Fin (q+1) => (cotangentDerivation pX).d
      (phi ((Fin.cons a t : Fin (q+1) → _) k))) =
      (fun k : Fin (q+1) => (cotangentDerivation pX).d
        ((Fin.cons (phi a) (fun j => phi (t j)) : Fin (q+1) → _) k)) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have ht := congrArg
    (sheafExteriorSection (cotangentSheaf pX) (q+1) (op c.inclusion.opensRange)) hf
  exact hall.trans (hs.trans ht).symm

set_option backward.isDefEq.respectTransparency true in
theorem omegaRLinear_hom_ext (pX : X ⟶ Spec (CommRingCat.of R)) (q : Nat)
    (N : RSheaf R (TopCat.of X))
    {f g : (baseLinear pX).obj (omega pX q) ⟶ N}
    (h : ∀ (U : X.Opens) (a : X.ringCatSheaf.obj.obj (op U))
      (t : Fin q → X.ringCatSheaf.obj.obj (op U)),
      (f.hom.app (op U)).hom
        (show (sheafExterior (cotangentSheaf pX) q).val.obj (op U) from
          a • sheafExteriorSection (cotangentSheaf pX) q (op U)
            (fun k => (cotangentDerivation pX).d (t k))) =
      (g.hom.app (op U)).hom
        (show (sheafExterior (cotangentSheaf pX) q).val.obj (op U) from
          a • sheafExteriorSection (cotangentSheaf pX) q (op U)
            (fun k => (cotangentDerivation pX).d (t k)))) : f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (affineChartBasis_isBasis pX)
  intro c
  apply (cancel_epi (omegaChartSections pX c.inclusion c.over q).toModuleIso.inv).mp
  apply ModuleCat.hom_ext
  apply forms_linearMap_ext_general R c.ring q
  intro a t
  change (f.hom.app (op c.inclusion.opensRange)).hom
      ((omegaChartSections pX c.inclusion c.over q).symm
        (a • exteriorPower.ιMulti c.ring q (fun k => KaehlerDifferential.D R c.ring (t k)))) =
    (g.hom.app (op c.inclusion.opensRange)).hom
      ((omegaChartSections pX c.inclusion c.over q).symm
        (a • exteriorPower.ιMulti c.ring q (fun k => KaehlerDifferential.D R c.ring (t k))))
  have hg := omegaChartSections_symm_generator pX c.inclusion c.over q a t
  have hf := congrArg (f.hom.app (op c.inclusion.opensRange)).hom hg
  have hh := congrArg (g.hom.app (op c.inclusion.opensRange)).hom hg
  have hp := h c.inclusion.opensRange
    ((IsOpenImmersion.ΓIsoTop c.inclusion).hom
      (algebraMap c.ring ((Spec c.ring).presheaf.obj (op ⊤)) a))
    (fun k => (IsOpenImmersion.ΓIsoTop c.inclusion).hom
      (algebraMap c.ring ((Spec c.ring).presheaf.obj (op ⊤)) (t k)))
  exact hf.trans (hp.trans hh.symm)

set_option backward.isDefEq.respectTransparency true in
theorem omegaDifferential_affine_inv_map {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (q : Nat) :
    (omegaChartSections pX i hi q).toModuleIso.inv ≫
      (omegaDifferential pX q).hom.app (op i.opensRange) =
      ModuleCat.ofHom (X := ModuleCat.of R (Forms R A q))
        (Y := ModuleCat.of R (Forms R A (q+1))) (generalExteriorDerivative R A q) ≫
          (omegaChartSections pX i hi (q+1)).toModuleIso.inv := by
  have hs : CommSq ((omegaDifferential pX q).hom.app (op i.opensRange))
      (omegaChartSections pX i hi q).toModuleIso.hom
      (omegaChartSections pX i hi (q+1)).toModuleIso.hom
      (ModuleCat.ofHom (X := ModuleCat.of R (Forms R A q))
        (Y := ModuleCat.of R (Forms R A (q+1))) (generalExteriorDerivative R A q)) :=
    ⟨omegaDifferential_affine_map pX i hi q⟩
  exact hs.vert_inv.w.symm

private theorem indexedMap_cast {F G : Nat → Type*} (f : ∀ n, F n → G n)
    {i j : Nat} (e : i = j) (x : F i) :
    f j (Eq.ndrec (motive := F) x e) = Eq.ndrec (motive := G) (f i x) e := by
  cases e
  rfl

private local instance sectionModule (M : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule

set_option backward.isDefEq.respectTransparency false in
private theorem chartTransport_leibniz {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (p q : Nat) (u : Forms R A p) (v : Forms R A q) :
    (omegaChartSections pX i hi (p+q+1)).symm
      (generalExteriorDerivative R A (p+q)
        (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v)) =
    Eq.ndrec (motive := fun n => SecR pX (omega pX n) i.opensRange)
      (((sheafExteriorWedgeBilinear (cotangentSheaf pX) (p+1) q (op i.opensRange)).toFun
        ((omegaChartSections pX i hi (p+1)).symm (generalExteriorDerivative R A p u))).toFun
        ((omegaChartSections pX i hi q).symm v)) (Nat.add_right_comm p 1 q) +
    (-1 : R)^p • Eq.ndrec (motive := fun n => SecR pX (omega pX n) i.opensRange)
      (((sheafExteriorWedgeBilinear (cotangentSheaf pX) p (q+1) (op i.opensRange)).toFun
        ((omegaChartSections pX i hi p).symm u)).toFun
        ((omegaChartSections pX i hi (q+1)).symm (generalExteriorDerivative R A q v)))
      (Nat.add_assoc p q 1).symm := by
  have h := congrArg (omegaChartSections pX i hi (p+q+1)).symm
    (generalExteriorDerivative_leibniz R A p q u v)
  erw [map_add, map_smul] at h
  let u1 := GradedMonoid.GMul.mul (A := fun n => Forms R A n)
    (generalExteriorDerivative R A p u) v
  let u2 := GradedMonoid.GMul.mul (A := fun n => Forms R A n)
    u (generalExteriorDerivative R A q v)
  have hc1 := indexedMap_cast (F := fun n => Forms R A n)
    (G := fun n => SecR pX (omega pX n) i.opensRange)
    (fun n => (omegaChartSections pX i hi n).symm) (Nat.add_right_comm p 1 q) u1
  have hc2 := indexedMap_cast (F := fun n => Forms R A n)
    (G := fun n => SecR pX (omega pX n) i.opensRange)
    (fun n => (omegaChartSections pX i hi n).symm) (Nat.add_assoc p q 1).symm u2
  have hc := congrArg₂
    (fun x y : SecR pX (omega pX (p+q+1)) i.opensRange => x+y) hc1
    (congrArg (fun x : SecR pX (omega pX (p+q+1)) i.opensRange => (-1 : R)^p • x) hc2)
  have hw1 := omegaChartSections_symm_wedge pX i hi (p+1) q
    (generalExteriorDerivative R A p u) v
  have hw2 := omegaChartSections_symm_wedge pX i hi p (q+1)
    u (generalExteriorDerivative R A q v)
  have ht1 := congrArg (fun x : SecR pX (omega pX (p+1+q)) i.opensRange =>
    Eq.ndrec (motive := fun n => SecR pX (omega pX n) i.opensRange) x
      (Nat.add_right_comm p 1 q)) hw1
  have ht2 := congrArg (fun x : SecR pX (omega pX (p+(q+1))) i.opensRange =>
    Eq.ndrec (motive := fun n => SecR pX (omega pX n) i.opensRange) x
      (Nat.add_assoc p q 1).symm) hw2
  have ht := congrArg₂
    (fun x y : SecR pX (omega pX (p+q+1)) i.opensRange => x+y) ht1
    (congrArg (fun x : SecR pX (omega pX (p+q+1)) i.opensRange => (-1 : R)^p • x) ht2)
  exact h.trans (hc.trans ht)

set_option backward.isDefEq.respectTransparency false in
private theorem chartLeibniz {A : Type} [CommRing A] [Algebra R A]
    (pX : X ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ pX = Spec.map (CommRingCat.ofHom (algebraMap R A))) (p q : Nat)
    (x : SecR pX (omega pX p) i.opensRange) (y : SecR pX (omega pX q) i.opensRange) :
    ((omegaDifferential pX (p+q)).hom.app (op i.opensRange)).hom
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) p q (op i.opensRange) x y) =
    Eq.ndrec (motive := fun n => SecR pX (omega pX n) i.opensRange)
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) (p+1) q (op i.opensRange)
        (((omegaDifferential pX p).hom.app (op i.opensRange)).hom x) y)
      (Nat.add_right_comm p 1 q) +
    (-1 : R)^p • Eq.ndrec (motive := fun n => SecR pX (omega pX n) i.opensRange)
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) p (q+1) (op i.opensRange)
        x (((omegaDifferential pX q).hom.app (op i.opensRange)).hom y))
      (Nat.add_assoc p q 1).symm := by
  obtain ⟨u, rfl⟩ := (omegaChartSections pX i hi p).symm.surjective x
  obtain ⟨v, rfl⟩ := (omegaChartSections pX i hi q).symm.surjective y
  have hd (n : Nat) (w : Forms R A n) := congrArg
    (fun m : ModuleCat.of R (Forms R A n) ⟶ SecR pX (omega pX (n+1)) i.opensRange => m.hom w)
    (omegaDifferential_affine_inv_map pX i hi n)
  have hdp := hd p u
  have hdq := hd q v
  have hdw := hd (p+q) (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v)
  change ((omegaDifferential pX p).hom.app (op i.opensRange)).hom
    ((omegaChartSections pX i hi p).symm u) =
    (omegaChartSections pX i hi (p+1)).symm (generalExteriorDerivative R A p u) at hdp
  change ((omegaDifferential pX q).hom.app (op i.opensRange)).hom
    ((omegaChartSections pX i hi q).symm v) =
    (omegaChartSections pX i hi (q+1)).symm (generalExteriorDerivative R A q v) at hdq
  change ((omegaDifferential pX (p+q)).hom.app (op i.opensRange)).hom
    ((omegaChartSections pX i hi (p+q)).symm
      (GradedMonoid.GMul.mul (A := fun n => Forms R A n) u v)) = _ at hdw
  have hw := omegaChartSections_symm_wedge pX i hi p q u v
  have hl := congrArg ((omegaDifferential pX (p+q)).hom.app (op i.opensRange)).hom hw
  rewrite [hdp, hdq]
  exact hl.symm.trans (hdw.trans (chartTransport_leibniz pX i hi p q u v))

set_option backward.isDefEq.respectTransparency false in
private theorem wedge_restrict (pX : X ⟶ Spec (CommRingCat.of R)) (p q : Nat)
    {U V : X.Opens} (f : V ⟶ U)
    (x : SecR pX (omega pX p) U) (y : SecR pX (omega pX q) U) :
    (((baseLinear pX).obj (omega pX (p+q))).obj.map f.op).hom
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) p q (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf pX) p q (op V)
      ((((baseLinear pX).obj (omega pX p)).obj.map f.op).hom x)
      ((((baseLinear pX).obj (omega pX q)).obj.map f.op).hom y) := by
  change (sheafExterior (cotangentSheaf pX) (p+q)).val.map f.op _ = _
  exact sheafExteriorWedge_restrict (cotangentSheaf pX) p q f.op x y

set_option backward.isDefEq.respectTransparency false in
private theorem sectionLeibniz (pX : X ⟶ Spec (CommRingCat.of R))
    (p q : Nat) (U : X.Opens) (x : SecR pX (omega pX p) U) (y : SecR pX (omega pX q) U) :
    ((omegaDifferential pX (p+q)).hom.app (op U)).hom
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) p q (op U) x y) =
    Eq.ndrec (motive := fun n => SecR pX (omega pX n) U)
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) (p+1) q (op U)
        (((omegaDifferential pX p).hom.app (op U)).hom x) y) (Nat.add_right_comm p 1 q) +
    (-1 : R)^p • Eq.ndrec (motive := fun n => SecR pX (omega pX n) U)
      (sheafExteriorWedgeBilinear (cotangentSheaf pX) p (q+1) (op U)
        x (((omegaDifferential pX q).hom.app (op U)).hom y)) (Nat.add_assoc p q 1).symm := by
  apply affineSections_ext pX (omega pX (p+q+1)) U
  intro c hc
  let V := c.inclusion.opensRange
  let f : V ⟶ U := homOfLE hc
  let F := fun n => SecR pX (omega pX n) U
  let G := fun n => SecR pX (omega pX n) V
  let rx (n : Nat) := (((baseLinear pX).obj (omega pX n)).obj.map f.op).hom
  let dU (n : Nat) := ((omegaDifferential pX n).hom.app (op U)).hom
  let dV (n : Nat) := ((omegaDifferential pX n).hom.app (op V)).hom
  let BU (i j : Nat) (u : F i) (v : F j) : F (i+j) :=
    sheafExteriorWedgeBilinear (cotangentSheaf pX) i j (op U) u v
  let BV (i j : Nat) (u : G i) (v : G j) : G (i+j) :=
    sheafExteriorWedgeBilinear (cotangentSheaf pX) i j (op V) u v
  have hn (n : Nat) (z : F n) : dV n (rx n z) = rx (n+1) (dU n z) :=
    congrArg (fun m : F n ⟶ G (n+1) => m.hom z) (omegaDifferential_restrict pX n f)
  have hw := wedge_restrict pX p q f x y
  have hl := (hn (p+q) (BU p q x y)).symm.trans (congrArg (dV (p+q)) hw)
  let e1 := Nat.add_right_comm p 1 q
  let e2 := (Nat.add_assoc p q 1).symm
  let w1 := BU (p+1) q (dU p x) y
  let w2 := BU p (q+1) x (dU q y)
  have hc1 := indexedMap_cast (F := fun n => (F n : Type)) (G := fun n => (G n : Type))
    (fun n => rx n) e1 w1
  have hc2 := indexedMap_cast (F := fun n => (F n : Type)) (G := fun n => (G n : Type))
    (fun n => rx n) e2 w2
  have hw1 := wedge_restrict pX (p+1) q f (dU p x) y
  have hw2 := wedge_restrict pX p (q+1) f x (dU q y)
  have hd1 := congrArg (fun z : G (p+1) => BV (p+1) q z (rx q y)) (hn p x).symm
  have hd2 := congrArg (fun z : G (q+1) => BV p (q+1) (rx p x) z) (hn q y).symm
  have ht1 := congrArg (fun z : G (p+1+q) => Eq.ndrec (motive := fun n => (G n : Type)) z e1)
    (hw1.trans hd1)
  have ht2 := congrArg (fun z : G (p+(q+1)) => Eq.ndrec (motive := fun n => (G n : Type)) z e2)
    (hw2.trans hd2)
  have h1 := hc1.trans ht1
  have h2 := hc2.trans ht2
  have hs := (rx (p+q+1)).map_smul ((-1 : R)^p) (Eq.ndrec (motive := fun n => (F n : Type)) w2 e2)
  have ha := (rx (p+q+1)).map_add (Eq.ndrec (motive := fun n => (F n : Type)) w1 e1)
    ((-1 : R)^p • Eq.ndrec (motive := fun n => (F n : Type)) w2 e2)
  have hsum := ha.trans (congrArg₂ (fun u v : G (p+q+1) => u+v) h1
    (hs.trans (congrArg (fun z : G (p+q+1) => (-1 : R)^p • z) h2)))
  have hlocal := chartLeibniz pX c.inclusion c.over p q (rx p x) (rx q y)
  exact hl.trans (hlocal.trans hsum.symm)

set_option backward.isDefEq.respectTransparency false in
theorem omegaDifferential_leibniz (pX : X ⟶ Spec (CommRingCat.of R)) (p q : Nat) (U : X.Opens)
    (x : SecR pX (omega pX p) U) (y : SecR pX (omega pX q) U) :
    let W := fun (i j : Nat) (u : SecR pX (omega pX i) U) (v : SecR pX (omega pX j) U) =>
      (show SecR pX (omega pX (i+j)) U from
        (omegaWedge pX i j).val.app (Opposite.op U)
          (sheafTensorSection (omega pX i) (omega pX j) (Opposite.op U) u v))
    ((omegaDifferential pX (p+q)).hom.app (Opposite.op U)).hom (W p q x y) =
      Eq.ndrec (motive := fun n => SecR pX (omega pX n) U)
        (W (p+1) q (((omegaDifferential pX p).hom.app (Opposite.op U)).hom x) y)
        (Nat.add_right_comm p 1 q) +
      (-1 : R)^p • Eq.ndrec (motive := fun n => SecR pX (omega pX n) U)
        (W p (q+1) x (((omegaDifferential pX q).hom.app (Opposite.op U)).hom y))
        (Nat.add_assoc p q 1).symm := by
  dsimp only
  simp only [omegaWedge, omega, sheafExteriorWedge_tmul]
  exact sectionLeibniz pX p q U x y


set_option backward.isDefEq.respectTransparency false in
theorem omegaDifferential_unit (pX : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) :
    (((baseLinear pX).map (omegaZeroIso pX).inv ≫ omegaDifferential pX 0).hom.app
      (op U)).hom (1 : X.presheaf.obj (op U)) = 0 := by
  have h : (baseLinear pX).map (omegaZeroIso pX).inv ≫ omegaDifferential pX 0 =
      omegaUniversalDifferential pX := by
    rw [omegaDifferential_zero, ← Category.assoc]
    exact (congrArg (fun m => m ≫ omegaUniversalDifferential pX)
      ((baseLinear pX).mapIso (omegaZeroIso pX)).inv_hom_id).trans (Category.id_comp _)
  rw [h]
  change (omegaDerivation pX).d (1 : X.presheaf.obj (op U)) = 0
  exact (omegaDerivation pX).d_one (op U)



end Projective.GeometricCohomology
