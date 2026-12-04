import PoleReduction.Toric.ToricOriginSection
import PoleReduction.Toric.ToricChartSections
import PoleReduction.DifferentialForms.IdealSheafGlue
import Mathlib.RingTheory.Coprime.Lemmas

/-!
The torus acts on the glued fan scheme by multiplying chart coordinates by their dual characters.
These maps descend because character multiplication respects the prescribed monomial transitions.
Inverting all coordinates identifies the torus complement with the reduced coordinate boundary.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped BigOperators

namespace Projective.ToricChart.SmoothFan

variable {R : Type} [CommRing R] [IsDomain R]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s → ℤ)} (F : SmoothFan f)

def toricTorus (_F : SmoothFan f) : Scheme := Spec (CommRingCat.of (AddMonoidAlgebra R (s → ℤ)))

def torusBase : F.toricTorus ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (s → ℤ))))

def torusChart (c : F.Cone) : F.toricTorus ⟶ F.schemeGlueData.U c :=
  Spec.map (CommRingCat.ofHom (F.chartToLaurent c).toRingHom)

def boundaryEquation : MvPolynomial s R := ∏ i, X i

private lemma chartToLaurent_boundary_isUnit (c : F.Cone) :
    IsUnit (F.chartToLaurent c (boundaryEquation (R := R) (s := s))) := by
  simp only [boundaryEquation, map_prod, chartToLaurent_X]
  exact IsUnit.prod_iff.mpr fun i _ => (CHK.latticeUnit R (F.dualCharacter c i)).isUnit

def torusLocalizationMap (c : F.Cone) :
    Localization.Away (boundaryEquation (R := R) (s := s)) →ₐ[R]
      AddMonoidAlgebra R (s → ℤ) :=
  IsLocalization.Away.liftAlgHom _ (F.chartToLaurent_boundary_isUnit c)

@[simp] theorem torusLocalizationMap_algebraMap (c : F.Cone) (p : MvPolynomial s R) :
    F.torusLocalizationMap c (algebraMap (MvPolynomial s R) _ p) =
      F.chartToLaurent c p :=
  IsLocalization.Away.lift_eq _ (F.chartToLaurent_boundary_isUnit c) p

omit [IsDomain R] [DecidableEq s] in
private lemma localizedCoordinate_isUnit (i : s) :
    IsUnit (algebraMap (MvPolynomial s R)
      (Localization.Away (boundaryEquation (R := R) (s := s))) (X i)) := by
  apply IsLocalization.Away.isUnit_of_dvd (boundaryEquation (R := R) (s := s))
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

private def torusLocalizationInverse (c : F.Cone) :
    AddMonoidAlgebra R (s → ℤ) →ₐ[R]
      Localization.Away (boundaryEquation (R := R) (s := s)) :=
  AddMonoidAlgebra.lift R _ _ {
    toFun w := laurentMonomial (fun i => algebraMap (MvPolynomial s R) _ (X i))
      (fun i => dotProduct w.toAdd (F.basis c i))
    map_one' := by
      simp only [toAdd_one, zero_dotProduct]
      exact laurentMonomial_zero _
    map_mul' u v := by
      change laurentMonomial _ (fun i => dotProduct (u.toAdd + v.toAdd) (F.basis c i)) = _
      simp only [add_dotProduct]
      exact laurentMonomial_add _ _ _ (fun i _ => localizedCoordinate_isUnit i) }

omit [IsDomain R] [DecidableEq s] in
private lemma torusLocalizationInverse_single (c : F.Cone) (w : s → ℤ) :
    F.torusLocalizationInverse c (AddMonoidAlgebra.single w 1) =
      laurentMonomial (fun i => algebraMap (MvPolynomial s R) _ (X i))
        (fun i => dotProduct w (F.basis c i)) := by
  simp [torusLocalizationInverse]

private lemma torusLocalizationMap_inverse (c : F.Cone) :
    (F.torusLocalizationMap c).comp (F.torusLocalizationInverse c) = AlgHom.id R _ := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _)
  intro w
  change F.torusLocalizationMap c (F.torusLocalizationInverse c
    (AddMonoidAlgebra.single w 1)) = AddMonoidAlgebra.single w 1
  rw [F.torusLocalizationInverse_single]
  change (F.torusLocalizationMap c).toRingHom _ = _
  rw [map_laurentMonomial _ _ _ (fun i _ => localizedCoordinate_isUnit i)]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    torusLocalizationMap_algebraMap, chartToLaurent_X]
  rw [LocalAlgebraHelpers.laurentMonomial_single, F.sum_dotProduct_dualCharacter]

private lemma torusLocalizationInverse_map (c : F.Cone) :
    (F.torusLocalizationInverse c).comp (F.torusLocalizationMap c) = AlgHom.id R _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers
    (boundaryEquation (R := R) (s := s)))
  apply MvPolynomial.algHom_ext
  intro i
  change F.torusLocalizationInverse c (F.torusLocalizationMap c
    (algebraMap (MvPolynomial s R) _ (X i))) = algebraMap _ _ (X i)
  rw [F.torusLocalizationMap_algebraMap, F.chartToLaurent_X,
    F.torusLocalizationInverse_single]
  simp only [F.dotProduct_dualCharacter]
  simp [laurentMonomial, apply_ite]

def torusLocalizationEquiv (c : F.Cone) :
    Localization.Away (boundaryEquation (R := R) (s := s)) ≃ₐ[R]
      AddMonoidAlgebra R (s → ℤ) :=
  AlgEquiv.ofAlgHom (F.torusLocalizationMap c) (F.torusLocalizationInverse c)
    (F.torusLocalizationMap_inverse c) (F.torusLocalizationInverse_map c)

private lemma torusChart_localization (c : F.Cone) : F.torusChart c =
    Spec.map (F.torusLocalizationEquiv c).toRingEquiv.toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial s R)
      (Localization.Away (boundaryEquation (R := R) (s := s))))) := by
  rw [torusChart, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact (F.torusLocalizationMap_algebraMap c p).symm

instance (c : F.Cone) : IsOpenImmersion (F.torusChart c) := by
  rw [F.torusChart_localization c]
  infer_instance

omit [IsDomain R] in
@[reassoc (attr := simp)] theorem torusChart_comp_base (c : F.Cone) :
    F.torusChart c ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial s R))) = F.torusBase := by
  rw [torusChart, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (F.chartToLaurent c).comp_algebraMap

private lemma chartToLaurent_overlap_isUnit (c d : F.Cone) :
    IsUnit (F.chartToLaurent c (F.overlapElement c d)) := by
  simp only [overlapElement, map_prod, chartToLaurent_X]
  exact IsUnit.prod_iff.mpr fun i _ => (CHK.latticeUnit R (F.dualCharacter c i)).isUnit

private def torusToOverlap (c d : F.Cone) : F.toricTorus ⟶ F.schemeGlueData.V (c, d) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (F.overlapElement c d)
    (F.chartToLaurent_overlap_isUnit c d)))

@[reassoc] private lemma torusToOverlap_f (c d : F.Cone) :
    F.torusToOverlap c d ≫ F.schemeGlueData.f c d = F.torusChart c := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact IsLocalization.Away.lift_comp _ (F.chartToLaurent_overlap_isUnit c d)

@[reassoc] private lemma torusToOverlap_t_f (c d : F.Cone) :
    F.torusToOverlap c d ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c =
      F.torusChart d := by
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    have hc := (F.overlapHom c d).commutes r
    simp only [IsScalarTower.algebraMap_apply R (MvPolynomial s R)
      (Localization.Away (F.overlapElement c d)),
      IsScalarTower.algebraMap_apply R (MvPolynomial s R)
      (Localization.Away (F.overlapElement d c)), MvPolynomial.algebraMap_eq] at hc
    change (IsLocalization.Away.lift _ (F.chartToLaurent_overlap_isUnit c d))
      (F.overlapHom c d (algebraMap (MvPolynomial s R) _ (C r))) = _
    rw [hc, IsLocalization.Away.lift_eq]
    exact ((F.chartToLaurent c).commutes r).trans ((F.chartToLaurent d).commutes r).symm
  · intro j
    change (IsLocalization.Away.lift _ (F.chartToLaurent_overlap_isUnit c d))
      (F.overlapHom c d (algebraMap _ _ (X j))) = _
    rw [F.overlapHom_X, F.map_transitionPoint _ c d _ (F.isUnit_overlapPoint c d)]
    simp only [overlapPoint, IsLocalization.Away.lift_eq]
    change F.transitionPoint c d (fun i => F.chartToLaurent c (X i)) j =
      F.chartToLaurent d (X j)
    simpa only [chartToLaurent_X] using F.transitionPoint_chartToLaurent d c j

@[reassoc] theorem torusChart_comp_ι_eq (c d : F.Cone) :
    F.torusChart c ≫ F.schemeGlueData.ι c = F.torusChart d ≫ F.schemeGlueData.ι d := by
  rw [← F.torusToOverlap_f c d, Category.assoc, ← F.schemeGlueData.glue_condition]
  simpa only [Category.assoc] using
    F.torusToOverlap_t_f_assoc c d (F.schemeGlueData.ι d)

private def torusAnchor : F.Cone := (F.complete 0).choose

def torusImmersion : F.toricTorus ⟶ F.schemeGlueData.glued :=
  F.torusChart F.torusAnchor ≫ F.schemeGlueData.ι F.torusAnchor

@[reassoc] theorem torusImmersion_eq_chart (c : F.Cone) :
    F.torusImmersion = F.torusChart c ≫ F.schemeGlueData.ι c :=
  F.torusChart_comp_ι_eq _ c

instance : IsOpenImmersion F.torusImmersion := by
  unfold torusImmersion
  infer_instance

@[reassoc (attr := simp)] theorem torusImmersion_comp_base :
    F.torusImmersion ≫ F.schemeBase = F.torusBase := by
  rw [F.torusImmersion_eq_chart F.torusAnchor, Category.assoc,
    F.chart_schemeBase, F.torusChart_comp_base]

@[simp] theorem torusChart_opensRange (c : F.Cone) :
    (F.torusChart c).opensRange =
      PrimeSpectrum.basicOpen (boundaryEquation (R := R) (s := s)) := by
  simp only [F.torusChart_localization c, Scheme.Hom.opensRange_comp_of_isIso]
  exact Scheme.Hom.opensRange_localizationAway
    (R := CommRingCat.of (MvPolynomial s R)) _

@[simp] theorem torusImmersion_chart_preimage (c : F.Cone) :
    F.schemeGlueData.ι c ⁻¹ᵁ F.torusImmersion.opensRange =
      PrimeSpectrum.basicOpen (boundaryEquation (R := R) (s := s)) := by
  simp only [F.torusImmersion_eq_chart c, Scheme.Hom.opensRange_comp,
    Scheme.Hom.preimage_image_eq, F.torusChart_opensRange]

def toricBoundary : F.schemeGlueData.glued.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(F.torusImmersion.opensRange : Set F.schemeGlueData.glued)ᶜ,
      F.torusImmersion.opensRange.isOpen.isClosed_compl⟩

@[simp] theorem toricBoundary_support :
    (F.toricBoundary.support : Set F.schemeGlueData.glued) =
      (Set.range F.torusImmersion)ᶜ := by
  simp [toricBoundary]

omit [DecidableEq s] in
private lemma boundaryIdeal_isRadical :
    (Ideal.span {boundaryEquation (R := R) (s := s)}).IsRadical := by
  classical
  intro p hp
  obtain ⟨n, hn⟩ := hp
  rw [Ideal.mem_span_singleton] at hn ⊢
  have hprod : ∀ (S : Finset s) (q : MvPolynomial s R),
      (∀ i ∈ S, X i ∣ q) → (∏ i ∈ S, X i) ∣ q := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      intro q hq
      obtain ⟨q', rfl⟩ := hq i (Finset.mem_insert_self i S)
      rw [Finset.prod_insert hi]
      apply mul_dvd_mul_left _
      apply ih
      intro j hj
      exact (MvPolynomial.X_prime (i := j)).dvd_or_dvd
        (hq j (Finset.mem_insert_of_mem hj)) |>.resolve_left
          (fun h => hi ((MvPolynomial.X_dvd_X.mp h) ▸ hj))
  apply hprod
  intro i _
  exact (MvPolynomial.X_prime (i := i)).dvd_of_dvd_pow
    ((Finset.dvd_prod_of_mem (fun j => (X j : MvPolynomial s R))
      (Finset.mem_univ i)).trans hn)

private lemma specIdeal_support {A : Type} [CommRing A] (I : Ideal A) :
    ((Projective.IdealGlue.specIdeal (A := CommRingCat.of A) I).support :
      Set (Spec (CommRingCat.of A))) =
      PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← Projective.IdealGlue.ker_SpecQuotient, Scheme.Hom.support_ker]
  change closure (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker]
  exact (PrimeSpectrum.isClosed_zeroLocus _).closure_eq

private lemma comap_radical_open {X Y : Scheme} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [IsOpenImmersion g] :
    (I.comap g).radical = I.radical.comap g := by
  ext U : 2
  simp only [Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.comap_radical]

@[simp] theorem toricBoundary_on_chart (c : F.Cone) :
    F.toricBoundary.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {boundaryEquation (R := R) (s := s)}) := by
  let J := Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
    (Ideal.span {boundaryEquation (R := R) (s := s)})
  have hJ : J.radical = J := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    let e := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial s R))).symm.commRingCatIsoToRingEquiv
    have he : RingHom.ker e.toRingHom ≤
        Ideal.span {boundaryEquation (R := R) (s := s)} := by
      intro p hp
      have hp0 : p = 0 := e.injective (hp.trans (map_zero e).symm)
      simp [hp0]
    have h := (Ideal.map_radical_of_surjective e.surjective he).symm
    rw [boundaryIdeal_isRadical.radical] at h
    simpa [J, Projective.IdealGlue.specIdeal, e,
      Scheme.IdealSheafData.radical_ideal] using h
  have hs : (F.toricBoundary.comap (F.schemeGlueData.ι c)).support = J.support := by
    ext x
    rw [Scheme.IdealSheafData.support_comap]
    change F.schemeGlueData.ι c x ∈ F.toricBoundary.support ↔ x ∈ J.support
    change F.schemeGlueData.ι c x ∈ (F.toricBoundary.support :
      Set F.schemeGlueData.glued) ↔
        x ∈ (J.support : Set (Spec (CommRingCat.of (MvPolynomial s R))))
    rw [F.toricBoundary_support]
    change x ∉ (F.schemeGlueData.ι c ⁻¹ᵁ F.torusImmersion.opensRange) ↔
      x ∈ (J.support : Set (Spec (CommRingCat.of (MvPolynomial s R))))
    rw [F.torusImmersion_chart_preimage]
    dsimp only [J]
    rw [specIdeal_support]
    rw [PrimeSpectrum.zeroLocus_span]
    change (¬¬boundaryEquation (R := R) (s := s) ∈ x.asIdeal) ↔
      (∀ a ∈ ({boundaryEquation (R := R) (s := s)} : Set (MvPolynomial s R)),
        a ∈ x.asIdeal)
    simp
  have hr : F.toricBoundary.radical = F.toricBoundary := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact congrArg Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal _))
  change F.toricBoundary.comap (F.schemeGlueData.ι c) = J
  rw [← hJ, ← Scheme.IdealSheafData.vanishingIdeal_support, ← hs,
    Scheme.IdealSheafData.vanishingIdeal_support, comap_radical_open, hr]

private def actionSections {Y : Scheme} {A : Type} [CommRing A]
    (g : Y ⟶ Spec (CommRingCat.of A)) : A →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop).hom

private def actionMorphism {Y : Scheme} {A : Type} [CommRing A]
    (g : A →+* Γ(Y, ⊤)) : Y ⟶ Spec (CommRingCat.of A) :=
  Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g)

private lemma actionSections_injective {Y : Scheme} {A : Type} [CommRing A] :
    Function.Injective (actionSections (Y := Y) (A := A)) := by
  intro g h he
  apply ext_to_Spec
  exact ConcreteCategory.hom_injective he

@[simp] private lemma actionSections_actionMorphism {Y : Scheme} {A : Type} [CommRing A]
    (g : A →+* Γ(Y, ⊤)) : actionSections (actionMorphism g) = g := by
  simp [actionMorphism, actionSections, ← Category.assoc]

@[simp] private lemma actionSections_comp_spec {Y : Scheme} {A B : Type}
    [CommRing A] [CommRing B] (g : Y ⟶ Spec (CommRingCat.of B)) (h : A →+* B) :
    actionSections (g ≫ Spec.map (CommRingCat.ofHom h)) = (actionSections g).comp h := by
  simp only [actionSections, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_assoc]
  rfl

@[simp] private lemma actionSections_comp {Y Z : Scheme} {A : Type} [CommRing A]
    (g : Y ⟶ Z) (h : Z ⟶ Spec (CommRingCat.of A)) :
    actionSections (g ≫ h) = g.appTop.hom.comp (actionSections h) := by
  simp [actionSections, ← Category.assoc]

private def chartActionOn {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) : Y ⟶ F.schemeGlueData.U c :=
  actionMorphism (MvPolynomial.eval₂Hom ((actionSections x).comp C)
    (fun i => actionSections t (AddMonoidAlgebra.single (F.dualCharacter c i) 1) *
      actionSections x (X i)))

omit [IsDomain R] in
@[simp] private lemma chartActionOn_C {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) (r : R) :
    actionSections (F.chartActionOn t c x) (C r) = actionSections x (C r) := by
  simp [chartActionOn]

omit [IsDomain R] in
@[simp] private lemma chartActionOn_X {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) (i : s) :
    actionSections (F.chartActionOn t c x) (X i) =
      actionSections t (AddMonoidAlgebra.single (F.dualCharacter c i) 1) *
        actionSections x (X i) := by
  simp [chartActionOn]

omit [IsDomain R] in
@[reassoc] private lemma chartActionOn_comp {Y Z : Scheme} (g : Y ⟶ Z)
    (t : Z ⟶ F.toricTorus) (c : F.Cone) (x : Z ⟶ F.schemeGlueData.U c) :
    g ≫ F.chartActionOn t c x = F.chartActionOn (g ≫ t) c (g ≫ x) := by
  apply actionSections_injective
  apply MvPolynomial.ringHom_ext <;> intro i <;> simp

omit [DecidableEq s] in
private lemma laurentMonomial_mul_units {A : Type} [CommRing A]
    (a b : s → A) (e : s → ℤ) (ha : ∀ i, IsUnit (a i)) :
    laurentMonomial (fun i => a i * b i) e = laurentMonomial a e * laurentMonomial b e := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp only [mul_pow, Ring.inverse_mul (Or.inl (ha i)), mul_comm]

private lemma transitionPoint_action {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c d : F.Cone) (x : s → Γ(Y, ⊤)) (j : s) :
    F.transitionPoint c d
      (fun i => actionSections t (AddMonoidAlgebra.single (F.dualCharacter c i) 1) * x i) j =
      actionSections t (AddMonoidAlgebra.single (F.dualCharacter d j) 1) *
        F.transitionPoint c d x j := by
  have hu (i : s) :
      IsUnit (actionSections t (AddMonoidAlgebra.single (F.dualCharacter c i) 1)) :=
    (CHK.latticeUnit R (F.dualCharacter c i)).isUnit.map (actionSections t)
  rw [transitionPoint, laurentMonomial_mul_units _ _ _ hu]
  congr 1
  change F.transitionPoint c d
    (fun i => actionSections t (AddMonoidAlgebra.single (F.dualCharacter c i) 1)) j = _
  have hh := F.map_transitionPoint (actionSections t) c d
    (fun i => AddMonoidAlgebra.single (F.dualCharacter c i) (1 : R))
    (fun i _ => (CHK.latticeUnit R (F.dualCharacter c i)).isUnit) j
  rw [F.transitionPoint_chartToLaurent d c j] at hh
  exact hh.symm

private def chartActionOverlap {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c d : F.Cone) (x : Y ⟶ F.schemeGlueData.V (c, d)) :
    Y ⟶ F.schemeGlueData.V (c, d) :=
  actionMorphism (IsLocalization.Away.lift (F.overlapElement c d)
    (show IsUnit (actionSections (F.chartActionOn t c (x ≫ F.schemeGlueData.f c d))
      (F.overlapElement c d)) from by
      rw [overlapElement, map_prod]
      apply IsUnit.prod_iff.mpr
      intro i hi
      rw [F.chartActionOn_X]
      apply IsUnit.mul
      · exact (CHK.latticeUnit R (F.dualCharacter c i)).isUnit.map (actionSections t)
      · change IsUnit (actionSections
          (x ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial s R)
            (Localization.Away (F.overlapElement c d))))) (X i))
        rw [actionSections_comp_spec]
        exact (F.isUnit_overlapPoint c d i (Finset.mem_compl.mp hi)).map (actionSections x)))

omit [IsDomain R] in
@[reassoc (attr := simp)] private lemma chartActionOverlap_f {Y : Scheme}
    (t : Y ⟶ F.toricTorus) (c d : F.Cone) (x : Y ⟶ F.schemeGlueData.V (c, d)) :
    F.chartActionOverlap t c d x ≫ F.schemeGlueData.f c d =
      F.chartActionOn t c (x ≫ F.schemeGlueData.f c d) := by
  apply actionSections_injective
  change actionSections (_ ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _))) = _
  simp only [chartActionOverlap, actionSections_comp_spec, actionSections_actionMorphism]
  exact IsLocalization.Away.lift_comp _ _

@[reassoc] private lemma chartActionOverlap_t_f {Y : Scheme}
    (t : Y ⟶ F.toricTorus) (c d : F.Cone) (x : Y ⟶ F.schemeGlueData.V (c, d)) :
    F.chartActionOverlap t c d x ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c =
      F.chartActionOn t d (x ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) := by
  apply actionSections_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [F.chartActionOn_C]
    change actionSections (_ ≫ Spec.map (CommRingCat.ofHom
      (F.overlapEquiv c d).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)))
      (C r) = actionSections (x ≫ Spec.map (CommRingCat.ofHom
        (F.overlapEquiv c d).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _))) (C r)
    simp only [← Category.assoc, actionSections_comp_spec, RingHom.comp_apply]
    have hc := (F.overlapHom c d).commutes r
    simp only [IsScalarTower.algebraMap_apply R (MvPolynomial s R)
      (Localization.Away (F.overlapElement c d)),
      IsScalarTower.algebraMap_apply R (MvPolynomial s R)
      (Localization.Away (F.overlapElement d c)), MvPolynomial.algebraMap_eq] at hc
    change actionSections (F.chartActionOverlap t c d x)
      (F.overlapHom c d (algebraMap _ _ (C r))) =
        actionSections x (F.overlapHom c d (algebraMap _ _ (C r)))
    rw [hc]
    have h := congrArg (fun h => actionSections h (C r)) (F.chartActionOverlap_f t c d x)
    rw [F.chartActionOn_C] at h
    change actionSections (F.chartActionOverlap t c d x ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d))))) (C r) =
      actionSections (x ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial s R) (Localization.Away (F.overlapElement c d))))) (C r) at h
    simpa only [actionSections_comp_spec, RingHom.comp_apply] using h
  · intro j
    rw [F.chartActionOn_X]
    have ht (z : Y ⟶ F.schemeGlueData.V (c, d)) :
        actionSections (z ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c) (X j) =
          F.transitionPoint c d (fun i => actionSections
            (z ≫ F.schemeGlueData.f c d) (X i)) j := by
      change actionSections (z ≫ Spec.map (CommRingCat.ofHom (F.overlapEquiv c d).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ _))) (X j) = _
      simp only [← Category.assoc, actionSections_comp_spec, RingHom.comp_apply]
      change actionSections z (F.overlapHom c d (algebraMap _ _ (X j))) = _
      rw [F.overlapHom_X, F.map_transitionPoint (actionSections z) c d _
        (F.isUnit_overlapPoint c d)]
      change _ = F.transitionPoint c d (fun i => actionSections
        (z ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _))) (X i)) j
      rw [actionSections_comp_spec]
      rfl
    rw [ht, ht, F.chartActionOverlap_f]
    simp only [F.chartActionOn_X]
    exact F.transitionPoint_action t c d _ j

private lemma chartActionOn_glue {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c d : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) (y : Y ⟶ F.schemeGlueData.U d)
    (h : x ≫ F.schemeGlueData.ι c = y ≫ F.schemeGlueData.ι d) :
    F.chartActionOn t c x ≫ F.schemeGlueData.ι c =
      F.chartActionOn t d y ≫ F.schemeGlueData.ι d := by
  let z := pullback.lift x y h ≫ (F.schemeOverlapIso c d).inv
  have hx : z ≫ F.schemeGlueData.f c d = x := by
    dsimp only [z]
    rw [← F.schemeOverlapIso_fst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hy : z ≫ F.schemeGlueData.t c d ≫ F.schemeGlueData.f d c = y := by
    dsimp only [z]
    rw [← F.schemeOverlapIso_snd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  rw [← hx, ← hy, ← F.chartActionOverlap_f,
    ← F.chartActionOverlap_t_f]
  simp only [Category.assoc, F.schemeGlueData.glue_condition]

private def torusActionCover :
    (pullback F.torusBase F.schemeBase).OpenCover :=
  F.schemeGlueData.openCover.pullback₁ (pullback.snd F.torusBase F.schemeBase)

private def actionCoverMap (c : F.Cone) :
    F.torusActionCover.X c ⟶ F.schemeGlueData.glued :=
  F.chartActionOn (pullback.fst _ _ ≫ pullback.fst F.torusBase F.schemeBase)
    c (pullback.snd _ _) ≫ F.schemeGlueData.ι c

private lemma actionCoverMap_compatible (c d : F.Cone) :
    pullback.fst (F.torusActionCover.f c) (F.torusActionCover.f d) ≫ F.actionCoverMap c =
      pullback.snd _ _ ≫ F.actionCoverMap d := by
  dsimp only [actionCoverMap]
  rw [← Category.assoc, ← Category.assoc,
    F.chartActionOn_comp, F.chartActionOn_comp]
  have ht := congrArg (fun z => z ≫ pullback.fst F.torusBase F.schemeBase)
    (pullback.condition (f := F.torusActionCover.f c) (g := F.torusActionCover.f d))
  change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ pullback.fst F.torusBase F.schemeBase =
    (pullback.snd _ _ ≫ pullback.fst _ _) ≫ pullback.fst F.torusBase F.schemeBase at ht
  simp only [Category.assoc] at ht
  rw [ht]
  apply F.chartActionOn_glue
  have hx := congrArg (fun z => z ≫ pullback.snd F.torusBase F.schemeBase)
    (pullback.condition (f := F.torusActionCover.f c) (g := F.torusActionCover.f d))
  change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ pullback.snd F.torusBase F.schemeBase =
    (pullback.snd _ _ ≫ pullback.fst _ _) ≫ pullback.snd F.torusBase F.schemeBase at hx
  simp only [Category.assoc, pullback.condition] at hx
  convert hx using 1 <;> simp only [Category.assoc] <;> rfl

def torusAction : pullback F.torusBase F.schemeBase ⟶ F.schemeGlueData.glued :=
  F.torusActionCover.glueMorphisms F.actionCoverMap F.actionCoverMap_compatible

@[reassoc (attr := simp)] private lemma torusActionCover_fac (c : F.Cone) :
    F.torusActionCover.f c ≫ F.torusAction = F.actionCoverMap c :=
  F.torusActionCover.ι_glueMorphisms _ _ c

omit [IsDomain R] in
private lemma chartActionOn_base {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) :
    F.chartActionOn t c x ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial s R))) =
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))) := by
  apply actionSections_injective
  rw [actionSections_comp_spec, actionSections_comp_spec]
  ext r
  exact F.chartActionOn_C t c x r

@[reassoc (attr := simp)] theorem torusAction_comp_base :
    F.torusAction ≫ F.schemeBase = pullback.snd F.torusBase F.schemeBase ≫ F.schemeBase := by
  apply F.torusActionCover.hom_ext
  intro c
  rw [← Category.assoc, F.torusActionCover_fac]
  dsimp only [actionCoverMap]
  rw [Category.assoc, F.chart_schemeBase, F.chartActionOn_base]
  change pullback.snd _ _ ≫ _ = (pullback.fst _ _ ≫ pullback.snd _ _) ≫ F.schemeBase
  rw [pullback.condition]
  change _ = (pullback.snd _ _ ≫ F.schemeGlueData.ι c) ≫ F.schemeBase
  rw [Category.assoc, F.chart_schemeBase]

private lemma torusAction_chartOn {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c)
    (h : t ≫ F.torusBase = x ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial s R)))) :
    pullback.lift t (x ≫ F.schemeGlueData.ι c)
      (by rw [Category.assoc, F.chart_schemeBase]; exact h) ≫ F.torusAction =
      F.chartActionOn t c x ≫ F.schemeGlueData.ι c := by
  let g := pullback.lift t (x ≫ F.schemeGlueData.ι c)
    (by rw [Category.assoc, F.chart_schemeBase]; exact h)
  let k : Y ⟶ F.torusActionCover.X c := pullback.lift g x (by simp only [g, pullback.lift_snd]; rfl)
  have hk : k ≫ F.torusActionCover.f c = g := pullback.lift_fst _ _ _
  change g ≫ F.torusAction = _
  rw [← hk, Category.assoc, F.torusActionCover_fac]
  dsimp only [actionCoverMap]
  rw [← Category.assoc, F.chartActionOn_comp]
  simp only [k, g, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd]

@[reassoc] theorem originSection_fixed (c : F.Cone) :
    pullback.lift (𝟙 F.toricTorus) (F.torusBase ≫ F.originSection c)
      (by simp) ≫ F.torusAction = F.torusBase ≫ F.originSection c := by
  let x := F.torusBase ≫ Spec.map (CommRingCat.ofHom
    (constantCoeff : MvPolynomial s R →+* R))
  have hx : x ≫ F.schemeGlueData.ι c = F.torusBase ≫ F.originSection c := by
    simp only [x, originSection, Category.assoc]
  have hb : 𝟙 F.toricTorus ≫ F.torusBase = x ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial s R))) := by
    rw [← F.chart_schemeBase c, ← Category.assoc, hx]
    simp
  have hfixed : F.chartActionOn (𝟙 F.toricTorus) c x = x := by
    apply actionSections_injective
    apply MvPolynomial.ringHom_ext
    · intro r
      exact F.chartActionOn_C _ _ _ _
    · intro i
      rw [F.chartActionOn_X]
      have hz : actionSections x (X i) = 0 := by
        dsimp only [x]
        rw [actionSections_comp_spec]
        change actionSections F.torusBase (constantCoeff (X i)) = 0
        simp
      rw [hz, mul_zero]
  simpa only [hx, hfixed] using F.torusAction_chartOn (𝟙 _) c x hb

private def torusProductOn {Y : Scheme} (t u : Y ⟶ F.toricTorus) : Y ⟶ F.toricTorus :=
  actionMorphism (AddMonoidAlgebra.liftNCRingHom
    ((actionSections u).comp (algebraMap R (AddMonoidAlgebra R (s → ℤ))))
    (((actionSections t).toMonoidHom.comp (AddMonoidAlgebra.of R (s → ℤ))) *
      ((actionSections u).toMonoidHom.comp (AddMonoidAlgebra.of R (s → ℤ))))
    (fun _ _ => Commute.all _ _))

omit [IsDomain R] [DecidableEq s] in
@[simp] private lemma torusProductOn_single {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (w : s → ℤ) (r : R) :
    actionSections (F.torusProductOn t u) (AddMonoidAlgebra.single w r) =
      actionSections u (algebraMap R (AddMonoidAlgebra R (s → ℤ)) r) *
        (actionSections t (AddMonoidAlgebra.single w 1) *
          actionSections u (AddMonoidAlgebra.single w 1)) := by
  simp [torusProductOn, AddMonoidAlgebra.of_apply]

omit [IsDomain R] [DecidableEq s] in
@[reassoc] private lemma torusProductOn_comp {Y Z : Scheme} (g : Y ⟶ Z)
    (t u : Z ⟶ F.toricTorus) :
    g ≫ F.torusProductOn t u = F.torusProductOn (g ≫ t) (g ≫ u) := by
  apply actionSections_injective
  apply AddMonoidAlgebra.ringHom_ext <;> intro i <;> simp

def torusUnit : Spec (CommRingCat.of R) ⟶ F.toricTorus :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.liftNCRingHom (RingHom.id R)
    (1 : Multiplicative (s → ℤ) →* R) (fun _ _ => Commute.all _ _)))

omit [IsDomain R] [DecidableEq s] in
@[reassoc (attr := simp)] theorem torusUnit_comp_base :
    F.torusUnit ≫ F.torusBase = 𝟙 _ := by
  rw [torusUnit, torusBase, ← Spec.map_comp]
  apply Spec.map_eq_id.mpr
  apply CommRingCat.hom_ext
  ext r
  change (AddMonoidAlgebra.liftNCRingHom (RingHom.id R)
    (1 : Multiplicative (s → ℤ) →* R) (fun _ _ => Commute.all _ _))
    (AddMonoidAlgebra.single 0 r) = r
  simp

omit [IsDomain R] [DecidableEq s] in
private lemma torusUnit_single {Y : Scheme} (p : Y ⟶ Spec (CommRingCat.of R))
    (w : s → ℤ) (r : R) :
    actionSections (p ≫ F.torusUnit) (AddMonoidAlgebra.single w r) = actionSections p r := by
  rw [torusUnit, actionSections_comp_spec]
  simp

def torusMultiplication : pullback F.torusBase F.torusBase ⟶ F.toricTorus :=
  F.torusProductOn (pullback.fst _ _) (pullback.snd _ _)

omit [IsDomain R] [DecidableEq s] in
@[reassoc (attr := simp)] theorem torusMultiplication_comp_base :
    F.torusMultiplication ≫ F.torusBase =
      pullback.snd F.torusBase F.torusBase ≫ F.torusBase := by
  apply actionSections_injective
  change actionSections (F.torusMultiplication ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (AddMonoidAlgebra R (s → ℤ))))) =
    actionSections (pullback.snd F.torusBase F.torusBase ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (AddMonoidAlgebra R (s → ℤ)))))
  rw [actionSections_comp_spec, actionSections_comp_spec]
  ext r
  change actionSections F.torusMultiplication (AddMonoidAlgebra.single 0 r) = _
  simp only [torusMultiplication, F.torusProductOn_single, ← AddMonoidAlgebra.one_def,
    map_one, mul_one]
  rfl

omit [IsDomain R] [DecidableEq s] in
@[reassoc] private lemma torusMultiplication_lift {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (h : t ≫ F.torusBase = u ≫ F.torusBase) :
    pullback.lift t u h ≫ F.torusMultiplication = F.torusProductOn t u := by
  rw [torusMultiplication, F.torusProductOn_comp]
  simp only [pullback.lift_fst, pullback.lift_snd]

omit [IsDomain R] in
private lemma chartActionOn_product {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) :
    F.chartActionOn (F.torusProductOn t u) c x =
      F.chartActionOn t c (F.chartActionOn u c x) := by
  apply actionSections_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [F.chartActionOn_C]
  · intro i
    simp only [F.chartActionOn_X, F.torusProductOn_single, map_one, one_mul,
      mul_assoc]

omit [IsDomain R] in
private lemma chartActionOn_unit {Y : Scheme} (p : Y ⟶ Spec (CommRingCat.of R))
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c) :
    F.chartActionOn (p ≫ F.torusUnit) c x = x := by
  apply actionSections_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    exact F.chartActionOn_C _ _ _ _
  · intro i
    rw [F.chartActionOn_X, F.torusUnit_single, map_one, one_mul]

def torusMulOn {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (h : t ≫ F.torusBase = u ≫ F.torusBase) : Y ⟶ F.toricTorus :=
  pullback.lift t u h ≫ F.torusMultiplication

omit [IsDomain R] [DecidableEq s] in
@[reassoc (attr := simp)] theorem torusMulOn_comp_base {Y : Scheme}
    (t u : Y ⟶ F.toricTorus) (h : t ≫ F.torusBase = u ≫ F.torusBase) :
    F.torusMulOn t u h ≫ F.torusBase = u ≫ F.torusBase := by
  simp only [torusMulOn, Category.assoc, F.torusMultiplication_comp_base,
    pullback.lift_snd_assoc]

omit [IsDomain R] [DecidableEq s] in
@[reassoc] private lemma torusMulOn_comp {Y Z : Scheme} (g : Y ⟶ Z)
    (t u : Z ⟶ F.toricTorus) (h : t ≫ F.torusBase = u ≫ F.torusBase) :
    g ≫ F.torusMulOn t u h = F.torusMulOn (g ≫ t) (g ≫ u)
      (by simpa only [Category.assoc] using congrArg (fun z => g ≫ z) h) := by
  simp only [torusMulOn, F.torusMultiplication_lift, F.torusProductOn_comp]

omit [IsDomain R] [DecidableEq s] in
private lemma torusMulOn_eq_product {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (h : t ≫ F.torusBase = u ≫ F.torusBase) :
    F.torusMulOn t u h = F.torusProductOn t u := F.torusMultiplication_lift t u h

def torusActOn {Y : Scheme} (t : Y ⟶ F.toricTorus) (x : Y ⟶ F.schemeGlueData.glued)
    (h : t ≫ F.torusBase = x ≫ F.schemeBase) : Y ⟶ F.schemeGlueData.glued :=
  pullback.lift t x h ≫ F.torusAction

@[reassoc (attr := simp)] theorem torusActOn_comp_base {Y : Scheme}
    (t : Y ⟶ F.toricTorus) (x : Y ⟶ F.schemeGlueData.glued)
    (h : t ≫ F.torusBase = x ≫ F.schemeBase) :
    F.torusActOn t x h ≫ F.schemeBase = x ≫ F.schemeBase := by
  simp only [torusActOn, Category.assoc, F.torusAction_comp_base, pullback.lift_snd_assoc]

@[reassoc] private lemma torusActOn_comp {Y Z : Scheme} (g : Y ⟶ Z)
    (t : Z ⟶ F.toricTorus) (x : Z ⟶ F.schemeGlueData.glued)
    (h : t ≫ F.torusBase = x ≫ F.schemeBase) :
    g ≫ F.torusActOn t x h = F.torusActOn (g ≫ t) (g ≫ x)
      (by simpa only [Category.assoc] using congrArg (fun z => g ≫ z) h) := by
  unfold torusActOn
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

private lemma torusActOn_chart {Y : Scheme} (t : Y ⟶ F.toricTorus)
    (c : F.Cone) (x : Y ⟶ F.schemeGlueData.U c)
    (h : t ≫ F.torusBase = (x ≫ F.schemeGlueData.ι c) ≫ F.schemeBase) :
    F.torusActOn t (x ≫ F.schemeGlueData.ι c) h =
      F.chartActionOn t c x ≫ F.schemeGlueData.ι c :=
  F.torusAction_chartOn t c x (by simpa only [Category.assoc, F.chart_schemeBase] using h)

@[simp] theorem torusAction_one {Y : Scheme} (x : Y ⟶ F.schemeGlueData.glued) :
    F.torusActOn (x ≫ F.schemeBase ≫ F.torusUnit) x (by simp) = x := by
  let U : Y.OpenCover := F.schemeGlueData.openCover.pullback₁ x
  apply U.hom_ext
  intro c
  rw [F.torusActOn_comp]
  have hx : U.f c ≫ x = pullback.snd x (F.schemeGlueData.ι c) ≫ F.schemeGlueData.ι c := by
    exact pullback.condition
  simp only [hx, F.torusActOn_chart]
  simpa only [Category.assoc] using congrArg (fun z => z ≫ F.schemeGlueData.ι c)
    (F.chartActionOn_unit (U.f c ≫ x ≫ F.schemeBase) c (pullback.snd x (F.schemeGlueData.ι c)))

@[reassoc] theorem torusAction_mul {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (x : Y ⟶ F.schemeGlueData.glued)
    (ht : t ≫ F.torusBase = x ≫ F.schemeBase)
    (hu : u ≫ F.torusBase = x ≫ F.schemeBase) :
    F.torusActOn (F.torusMulOn t u (ht.trans hu.symm)) x
      (by rw [F.torusMulOn_comp_base]; exact hu) =
      F.torusActOn t (F.torusActOn u x hu)
        (by rw [F.torusActOn_comp_base]; exact ht) := by
  let U : Y.OpenCover := F.schemeGlueData.openCover.pullback₁ x
  apply U.hom_ext
  intro c
  have hx : U.f c ≫ x = pullback.snd x (F.schemeGlueData.ι c) ≫ F.schemeGlueData.ι c := by
    exact pullback.condition
  simp only [F.torusActOn_comp, hx, F.torusActOn_chart,
    F.torusMulOn_eq_product, F.torusProductOn_comp, F.chartActionOn_product]

open scoped TensorProduct

def torusChartCoaction (c : F.Cone) : MvPolynomial s R →ₐ[R]
    AddMonoidAlgebra R (s → ℤ) ⊗[R] MvPolynomial s R :=
  aeval (fun i => AddMonoidAlgebra.single (F.dualCharacter c i) 1 ⊗ₜ[R] X i)

omit [IsDomain R] in
@[simp] theorem torusChartCoaction_X (c : F.Cone) (i : s) :
    F.torusChartCoaction c (X i) =
      AddMonoidAlgebra.single (F.dualCharacter c i) 1 ⊗ₜ[R] X i := by
  simp [torusChartCoaction]

def torusChartAction (c : F.Cone) :
    pullback F.torusBase (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R)))) ⟶
      F.schemeGlueData.U c :=
  (pullbackSpecIso R (AddMonoidAlgebra R (s → ℤ)) (MvPolynomial s R)).hom ≫
    Spec.map (CommRingCat.ofHom (F.torusChartCoaction c).toRingHom)

@[simp] private lemma actionSections_spec {A B : Type} [CommRing A] [CommRing B]
    (h : A →+* B) :
    actionSections (Spec.map (CommRingCat.ofHom h)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp h := by
  simp [actionSections, ← Scheme.ΓSpecIso_inv_naturality]

omit [IsDomain R] in
private lemma torusChartAction_eq (c : F.Cone) :
    F.torusChartAction c = F.chartActionOn (pullback.fst _ _) c (pullback.snd _ _) := by
  apply (cancel_epi
    (pullbackSpecIso R (AddMonoidAlgebra R (s → ℤ)) (MvPolynomial s R)).inv).mp
  rw [torusChartAction, Iso.inv_hom_id_assoc, F.chartActionOn_comp]
  dsimp only [torusBase]
  rw [pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd]
  apply actionSections_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [F.chartActionOn_C]
    simp [torusChartCoaction]
    congr 1
    have hb : (algebraMap R (AddMonoidAlgebra R (s → ℤ)) r) ⊗ₜ[R]
        (1 : MvPolynomial s R) =
        (1 : AddMonoidAlgebra R (s → ℤ)) ⊗ₜ[R] (algebraMap R (MvPolynomial s R) r) := by
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul]
    simpa using hb
  · intro i
    rw [F.chartActionOn_X]
    simp [← map_mul, Algebra.TensorProduct.includeRight_apply]

@[reassoc] theorem torusAction_on_chart (c : F.Cone) :
    pullback.map F.torusBase
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))))
      F.torusBase F.schemeBase (𝟙 _) (F.schemeGlueData.ι c) (𝟙 _)
      (by simp) (by simp) ≫ F.torusAction =
      F.torusChartAction c ≫ F.schemeGlueData.ι c := by
  rw [F.torusChartAction_eq]
  have h := F.torusAction_chartOn (pullback.fst F.torusBase
    (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R))))) c
    (pullback.snd _ _) pullback.condition
  convert h using 2
  apply pullback.hom_ext <;> simp

omit [IsDomain R] [DecidableEq s] in
private lemma torusHom_ext {Y : Scheme} {t u : Y ⟶ F.toricTorus}
    (hbase : t ≫ F.torusBase = u ≫ F.torusBase)
    (hchar : ∀ w : s → ℤ, actionSections t (AddMonoidAlgebra.single w 1) =
      actionSections u (AddMonoidAlgebra.single w 1)) : t = u := by
  apply actionSections_injective
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    have h := congrArg (fun z => actionSections z r) hbase
    change actionSections (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))) r =
      actionSections (u ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))) r at h
    simpa only [actionSections_comp_spec, RingHom.comp_apply,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply] using h
  · exact hchar

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem torusMultiplication_one_left {Y : Scheme} (t : Y ⟶ F.toricTorus) :
    F.torusMulOn (t ≫ F.torusBase ≫ F.torusUnit) t (by simp) = t := by
  apply F.torusHom_ext
  · simp
  · intro w
    rw [F.torusMulOn_eq_product, F.torusProductOn_single]
    have h := F.torusUnit_single (t ≫ F.torusBase) w 1
    simp only [Category.assoc] at h
    simp only [map_one, one_mul, h]

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem torusMultiplication_one_right {Y : Scheme} (t : Y ⟶ F.toricTorus) :
    F.torusMulOn t (t ≫ F.torusBase ≫ F.torusUnit) (by simp) = t := by
  apply F.torusHom_ext
  · simp
  · intro w
    rw [F.torusMulOn_eq_product, F.torusProductOn_single]
    have h := F.torusUnit_single (t ≫ F.torusBase) w 1
    simp only [Category.assoc] at h
    simp only [map_one, one_mul, h, mul_one]

omit [IsDomain R] [DecidableEq s] in
@[reassoc] theorem torusMultiplication_assoc {Y : Scheme} (t u v : Y ⟶ F.toricTorus)
    (htu : t ≫ F.torusBase = u ≫ F.torusBase)
    (huv : u ≫ F.torusBase = v ≫ F.torusBase) :
    F.torusMulOn (F.torusMulOn t u htu) v
      (by rw [F.torusMulOn_comp_base]; exact huv) =
      F.torusMulOn t (F.torusMulOn u v huv)
        (by rw [F.torusMulOn_comp_base]; exact htu.trans huv) := by
  apply F.torusHom_ext
  · simp
  · intro w
    simp only [F.torusMulOn_eq_product, F.torusProductOn_single, map_one, one_mul, mul_assoc]

def torusInverse : F.toricTorus ⟶ F.toricTorus :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R
    (-AddMonoidHom.id (s → ℤ))).toRingHom)

omit [IsDomain R] [DecidableEq s] in
@[reassoc (attr := simp)] theorem torusInverse_comp_base :
    F.torusInverse ≫ F.torusBase = F.torusBase := by
  rw [torusInverse, torusBase, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (AddMonoidAlgebra.mapDomainAlgHom R R (-AddMonoidHom.id (s → ℤ))).comp_algebraMap

omit [IsDomain R] [DecidableEq s] in
private lemma torusInverse_single {Y : Scheme} (t : Y ⟶ F.toricTorus) (w : s → ℤ) :
    actionSections (t ≫ F.torusInverse) (AddMonoidAlgebra.single w 1) =
      actionSections t (AddMonoidAlgebra.single (-w) 1) := by
  rw [torusInverse, actionSections_comp_spec]
  simp

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem torusMultiplication_inv_right {Y : Scheme} (t : Y ⟶ F.toricTorus) :
    F.torusMulOn t (t ≫ F.torusInverse) (by simp) = t ≫ F.torusBase ≫ F.torusUnit := by
  apply F.torusHom_ext
  · simp
  · intro w
    rw [F.torusMulOn_eq_product, F.torusProductOn_single, F.torusInverse_single]
    have h := F.torusUnit_single (t ≫ F.torusBase) w 1
    simp only [Category.assoc] at h
    rw [h]
    simp only [map_one, one_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
      add_neg_cancel, ← AddMonoidAlgebra.one_def]

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem torusMultiplication_inv_left {Y : Scheme} (t : Y ⟶ F.toricTorus) :
    F.torusMulOn (t ≫ F.torusInverse) t (by simp) = t ≫ F.torusBase ≫ F.torusUnit := by
  apply F.torusHom_ext
  · simp
  · intro w
    rw [F.torusMulOn_eq_product, F.torusProductOn_single, F.torusInverse_single]
    have h := F.torusUnit_single (t ≫ F.torusBase) w 1
    simp only [Category.assoc] at h
    rw [h]
    simp only [map_one, one_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, ← AddMonoidAlgebra.one_def]

def torusMultiplicationCoaction (_F : SmoothFan f) : AddMonoidAlgebra R (s → ℤ) →ₐ[R]
    AddMonoidAlgebra R (s → ℤ) ⊗[R] AddMonoidAlgebra R (s → ℤ) :=
  AddMonoidAlgebra.lift R _ _
    (((Algebra.TensorProduct.includeLeft : AddMonoidAlgebra R (s → ℤ) →ₐ[R]
        AddMonoidAlgebra R (s → ℤ) ⊗[R] AddMonoidAlgebra R (s → ℤ)).toMonoidHom.comp
          (AddMonoidAlgebra.of R (s → ℤ))) *
      ((Algebra.TensorProduct.includeRight : AddMonoidAlgebra R (s → ℤ) →ₐ[R]
        AddMonoidAlgebra R (s → ℤ) ⊗[R] AddMonoidAlgebra R (s → ℤ)).toMonoidHom.comp
          (AddMonoidAlgebra.of R (s → ℤ))))

omit [IsDomain R] [DecidableEq s] in
@[simp] theorem torusMultiplicationCoaction_single (w : s → ℤ) :
    F.torusMultiplicationCoaction (AddMonoidAlgebra.single w 1) =
      AddMonoidAlgebra.single w 1 ⊗ₜ[R] AddMonoidAlgebra.single w 1 := by
  simp [torusMultiplicationCoaction, Algebra.TensorProduct.includeRight_apply]

omit [IsDomain R] [DecidableEq s] in
@[reassoc] theorem torusMultiplication_eq_spec :
    F.torusMultiplication =
      (pullbackSpecIso R (AddMonoidAlgebra R (s → ℤ)) (AddMonoidAlgebra R (s → ℤ))).hom ≫
        Spec.map (CommRingCat.ofHom F.torusMultiplicationCoaction.toRingHom) := by
  apply (cancel_epi
    (pullbackSpecIso R (AddMonoidAlgebra R (s → ℤ)) (AddMonoidAlgebra R (s → ℤ))).inv).mp
  rw [torusMultiplication, F.torusProductOn_comp, Iso.inv_hom_id_assoc]
  dsimp only [torusBase]
  rw [pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd]
  apply F.torusHom_ext
  · apply actionSections_injective
    change actionSections (F.torusProductOn _ _ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (AddMonoidAlgebra R (s → ℤ))))) =
      actionSections (Spec.map _ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap R (AddMonoidAlgebra R (s → ℤ)))))
    rw [actionSections_comp_spec, actionSections_comp_spec]
    ext r
    change actionSections (F.torusProductOn _ _) (AddMonoidAlgebra.single 0 r) = _
    simp only [F.torusProductOn_single, ← AddMonoidAlgebra.one_def, map_one, mul_one]
    simp only [actionSections_spec, RingHom.comp_apply]
    congr 1
    exact (Algebra.TensorProduct.includeRight : AddMonoidAlgebra R (s → ℤ) →ₐ[R]
      AddMonoidAlgebra R (s → ℤ) ⊗[R] AddMonoidAlgebra R (s → ℤ)).commutes r |>.trans
        (F.torusMultiplicationCoaction.commutes r).symm
  · intro w
    simp [F.torusProductOn_single, ← map_mul, Algebra.TensorProduct.includeRight_apply]

omit [IsDomain R] in
private lemma torusChart_sections {Y : Scheme} (u : Y ⟶ F.toricTorus)
    (c : F.Cone) (p : MvPolynomial s R) :
    actionSections (u ≫ F.torusChart c) p = actionSections u (F.chartToLaurent c p) := by
  rw [torusChart, actionSections_comp_spec]
  rfl

@[reassoc] theorem torusAction_on_torus {Y : Scheme} (t u : Y ⟶ F.toricTorus)
    (h : t ≫ F.torusBase = u ≫ F.torusBase) :
    F.torusActOn t (u ≫ F.torusImmersion) (by simpa using h) =
      F.torusMulOn t u h ≫ F.torusImmersion := by
  let c := F.torusAnchor
  simp only [F.torusImmersion_eq_chart c, ← Category.assoc]
  rw [F.torusActOn_chart]
  congr 1
  rw [F.torusMulOn_eq_product]
  apply actionSections_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [F.chartActionOn_C, F.torusChart_sections, F.torusChart_sections]
    simp [chartToLaurent, F.torusProductOn_single, ← AddMonoidAlgebra.one_def]
  · intro i
    rw [F.chartActionOn_X, F.torusChart_sections, F.torusChart_sections,
      F.chartToLaurent_X, F.torusProductOn_single]
    simp only [map_one, one_mul]

end Projective.ToricChart.SmoothFan
