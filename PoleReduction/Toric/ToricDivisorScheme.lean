import PoleReduction.Toric.ToricTorusAction
import PoleReduction.Toric.NewtonVertices
import PoleReduction.Toric.ToricFaceFibers
import PoleReduction.DifferentialForms.CommonResidue.SNCAdaptedAtlas
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.Ideal

/-!
The toric hypersurface closure is the kernel of its actual map into the fan scheme.
A nonzero constant coefficient makes the chart equation saturated under coordinate inversion.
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

def torusHypersurface (_F : SmoothFan f) : Scheme :=
  Spec (CommRingCat.of (AddMonoidAlgebra R (s → ℤ) ⧸ Ideal.span {f}))

def torusHypersurfaceι : F.torusHypersurface ⟶ F.toricTorus :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))

def toricClosureIdeal : F.schemeGlueData.glued.IdealSheafData :=
  (F.torusHypersurfaceι ≫ F.torusImmersion).ker

def toricDivisor : Scheme := F.toricClosureIdeal.subscheme

def toricDivisorι : F.toricDivisor ⟶ F.schemeGlueData.glued :=
  F.toricClosureIdeal.subschemeι

omit [IsDomain R] [DecidableEq s] in
private theorem equation_constantCoeff_ne_zero (c : F.Cone) :
    constantCoeff (F.equation c) ≠ 0 := by
  rw [equation, constantCoeff_chartPolynomial f (F.basis c) (F.vertex c) (F.vertex_le c)]
  exact Finsupp.mem_support_iff.mp (F.vertex_mem c)

omit [IsDomain R] [DecidableEq s] in
private theorem X_not_dvd_equation (c : F.Cone) (i : s) :
    ¬ (X i : MvPolynomial s R) ∣ F.equation c := by
  rintro ⟨q, hq⟩
  exact F.equation_constantCoeff_ne_zero c (by rw [hq, map_mul, constantCoeff_X, zero_mul])

omit [DecidableEq s] in
private theorem equation_dvd_coordinate_mul_iff (c : F.Cone) (i : s)
    (q : MvPolynomial s R) :
    F.equation c ∣ X i * q ↔ F.equation c ∣ q := by
  rw [MvPolynomial.dvd_X_mul_iff]
  simp [F.X_not_dvd_equation c i]

omit [DecidableEq s] in
private theorem equation_dvd_boundary_mul_iff (c : F.Cone) (q : MvPolynomial s R) :
    F.equation c ∣ boundaryEquation (R := R) (s := s) * q ↔ F.equation c ∣ q := by
  classical
  suffices ∀ I : Finset s, F.equation c ∣ (∏ i ∈ I, X i) * q ↔ F.equation c ∣ q by
    exact this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, F.equation_dvd_coordinate_mul_iff, ih]

omit [DecidableEq s] in
theorem equation_saturated (c : F.Cone) :
    Ideal.comap (algebraMap (MvPolynomial s R)
      (Localization.Away (boundaryEquation (R := R) (s := s))))
      (Ideal.map (algebraMap (MvPolynomial s R)
        (Localization.Away (boundaryEquation (R := R) (s := s))))
        (Ideal.span {F.equation c})) = Ideal.span {F.equation c} := by
  classical
  apply le_antisymm ?_ Ideal.le_comap_map
  intro q hq
  obtain ⟨a, ha, haq⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (boundaryEquation (R := R) (s := s))) _ _ q).mp hq
  obtain ⟨n, rfl⟩ := ha
  rw [Ideal.mem_span_singleton] at haq ⊢
  induction n with
  | zero => simpa using haq
  | succ n ih =>
    apply ih
    apply (F.equation_dvd_boundary_mul_iff c _).mp
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using haq

omit [DecidableEq s] in
theorem equation_regular (c : F.Cone) : IsRegular (F.equation c) :=
  IsRegular.of_ne_zero (F.equation_ne_zero c)

omit [DecidableEq s] in
omit [DecidableEq s] in
theorem equation_regular_on_principal (c : F.Cone) (g : MvPolynomial s R) :
    Function.Injective (fun q : Localization.Away g =>
      algebraMap (MvPolynomial s R) (Localization.Away g) (F.equation c) * q) :=
  equation_mul_injective g (F.equation c) (F.equation_ne_zero c)

private theorem chartToLaurent_comap_equation (c : F.Cone) :
    Ideal.comap (F.chartToLaurent c).toRingHom (Ideal.span {f}) =
      Ideal.span {F.equation c} := by
  let a := algebraMap (MvPolynomial s R)
    (Localization.Away (boundaryEquation (R := R) (s := s)))
  let e := (F.torusLocalizationEquiv c).toRingEquiv
  have hcomp : e.toRingHom.comp a = (F.chartToLaurent c).toRingHom := by
    apply RingHom.ext
    intro p
    exact F.torusLocalizationMap_algebraMap c p
  have hmap : Ideal.map e.toRingHom (Ideal.map a (Ideal.span {F.equation c})) =
      Ideal.span {f} := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    rw [hcomp]
    change Ideal.span {F.chartToLaurent c (F.equation c)} = _
    rw [F.chartToLaurent_equation]
    exact Ideal.span_singleton_mul_left_unit (CHK.latticeUnit R (-F.vertex c)).isUnit f
  rw [← hmap, ← hcomp, ← Ideal.comap_comap]
  have he : Ideal.comap e.toRingHom
      (Ideal.map e.toRingHom (Ideal.map a (Ideal.span {F.equation c}))) =
      Ideal.map a (Ideal.span {F.equation c}) := by
    rw [Ideal.comap_map_of_surjective e.toRingHom e.surjective]
    have hz : Ideal.comap e.toRingHom ⊥ = ⊥ := by
      ext q
      simp
    rw [hz, sup_bot_eq]
  rw [he]
  exact F.equation_saturated c

private instance : QuasiCompact (F.torusHypersurfaceι ≫ F.torusImmersion) := by
  let : IsAffine F.torusHypersurface := by
    dsimp [torusHypersurface]
    infer_instance
  exact quasiCompact_of_compactSpace _

@[simp] theorem toricClosureIdeal_on_chart (c : F.Cone) :
    F.toricClosureIdeal.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {F.equation c}) := by
  let g := F.torusHypersurfaceι ≫ F.torusChart c
  have H : IsPullback g (𝟙 F.torusHypersurface) (F.schemeGlueData.ι c)
      (F.torusHypersurfaceι ≫ F.torusImmersion) := by
    apply IsPullback.of_vert_isIso_mono
    constructor
    dsimp [g]
    simp only [Category.id_comp, Category.assoc, ← F.torusImmersion_eq_chart c]
  rw [toricClosureIdeal, Projective.IdealGlue.comap_ker_of_isPullback_open _ g _ _ H]
  dsimp [g, torusHypersurfaceι, torusChart]
  rw [← Spec.map_comp, Projective.IdealGlue.ker_SpecMap]
  congr 1
  rw [CommRingCat.hom_comp, ← RingHom.comap_ker]
  change Ideal.comap (F.chartToLaurent c).toRingHom
    (RingHom.ker (Ideal.Quotient.mk (Ideal.span {f}))) = _
  rw [Ideal.mk_ker]
  exact F.chartToLaurent_comap_equation c

private theorem specIdeal_top {A : Type} [CommRing A] :
    Projective.IdealGlue.specIdeal (A := CommRingCat.of A) ⊤ = ⊤ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [Projective.IdealGlue.specIdeal, Ideal.map_top]

theorem originNeighborhood_avoids_closure (c : F.Cone) :
    Set.range (F.originNeighborhoodι c) ∩ (F.toricClosureIdeal.support : Set _) = ∅ := by
  have he : F.toricClosureIdeal.comap (F.originNeighborhoodι c) = ⊤ := by
    rw [originNeighborhoodι, Scheme.IdealSheafData.comap_comp,
      F.toricClosureIdeal_on_chart, Projective.IdealGlue.comap_specIdeal,
      Ideal.map_span, Set.image_singleton]
    change Projective.IdealGlue.specIdeal (A := CommRingCat.of
      (Localization.Away (F.equation c)))
      (Ideal.span {algebraMap (MvPolynomial s R) (Localization.Away (F.equation c))
        (F.equation c)}) = ⊤
    rw [Ideal.span_singleton_eq_top.mpr (IsLocalization.Away.algebraMap_isUnit _),
      specIdeal_top]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨y, rfl⟩, hx⟩
  have hy : y ∈ (F.toricClosureIdeal.comap (F.originNeighborhoodι c)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hx
  rw [he, Scheme.IdealSheafData.support_top] at hy
  exact hy

theorem originSection_avoids_closure (c : F.Cone)
    (hvertices : ∀ v ∈ f.coeff.support,
      Toric.exponentPoint v ∈ (Toric.newtonPolytope f).extremePoints ℝ →
        IsUnit (f.coeff v)) :
    Set.range (F.originSection c) ∩ (F.toricClosureIdeal.support : Set _) = ∅ := by
  have hu := hvertices (F.vertex c) (F.vertex_mem c) (F.vertex_mem_extremePoints c)
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨y, rfl⟩, hx⟩
  have hy : F.originSection c y ∈
      Set.range (F.originNeighborhoodι c) ∩ (F.toricClosureIdeal.support : Set _) := by
    refine ⟨?_, hx⟩
    exact ⟨F.originInNeighborhood c hu y,
      congrArg (fun g => g y) (F.originInNeighborhood_comp_ι c hu)⟩
  rw [F.originNeighborhood_avoids_closure c] at hy
  exact hy

def toricCartier : {I : F.schemeGlueData.glued.IdealSheafData //
    I = F.toricClosureIdeal ∧ ∀ c,
      I.comap (F.schemeGlueData.ι c) =
        Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
          (Ideal.span {F.equation c}) ∧ IsRegular (F.equation c)} :=
  ⟨F.toricClosureIdeal, rfl, fun c => ⟨F.toricClosureIdeal_on_chart c, F.equation_regular c⟩⟩

theorem toricDivisor_cartier (c : F.Cone) :
    F.toricClosureIdeal.comap (F.schemeGlueData.ι c) =
      Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {F.equation c}) ∧ IsRegular (F.equation c) :=
  ⟨F.toricClosureIdeal_on_chart c, F.equation_regular c⟩

private def localizedPartial (g : MvPolynomial s R) (i : s) :
    KaehlerDifferential R (Localization.Away g) →ₗ[Localization.Away g]
      Localization.Away g :=
  (((KaehlerDifferential.mvPolynomialBasis R s).baseChange (Localization.Away g)).coord i).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial s R)
      (Localization.Away g)).symm.toLinearMap

omit [IsDomain R] [Fintype s] [DecidableEq s] in
private theorem localizedPartial_D (g q : MvPolynomial s R) (i : s) :
    localizedPartial g i
      (KaehlerDifferential.D R (Localization.Away g)
        (algebraMap (MvPolynomial s R) (Localization.Away g) q)) =
      algebraMap (MvPolynomial s R) (Localization.Away g) (pderiv i q) := by
  dsimp [localizedPartial, Module.Basis.coord]
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_apply]
  simp [Algebra.smul_def]

def divisorCoordinates (c : F.Cone) (J : Finset s) (g : MvPolynomial s R) :
    Fin (J.card + 1) → Localization.Away g :=
  Fin.cases (algebraMap (MvPolynomial s R) (Localization.Away g) (F.equation c))
    (fun i => algebraMap (MvPolynomial s R) (Localization.Away g) (X ((J.equivFin).symm i).val))

omit [IsDomain R] [DecidableEq s] in
set_option maxSynthPendingDepth 8 in
private theorem divisorCoordinates_formallySmooth (c : F.Cone) (J : Finset s)
    (g : MvPolynomial s R) (k : s) (hk : k ∉ J)
    (hu : IsUnit (algebraMap (MvPolynomial s R) (Localization.Away g)
      (pderiv k (F.equation c)))) :
    let : Algebra (MvPolynomial (Fin (J.card + 1)) R) (Localization.Away g) :=
      (aeval (F.divisorCoordinates c J g)).toRingHom.toAlgebra
    Algebra.FormallySmooth (MvPolynomial (Fin (J.card + 1)) R) (Localization.Away g) := by
  classical
  let P := Localization.Away g
  let d := fun i => algebraMap (MvPolynomial s R) P (pderiv i (F.equation c))
  let l := localizedPartial (R := R) (s := s) g
  let v : P := ↑(hu.unit⁻¹)
  let pi : KaehlerDifferential R P →ₗ[P] (Fin (J.card + 1) → P) :=
    LinearMap.pi (Fin.cases (v • l k)
      (fun i => l ((J.equivFin).symm i).val -
        (d ((J.equivFin).symm i).val * v) • l k))
  have hv : v * d k = 1 := hu.val_inv_mul
  have heq (i : s) : l i (KaehlerDifferential.D R P (algebraMap (MvPolynomial s R) P
      (F.equation c))) = d i := localizedPartial_D g (F.equation c) i
  have hX (i j : s) : l i (KaehlerDifferential.D R P
      (algebraMap (MvPolynomial s R) P (X j))) = if j = i then 1 else 0 := by
    rw [localizedPartial_D]
    by_cases h : j = i
    · subst j; simp
    · simp [pderiv_X_of_ne h, h]
  have : Algebra.FormallySmooth R P := Algebra.FormallySmooth.comp R (MvPolynomial s R) P
  apply Projective.CommonResidue.formallySmooth_eval_of_split_differentials
    (F.divisorCoordinates c J g) pi
  intro i
  ext j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change v * l k (KaehlerDifferential.D R P
        (algebraMap (MvPolynomial s R) P (F.equation c))) = 1
      rw [heq, hv]
    · change l ((J.equivFin).symm j).val (KaehlerDifferential.D R P
        (algebraMap (MvPolynomial s R) P (F.equation c))) -
        (d ((J.equivFin).symm j).val * v) * l k (KaehlerDifferential.D R P
          (algebraMap (MvPolynomial s R) P (F.equation c))) = 0
      rw [heq, heq, mul_assoc, hv, mul_one, sub_self]
  · have hik : ((J.equivFin).symm i).val ≠ k :=
      fun h => hk (h ▸ ((J.equivFin).symm i).property)
    refine Fin.cases ?_ (fun j => ?_) j
    · change v * l k (KaehlerDifferential.D R P
        (algebraMap (MvPolynomial s R) P (X ((J.equivFin).symm i).val))) = 0
      rw [hX, ite_eq_right (by exact hik), mul_zero]
    · have hij : ((J.equivFin).symm i).val = ((J.equivFin).symm j).val ↔ i = j := by
        rw [Subtype.val_inj, Equiv.apply_eq_iff_eq]
      simp only [Pi.single_apply]
      change l ((J.equivFin).symm j).val (KaehlerDifferential.D R P
          (algebraMap (MvPolynomial s R) P (X ((J.equivFin).symm i).val))) -
        (d ((J.equivFin).symm j).val * v) * l k (KaehlerDifferential.D R P
          (algebraMap (MvPolynomial s R) P (X ((J.equivFin).symm i).val))) =
        if j.succ = i.succ then 1 else 0
      rw [hX, hX]
      simp only [hik, ite_false, mul_zero, sub_zero, hij, Fin.succ_inj, eq_comm]

omit [IsDomain R] in
set_option maxSynthPendingDepth 8 in
theorem divisorCoordinates_smooth (c : F.Cone) (J : Finset s) (k : s) (hk : k ∉ J) :
    let g := coverElement (F.equation c) J (some k)
    let : Algebra (MvPolynomial (Fin (J.card + 1)) R) (Localization.Away g) :=
      (aeval (F.divisorCoordinates c J g)).toRingHom.toAlgebra
    Algebra.Smooth (MvPolynomial (Fin (J.card + 1)) R) (Localization.Away g) := by
  dsimp only
  let g := coverElement (F.equation c) J (some k)
  let P := Localization.Away g
  let A := MvPolynomial (Fin (J.card + 1)) R
  let : Algebra A P :=
    (aeval (F.divisorCoordinates c J g) : A →ₐ[R] P).toRingHom.toAlgebra
  let : SMul A P := Algebra.toSMul
  have : IsScalarTower R A P := IsScalarTower.of_algebraMap_eq (R := R) (S := A)
    (A := P) fun r => (aeval_C (F.divisorCoordinates c J g) r).symm
  have : Algebra.FinitePresentation (MvPolynomial s R) P :=
    IsLocalization.Away.finitePresentation g
  have : Algebra.FinitePresentation R P :=
    Algebra.FinitePresentation.trans R (MvPolynomial s R) P
  have : Algebra.FinitePresentation A P :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A P
  have : Algebra.FormallySmooth A P := F.divisorCoordinates_formallySmooth c J g k hk
    (isUnit_pderiv_coverElement_some (F.equation c) J k)
  exact Algebra.Smooth.mk

def divisorCoordinateMap (c : F.Cone) (J : Finset s) (k : s) :
    Spec (CommRingCat.of (Localization.Away (coverElement (F.equation c) J (some k)))) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin (J.card + 1)) R)) :=
  Spec.map (CommRingCat.ofHom
    (aeval (F.divisorCoordinates c J (coverElement (F.equation c) J (some k)))).toRingHom)

omit [IsDomain R] in
theorem divisorCoordinateMap_smooth (c : F.Cone) (J : Finset s) (k : s) (hk : k ∉ J) :
    Smooth (F.divisorCoordinateMap c J k) := by
  apply HasRingHomProperty.Spec_iff.mpr
  exact F.divisorCoordinates_smooth c J k hk

def boundaryAt (x : PrimeSpectrum (MvPolynomial s R)) : Finset s :=
  by classical exact Finset.univ.filter (fun i => X i ∈ x.asIdeal)

omit [IsDomain R] in
private theorem exists_derivative_neighborhood (hf : FaceNondegenerate f) (c : F.Cone)
    (x : PrimeSpectrum (MvPolynomial s R)) (hx : F.equation c ∈ x.asIdeal) :
    ∃ k, k ∉ boundaryAt x ∧
      coverElement (F.equation c) (boundaryAt x) (some k) ∉ x.asIdeal := by
  classical
  let A := MvPolynomial s R
  let L := AlgebraicClosure x.asIdeal.ResidueField
  let phi : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  have hphi : phi = aeval (fun i => phi (X i)) := MvPolynomial.aeval_unique phi
  have hz (q : A) : phi q = 0 ↔ q ∈ x.asIdeal := by
    change algebraMap A L q = 0 ↔ q ∈ x.asIdeal
    rw [IsScalarTower.algebraMap_apply A x.asIdeal.ResidueField L]
    rw [map_eq_zero]
    exact Ideal.algebraMap_residueField_eq_zero
  have he : aeval (fun i => phi (X i)) (F.equation c) = 0 := by
    rw [← hphi]
    exact (hz _).mpr hx
  obtain ⟨k, hk, hd⟩ := F.chartTransverse_equation hf c L (fun i => phi (X i)) he
  have hk' : X k ∉ x.asIdeal := fun h => hk ((hz _).mpr h)
  have hd' : pderiv k (F.equation c) ∉ x.asIdeal := by
    rw [← hphi] at hd
    exact fun h => hd ((hz _).mpr h)
  refine ⟨k, by simpa [boundaryAt] using hk', ?_⟩
  apply x.isPrime.mul_notMem ?_ hd'
  apply x.asIdeal.primeCompl.prod_mem
  intro i hi
  simpa [boundaryAt] using (Finset.mem_compl.mp hi)

private theorem specIdeal_support {A : Type} [CommRing A] (I : Ideal A) :
    ((Projective.IdealGlue.specIdeal (A := CommRingCat.of A) I).support :
      Set (Spec (CommRingCat.of A))) = PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [← Projective.IdealGlue.ker_SpecQuotient, Scheme.Hom.support_ker]
  change closure (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  exact (PrimeSpectrum.isClosed_zeroLocus _).closure_eq

theorem toricClosure_support_on_chart (c : F.Cone)
    (x : PrimeSpectrum (MvPolynomial s R)) :
    F.schemeGlueData.ι c x ∈ F.toricClosureIdeal.support ↔ F.equation c ∈ x.asIdeal := by
  calc
    _ ↔ x ∈ (F.toricClosureIdeal.comap (F.schemeGlueData.ι c)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    _ ↔ x ∈ ((Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
        (Ideal.span {F.equation c})).support : Set (Spec (CommRingCat.of (MvPolynomial s R)))) := by
      rw [F.toricClosureIdeal_on_chart]
      rfl
    _ ↔ _ := by
      rw [specIdeal_support, PrimeSpectrum.zeroLocus_span]
      change (∀ q ∈ ({F.equation c} : Set (MvPolynomial s R)), q ∈ x.asIdeal) ↔ _
      simp only [Set.mem_singleton_iff, forall_eq]

theorem toricDivisor_transverse [IsDiscreteValuationRing R]
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing R)))
    (hp : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField R)))
    (c : F.Cone) (x : PrimeSpectrum (MvPolynomial s R))
    (hx : F.schemeGlueData.ι c x ∈ F.toricClosureIdeal.support) :
    ∃ k, k ∉ boundaryAt x ∧
      x ∈ PrimeSpectrum.basicOpen
        (coverElement (F.equation c) (boundaryAt x) (some k)) ∧
      Smooth (F.divisorCoordinateMap c (boundaryAt x) k) := by
  obtain ⟨k, hk, hxk⟩ := F.exists_derivative_neighborhood
    (faceNondegenerate_of_geometricFibers f h0 hp) c x
    ((F.toricClosure_support_on_chart c x).mp hx)
  exact ⟨k, hk, hxk, F.divisorCoordinateMap_smooth c (boundaryAt x) k hk⟩

abbrev chartDivisorRing (c : F.Cone) := MvPolynomial s R ⧸ Ideal.span {F.equation c}

omit [IsDomain R] in
set_option maxSynthPendingDepth 8 in
private theorem localizedChartDivisor_smooth (c : F.Cone) (a : CoverIndex s) :
    let g := coverElement (F.equation c) a.val.1 a.val.2
    Algebra.Smooth R (Localization.Away g ⧸
      Ideal.map (algebraMap (MvPolynomial s R) (Localization.Away g))
        (Ideal.span {F.equation c})) := by
  let g := coverElement (F.equation c) a.val.1 a.val.2
  let P := Localization.Away g
  let Q := P ⧸ Ideal.map (algebraMap (MvPolynomial s R) P) (Ideal.span {F.equation c})
  have : Algebra.FinitePresentation (MvPolynomial s R) P :=
    IsLocalization.Away.finitePresentation g
  have : Algebra.FinitePresentation R P :=
    Algebra.FinitePresentation.trans R (MvPolynomial s R) P
  have : Algebra.FinitePresentation R Q :=
    Algebra.FinitePresentation.quotient
      (by rw [Ideal.map_span, Set.image_singleton]; exact Submodule.fg_span_singleton _)
  have : Algebra.FormallySmooth R Q := by
    obtain ⟨⟨J, o⟩, ha⟩ := a
    cases o with
    | none =>
      have htop : Ideal.map (algebraMap (MvPolynomial s R) P)
          (Ideal.span {F.equation c}) = ⊤ := by
        rw [Ideal.map_span, Set.image_singleton]
        exact Ideal.span_singleton_eq_top.mpr (isUnit_coverElement_none (F.equation c) J)
      have : Subsingleton Q := Ideal.Quotient.subsingleton_iff.mpr htop
      infer_instance
    | some k =>
      let := boundaryAlgebra (∅ : Finset s) g
      have := boundaryAlgebra_isScalarTower (∅ : Finset s) g
      have : Algebra.FormallySmooth (MvPolynomial (∅ : Finset s) R) Q := by
        dsimp [Q]
        rw [Ideal.map_span, Set.image_singleton]
        exact formallySmooth_quotient_of_isUnit_pderiv (∅ : Finset s) g (F.equation c) k
          (Finset.notMem_empty k) (isUnit_pderiv_coverElement_some (F.equation c) J k)
      exact Algebra.FormallySmooth.comp R (MvPolynomial (∅ : Finset s) R) Q
  exact Algebra.Smooth.mk

omit [IsDomain R] [DecidableEq s] in
set_option maxSynthPendingDepth 8 in
private theorem chartDivisorRing_smooth_of_faceNondegenerate (hf : FaceNondegenerate f)
    (c : F.Cone) : Algebra.Smooth R (F.chartDivisorRing c) := by
  classical
  let A := MvPolynomial s R
  let I : Ideal A := Ideal.span {F.equation c}
  let B := A ⧸ I
  let q : A →+* B := Ideal.Quotient.mk I
  let g : CoverIndex s → A := fun a => coverElement (F.equation c) a.val.1 a.val.2
  have hg : Ideal.span (Set.range (fun a => q (g a))) = ⊤ := by
    rw [show Set.range (fun a => q (g a)) = q '' Set.range g from
      Set.range_comp q g, ← Ideal.map_span]
    rw [show Ideal.span (Set.range g) = ⊤ from
      span_coverElement_eq_top _ (F.chartTransverse_equation hf c), Ideal.map_top]
  apply RingHom.smooth_algebraMap.mp
  apply RingHom.Smooth.ofLocalizationSpanTarget.ofIsLocalization
    RingHom.Smooth.respectsIso (algebraMap R B) (Set.range (fun a => q (g a))) hg
  rintro ⟨z, a, rfl⟩
  let P := Localization.Away (g a)
  let Q := P ⧸ I.map (algebraMap A P)
  let : Algebra B Q := Ideal.Quotient.algebraQuotientOfLEComap
    (show I ≤ Ideal.comap (algebraMap A P) (I.map (algebraMap A P)) from Ideal.le_comap_map)
  have : IsScalarTower R B Q := IsScalarTower.of_algebraMap_eq fun r => rfl
  have : IsLocalization.Away (q (g a)) Q :=
    LocalParameterLocalization.quotient_isLocalization A P (g a) I
  have : Algebra.Smooth R Q := F.localizedChartDivisor_smooth c a
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← IsScalarTower.algebraMap_eq R B Q, RingHom.smooth_algebraMap]
  infer_instance

omit [DecidableEq s] in
theorem chartDivisorRing_smooth [IsDiscreteValuationRing R]
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing R)))
    (hp : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField R))) (c : F.Cone) :
    Algebra.Smooth R (F.chartDivisorRing c) :=
  F.chartDivisorRing_smooth_of_faceNondegenerate (faceNondegenerate_of_geometricFibers f h0 hp) c

omit [IsDomain R] [DecidableEq s] in
private theorem chartSubscheme_smooth (hf : FaceNondegenerate f) (c : F.Cone) :
    Smooth ((Projective.IdealGlue.specIdeal (A := CommRingCat.of (MvPolynomial s R))
      (Ideal.span {F.equation c})).subschemeι ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial s R)))) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {F.equation c})))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← Projective.IdealGlue.ker_SpecQuotient]
  apply (MorphismProperty.cancel_left_of_respectsIso (@Smooth) q.toImage _).mp
  rw [← Category.assoc]
  change Smooth ((q.toImage ≫ q.imageι) ≫ _)
  rw [q.toImage_imageι]
  dsimp [q]
  rw [← Spec.map_comp]
  apply HasRingHomProperty.Spec_iff.mpr
  change RingHom.Smooth (algebraMap R (F.chartDivisorRing c))
  rw [RingHom.smooth_algebraMap]
  exact F.chartDivisorRing_smooth_of_faceNondegenerate hf c

theorem toricDivisor_smooth [IsDiscreteValuationRing R]
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing R)))
    (hp : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField R))) :
    Smooth (F.toricDivisorι ≫ F.schemeBase) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover
    (F.schemeGlueData.openCover.pullback₂ F.toricDivisorι)).mpr
  intro c
  change F.Cone at c
  change Smooth (pullback.snd (F.schemeGlueData.ι c) F.toricDivisorι ≫
    (F.toricDivisorι ≫ F.schemeBase))
  apply (MorphismProperty.cancel_left_of_respectsIso (@Smooth)
    (F.toricClosureIdeal.comapIso (F.schemeGlueData.ι c)).hom _).mp
  rw [← pullback.condition_assoc]
  change Smooth ((F.toricClosureIdeal.comapIso (F.schemeGlueData.ι c)).hom ≫
    pullback.fst (F.schemeGlueData.ι c) F.toricClosureIdeal.subschemeι ≫
    F.schemeGlueData.ι c ≫ F.schemeBase)
  rw [Scheme.IdealSheafData.comapIso_hom_fst_assoc, F.chart_schemeBase]
  rw [F.toricClosureIdeal_on_chart]
  exact F.chartSubscheme_smooth (faceNondegenerate_of_geometricFibers f h0 hp) c

theorem toricDivisor_flat [IsDiscreteValuationRing R]
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing R)))
    (hp : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField R))) :
    Flat (F.toricDivisorι ≫ F.schemeBase) := by
  have := F.toricDivisor_smooth h0 hp
  infer_instance

omit [DecidableEq s] in
theorem chartDivisorRing_no_vertical_torsion [IsDiscreteValuationRing R]
    (h0 : FaceNondegenerateOver f (AlgebraicClosure (FractionRing R)))
    (hp : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField R))) (c : F.Cone) :
    Module.IsTorsionFree R (F.chartDivisorRing c) := by
  have := F.chartDivisorRing_smooth h0 hp c
  infer_instance

def divisorFiberBoundaryMap (c : F.Cone) (J : Finset s) (k : s) :
    Spec (CommRingCat.of (Localization.Away (coverElement (F.equation c) J (some k)) ⧸
      Ideal.span {algebraMap (MvPolynomial s R)
        (Localization.Away (coverElement (F.equation c) J (some k))) (F.equation c)})) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin J.card) R)) :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp
    (CommonResidue.evalTwoHom (algebraMap R _)
      (fun i => algebraMap (MvPolynomial s R) _ (X ((J.equivFin).symm i).val)))))

omit [IsDomain R] in
theorem divisorFiberBoundaryMap_smooth (c : F.Cone) (J : Finset s) (k : s) (hk : k ∉ J) :
    Smooth (F.divisorFiberBoundaryMap c J k) := by
  let g := coverElement (F.equation c) J (some k)
  let P := Localization.Away g
  let t := algebraMap (MvPolynomial s R) P (F.equation c)
  let y : Fin J.card → P := fun i =>
    algebraMap (MvPolynomial s R) P (X ((J.equivFin).symm i).val)
  have he : CommonResidue.evalTwoHom (algebraMap R P) (Fin.cases t y) =
      (aeval (F.divisorCoordinates c J g)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change CommonResidue.evalTwoHom (algebraMap R P) (Fin.cases t y) (C r) =
        aeval (F.divisorCoordinates c J g) (C r)
      simp only [CommonResidue.evalTwoHom, RingHom.comp_apply, map_C, eval_C, aeval_C]
      rfl
    · intro i
      change CommonResidue.evalTwoHom (algebraMap R P) (Fin.cases t y) (X i) =
        aeval (F.divisorCoordinates c J g) (X i)
      simp only [CommonResidue.evalTwoHom, RingHom.comp_apply, map_X, eval_X, aeval_X]
      rfl
  have hs : CommonResidue.SmoothMap
      (CommonResidue.evalTwoHom (algebraMap R P) (Fin.cases t y)) := by
    rw [he]
    exact F.divisorCoordinates_smooth c J k hk
  apply HasRingHomProperty.Spec_iff.mpr
  exact (CommonResidue.smoothMap_boundary_and_transverse_of_augmented
    (algebraMap R P) y t hs).2

end Projective.ToricChart.SmoothFan
