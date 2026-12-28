import PoleReduction.DifferentialForms.CommonResidue.RelativeStrictSNCPair
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Smooth strict SNC strata give independent divisor differentials.
Extending their equations to etale coordinates constructs the pointwise labelled witness,
including the transverse equation on its support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

local infixr:35 " AND " => And

namespace Projective.CommonResidue.GeometricSNC

variable {R : Type} [CommRing R] {n : Nat} (G : RelativeStrictSNCPair R n)

private theorem regular_generator_restrict {X : Scheme} (I : X.IdealSheafData)
    {U V : X.affineOpens} (hVU : V.val <= U.val) (t : AffineSections X U)
    (ht : I.ideal U = Ideal.span {t})
    (hreg : Function.Injective (fun a : AffineSections X U => t * a)) :
    I.ideal V = Ideal.span {(X.presheaf.map (homOfLE hVU).op).hom t} AND
      Function.Injective (fun a : AffineSections X V =>
        (X.presheaf.map (homOfLE hVU).op).hom t * a) := by
  let phi := (X.presheaf.map (homOfLE hVU).op).hom
  have he : RingHom.Etale phi := by
    have h := Scheme.Hom.etale_appLE (f := CategoryStruct.id X) U.property V.property hVU
    change RingHom.Etale phi at h
    exact h
  let := phi.toAlgebra
  have : Algebra.Etale (AffineSections X U) (AffineSections X V) := he
  refine And.intro ?_ ?_
  next =>
    rw [<- I.map_ideal hVU, ht, Ideal.map_span, Set.image_singleton]
    rfl
  next =>
    have h : IsSMulRegular (AffineSections X U) t := hreg
    exact IsSMulRegular.of_flat (S := AffineSections X V) h

private theorem cartier_equation_at {X : Scheme} (I : X.IdealSheafData)
    (hI : CartierIdeal X I) (x : X) :
    exists U : X.affineOpens, Membership.mem U.val x AND
      exists t : AffineSections X U, I.ideal U = Ideal.span {t} AND
        Function.Injective (fun a : AffineSections X U => t * a) AND
        (Not (Membership.mem I.support x) -> t = 1) := by
  classical
  let U := (hI x).choose
  have hx := (hI x).choose_spec.1
  let t : AffineSections X U := (hI x).choose_spec.2.choose
  have ht := (hI x).choose_spec.2.choose_spec.1
  have hreg := (hI x).choose_spec.2.choose_spec.2
  by_cases h : Membership.mem I.support x
  next =>
    exact Exists.intro U (And.intro hx (Exists.intro t
      (And.intro ht (And.intro hreg (fun hn => False.elim (hn h))))))
  next =>
    have hxt : Membership.mem (X.basicOpen t) x := by
      rw [I.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span,
        Scheme.zeroLocus_singleton] at h
      exact Classical.not_not.mp h
    refine Exists.intro (X.affineBasicOpen t) (And.intro hxt
      (Exists.intro 1 (And.intro ?_ (And.intro ?_ (fun _ => rfl)))))
    next =>
      rw [<- I.map_ideal_basicOpen, ht, Ideal.map_span, Set.image_singleton]
      let : Algebra (AffineSections X U) (AffineSections X (X.affineBasicOpen t)) :=
        (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom.toAlgebra
      have : IsLocalization.Away t (AffineSections X (X.affineBasicOpen t)) :=
        U.property.isLocalization_basicOpen t
      have hu := IsLocalization.Away.algebraMap_isUnit
        (S := AffineSections X (X.affineBasicOpen t)) t
      change Ideal.span {algebraMap (AffineSections X U)
        (AffineSections X (X.affineBasicOpen t)) t} = Ideal.span {1}
      rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.span_singleton_one]
    next => intro a b h; simpa only [one_mul] using h

theorem RelativeStrictSNCPair.exists_simultaneous_equations (x : G.X) :
    exists U : G.X.affineOpens, Membership.mem U.val x AND
      exists y : G.J -> AffineSections G.X U, exists t : AffineSections G.X U,
        (forall j, (G.boundary j).ideal U = Ideal.span {y j} AND
          Function.Injective (fun a : AffineSections G.X U => y j * a)) AND
        G.transverse.ideal U = Ideal.span {t} AND
        Function.Injective (fun a : AffineSections G.X U => t * a) AND
        (forall j, Not (Membership.mem (G.boundary j).support x) -> y j = 1) AND
        (Not (Membership.mem G.transverse.support x) -> t = 1) := by
  classical
  let I : Option G.J -> G.X.IdealSheafData := fun j =>
    match j with
    | none => G.transverse
    | some j => G.boundary j
  have hI (j : Option G.J) : CartierIdeal G.X (I j) := by
    cases j with
    | none => exact G.transverseCartier
    | some j => exact G.boundaryCartier j
  choose U hx t ht hreg hunit using fun j => cartier_equation_at (I j) (hI j) x
  let V : G.X.affineOpens := Subtype.mk (iInf fun j => (U j).val)
    (IsAffineOpen.iInf fun j => (U j).property)
  have hVU (j : Option G.J) : V.val <= (U j).val := iInf_le _ j
  let a (j : Option G.J) : AffineSections G.X V :=
    (G.X.presheaf.map (homOfLE (hVU j)).op).hom (t j)
  have ha (j : Option G.J) := regular_generator_restrict (I j) (hVU j) (t j) (ht j) (hreg j)
  refine Exists.intro V (And.intro ?_ (Exists.intro (fun j => a (some j))
    (Exists.intro (a none) (And.intro (fun j => ha (some j))
      (And.intro (ha none).1 (And.intro (ha none).2 (And.intro ?_ ?_)))))))
  next =>
    change Membership.mem ((iInf fun j => (U j).val : G.X.Opens) : Set G.X) x
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  next => intro j hj; dsimp [a]; rw [hunit (some j) hj, map_one]
  next => intro hD; dsimp [a]; rw [hunit none hD, map_one]

theorem RelativeStrictSNCPair.smooth_baseOn (U : G.X.affineOpens) :
    SmoothMap (baseOn (beta G) U) := by
  have : Smooth G.toBase := SmoothOfRelativeDimension.smooth n G.toBase
  have hs := G.toBase.smooth_appLE
    (isAffineOpen_top (Spec (CommRingCat.of R))) U.property
    (show U.val <= ((TopologicalSpace.Opens.map G.toBase.base).obj Top.top) from le_top)
  let rho := Projective.GeometricCohomology.baseScalarMap
    (CategoryStruct.id (Spec (CommRingCat.of R)))
  have he : RingHom.Smooth rho := by
    apply RingHom.Smooth.of_bijective
    dsimp [rho, Projective.GeometricCohomology.baseScalarMap]
    exact ConcreteCategory.bijective_of_isIso _
  have h := RingHom.Smooth.comp he hs
  change SmoothMap (baseOn (beta G) U) at h
  exact h

private theorem mem_support_finset_sup {X : Scheme} {J : Type}
    (D : J -> X.IdealSheafData) (s : Finset J) (x : X)
    (hx : forall j, Membership.mem s j -> Membership.mem (D j).support x) :
    Membership.mem (s.sup D).support x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, Scheme.IdealSheafData.support_bot]; trivial
  | @insert j s _ ih =>
    simp only [Finset.sup_insert, Scheme.IdealSheafData.support_sup]
    exact And.intro (hx j (Finset.mem_insert_self _ _))
      (ih (fun k hk => hx k (Finset.mem_insert_of_mem hk)))

theorem RelativeStrictSNCPair.boundaryStrata_at (s : Finset G.J) (x : G.X)
    (hx : forall j, Membership.mem s j -> Membership.mem (G.boundary j).support x) :
    s.card <= n AND SmoothOfRelativeDimension (n - s.card)
      (CategoryStruct.comp (closedInclusion (s.sup G.boundary)) G.toBase) := by
  have hs := mem_support_finset_sup G.boundary s x hx
  rcases G.boundaryStrata s with h | h
  next => exact h
  next =>
    exact False.elim (h.false (Subtype.mk x hs))

theorem RelativeStrictSNCPair.transverseStrata_at (s : Finset G.J) (x : G.X)
    (hx : forall j, Membership.mem s j -> Membership.mem (G.boundary j).support x)
    (hD : Membership.mem G.transverse.support x) :
    s.card + 1 <= n AND SmoothOfRelativeDimension (n - (s.card + 1))
      (CategoryStruct.comp (closedInclusion (Max.max (s.sup G.boundary) G.transverse))
        G.toBase) := by
  have hs := mem_support_finset_sup G.boundary s x hx
  have hmem : Membership.mem (Max.max (s.sup G.boundary) G.transverse).support x := by
    rw [Scheme.IdealSheafData.support_sup]
    exact And.intro hs hD
  rcases G.transverseStrata s with h | h
  next => exact h
  next =>
    exact False.elim (h.false (Subtype.mk x hmem))

local infixr:30 " OR " => Or

private abbrev Fibre {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (k : Type) [Field k] [Algebra B k] :=
  TensorProduct B k (KaehlerDifferential R B)

private def fibreD {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (k : Type) [Field k] [Algebra B k] (a : B) : Fibre (R := R) (B := B) k :=
  TensorProduct.tmul B (1 : k) (KaehlerDifferential.D R B a)

private theorem independent_of_exact_dimensions
    {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V]
    {r n : Nat} (a : Fin r -> V) (f : LinearMap (RingHom.id k) V W)
    (hf : Function.Surjective f)
    (hex : f.ker = Submodule.span k (Set.range a))
    (hV : Module.finrank k V = n)
    (hW : Module.finrank k W + r = n) : LinearIndependent k a := by
  apply (linearIndependent_iff_card_eq_finrank_span).mpr
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, hex, hV] at h
  change Fintype.card (Fin r) = Module.finrank k (Submodule.span k (Set.range a))
  simp only [Fintype.card_fin]
  omega

private theorem fibre_finrank_standardSmooth
    {R B k : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Field k] [Algebra B k] (n : Nat)
    [Algebra.IsStandardSmoothOfRelativeDimension n R B] :
    Module.finrank k (Fibre (R := R) (B := B) k) = n := by
  have : Nontrivial B := (algebraMap B k).domain_nontrivial
  have : Algebra.IsStandardSmooth R B :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  apply Nat.cast_injective (R := Cardinal)
  rw [Module.finrank_eq_rank]
  change Module.rank k (TensorProduct B k (KaehlerDifferential R B)) = _
  rw [Module.rank_baseChange,
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n]
  simp


private theorem fibre_finrank_locally_standardSmooth
    {R B k : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Field k] [Algebra B k] [Algebra.EssFiniteType R B] (n : Nat)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap R B)) :
    Module.finrank k (Fibre (R := R) (B := B) k) = n := by
  classical
  let s := h.choose
  have hs := h.choose_spec.1
  have ht := h.choose_spec.2
  have hex : exists f, Membership.mem s f AND Not (algebraMap B k f = 0) := by
    by_contra! hn
    have hh : Ideal.span s <= RingHom.ker (algebraMap B k) := by
      apply Ideal.span_le.mpr
      intro f hf
      exact hn f hf
    rw [hs] at hh
    have hone := hh (show Membership.mem (Top.top : Ideal B) 1 from trivial)
    have : (1 : k) = 0 := by simpa only [RingHom.mem_ker, map_one] using hone
    exact one_ne_zero this
  let f := hex.choose
  have hf := hex.choose_spec.1
  have hfk := hex.choose_spec.2
  let C := Localization.Away f
  let phi : RingHom C k := IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr hfk)
  let : Algebra C k := phi.toAlgebra
  have : IsScalarTower B C k := IsScalarTower.of_algebraMap_eq' (by
    ext b
    exact (IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr hfk) b).symm)
  have hC : Algebra.IsStandardSmoothOfRelativeDimension n R C := by
    have hh := ht f hf
    change RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap B C).comp (algebraMap R B)) at hh
    rw [<- IsScalarTower.algebraMap_eq R B C] at hh
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp hh
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B C
  let E := (TensorProduct.AlgebraTensorModule.cancelBaseChange B C k k
    (KaehlerDifferential R B)).symm.trans (LinearEquiv.baseChange C k _ _ e)
  exact E.finrank_eq.trans (fibre_finrank_standardSmooth (R := R) (B := C) (k := k) n)

private theorem locally_standardSmooth_baseOn
    {R : Type} [CommRing R] {X : Scheme}
    (f : Quiver.Hom X (Spec (CommRingCat.of R))) (n : Nat)
    [SmoothOfRelativeDimension n f] (U : X.affineOpens) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (baseOn (Projective.GeometricCohomology.baseScalarMap f) U) := by
  have hs := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f
    (inferInstance : SmoothOfRelativeDimension n f)
    (Subtype.mk Top.top (isAffineOpen_top (Spec (CommRingCat.of R)))) U
    (show U.val <= ((TopologicalSpace.Opens.map f.base).obj Top.top) from le_top)
  let rho := Projective.GeometricCohomology.baseScalarMap
    (CategoryStruct.id (Spec (CommRingCat.of R)))
  have hrho : Function.Bijective rho := by
    dsimp [rho, Projective.GeometricCohomology.baseScalarMap]
    exact ConcreteCategory.bijective_of_isIso _
  let e := RingEquiv.ofBijective rho hrho
  have h := (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))).right _ e hs
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
    (baseOn (Projective.GeometricCohomology.baseScalarMap f) U) at h
  exact h

private theorem ker_mapBaseChange_eq_span
    {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    {r : Nat} (a : Fin r -> B)
    (hsur : Function.Surjective (algebraMap B C))
    (hgen : RingHom.ker (algebraMap B C) = Ideal.span (Set.range a)) :
    (KaehlerDifferential.mapBaseChange R B C).ker =
      Submodule.span C (Set.range (fun i => TensorProduct.tmul B (1 : C)
        (KaehlerDifferential.D R B (a i)))) := by
  classical
  let v (b : B) := TensorProduct.tmul B (1 : C) (KaehlerDifferential.D R B b)
  let N := Submodule.span C (Set.range (fun i => v (a i)))
  have hmem (b : B) (hb : Membership.mem (RingHom.ker (algebraMap B C)) b) :
      Membership.mem N (v b) := by
    rw [hgen] at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      have hi := hb.choose_spec
      rw [<- hi]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => simp [v]
    | add b c _ _ ihb ihc =>
      simpa only [v, map_add, TensorProduct.tmul_add] using N.add_mem ihb ihc
    | smul c b hb ih =>
      have hz : algebraMap B C b = 0 := by
        apply RingHom.mem_ker.mp
        rwa [hgen]
      change Membership.mem N (v (c * b))
      have hv : v (c * b) = HSMul.hSMul (algebraMap B C c) (v b) := by
        simp only [v, Derivation.leibniz, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def, mul_one, hz, TensorProduct.zero_tmul, add_zero,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [hv]
      exact N.smul_mem _ ih
  apply le_antisymm
  next =>
    intro z hz
    have hr := KaehlerDifferential.range_kerCotangentToTensor R B C hsur
    have hzr : Membership.mem (KaehlerDifferential.kerCotangentToTensor R B C).range z := by
      rw [hr]
      exact hz
    let c := hzr.choose
    have hc := hzr.choose_spec
    let b := (Ideal.toCotangent_surjective (RingHom.ker (algebraMap B C)) c).choose
    have hb := (Ideal.toCotangent_surjective (RingHom.ker (algebraMap B C)) c).choose_spec
    have hcN : Membership.mem N (KaehlerDifferential.kerCotangentToTensor R B C c) := by
      rw [<- hb, KaehlerDifferential.kerCotangentToTensor_toCotangent]
      exact hmem b.val b.property
    exact (congrArg (fun w => Membership.mem N w) hc).mp hcN
  next =>
    apply Submodule.span_le.mpr
    intro z hz
    let i := hz.choose
    have hi := hz.choose_spec
    have ha : algebraMap B C (a i) = 0 := by
      apply RingHom.mem_ker.mp
      rw [hgen]
      exact Ideal.subset_span (Set.mem_range_self i)
    have hzker : Membership.mem (KaehlerDifferential.mapBaseChange R B C).ker
        (v (a i)) := by
      change KaehlerDifferential.mapBaseChange R B C (v (a i)) = 0
      simp only [v, KaehlerDifferential.mapBaseChange_tmul,
        KaehlerDifferential.map_D, ha, map_zero, smul_zero]
    exact (congrArg (fun w => Membership.mem
      (KaehlerDifferential.mapBaseChange R B C).ker w) hi).mp hzker

private theorem independent_differentials_of_locally_standardSmooth
    {R B C k : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    [Field k] [Algebra B k] [Algebra C k] [IsScalarTower B C k]
    [Algebra.EssFiniteType R B] [Algebra.EssFiniteType R C]
    {r n : Nat} (a : Fin r -> B) (hr : r <= n)
    (hsur : Function.Surjective (algebraMap B C))
    (hgen : RingHom.ker (algebraMap B C) = Ideal.span (Set.range a))
    (hB : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap R B))
    (hC : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n - r))
      (algebraMap R C)) :
    LinearIndependent k (fun i => fibreD (R := R) k (a i)) := by
  classical
  let v (i : Fin r) := TensorProduct.tmul B (1 : C) (KaehlerDifferential.D R B (a i))
  let L := (Pi.basisFun C (Fin r)).constr C v
  let g := KaehlerDifferential.mapBaseChange R B C
  have hg : Function.Surjective g := KaehlerDifferential.mapBaseChange_surjective R B C hsur
  have hex : Function.Exact L g := by
    apply LinearMap.exact_iff.mpr
    rw [Module.Basis.constr_range]
    exact ker_mapBaseChange_eq_span a hsur hgen
  have hext : Function.Exact (L.baseChange k) (g.baseChange k) :=
    lTensor_exact k hex hg
  have hgt : Function.Surjective (g.baseChange k) := LinearMap.lTensor_surjective k hg
  let vt (i : Fin r) := TensorProduct.tmul C (1 : k) (v i)
  have hLt : L.baseChange k = ((Pi.basisFun C (Fin r)).baseChange k).constr k vt := by
    apply ((Pi.basisFun C (Fin r)).baseChange k).ext
    intro i
    simp [L, vt]
  have hkert : (g.baseChange k).ker = Submodule.span k (Set.range vt) := by
    rw [LinearMap.exact_iff] at hext
    rw [hext, hLt, Module.Basis.constr_range]
  let E := TensorProduct.AlgebraTensorModule.cancelBaseChange B C k k
    (KaehlerDifferential R B)
  have hdV : Module.finrank k (TensorProduct C k (TensorProduct B C
      (KaehlerDifferential R B))) = n :=
    E.finrank_eq.trans (fibre_finrank_locally_standardSmooth (k := k) n hB)
  have hdW : Module.finrank k (Fibre (R := R) (B := C) k) + r = n := by
    rw [fibre_finrank_locally_standardSmooth (k := k) (n - r) hC]
    exact Nat.sub_add_cancel hr
  have hind := independent_of_exact_dimensions vt (g.baseChange k) hgt hkert hdV hdW
  have hi := hind.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  simpa [E, vt, v, fibreD, Function.comp_def] using hi

private theorem baseOn_naturality
    {R : Type} [CommRing R] {X Y : Scheme}
    (f : Quiver.Hom X (Spec (CommRingCat.of R))) (g : Quiver.Hom Y X)
    (U : X.affineOpens) (V : Y.affineOpens)
    (h : V.val <= (TopologicalSpace.Opens.map g.base).obj U.val) :
    (g.appLE U.val V.val h).hom.comp
      (baseOn (Projective.GeometricCohomology.baseScalarMap f) U) =
    baseOn (Projective.GeometricCohomology.baseScalarMap (CategoryStruct.comp g f)) V := by
  change ((g.appLE U.val V.val h).hom.comp
    (f.appLE Top.top U.val le_top).hom).comp (Projective.GeometricCohomology.baseScalarMap
      (CategoryStruct.id (Spec (CommRingCat.of R)))) =
    ((CategoryStruct.comp g f).appLE Top.top V.val le_top).hom.comp
      (Projective.GeometricCohomology.baseScalarMap
      (CategoryStruct.id (Spec (CommRingCat.of R))))
  congr 1
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE g f
    Top.top U.val V.val le_top h)

private theorem smooth_of_locally_standardSmooth
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {n : Nat}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap R B)) : Algebra.Smooth R B := by
  have hs := RingHom.locally_of_locally
    (fun {_ _} {_ _} {f} hf =>
      RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth n f hf) h
  exact (RingHom.smooth_algebraMap).mp (RingHom.smooth_iff_locally_isStandardSmooth.mpr hs)

private theorem ideal_le_prime_of_support
    {X : Scheme} (I : X.IdealSheafData) (U : X.affineOpens)
    (x : X) (hx : Membership.mem U.val x) (hI : Membership.mem I.support x) :
    I.ideal U <= (U.property.primeIdealOf (Subtype.mk x hx)).asIdeal := by
  have hz := (I.mem_support_iff_of_mem hx).mp hI
  have hz' : Membership.mem (PrimeSpectrum.zeroLocus
      (I.ideal U : Set (AffineSections X U)))
      (U.property.primeIdealOf (Subtype.mk x hx)) := by
    rw [<- U.property.fromSpec_preimage_zeroLocus]
    change Membership.mem (X.zeroLocus (I.ideal U : Set (AffineSections X U)))
      (U.property.fromSpec (U.property.primeIdealOf (Subtype.mk x hx)))
    rwa [U.property.fromSpec_primeIdealOf]
  exact hz'

private theorem independent_differentials_of_stratum
    {R : Type} [CommRing R] {X : Scheme}
    (f : Quiver.Hom X (Spec (CommRingCat.of R))) (n : Nat)
    [SmoothOfRelativeDimension n f] (I : X.IdealSheafData)
    {r : Nat} (hr : r <= n)
    [SmoothOfRelativeDimension (n - r) (CategoryStruct.comp (closedInclusion I) f)]
    (U : X.affineOpens) (x : X) (hx : Membership.mem U.val x)
    (hI : Membership.mem I.support x) (a : Fin r -> AffineSections X U)
    (ha : I.ideal U = Ideal.span (Set.range a)) :
    let : Algebra R (AffineSections X U) :=
      (baseOn (Projective.GeometricCohomology.baseScalarMap f) U).toAlgebra
    let p := U.property.primeIdealOf (Subtype.mk x hx)
    LinearIndependent p.asIdeal.ResidueField (fun i =>
      fibreD (R := R) p.asIdeal.ResidueField (a i)) := by
  classical
  let B := AffineSections X U
  let rho := baseOn (Projective.GeometricCohomology.baseScalarMap f) U
  let : Algebra R B := rho.toAlgebra
  let p := U.property.primeIdealOf (Subtype.mk x hx)
  let k := p.asIdeal.ResidueField
  have : IsClosedImmersion (closedInclusion I) := by
    dsimp [closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
    infer_instance
  have : IsAffineHom (closedInclusion I) := inferInstance
  have : QuasiCompact (closedInclusion I) := inferInstance
  let V : I.subscheme.affineOpens := Subtype.mk
    ((TopologicalSpace.Opens.map (closedInclusion I).base).obj U.val)
    (U.property.preimage (closedInclusion I))
  let C := AffineSections I.subscheme V
  let phi : RingHom B C := ((closedInclusion I).app U.val).hom
  let : Algebra B C := phi.toAlgebra
  let : Algebra R C := (phi.comp rho).toAlgebra
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' rfl
  have hcomp : phi.comp rho = baseOn
      (Projective.GeometricCohomology.baseScalarMap
        (CategoryStruct.comp (closedInclusion I) f)) V := by
    have hh := baseOn_naturality f (closedInclusion I) U V le_rfl
    change ((closedInclusion I).appLE U.val
      ((TopologicalSpace.Opens.map (closedInclusion I).base).obj U.val)
      le_rfl).hom.comp rho = _ at hh
    rw [Scheme.Hom.appLE_eq_app] at hh
    exact hh
  have hB : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap R B) := locally_standardSmooth_baseOn f n U
  have hC : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n - r))
      (algebraMap R C) := by
    rw [RingHom.algebraMap_toAlgebra, hcomp]
    exact locally_standardSmooth_baseOn (CategoryStruct.comp (closedInclusion I) f) (n - r) V
  have : Algebra.Smooth R B := smooth_of_locally_standardSmooth hB
  have : Algebra.Smooth R C := smooth_of_locally_standardSmooth hC
  have hsur : Function.Surjective (algebraMap B C) :=
    (closedInclusion I).app_surjective U.val U.property
  have hkerI : (closedInclusion I).ker = I := by
    simp [closedInclusion, Scheme.IdealSheafData.subschemeFunctor]
  have hker_app : RingHom.ker phi = I.ideal U := by
    change RingHom.ker ((closedInclusion I).app U.val).hom = _
    rw [<- Scheme.Hom.ker_apply, hkerI]
  have hgen : RingHom.ker (algebraMap B C) = Ideal.span (Set.range a) := by
    change RingHom.ker ((closedInclusion I).app U.val).hom = _
    rw [hker_app, ha]
  have hIp := ideal_le_prime_of_support I U x hx hI
  have hker : RingHom.ker (algebraMap B C) <= RingHom.ker (algebraMap B k) := by
    change RingHom.ker phi <= _
    rw [Ideal.ker_algebraMap_residueField]
    change RingHom.ker ((closedInclusion I).app U.val).hom <= _
    rw [hker_app]
    exact hIp
  let phiK : RingHom C k := (algebraMap B C).liftOfSurjective hsur
    (Subtype.mk (algebraMap B k) hker)
  let : Algebra C k := phiK.toAlgebra
  have hphiK : phiK.comp (algebraMap B C) = algebraMap B k :=
    congrArg Subtype.val (((algebraMap B C).liftOfSurjective hsur).left_inv
      (Subtype.mk (algebraMap B k) hker))
  have : IsScalarTower B C k := IsScalarTower.of_algebraMap_eq' hphiK.symm
  exact independent_differentials_of_locally_standardSmooth a hr hsur hgen hB hC

private theorem exists_etale_coordinates_of_independent
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Smooth R B] (p : PrimeSpectrum B)
    {r : Nat} (a : Fin r -> B)
    (hind : LinearIndependent p.asIdeal.ResidueField
      (fun i => fibreD (R := R) p.asIdeal.ResidueField (a i))) :
    exists f : B, Not (Membership.mem p.asIdeal f) AND
      exists N : Nat, exists z : Fin N -> Localization.Away f,
        exists e : Function.Embedding (Fin r) (Fin N),
          EtaleMap (evalTwoHom
            ((algebraMap B (Localization.Away f)).comp (algebraMap R B)) z) AND
          (forall i, z (e i) = algebraMap B (Localization.Away f) (a i)) := by
  classical
  let A := MvPolynomial (Fin r) R
  let : Algebra A B := (MvPolynomial.aeval a).toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    ext b
    exact (MvPolynomial.aeval_C a b).symm)
  have : Algebra.IsSmoothAt A p.asIdeal := isSmoothAt_eval_of_linearIndependent p.asIdeal a hind
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A B
  let h := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A p.asIdeal
  let f := h.choose
  have hf := h.choose_spec.1
  let Q := Localization.Away f
  have hstd : Algebra.IsStandardSmooth A Q := h.choose_spec.2
  have hring : RingHom.IsStandardSmooth (algebraMap A Q) :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  let fac := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hring
  let m := fac.choose
  let T := MvPolynomial (Fin m) A
  let psi : RingHom T Q := fac.choose_spec.choose
  let : Algebra T Q := psi.toAlgebra
  have htw : IsScalarTower A T Q :=
    IsScalarTower.of_algebraMap_eq' fac.choose_spec.choose_spec.1.symm
  have het : Algebra.Etale T Q := fac.choose_spec.choose_spec.2
  let E : RingEquiv (MvPolynomial (Fin (m + r)) R) T :=
    ((MvPolynomial.renameEquiv R finSumFinEquiv.symm).trans
      (MvPolynomial.sumAlgEquiv R (Fin m) (Fin r))).toRingEquiv
  let z (i : Fin (m + r)) : Q := algebraMap T Q (E (MvPolynomial.X i))
  let e : Function.Embedding (Fin r) (Fin (m + r)) :=
    (Function.Embedding.inr : Function.Embedding (Fin r)
      (Sum (Fin m) (Fin r))).trans finSumFinEquiv.toEmbedding
  have hbase (b : R) :
      algebraMap T Q (E (MvPolynomial.C b)) =
        algebraMap B Q (algebraMap R B b) := by
    have hEC : E (MvPolynomial.C b) = MvPolynomial.C (MvPolynomial.C b) := by
      simp [E]
    rw [hEC]
    change algebraMap T Q (algebraMap A T (algebraMap R A b)) = _
    rw [<- IsScalarTower.algebraMap_apply A T Q, <- IsScalarTower.algebraMap_apply R A Q,
      <- IsScalarTower.algebraMap_apply R B Q]
  have hmap : evalTwoHom ((algebraMap B Q).comp (algebraMap R B)) z =
      (algebraMap T Q).comp E.toRingHom := by
    apply MvPolynomial.ringHom_ext
    next =>
      intro b
      simp only [evalTwoHom, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
      change algebraMap B Q (algebraMap R B b) = algebraMap T Q (E (MvPolynomial.C b))
      exact (hbase b).symm
    next =>
      intro i
      simp only [evalTwoHom, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
      rfl
  have hEt : EtaleMap (evalTwoHom ((algebraMap B Q).comp (algebraMap R B)) z) := by
    rw [hmap]
    change RingHom.Etale ((algebraMap T Q).comp E.toRingHom)
    apply RingHom.Etale.respectsIso.right (algebraMap T Q) E
    exact (RingHom.etale_algebraMap).mpr inferInstance
  have hz (i : Fin r) : z (e i) = algebraMap B Q (a i) := by
    have hEX : E (MvPolynomial.X (e i)) = MvPolynomial.C (MvPolynomial.X i) := by
      simp [E, e]
    change algebraMap T Q (E (MvPolynomial.X (e i))) = _
    rw [hEX]
    change algebraMap T Q (algebraMap A T (MvPolynomial.X i)) = _
    rw [<- IsScalarTower.algebraMap_apply A T Q, IsScalarTower.algebraMap_apply A B Q]
    change algebraMap B Q ((MvPolynomial.aeval a) (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  exact Exists.intro f (And.intro hf (Exists.intro (m + r) (Exists.intro z
    (Exists.intro e (And.intro hEt hz)))))

private theorem ideal_finsetSup_eq_span
    {X : Scheme} {J : Type} (D : J -> X.IdealSheafData) (s : Finset J)
    (U : X.affineOpens) (y : J -> AffineSections X U)
    (hy : forall j, (D j).ideal U = Ideal.span {y j})
    {r : Nat} (e : Function.Embedding (Fin r) J) (he : Set.range e = (s : Set J)) :
    (s.sup D).ideal U = Ideal.span (Set.range (fun i => y (e i))) := by
  classical
  have hsup : (s.sup D).ideal U = s.sup (fun j => (D j).ideal U) := by
    clear he
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert j s _ ih =>
      simp only [Finset.sup_insert, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, ih]
  rw [hsup]
  apply le_antisymm
  next =>
    apply Finset.sup_le
    intro j hj
    have hj' : Membership.mem (Set.range e) j := by rwa [he]
    let i := hj'.choose
    have hi := hj'.choose_spec
    rw [hy, <- hi]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_range_self i))
  next =>
    apply Ideal.span_le.mpr
    intro b hb
    let i := hb.choose
    have hi := hb.choose_spec
    have hmem : Membership.mem s (e i) := by
      change Membership.mem (s : Set J) (e i)
      rw [<- he]
      exact Set.mem_range_self i
    have hle := Finset.le_sup (f := fun j => (D j).ideal U) hmem
    apply hle
    rw [hy, <- hi]
    exact Ideal.mem_span_singleton_self _

private theorem witness_of_independent
    {R B J : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    (D : J -> Ideal B) (H : Ideal B) (p : PrimeSpectrum B)
    {m r : Nat} (a : Fin m -> B)
    (hind : LinearIndependent p.asIdeal.ResidueField
      (fun i => fibreD (R := R) p.asIdeal.ResidueField (a i)))
    (labels : Function.Embedding (Fin r) J)
    (c : Function.Embedding (Fin r) (Fin m))
    (hD : forall i, D (labels i) = Ideal.span {a (c i)})
    (hp : forall i, Membership.mem p.asIdeal (a (c i)))
    (homit : forall j, Not (Membership.mem (Set.range labels) j) -> D j = Top.top)
    (hH : H = Top.top OR exists k : Fin m,
      Not (Membership.mem (Set.range c) k) AND Membership.mem p.asIdeal (a k) AND
        H = Ideal.span {a k}) :
    Nonempty (EtaleCoordinateWitness (algebraMap R B) D H p) := by
  classical
  let h := exists_etale_coordinates_of_independent p a hind
  let f := h.choose
  have hf := h.choose_spec.1
  let Q := Localization.Away f
  let phi : RingHom B Q := algebraMap B Q
  let N := h.choose_spec.2.choose
  let z : Fin N -> Q := h.choose_spec.2.choose_spec.choose
  let e : Function.Embedding (Fin m) (Fin N) :=
    h.choose_spec.2.choose_spec.choose_spec.choose
  have hz : EtaleMap (evalTwoHom (phi.comp (algebraMap R B)) z) AND
      (forall i, z (e i) = phi (a i)) :=
    h.choose_spec.2.choose_spec.choose_spec.choose_spec
  have hq : exists q : PrimeSpectrum Q, PrimeSpectrum.comap phi q = p := by
    have hpf : Membership.mem (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum B)) p := hf
    rw [<- PrimeSpectrum.localization_away_comap_range Q f] at hpf
    exact hpf
  let q := hq.choose
  have hqp := hq.choose_spec
  have hmem (b : B) (hb : Membership.mem p.asIdeal b) : Membership.mem q.asIdeal (phi b) := by
    change Membership.mem (PrimeSpectrum.comap phi q).asIdeal b
    rwa [hqp]
  refine Nonempty.intro
    { Q := Q
      toQ := phi
      etaleToQ := ?_
      q := q
      liesOver := hqp
      n := N
      z := z
      etaleCoordinates := hz.1
      r := r
      labels := labels
      boundaryCoord := c.trans e
      boundaryIdeal := ?_
      boundaryAtPoint := ?_
      omittedIdeal := ?_
      transverse := ?_ }
  next =>
    change RingHom.Etale (algebraMap B Q)
    exact RingHom.etale_algebraMap.mpr inferInstance
  next =>
    intro i
    rw [hD, Ideal.map_span, Set.image_singleton, <- hz.2]
    rfl
  next =>
    intro i
    change Membership.mem q.asIdeal (z (e (c i)))
    rw [hz.2]
    exact hmem _ (hp i)
  next =>
    intro j hj
    rw [homit j hj, Ideal.map_top]
  next =>
    cases hH with
    | inl hH => exact Or.inl (by rw [hH, Ideal.map_top])
    | inr hH =>
      let k := hH.choose
      have hk := hH.choose_spec
      apply Or.inr
      refine Exists.intro (e k) (And.intro ?_ (And.intro ?_ ?_))
      next =>
        intro hbad
        let i := hbad.choose
        have hi := hbad.choose_spec
        apply hk.1
        exact Exists.intro i (e.injective hi)
      next => rw [hz.2]; exact hmem _ hk.2.1
      next => rw [hk.2.2, Ideal.map_span, Set.image_singleton, hz.2]

theorem relativeStrictSNC_SNCAt {R : Type} [CommRing R] {n : Nat}
    (G : RelativeStrictSNCPair R n) (x : G.X) :
    SNCAt (beta G) G.boundary G.transverse x := by
  classical
  let : Fintype G.J := Fintype.ofFinite G.J
  let eqs := G.exists_simultaneous_equations x
  let U := eqs.choose
  have hx := eqs.choose_spec.1
  let B := AffineSections G.X U
  let y : G.J -> B := eqs.choose_spec.2.choose
  let t : B := eqs.choose_spec.2.choose_spec.choose
  have hy (j) : (G.boundary j).ideal U = Ideal.span {y j} :=
    (eqs.choose_spec.2.choose_spec.choose_spec.1 j).1
  have ht : G.transverse.ideal U = Ideal.span {t} :=
    eqs.choose_spec.2.choose_spec.choose_spec.2.1
  have hunity (j) (hj : Not (Membership.mem (G.boundary j).support x)) : y j = 1 :=
    eqs.choose_spec.2.choose_spec.choose_spec.2.2.2.1 j hj
  have hunitt (hD : Not (Membership.mem G.transverse.support x)) : t = 1 :=
    eqs.choose_spec.2.choose_spec.choose_spec.2.2.2.2 hD
  let : Algebra R B := (baseOn (beta G) U).toAlgebra
  have : Algebra.Smooth R B := G.smooth_baseOn U
  let s := Finset.univ.filter (fun j : G.J => Membership.mem (G.boundary j).support x)
  let r := s.card
  let e : Function.Embedding (Fin r) G.J := (Finset.equivFin s).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun j => Membership.mem s j))
  have he : Set.range e = (s : Set G.J) := by
    ext j
    constructor
    next =>
      intro hj
      let i := hj.choose
      have hi := hj.choose_spec
      rw [<- hi]
      exact ((Finset.equivFin s).symm i).property
    next =>
      intro hj
      exact Exists.intro ((Finset.equivFin s) (Subtype.mk j hj)) (by simp [e])
  have hpoints (j) (hj : Membership.mem s j) : Membership.mem (G.boundary j).support x :=
    (Finset.mem_filter.mp hj).2
  have hselected (i : Fin r) : Membership.mem (G.boundary (e i)).support x := by
    apply hpoints
    change Membership.mem (s : Set G.J) (e i)
    rw [<- he]
    exact Set.mem_range_self i
  have homit (j) (hj : Not (Membership.mem (Set.range e) j)) :
      (G.boundary j).ideal U = Top.top := by
    have hnj : Not (Membership.mem (G.boundary j).support x) := by
      intro hbad
      apply hj
      rw [he]
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hbad)
    rw [hy, hunity j hnj, Ideal.span_singleton_one]
  have hp (i : Fin r) : Membership.mem
      (U.property.primeIdealOf (Subtype.mk x hx)).asIdeal (y (e i)) := by
    apply ideal_le_prime_of_support (G.boundary (e i)) U x hx (hselected i)
    rw [hy]
    exact Ideal.mem_span_singleton_self _
  have hsum := mem_support_finset_sup G.boundary s x hpoints
  have hsy := ideal_finsetSup_eq_span G.boundary s U y hy e he
  refine Exists.intro U (Exists.intro hx ?_)
  let p := U.property.primeIdealOf (Subtype.mk x hx)
  by_cases hD : Membership.mem G.transverse.support x
  next =>
    have hs := G.transverseStrata_at s x hpoints hD
    let I := Max.max (s.sup G.boundary) G.transverse
    have : SmoothOfRelativeDimension (n - (r + 1))
        (CategoryStruct.comp (closedInclusion I) G.toBase) := hs.2
    let a : Fin (r + 1) -> B := Fin.snoc (fun i => y (e i)) t
    have hI : Membership.mem I.support x := by
      rw [Scheme.IdealSheafData.support_sup]
      exact And.intro hsum hD
    have ha : I.ideal U = Ideal.span (Set.range a) := by
      change ((s.sup G.boundary).ideal U) + G.transverse.ideal U = _
      rw [hsy, ht, show Set.range a = insert t (Set.range (fun i => y (e i)))
        from Fin.range_snoc _ _, Ideal.span_insert, sup_comm]
      rfl
    have hind := independent_differentials_of_stratum G.toBase n I hs.1 U x hx hI a ha
    let c : Function.Embedding (Fin r) (Fin (r + 1)) := Fin.castSuccEmb
    apply witness_of_independent (fun j => (G.boundary j).ideal U) (G.transverse.ideal U)
      p a hind e c
    next => intro i; simpa only [c, Fin.coe_castSuccEmb, a, Fin.snoc_castSucc] using hy (e i)
    next => intro i; simpa only [c, Fin.coe_castSuccEmb, a, Fin.snoc_castSucc] using hp i
    next => exact homit
    next =>
      apply Or.inr
      refine Exists.intro (Fin.last r) (And.intro ?_ (And.intro ?_ ?_))
      next => simp [c]
      next =>
        simp only [a, Fin.snoc_last]
        apply ideal_le_prime_of_support G.transverse U x hx hD
        rw [ht]
        exact Ideal.mem_span_singleton_self _
      next => simpa only [a, Fin.snoc_last] using ht
  next =>
    have hs := G.boundaryStrata_at s x hpoints
    have : SmoothOfRelativeDimension (n - r)
        (CategoryStruct.comp (closedInclusion (s.sup G.boundary)) G.toBase) := hs.2
    have hind := independent_differentials_of_stratum G.toBase n (s.sup G.boundary)
      hs.1 U x hx hsum (fun i => y (e i)) hsy
    apply witness_of_independent (fun j => (G.boundary j).ideal U) (G.transverse.ideal U)
      p (fun i => y (e i)) hind e (Function.Embedding.refl _)
    next => exact fun i => hy (e i)
    next => exact hp
    next => exact homit
    next => exact Or.inl (by rw [ht, hunitt hD, Ideal.span_singleton_one])

end Projective.CommonResidue.GeometricSNC
