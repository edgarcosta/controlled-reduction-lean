import PoleReduction.DifferentialForms.CommonResidue.RelativeStrictSNCPair

/-! Local equations and nonempty strata of a labelled strict SNC pair. -/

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

end Projective.CommonResidue.GeometricSNC
