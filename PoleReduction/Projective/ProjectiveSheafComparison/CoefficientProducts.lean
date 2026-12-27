import PoleReduction.Projective.ProjectiveSheafComparison.CoefficientComparison
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private projectiveExactFunctor_homologyπ_forward
  from PoleReduction.Projective.ProjectiveSheafComparison.CoefficientForms
open private coefficientDRComplex coefficientHodgeComplex projectiveCoefficientHodge_inject
  from PoleReduction.Projective.ProjectiveSheafComparison.CoefficientComparison

open MvPolynomial KaehlerDifferential
open scoped ZeroObject BigOperators

/-!
## Coefficient compatibility with restrictions, cochain products, and the unit
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct ChangeOfRings
namespace Projective.GeometricCohomology

private theorem coefficientEquiv_symm_binary
    {A B C A' B' C' : Type*}
    (fA : A → A') (gA : A' → A) (fB : B → B') (gB : B' → B)
    (fC : C → C') (gC : C' → C)
    (hA : ∀ x, fA (gA x) = x) (hB : ∀ y, fB (gB y) = y)
    (hC : ∀ z, gC (fC z) = z)
    (mu : A → B → C) (nu : A' → B' → C')
    (h : ∀ x y, fC (mu x y) = nu (fA x) (fB y)) (x : A') (y : B') :
    gC (nu x y) = mu (gA x) (gB y) := by
  have he : fC (mu (gA x) (gB y)) = nu x y :=
    (h (gA x) (gB y)).trans (congrArg₂ nu (hA x) (hB y))
  exact (congrArg gC he.symm).trans (hC (mu (gA x) (gB y)))

private theorem coefficientEquiv_unit
    {A B : Type*} (f : A → B) (g : B → A)
    (hfg : ∀ y, f (g y) = y) (x : A) (y : B) (h : g y = x) :
    f x = y :=
  (congrArg f h.symm).trans (hfg y)

private theorem coefficientModuleHom_apply
    {k : Type*} [CommRing k] {M N P : ModuleCat k}
    (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

private theorem coefficientModuleHom_congr
    {k : Type*} [CommRing k] {M N : ModuleCat k}
    {f g : M ⟶ N} (h : f = g) (x : M) : f.hom x = g.hom x :=
  congrArg (fun u : M ⟶ N => u.hom x) h

private theorem coefficientIso_hom_surjective
    {k : Type*} [CommRing k] {M N : ModuleCat k} (e : M ≅ N) :
    Function.Surjective e.hom := by
  intro y
  exact ⟨e.inv y, ModuleCat.hom_inv_apply e y⟩

private theorem coefficientRestriction_square_apply
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {A B : ModuleCat R} {C D : ModuleCat S}
    (u : A ⟶ B) (v : C ⟶ D)
    (f : A ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj C)
    (g : B ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj D)
    (h : u ≫ g = f ≫ (ModuleCat.restrictScalars (algebraMap R S)).map v)
    (x : A) : g.hom (u.hom x) = v.hom (f.hom x) := by
  exact congrArg
    (fun k : A ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj D => k.hom x) h

private theorem coefficientRestriction_smul
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat R} {N : ModuleCat S}
    (f : M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj N)
    (r : R) (x : M) : f.hom (r • x) = (algebraMap R S r) • f.hom x :=
  f.hom.map_smul r x

private theorem coefficientBilinear_smul
    {k : Type*} [CommRing k]
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C]
    (mu : A →ₗ[k] B →ₗ[k] C) (s t : k) (x : A) (y : B) :
    (s * t) • mu x y = mu (s • x) (t • y) := by
  simp only [map_smul, LinearMap.smul_apply, mul_smul]
  exact smul_comm s t (mu x y)

private theorem coefficientExtend_tmul
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat R} {N : ModuleCat S}
    (f : (ModuleCat.extendScalars (algebraMap R S)).obj M ⟶ N)
    (s : S) (x : M) :
    f.hom (s ⊗ₜ[R, algebraMap R S] x) =
      s • f.hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) := by
  have ht : s • ((1 : S) ⊗ₜ[R, algebraMap R S] x :
      (ModuleCat.extendScalars (algebraMap R S)).obj M) =
      s ⊗ₜ[R, algebraMap R S] x :=
    (ModuleCat.ExtendScalars.smul_tmul (algebraMap R S) s 1 x).trans
      (congrArg (fun t : S => t ⊗ₜ[R, algebraMap R S] x) (mul_one s))
  exact (congrArg
    (fun z : (ModuleCat.extendScalars (algebraMap R S)).obj M => f.hom z) ht.symm).trans
      (f.hom.map_smul s ((1 : S) ⊗ₜ[R, algebraMap R S] x))

private theorem coefficientAdjunction_one
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat R} {N : ModuleCat S}
    (f : (ModuleCat.extendScalars (algebraMap R S)).obj M ⟶ N)
    (g : M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj N)
    (h : ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv M N) f = g)
    (x : M) : f.hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) = g.hom x := by
  simpa only [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] using
    coefficientModuleHom_congr h x

private theorem coefficientTensor_square_apply
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {A B : ModuleCat R} {C D : ModuleCat S}
    (u : A ⟶ B) (v : C ⟶ D)
    (f : (ModuleCat.extendScalars (algebraMap R S)).obj A ⟶ C)
    (g : (ModuleCat.extendScalars (algebraMap R S)).obj B ⟶ D)
    (h : f ≫ v = (ModuleCat.extendScalars (algebraMap R S)).map u ≫ g)
    (s : S) (x : A) :
    g.hom (s ⊗ₜ[R, algebraMap R S] u.hom x) =
      v.hom (f.hom (s ⊗ₜ[R, algebraMap R S] x)) := by
  have he := coefficientModuleHom_congr h (s ⊗ₜ[R, algebraMap R S] x)
  change v.hom (f.hom (s ⊗ₜ[R, algebraMap R S] x)) =
    g.hom (((ModuleCat.extendScalars (algebraMap R S)).map u).hom
      (s ⊗ₜ[R, algebraMap R S] x)) at he
  erw [ModuleCat.ExtendScalars.map_tmul] at he
  exact he.symm

section CoefficientProductsOnSections

attribute [local instance 100] formsScalarModule formsScalarTower formsTower

variable {R : Type} [CommRing R] {X : Scheme}
  (p : X ⟶ Spec (CommRingCat.of R))
attribute [local instance] projectiveSectionModule deRhamSectionModule

private theorem coefficientSectionTransport_wedge
    {U V : X.Opens} (h : U = V) (q t : Nat)
    (x : SecR p (omega p q) V) (y : SecR p (omega p t) V) :
    ((((baseLinear p).obj (omega p (q + t))).obj.mapIso (eqToIso h).op).toLinearEquiv)
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op V) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U)
      (((((baseLinear p).obj (omega p q)).obj.mapIso (eqToIso h).op).toLinearEquiv) x)
      (((((baseLinear p).obj (omega p t)).obj.mapIso (eqToIso h).op).toLinearEquiv) y) := by
  cases h
  change (((baseLinear p).obj (omega p (q + t))).obj.map (𝟙 (op U)))
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U)
      ((((baseLinear p).obj (omega p q)).obj.map (𝟙 (op U))) x)
      ((((baseLinear p).obj (omega p t)).obj.map (𝟙 (op U))) y)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

private theorem coefficientSectionTransport_symm_wedge
    {U V : X.Opens} (h : U = V) (q t : Nat)
    (x : SecR p (omega p q) U) (y : SecR p (omega p t) U) :
    ((((baseLinear p).obj (omega p (q + t))).obj.mapIso (eqToIso h).op).toLinearEquiv).symm
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op V)
      (((((baseLinear p).obj (omega p q)).obj.mapIso (eqToIso h).op).toLinearEquiv).symm x)
      (((((baseLinear p).obj (omega p t)).obj.mapIso (eqToIso h).op).toLinearEquiv).symm y) := by
  cases h
  change (((baseLinear p).obj (omega p (q + t))).obj.map (𝟙 (op U)))
      (sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf p) q t (op U)
      ((((baseLinear p).obj (omega p q)).obj.map (𝟙 (op U))) x)
      ((((baseLinear p).obj (omega p t)).obj.map (𝟙 (op U))) y)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

private theorem coefficientSectionTransport_unit
    {U V : X.Opens} (h : U = V) :
    ((((baseLinear p).obj (omega p 0)).obj.mapIso (eqToIso h).op).toLinearEquiv)
      (sheafExteriorUnit (cotangentSheaf p) (op V)) =
    sheafExteriorUnit (cotangentSheaf p) (op U) := by
  cases h
  change (((baseLinear p).obj (omega p 0)).obj.map (𝟙 (op U))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem coefficientSectionTransport_symm_unit
    {U V : X.Opens} (h : U = V) :
    ((((baseLinear p).obj (omega p 0)).obj.mapIso (eqToIso h).op).toLinearEquiv).symm
      (sheafExteriorUnit (cotangentSheaf p) (op U)) =
    sheafExteriorUnit (cotangentSheaf p) (op V) := by
  cases h
  change (((baseLinear p).obj (omega p 0)).obj.map (𝟙 (op U))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

private theorem coefficientChartSections_symm_unit
    (A : Type) [CommRing A] [Algebra R A]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    (omegaChartSections p i hi 0).symm
      (exteriorPower.ιMulti A 0 Fin.elim0) =
      sheafExteriorUnit (cotangentSheaf p) (op i.opensRange) := by
  have h := omegaChartSections_symm_generator p i hi 0
    (1 : A) (fun j => Fin.elim0 j)
  have hA : (fun j : Fin 0 => KaehlerDifferential.D R A (Fin.elim0 j)) =
      Fin.elim0 := funext fun j => Fin.elim0 j
  have hV : (fun j : Fin 0 => (cotangentDerivation p).d
      ((IsOpenImmersion.ΓIsoTop i).hom
        (algebraMap A ((Spec (CommRingCat.of A)).presheaf.obj (op ⊤)) (Fin.elim0 j)))) =
      Fin.elim0 := funext fun j => Fin.elim0 j
  have hOneA (z : Forms R A 0) : (1 : A) • z = z := by
    apply Subtype.ext
    change (1 : A) • (z : ExteriorAlgebra A Ω[A⁄R]) = (z : ExteriorAlgebra A Ω[A⁄R])
    exact one_smul A _
  have hOneV (z : SecR p (omega p 0) i.opensRange) :
      (1 : X.presheaf.obj (op i.opensRange)) • z = z :=
    @one_smul (X.presheaf.obj (op i.opensRange))
      (SecR p (omega p 0) i.opensRange) _
      (((omega p 0).val.obj (op i.opensRange)).isModule.toDistribMulAction.toMulAction) z
  simpa only [map_one, hOneA, hOneV, hA, hV, sheafExteriorUnit_section] using h



private theorem coefficientChartSections_unit
    (A : Type) [CommRing A] [Algebra R A]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    omegaChartSections p i hi 0
      (sheafExteriorUnit (cotangentSheaf p) (op i.opensRange)) =
      exteriorPower.ιMulti A 0 Fin.elim0 := by
  have h := congrArg
    (fun z : SecR p (omega p 0) i.opensRange => omegaChartSections p i hi 0 z)
    (coefficientChartSections_symm_unit p A i hi)
  exact h.symm.trans (ComparisonEvaluation.rightInverse (omegaChartSections p i hi 0)
    (exteriorPower.ιMulti A 0 Fin.elim0))


variable (R) (n : Nat)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem coefficientOrderedSections_def (I : StandardIntersectionIndex n) (q : Nat) :
    projectiveOrderedSections R n I q =
      (projectiveOrderedTransport R n I q).trans (projectiveChartSections R n I q) := rfl

private theorem coefficientTrans_apply
    {k : Type*} [Semiring k] {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module k A] [Module k B] [Module k C]
    (e : A ≃ₗ[k] B) (f : B ≃ₗ[k] C) (x : A) :
    (e.trans f) x = f (e x) := rfl

private theorem coefficientTrans_symm_apply
    {k : Type*} [Semiring k] {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module k A] [Module k B] [Module k C]
    (e : A ≃ₗ[k] B) (f : B ≃ₗ[k] C) (x : C) :
    (e.trans f).symm x = e.symm (f.symm x) := rfl

private theorem coefficientOrderedSections_apply (I : StandardIntersectionIndex n) (q : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :
    (projectiveOrderedSections R n I q) x = (projectiveChartSections R n I q)
      ((projectiveOrderedTransport R n I q) x) :=
  (congrFun (congrArg DFunLike.coe (coefficientOrderedSections_def R n I q)) x).trans
    (coefficientTrans_apply (projectiveOrderedTransport R n I q)
      (projectiveChartSections R n I q) x)

private theorem coefficientOrderedSections_symm_apply (I : StandardIntersectionIndex n) (q : Nat)
    (x : Forms R (StandardIntersectionRing R n I.val) q) :
    (projectiveOrderedSections R n I q).symm x =
      (projectiveOrderedTransport R n I q).symm ((projectiveChartSections R n I q).symm x) :=
  (congrFun (congrArg (fun e => DFunLike.coe e.symm)
    (coefficientOrderedSections_def R n I q)) x).trans
      (coefficientTrans_symm_apply (projectiveOrderedTransport R n I q)
        (projectiveChartSections R n I q) x)

theorem projectiveOrderedSections_wedge (I : StandardIntersectionIndex n) (q t : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I)
    (y : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) t)) I) :
    projectiveOrderedSections R n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) x y) =
    GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j)
      (projectiveOrderedSections R n I q x) (projectiveOrderedSections R n I t y) := by
  let hI : (projectiveAffineInclusion R n I).opensRange =
      I.val.inf (projectiveOrderedCover R n).opens :=
    (projectiveAffineInclusion_range R n I).trans
      (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  have hLiteral (j : Nat)
      (z : SecR (toBase R n) (omega (toBase R n) j)
        (projectiveAffineInclusion R n I).opensRange) :
      projectiveChartSections R n I j z =
        omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
          (projectiveAffineInclusion_toBase R n I) j z := by
    as_aux_lemma =>
      have he : projectiveChartSections R n I j =
          omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
            (projectiveAffineInclusion_toBase R n I) j := by
        delta projectiveChartSections
        exact Eq.refl _
      exact congrArg
        (fun e : SecR (toBase R n) (omega (toBase R n) j)
            (projectiveAffineInclusion R n I).opensRange ≃ₗ[R]
              Forms R (StandardIntersectionRing R n I.val) j => e z) he
  have hTransport (j : Nat)
      (z : OrderedSections.coefficients (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) j)) I) :
      projectiveOrderedTransport R n I j z =
        ((((baseLinear (toBase R n)).obj (omega (toBase R n) j)).obj.mapIso
          (eqToIso hI).op).toLinearEquiv) z := by
    as_aux_lemma =>
      have he : projectiveOrderedTransport R n I j =
          ((((baseLinear (toBase R n)).obj (omega (toBase R n) j)).obj.mapIso
            (eqToIso hI).op).toLinearEquiv) := by
        delta projectiveOrderedTransport
        rfl
      exact congrArg
        (fun e : OrderedSections.coefficients (projectiveOrderedCover R n)
            ((baseLinear (toBase R n)).obj (omega (toBase R n) j)) I ≃ₗ[R]
              SecR (toBase R n) (omega (toBase R n) j)
                (projectiveAffineInclusion R n I).opensRange => e z) he
  have ht := coefficientSectionTransport_wedge (toBase R n) hI q t x y
  have htIn := congrArg₂
    (fun (u : SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange)
      (v : SecR (toBase R n) (omega (toBase R n) t)
        (projectiveAffineInclusion R n I).opensRange) =>
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (projectiveAffineInclusion R n I).opensRange) u v)
    (hTransport q x).symm (hTransport t y).symm
  have htActual := (hTransport (q + t)
    (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens)) x y)).trans (ht.trans htIn)
  have hOne := coefficientOrderedSections_apply R n I (q + t)
    (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens)) x y)
  have hLit := hLiteral (q + t)
    (projectiveOrderedTransport R n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) x y))
  have hTwo := congrArg
    (fun z : SecR (toBase R n) (omega (toBase R n) (q + t))
        (projectiveAffineInclusion R n I).opensRange =>
      omegaChartSections (toBase R n) (projectiveAffineInclusion R n I)
        (projectiveAffineInclusion_toBase R n I) (q + t) z) htActual
  have hThree := projectiveChartSections_wedge R n I q t
    (projectiveOrderedTransport R n I q x)
    (projectiveOrderedTransport R n I t y)
  have hx := (coefficientOrderedSections_apply R n I q x).trans
    (hLiteral q (projectiveOrderedTransport R n I q x))
  have hy := (coefficientOrderedSections_apply R n I t y).trans
    (hLiteral t (projectiveOrderedTransport R n I t y))
  have hFour := congrArg₂
    (fun (u : Forms R (StandardIntersectionRing R n I.val) q)
      (v : Forms R (StandardIntersectionRing R n I.val) t) =>
      GradedMonoid.GMul.mul
        (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) u v)
    hx.symm hy.symm
  exact hOne.trans (hLit.trans (hTwo.trans (hThree.trans hFour)))


theorem projectiveOrderedSections_symm_wedge (I : StandardIntersectionIndex n)
    (q t : Nat) (x : Forms R (StandardIntersectionRing R n I.val) q)
    (y : Forms R (StandardIntersectionRing R n I.val) t) :
    (projectiveOrderedSections R n I (q + t)).symm
      (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) x y) =
    sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (I.val.inf (projectiveOrderedCover R n).opens))
      ((projectiveOrderedSections R n I q).symm x)
      ((projectiveOrderedSections R n I t).symm y) := by
  have hf := projectiveOrderedSections_wedge R n I q t
    ((projectiveOrderedSections R n I q).symm x)
    ((projectiveOrderedSections R n I t).symm y)
  have hc := congrArg₂
    (fun (u : Forms R (StandardIntersectionRing R n I.val) q)
      (v : Forms R (StandardIntersectionRing R n I.val) t) =>
      GradedMonoid.GMul.mul
        (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) u v)
    (ComparisonEvaluation.rightInverse (projectiveOrderedSections R n I q) x)
    (ComparisonEvaluation.rightInverse (projectiveOrderedSections R n I t) y)
  have he := hf.trans hc
  have hi := congrArg
    (fun w : Forms R (StandardIntersectionRing R n I.val) (q + t) =>
      (projectiveOrderedSections R n I (q + t)).symm w) he.symm
  exact hi.trans
    (ComparisonEvaluation.leftInverse (projectiveOrderedSections R n I (q + t))
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens))
        ((projectiveOrderedSections R n I q).symm x)
        ((projectiveOrderedSections R n I t).symm y)))


private theorem projectiveChartSections_symm_unit (I : StandardIntersectionIndex n) :
    (projectiveChartSections R n I 0).symm
      (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0) =
      sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (projectiveAffineInclusion R n I).opensRange) := by
  exact coefficientChartSections_symm_unit (toBase R n)
    (StandardIntersectionRing R n I.val) (projectiveAffineInclusion R n I)
    (projectiveAffineInclusion_toBase R n I)

theorem projectiveOrderedSections_unit (I : StandardIntersectionIndex n) :
    projectiveOrderedSections R n I 0
      (sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (I.val.inf (projectiveOrderedCover R n).opens))) =
      exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0 := by
  have hinv :
      (projectiveOrderedSections R n I 0).symm
        (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0) =
        sheafExteriorUnit (cotangentSheaf (toBase R n))
          (op (I.val.inf (projectiveOrderedCover R n).opens)) := by
    as_aux_lemma =>
      let hI := (projectiveAffineInclusion_range R n I).trans
        (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
      exact (coefficientOrderedSections_symm_apply R n I 0 _).trans
        ((congrArg (fun z => (projectiveOrderedTransport R n I 0).symm z)
          (projectiveChartSections_symm_unit R n I)).trans
          (coefficientSectionTransport_symm_unit (toBase R n) hI))
  have h := congrArg
    (fun z : OrderedSections.coefficients (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) 0)) I =>
      projectiveOrderedSections R n I 0 z) hinv
  exact h.symm.trans
    (ComparisonEvaluation.rightInverse (projectiveOrderedSections R n I 0)
      (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0))


theorem projectiveOrderedSections_symm_unit (I : StandardIntersectionIndex n) :
    (projectiveOrderedSections R n I 0).symm
      (exteriorPower.ιMulti (StandardIntersectionRing R n I.val) 0 Fin.elim0) =
      sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (I.val.inf (projectiveOrderedCover R n).opens)) := by
  let hI := (projectiveAffineInclusion_range R n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  exact (coefficientOrderedSections_symm_apply R n I 0 _).trans
    ((congrArg (fun z => (projectiveOrderedTransport R n I 0).symm z)
      (projectiveChartSections_symm_unit R n I)).trans
      (coefficientSectionTransport_symm_unit (toBase R n) hI))

end CoefficientProductsOnSections

section CoefficientProductsOnOrderedRows

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)
attribute [local instance] projectiveSectionModule deRhamSectionModule
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] formsScalarModule formsScalarTower formsTower

private theorem coefficientOrderedSections_inv_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (w : Forms R (StandardIntersectionRing R n I.val) q) :
    OrderedSections.restrict (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) hIJ
        ((projectiveOrderedSections R n I q).symm w) =
      (projectiveOrderedSections R n J q).symm
        (ambientStandardCechRestriction R n q hIJ w) := by
  simpa only [projectiveOrderedSections, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, projectiveOrderedTransport, projectiveChartSections,
    ambientStandardCechRestriction, OrderedSections.restrict, LinearMap.comp_apply,
    LinearEquiv.coe_coe, OrderedSections.coefficients, sections,
    projectiveOrderedCover, ModuleCat.Hom.hom] using
      projectiveOrderedSections_inv_restrict R n hIJ q w

theorem projectiveCoefficientOrderedSectionMap_restrict
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) (q : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I) :
    projectiveCoefficientOrderedSectionMap R S n J q
      (OrderedSections.restrict (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) hIJ x) =
      OrderedSections.restrict (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) q)) hIJ
          (projectiveCoefficientOrderedSectionMap R S n I q x) := by
  obtain ⟨w, rfl⟩ := (projectiveOrderedSections R n I q).symm.surjective x
  rw [coefficientOrderedSections_inv_restrict, projectiveCoefficientOrderedSectionMap_inv,
    projectiveCoefficientOrderedSectionMap_inv, projectiveChartCoefficientForm_restrict,
    coefficientOrderedSections_inv_restrict]

private theorem coefficientBinary_of_surjective
    {A B C A' B' : Type*} (u : A' → A) (v : B' → B)
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (f g : A → B → C) (h : ∀ a b, f (u a) (v b) = g (u a) (v b))
    (x : A) (y : B) : f x y = g x y := by
  obtain ⟨a, rfl⟩ := hu x
  obtain ⟨b, rfl⟩ := hv y
  exact h a b

theorem projectiveCoefficientOrderedSectionMap_wedge (I : StandardIntersectionIndex n)
    (q t : Nat)
    (x : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I)
    (y : OrderedSections.coefficients (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) t)) I) :
    projectiveCoefficientOrderedSectionMap R S n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) x y) =
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
        (op (I.val.inf (projectiveOrderedCover S n).opens))
        (projectiveCoefficientOrderedSectionMap R S n I q x)
        (projectiveCoefficientOrderedSectionMap R S n I t y) := by
  apply coefficientBinary_of_surjective
    (fun u => (projectiveOrderedSections R n I q).symm u)
    (fun v => (projectiveOrderedSections R n I t).symm v)
    (projectiveOrderedSections R n I q).symm.surjective
    (projectiveOrderedSections R n I t).symm.surjective
    (fun u v => projectiveCoefficientOrderedSectionMap R S n I (q + t)
      (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
        (op (I.val.inf (projectiveOrderedCover R n).opens)) u v))
    (fun u v => sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
      (op (I.val.inf (projectiveOrderedCover S n).opens))
      (projectiveCoefficientOrderedSectionMap R S n I q u)
      (projectiveCoefficientOrderedSectionMap R S n I t v)) _ x y
  intro u v
  have h₁ := congrArg
    (fun z => projectiveCoefficientOrderedSectionMap R S n I (q + t) z)
    (projectiveOrderedSections_symm_wedge R n I q t u v).symm
  have h₂ := projectiveCoefficientOrderedSectionMap_inv R S n I (q + t)
    (GradedMonoid.GMul.mul (A := fun j => Forms R (StandardIntersectionRing R n I.val) j) u v)
  have h₃ := congrArg (fun z => (projectiveOrderedSections S n I (q + t)).symm z)
    (projectiveChartCoefficientForm_wedge R S n I q t u v)
  have h₄ := projectiveOrderedSections_symm_wedge S n I q t
    (projectiveChartCoefficientForm R S n I q u)
    (projectiveChartCoefficientForm R S n I t v)
  have h₅ := congrArg₂
    (fun (u' : OrderedSections.coefficients (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) q)) I)
      (v' : OrderedSections.coefficients (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) t)) I) =>
      sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
        (op (I.val.inf (projectiveOrderedCover S n).opens)) u' v')
    (projectiveCoefficientOrderedSectionMap_inv R S n I q u).symm
    (projectiveCoefficientOrderedSectionMap_inv R S n I t v).symm
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))


theorem projectiveCoefficientOrderedSectionMap_unit (I : StandardIntersectionIndex n) :
    projectiveCoefficientOrderedSectionMap R S n I 0
      (sheafExteriorUnit (cotangentSheaf (toBase R n))
        (op (I.val.inf (projectiveOrderedCover R n).opens))) =
      sheafExteriorUnit (cotangentSheaf (toBase S n))
        (op (I.val.inf (projectiveOrderedCover S n).opens)) := by
  rw [← projectiveOrderedSections_symm_unit R n I,
    projectiveCoefficientOrderedSectionMap_inv, projectiveChartCoefficientForm_unit,
    projectiveOrderedSections_symm_unit]

theorem projectiveGeometricCoefficientRow_orderedPairing (a q b t : Nat)
    (x : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) a q)
    (y : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) b t) :
    projectiveGeometricCoefficientRow R S n (q + t) (a + b)
      (CechProducts.orderedPairing (projectiveOrderedCover R n)
        ((deRhamSectionDGA (toBase R n)).pairing q t) a b x y) =
      CechProducts.orderedPairing (projectiveOrderedCover S n)
        ((deRhamSectionDGA (toBase S n)).pairing q t) a b
          (projectiveGeometricCoefficientRow R S n q a x)
          (projectiveGeometricCoefficientRow R S n t b y) := by
  funext J
  rw [projectiveGeometricCoefficientRow_apply]
  change projectiveCoefficientOrderedSectionMap R S n J.val (q + t)
    (sheafExteriorWedgeBilinear (cotangentSheaf (toBase R n)) q t
      (op (J.val.val.inf (projectiveOrderedCover R n).opens)) _ _) = _
  erw [projectiveCoefficientOrderedSectionMap_wedge R S n J.val q t]
  erw [projectiveCoefficientOrderedSectionMap_restrict R S n
    (CechProducts.subinterval_subset J 0 a (by omega)) q]
  erw [projectiveCoefficientOrderedSectionMap_restrict R S n
    (CechProducts.subinterval_subset J a b (le_refl _)) t]
  change _ = sheafExteriorWedgeBilinear (cotangentSheaf (toBase S n)) q t
    (op (J.val.val.inf (projectiveOrderedCover S n).opens)) _ _
  erw [projectiveGeometricCoefficientRow_apply R S n q a x (CechProducts.front a b J),
    projectiveGeometricCoefficientRow_apply R S n t b y (CechProducts.back a b J)]
  rfl

theorem projectiveGeometricCoefficientRow_bidegreePairing (a q b t : Nat)
    (x : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) a q)
    (y : doubleTerm (projectiveOrderedCover R n) (deRham (toBase R n)) b t) :
    projectiveGeometricCoefficientRow R S n (q + t) (a + b)
      (cechBidegreePairing (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a q b t x y) =
      cechBidegreePairing (projectiveOrderedCover S n)
        (deRhamSectionDGA (toBase S n)).toSectionPairing a q b t
          (projectiveGeometricCoefficientRow R S n q a x)
          (projectiveGeometricCoefficientRow R S n t b y) := by
  have hs := coefficientRestriction_smul
    (projectiveGeometricCoefficientRow R S n (q + t) (a + b))
    ((-1 : R) ^ (q * b))
    (CechProducts.orderedPairing (projectiveOrderedCover R n)
      ((deRhamSectionDGA (toBase R n)).pairing q t) a b x y)
  have hc : algebraMap R S ((-1 : R) ^ (q * b)) = (-1 : S) ^ (q * b) := by
    simp only [map_pow, map_neg, map_one]
  have he := hs.trans (congrArg₂ (fun c z => c • z) hc
    (projectiveGeometricCoefficientRow_orderedPairing R S n a q b t x y))
  simpa only [cechBidegreePairing, LinearMap.smul_apply] using he

end CoefficientProductsOnOrderedRows

section CoefficientProductsOnTotals

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Restriction of a bilinear map uses the actual restriction-of-scalars module actions. -/
def coefficientRestrictBilinear {A B C : ModuleCat S} (mu : A →ₗ[S] B →ₗ[S] C) :
    (ModuleCat.restrictScalars (algebraMap R S)).obj A →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R S)).obj B →ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R S)).obj C where
  toFun x :=
    { toFun := fun y => mu x y
      map_add' := fun y z => (mu x).map_add y z
      map_smul' := fun r y => (mu x).map_smul (algebraMap R S r) y }
  map_add' x y := by
    ext z
    exact LinearMap.congr_fun (mu.map_add x y) z
  map_smul' r x := by
    ext y
    exact LinearMap.congr_fun (mu.map_smul (algebraMap R S r) x) y

private theorem coefficientTotalPairing
    (B : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (C : HomologicalComplex₂ (ModuleCat.{0} S) (ComplexShape.up Nat) (ComplexShape.up Nat))
    (mu : ∀ a q b t, (B.X a).X q →ₗ[R] (B.X b).X t →ₗ[R] (B.X (a + b)).X (q + t))
    (nu : ∀ a q b t, (C.X a).X q →ₗ[S] (C.X b).X t →ₗ[S] (C.X (a + b)).X (q + t))
    (F : ∀ m, (B.total (ComplexShape.up Nat)).X m ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj ((C.total (ComplexShape.up Nat)).X m))
    (G : ∀ a q, (B.X a).X q ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj ((C.X a).X q))
    (hi : ∀ a q m (h : a + q = m) (x : (B.X a).X q),
      (F m).hom (B.ιTotal (ComplexShape.up Nat) a q m h x) =
        C.ιTotal (ComplexShape.up Nat) a q m h ((G a q).hom x))
    (hm : ∀ a q b t (x : (B.X a).X q) (y : (B.X b).X t),
      (G (a + b) (q + t)).hom (mu a q b t x y) =
        nu a q b t ((G a q).hom x) ((G b t).hom y))
    (a b : Nat) (x : (B.total (ComplexShape.up Nat)).X a)
    (y : (B.total (ComplexShape.up Nat)).X b) :
    (F (a + b)).hom (CechProducts.totalBilinear B B B mu a b x y) =
      CechProducts.totalBilinear C C C nu a b ((F a).hom x) ((F b).hom y) := by
  let lhs := (CechProducts.totalBilinear B B B mu a b).compr₂ (F (a + b)).hom
  let rhs := (coefficientRestrictBilinear (R := R)
    (CechProducts.totalBilinear C C C nu a b)).compl₁₂ (F a).hom (F b).hom
  have he : lhs = rhs := by
    apply CechProducts.total_linear_ext B a
      (A := ModuleCat.of R ((B.total (ComplexShape.up Nat)).X b →ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R S)).obj
          ((C.total (ComplexShape.up Nat)).X (a + b))))
    intro c q hc u
    apply CechProducts.total_linear_ext B b
      (A := (ModuleCat.restrictScalars (algebraMap R S)).obj
        ((C.total (ComplexShape.up Nat)).X (a + b)))
    intro e t he v
    change (F (a + b)).hom
      (CechProducts.totalBilinear B B B mu a b
        (B.ιTotal (ComplexShape.up Nat) c q a hc u)
        (B.ιTotal (ComplexShape.up Nat) e t b he v)) =
      CechProducts.totalBilinear C C C nu a b
        ((F a).hom (B.ιTotal (ComplexShape.up Nat) c q a hc u))
        ((F b).hom (B.ιTotal (ComplexShape.up Nat) e t b he v))
    rw [CechProducts.totalBilinear_inject, hi, hi, hi,
      CechProducts.totalBilinear_inject, hm]
  exact congrArg (fun k => k x y) he

private theorem coefficientCechPairing
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    (K : RSheafComplex R T) (L : RSheafComplex S W)
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (G : ∀ a q, ModuleCat.of R (doubleTerm U K a q) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (doubleTerm V L a q)))
    (mu : SectionPairing K K K) (nu : SectionPairing L L L)
    (hi : ∀ a q m (h : a + q = m),
      cechInject U K a q m h ≫ F.f m =
        G a q ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
          (cechInject V L a q m h))
    (hm : ∀ a q b t (x : doubleTerm U K a q) (y : doubleTerm U K b t),
      G (a + b) (q + t) (cechBidegreePairing U mu a q b t x y) =
        cechBidegreePairing V nu a q b t (G a q x) (G b t y))
    (a b : Nat) (x : (cech U K).X a) (y : (cech U K).X b) :
    F.f (a + b) (cechPairing U mu a b x y) =
      cechPairing V nu a b (F.f a x) (F.f b y) := by
  exact coefficientTotalPairing (cechBicomplex U K) (cechBicomplex V L)
    (cechBidegreePairing U mu) (cechBidegreePairing V nu)
    (fun m => F.f m) G
    (fun c q m h z => coefficientRestriction_square_apply
      (cechInject U K c q m h) (cechInject V L c q m h)
      (G c q) (F.f m) (hi c q m h) z)
    hm a b x y

private theorem coefficientCechUnit
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K : RSheafComplex R T} {L : RSheafComplex S W}
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (G : ModuleCat.of R (doubleTerm U K 0 0) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (doubleTerm V L 0 0)))
    (A : SectionDGA K) (B : SectionDGA L)
    (hi : cechInject U K 0 0 0 rfl ≫ F.f 0 =
      G ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
        (cechInject V L 0 0 0 rfl))
    (hu : G (fun J => A.unit (inter U J)) = fun J => B.unit (inter V J)) :
    F.f 0 (cechUnitCochain U A) = cechUnitCochain V B := by
  exact (coefficientRestriction_square_apply
    (cechInject U K 0 0 0 rfl) (cechInject V L 0 0 0 rfl)
    G (F.f 0) hi (fun J => A.unit (inter U J))).trans
      (congrArg (fun z => cechInject V L 0 0 0 rfl z) hu)

variable (R S) [Module.Flat R S] (n : Nat)

theorem projectiveGeometricCoefficientCechComplex_pairing (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X b) :
    (projectiveGeometricCoefficientCechComplex R S n).f (a + b)
      (cechPairing (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    cechPairing (projectiveOrderedCover S n)
      (deRhamSectionDGA (toBase S n)).toSectionPairing a b
        ((projectiveGeometricCoefficientCechComplex R S n).f a x)
        ((projectiveGeometricCoefficientCechComplex R S n).f b y) := by
  exact coefficientCechPairing
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (deRham (toBase R n)) (deRham (toBase S n))
    (projectiveGeometricCoefficientCechComplex R S n)
    (fun a q => projectiveGeometricCoefficientRow R S n q a)
    (deRhamSectionDGA (toBase R n)).toSectionPairing
    (deRhamSectionDGA (toBase S n)).toSectionPairing
    (projectiveGeometricCoefficientCechComplex_inject R S n)
    (fun c q e t u v =>
      projectiveGeometricCoefficientRow_bidegreePairing R S n c q e t u v)
    a b x y


theorem projectiveGeometricCoefficientCechComplex_unit :
    (projectiveGeometricCoefficientCechComplex R S n).f 0
      (cechUnitCochain (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))) =
      cechUnitCochain (projectiveOrderedCover S n) (deRhamSectionDGA (toBase S n)) := by
  apply coefficientCechUnit
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (projectiveGeometricCoefficientRow R S n 0 0)
    (deRhamSectionDGA (toBase R n)) (deRhamSectionDGA (toBase S n))
    (projectiveGeometricCoefficientCechComplex_inject R S n 0 0 0 rfl)
  funext J
  exact (projectiveGeometricCoefficientRow_apply R S n 0 0 _ J).trans
    (projectiveCoefficientOrderedSectionMap_unit R S n J.val)


end CoefficientProductsOnTotals
end Projective.GeometricCohomology
end


/-!
## Coefficient compatibility with de Rham products and the unit on homology
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section CoefficientHomologyProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

/-- The homology map of a map into a scalar-restricted complex. -/
def coefficientHomologyMap {C : CochainComplex (ModuleCat R) Nat}
    {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D) (m : Nat) :
    C.homology m ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj (D.homology m) :=
  HomologicalComplex.homologyMap F m ≫
    (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom

private theorem cochainClass_eq_literal
    {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) Nat) (m : Nat)
    (x : literalCochainCycles C m) : cochainClass C m x = literalCochainClass C m x := by
  let z := literalCochainCyclesLift C m x
  have hz : C.iCycles m z = x.val :=
    ConcreteCategory.congr_hom (literalCochainCyclesLift_i C m) x
  have hx : (⟨C.iCycles m z, cochain_cycles_closed C m z⟩ :
      literalCochainCycles C m) = x := Subtype.ext hz
  exact (congrArg (cochainClass C m) hx).symm.trans (cochainClass_of_cycles C m z)

theorem restrictionHomology_literalCochainClass
    (D : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (x : literalCochainCycles ((CechCoefficients.resComplex (algebraMap R S)).obj D) m) :
    (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (literalCochainClass ((CechCoefficients.resComplex (algebraMap R S)).obj D) m x) =
      literalCochainClass D m ⟨x.val, x.property⟩ := by
  let Q := ModuleCat.restrictScalars (algebraMap R S)
  let C := (CechCoefficients.resComplex (algebraMap R S)).obj D
  let z := literalCochainCyclesLift C m x
  let w := literalCochainCyclesLift D m ⟨x.val, x.property⟩
  let e := (D.sc m).mapCyclesIso Q
  have hi : Q.map (D.iCycles m) (e.hom z) = C.iCycles m z :=
    ConcreteCategory.congr_hom ((D.sc m).mapCyclesIso_hom_iCycles Q) z
  have hz : C.iCycles m z = x.val :=
    ConcreteCategory.congr_hom (literalCochainCyclesLift_i C m) x
  have hw : D.iCycles m w = x.val :=
    ConcreteCategory.congr_hom (literalCochainCyclesLift_i D m)
      (⟨x.val, x.property⟩ : literalCochainCycles D m)
  have he : e.hom z = w :=
    ((ModuleCat.mono_iff_injective (D.iCycles m)).mp inferInstance)
      (hi.trans (hz.trans hw.symm))
  have hπ := ConcreteCategory.congr_hom
    (projectiveExactFunctor_homologyπ_forward Q (D.sc m)) z
  change (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (C.homologyπ m z) = D.homologyπ m w
  exact hπ.trans (congrArg (D.homologyπ m) he)

theorem restrictionHomology_cochainClass
    (D : CochainComplex (ModuleCat S) Nat) (m : Nat)
    (x : literalCochainCycles ((CechCoefficients.resComplex (algebraMap R S)).obj D) m) :
    (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (cochainClass ((CechCoefficients.resComplex (algebraMap R S)).obj D) m x) =
      cochainClass D m ⟨x.val, x.property⟩ := by
  exact (congrArg
      (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (cochainClass_eq_literal _ m x)).trans
    ((restrictionHomology_literalCochainClass R S D m x).trans
      (cochainClass_eq_literal D m ⟨x.val, x.property⟩).symm)

theorem coefficientHomologyMap_cochainClass
    {C : CochainComplex (ModuleCat R) Nat} {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D) (m : Nat)
    (x : literalCochainCycles C m) :
    coefficientHomologyMap R S F m (cochainClass C m x) =
      cochainClass D m
        ⟨F.f m x.val, (cochainCycleMap F m x).property⟩ := by
  exact (congrArg
      (CechCoefficients.homologyRestrictionIso (algebraMap R S) D m).hom
      (cochainClass_naturality F m x)).trans
    (restrictionHomology_cochainClass R S D m (cochainCycleMap F m x))

private theorem coefficientCechHomology_unit
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K : RSheafComplex R T} {L : RSheafComplex S W}
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (A : SectionDGA K) (B : SectionDGA L)
    (h : F.f 0 (cechUnitCochain U A) = cechUnitCochain V B) :
    coefficientHomologyMap R S F 0 (cechHUnit U A) = cechHUnit V B := by
  exact (coefficientHomologyMap_cochainClass R S F 0
    ⟨cechUnitCochain U A, cechUnitCochain_closed U A⟩).trans
      (congrArg (cochainClass (cech V L) 0) (Subtype.ext h))

theorem coefficientHomologyMap_cup
    {C : CochainComplex (ModuleCat R) Nat} {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D)
    (mu : CechProducts.GradedPairing C C C) (nu : CechProducts.GradedPairing D D D)
    (hmu : ∀ a b (x : C.X a) (y : C.X b),
      F.f (a + b) (mu.app a b x y) = nu.app a b (F.f a x) (F.f b y))
    (a b : Nat) (x : C.homology a) (y : C.homology b) :
    coefficientHomologyMap R S F (a + b) (CechProducts.gradedCup mu a b x y) =
      CechProducts.gradedCup nu a b
        (coefficientHomologyMap R S F a x) (coefficientHomologyMap R S F b y) := by
  obtain ⟨z, rfl⟩ := CechProducts.cochainClass_surjective C a x
  obtain ⟨w, rfl⟩ := CechProducts.cochainClass_surjective C b y
  rw [CechProducts.gradedCup_cochainClass, coefficientHomologyMap_cochainClass,
    coefficientHomologyMap_cochainClass, coefficientHomologyMap_cochainClass,
    CechProducts.gradedCup_cochainClass]
  apply congrArg (cochainClass D (a + b))
  exact Subtype.ext (hmu a b z.val w.val)

private theorem coefficientCechHomology_cup
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K : RSheafComplex R T} {L : RSheafComplex S W}
    (F : cech U K ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L))
    (mu : SectionPairing K K K) (nu : SectionPairing L L L)
    (hmu : ∀ a b (x : (cech U K).X a) (y : (cech U K).X b),
      F.f (a + b) (cechPairing U mu a b x y) =
        cechPairing V nu a b (F.f a x) (F.f b y))
    (a b : Nat) (x : (cech U K).homology a) (y : (cech U K).homology b) :
    coefficientHomologyMap R S F (a + b) (cechCup U mu a b x y) =
      cechCup V nu a b (coefficientHomologyMap R S F a x)
        (coefficientHomologyMap R S F b y) := by
  exact coefficientHomologyMap_cup R S F
    (cechGradedPairing U mu) (cechGradedPairing V nu) hmu a b x y

end CoefficientHomologyProducts

section ProjectiveCoefficientProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

private abbrev coefficientCechDRHom (m : Nat) :=
  coefficientHomologyMap R S (projectiveGeometricCoefficientCechComplex R S n) m

private abbrev coefficientDRHom (m : Nat) :=
  geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) m

private theorem coefficientCechDRHom_comparison (m : Nat) :
    coefficientCechDRHom R S n m ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveCechDeRhamComparison S n m).hom =
      (projectiveCechDeRhamComparison R n m).hom ≫ coefficientDRHom R S n m := by
  have h := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (T := TopCat.of (space R n)) (W := TopCat.of (space S n))
    (algebraMap R S) (projectiveOrderedCover R n)
    (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n) m
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic S n),
    CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic R n)] at h
  simpa only [coefficientCechDRHom, coefficientHomologyMap,
    projectiveGeometricCoefficientCechComplex, projectiveCechDeRhamComparison,
    coefficientDRHom, geometricDeRhamCoefficientHom,
    ProjectiveCoefficientCech.coefficientHyperHHom, coefficientDRComplex,
    HdR, Category.assoc] using h

private theorem coefficientCechDRHom_comparison_apply (m : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology m) :
    (coefficientDRHom R S n m).hom ((projectiveCechDeRhamComparison R n m).hom x) =
      (projectiveCechDeRhamComparison S n m).hom ((coefficientCechDRHom R S n m).hom x) := by
  exact coefficientRestriction_square_apply
    (projectiveCechDeRhamComparison R n m).hom
    (projectiveCechDeRhamComparison S n m).hom
    (coefficientCechDRHom R S n m) (coefficientDRHom R S n m)
    (coefficientCechDRHom_comparison R S n m).symm x

private theorem coefficientCechDRHom_cup (a b : Nat)
    (x : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology a)
    (y : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).homology b) :
    coefficientCechDRHom R S n (a + b)
      (cechCup (projectiveOrderedCover R n)
        (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    cechCup (projectiveOrderedCover S n)
      (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (coefficientCechDRHom R S n a x) (coefficientCechDRHom R S n b y) :=
  coefficientCechHomology_cup R S (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (deRhamSectionDGA (toBase R n)).toSectionPairing
    (deRhamSectionDGA (toBase S n)).toSectionPairing
    (projectiveGeometricCoefficientCechComplex_pairing R S n) a b x y

private theorem coefficientCechDRHom_unit :
    coefficientCechDRHom R S n 0
      (cechHUnit (projectiveOrderedCover R n) (deRhamSectionDGA (toBase R n))) =
    cechHUnit (projectiveOrderedCover S n) (deRhamSectionDGA (toBase S n)) := by
  exact coefficientCechHomology_unit R S
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (deRhamSectionDGA (toBase R n)) (deRhamSectionDGA (toBase S n))
    (projectiveGeometricCoefficientCechComplex_unit R S n)


theorem projectiveDeRhamCoefficientHom_cup (a b : Nat)
    (x : HdR (toBase R n) a) (y : HdR (toBase R n) b) :
    coefficientDRHom R S n (a + b)
      (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (coefficientDRHom R S n a x) (coefficientDRHom R S n b y) := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveCechDeRhamComparison R n a) x
  obtain ⟨w, rfl⟩ := coefficientIso_hom_surjective (projectiveCechDeRhamComparison R n b) y
  have hR := projectiveCechDeRhamComparison_cup R n a b z w
  have hC := coefficientCechDRHom_cup R S n a b z w
  have hS := projectiveCechDeRhamComparison_cup S n a b
    ((coefficientCechDRHom R S n a).hom z) ((coefficientCechDRHom R S n b).hom w)
  exact (congrArg (fun u => (coefficientDRHom R S n (a + b)).hom u) hR.symm).trans
    ((coefficientCechDRHom_comparison_apply R S n (a + b) _).trans
      ((congrArg (projectiveCechDeRhamComparison S n (a + b)).hom hC).trans
        (hS.trans (congrArg₂
          (fun (u : HdR (toBase S n) a) (v : HdR (toBase S n) b) =>
            hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b u v)
          (coefficientCechDRHom_comparison_apply R S n a z).symm
          (coefficientCechDRHom_comparison_apply R S n b w).symm))))

theorem projectiveDeRhamCoefficientHom_unit :
    coefficientDRHom R S n 0 (hyperHUnit (deRhamSectionDGA (toBase R n))) =
      hyperHUnit (deRhamSectionDGA (toBase S n)) := by
  exact (congrArg (fun u => (coefficientDRHom R S n 0).hom u)
    (projectiveCechDeRhamComparison_unit R n).symm).trans
    ((coefficientCechDRHom_comparison_apply R S n 0 _).trans
      ((congrArg (projectiveCechDeRhamComparison S n 0).hom
        (coefficientCechDRHom_unit R S n)).trans
        (projectiveCechDeRhamComparison_unit S n)))

theorem betaDR_geom_tmul (m : Nat) (s : S) (x : HdR (toBase R n) m) :
    betaDR_geom R S n m (s ⊗ₜ[R,algebraMap R S] x) = s • coefficientDRHom R S n m x := by
  have h1 : (betaDR_geom R S n m).hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      (coefficientDRHom R S n m).hom x := by
    exact coefficientAdjunction_one (betaDR_geom R S n m) (coefficientDRHom R S n m)
      (geometricDeRhamCoefficientTensor_adjunction (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) m) x
  exact (coefficientExtend_tmul (betaDR_geom R S n m) s x).trans
    (congrArg (fun z : HdR (toBase S n) m => s • z) h1)

theorem betaDR_geom_cup (a b : Nat) (s t : S)
    (x : HdR (toBase R n) a) (y : HdR (toBase R n) b) :
    betaDR_geom R S n (a + b)
      ((s * t) ⊗ₜ[R,algebraMap R S] hyperHCup
        (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y) =
    hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b
      (betaDR_geom R S n a (s ⊗ₜ[R,algebraMap R S] x))
      (betaDR_geom R S n b (t ⊗ₜ[R,algebraMap R S] y)) := by
  exact (betaDR_geom_tmul R S n (a + b) (s * t)
    (hyperHCup (deRhamSectionDGA (toBase R n)).toSectionPairing a b x y)).trans
    ((congrArg (fun z : HdR (toBase S n) (a + b) => (s * t) • z)
      (projectiveDeRhamCoefficientHom_cup R S n a b x y)).trans
      ((coefficientBilinear_smul
        (hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b)
        s t _ _).trans
        (congrArg₂ (fun (u : HdR (toBase S n) a) (v : HdR (toBase S n) b) =>
          hyperHCup (deRhamSectionDGA (toBase S n)).toSectionPairing a b u v)
          (betaDR_geom_tmul R S n a s x).symm
          (betaDR_geom_tmul R S n b t y).symm)))

theorem betaDR_geom_unit :
    betaDR_geom R S n 0 ((1 : S) ⊗ₜ[R,algebraMap R S] hyperHUnit (deRhamSectionDGA (toBase R n))) =
      hyperHUnit (deRhamSectionDGA (toBase S n)) := by
  exact (betaDR_geom_tmul R S n 0 1
    (hyperHUnit (deRhamSectionDGA (toBase R n)))).trans
    ((one_smul S _).trans (projectiveDeRhamCoefficientHom_unit R S n))

end ProjectiveCoefficientProducts
end Projective.GeometricCohomology
end


/-!
## Identity and composition of coefficient maps
-/


noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms

namespace Projective.GeometricCohomology

section CoefficientHomologyFunctoriality

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]

private theorem coefficientCochainClass_surjective
    {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) Nat) (m : Nat) :
    Function.Surjective (cochainClass C m) := by
  intro x
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective (C.homologyπ m)).mp inferInstance x
  refine ⟨⟨C.iCycles m z, cochain_cycles_closed C m z⟩, ?_⟩
  exact (cochainClass_of_cycles C m z).trans hz

theorem coefficientHomologyMap_identity
    (C : CochainComplex (ModuleCat R) Nat)
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R R)).obj C)
    (hF : ∀ i (x : C.X i), F.f i x = x) (m : Nat) (x : C.homology m) :
    coefficientHomologyMap R R F m x = x := by
  obtain ⟨z, rfl⟩ := coefficientCochainClass_surjective C m x
  rw [coefficientHomologyMap_cochainClass]
  apply congrArg (cochainClass C m)
  exact Subtype.ext (hF m z.val)

variable [Algebra R S] [Algebra S T] [Algebra R T]

theorem coefficientHomologyMap_composition
    {C : CochainComplex (ModuleCat R) Nat}
    {D : CochainComplex (ModuleCat S) Nat}
    {E : CochainComplex (ModuleCat T) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D)
    (G : D ⟶ (CechCoefficients.resComplex (algebraMap S T)).obj E)
    (H : C ⟶ (CechCoefficients.resComplex (algebraMap R T)).obj E)
    (h : ∀ i (x : C.X i), G.f i (F.f i x) = H.f i x)
    (m : Nat) (x : C.homology m) :
    coefficientHomologyMap S T G m (coefficientHomologyMap R S F m x) =
      coefficientHomologyMap R T H m x := by
  obtain ⟨z, rfl⟩ := coefficientCochainClass_surjective C m x
  rw [coefficientHomologyMap_cochainClass, coefficientHomologyMap_cochainClass,
    coefficientHomologyMap_cochainClass]
  apply congrArg (cochainClass E m)
  exact Subtype.ext (h m z.val)

theorem coefficientHomologyMap_smul
    {C : CochainComplex (ModuleCat R) Nat} {D : CochainComplex (ModuleCat S) Nat}
    (F : C ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D)
    (m : Nat) (r : R) (x : C.homology m) :
    coefficientHomologyMap R S F m (r • x) =
      algebraMap R S r • coefficientHomologyMap R S F m x :=
  (coefficientHomologyMap R S F m).hom.map_smul r x

end CoefficientHomologyFunctoriality

section FlatCoefficientPureTensors

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

theorem betaDR_alg_one (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_alg R S n m ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      coefficientHomologyMap R S (projectiveTotalCoefficientMap R S n) m x :=
  ConcreteCategory.congr_hom (betaDR_alg_adjunction R S n m) x

theorem betaH_alg_one (q a : Nat)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_alg R S n q a ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      coefficientHomologyMap R S (projectiveCechCoefficientMap R S n q) a x :=
  ConcreteCategory.congr_hom (betaH_alg_adjunction R S n q a) x

theorem betaDR_alg_tmul (m : Nat) (s : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_alg R S n m (s ⊗ₜ[R, algebraMap R S] x) =
      s • coefficientHomologyMap R S (projectiveTotalCoefficientMap R S n) m x := by
  exact (coefficientExtend_tmul (betaDR_alg R S n m) s x).trans
    (congrArg (fun z : (ambientStandardCechTotalComplex S n 0).homology m => s • z)
      (betaDR_alg_one R S n m x))

theorem betaH_alg_tmul (q a : Nat) (s : S)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x) =
      s • coefficientHomologyMap R S (projectiveCechCoefficientMap R S n q) a x := by
  exact (coefficientExtend_tmul (betaH_alg R S n q a) s x).trans
    (congrArg (fun z : (ambientStandardCechComplex S n q).homology a => s • z)
      (betaH_alg_one R S n q a x))

theorem betaDR_geom_comparison_tmul (m : Nat) (s : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_geom R S n m
        (s ⊗ₜ[R, algebraMap R S] (projectiveDeRhamComparison R n m).hom x) =
      (projectiveDeRhamComparison S n m).hom
        (betaDR_alg R S n m (s ⊗ₜ[R, algebraMap R S] x)) := by
  exact coefficientTensor_square_apply
    (projectiveDeRhamComparison R n m).hom (projectiveDeRhamComparison S n m).hom
    (betaDR_alg R S n m) (betaDR_geom R S n m)
    (projectiveDeRhamCoefficient_square R S n m) s x

theorem betaH_geom_comparison_tmul (q a : Nat) (s : S)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_geom R S n q a
        (s ⊗ₜ[R, algebraMap R S] (projectiveHodgeComparison R n q a).hom x) =
      (projectiveHodgeComparison S n q a).hom
        (betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x)) := by
  exact coefficientTensor_square_apply
    (projectiveHodgeComparison R n q a).hom (projectiveHodgeComparison S n q a).hom
    (betaH_alg R S n q a) (betaH_geom R S n q a)
    (projectiveHodgeCoefficient_square R S n q a) s x

end FlatCoefficientPureTensors

section FlatCoefficientIdentity

variable (R : Type) [CommRing R] (n : Nat)

theorem betaDR_alg_identity (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    betaDR_alg R R n m ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  rw [betaDR_alg_one]
  apply coefficientHomologyMap_identity
  intro i z
  exact (projectiveTotalCoefficientMap_f_apply R R n i z).trans
    (projectiveTotalCoefficientForm_identity R n 0 i z)

theorem betaH_alg_identity (q a : Nat)
    (x : (ambientStandardCechComplex R n q).homology a) :
    betaH_alg R R n q a ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  rw [betaH_alg_one]
  apply coefficientHomologyMap_identity
  intro i z
  exact (projectiveCechCoefficientMap_f_apply R R n q i z).trans
    (projectiveCechCoefficientForm_identity R n i q z)

theorem betaDR_geom_identity (m : Nat) (x : HdR (toBase R n) m) :
    betaDR_geom R R n m ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveDeRhamComparison R n m) x
  exact (betaDR_geom_comparison_tmul R R n m 1 z).trans
    (congrArg (projectiveDeRhamComparison R n m).hom (betaDR_alg_identity R n m z))

theorem betaH_geom_identity (q a : Nat) (x : HodgeH (toBase R n) q a) :
    betaH_geom R R n q a ((1 : R) ⊗ₜ[R, algebraMap R R] x) = x := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveHodgeComparison R n q a) x
  exact (betaH_geom_comparison_tmul R R n q a 1 z).trans
    (congrArg (projectiveHodgeComparison R n q a).hom (betaH_alg_identity R n q a z))

end FlatCoefficientIdentity

section FlatCoefficientComposition

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Flat R S] [Module.Flat S T] (n : Nat)

include S in
theorem projectiveFlatComposite : Module.Flat R T := Module.Flat.trans R S T

omit [Module.Flat R S] [Module.Flat S T] in
theorem projectiveTotalCoefficientHomology_composition (m : Nat)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    coefficientHomologyMap S T (projectiveTotalCoefficientMap S T n) m
        (coefficientHomologyMap R S (projectiveTotalCoefficientMap R S n) m x) =
      coefficientHomologyMap R T (projectiveTotalCoefficientMap R T n) m x := by
  apply coefficientHomologyMap_composition
  intro i z
  exact (congrArg (fun w => (projectiveTotalCoefficientMap S T n).f i w)
      (projectiveTotalCoefficientMap_f_apply R S n i z)).trans
    ((projectiveTotalCoefficientMap_f_apply S T n i _).trans
      ((projectiveTotalCoefficientForm_composition R S T n 0 i z).trans
        (projectiveTotalCoefficientMap_f_apply R T n i z).symm))

omit [Module.Flat R S] [Module.Flat S T] in
theorem projectiveCechCoefficientHomology_composition (q a : Nat)
    (x : (ambientStandardCechComplex R n q).homology a) :
    coefficientHomologyMap S T (projectiveCechCoefficientMap S T n q) a
        (coefficientHomologyMap R S (projectiveCechCoefficientMap R S n q) a x) =
      coefficientHomologyMap R T (projectiveCechCoefficientMap R T n q) a x := by
  apply coefficientHomologyMap_composition
  intro i z
  exact (congrArg (fun w => (projectiveCechCoefficientMap S T n q).f i w)
      (projectiveCechCoefficientMap_f_apply R S n q i z)).trans
    ((projectiveCechCoefficientMap_f_apply S T n q i _).trans
      ((projectiveCechCoefficientForm_composition R S T n i q z).trans
        (projectiveCechCoefficientMap_f_apply R T n q i z).symm))

theorem betaDR_alg_composition (m : Nat) (s : S) (t : T)
    (x : (ambientStandardCechTotalComplex R n 0).homology m) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaDR_alg S T n m
        (t ⊗ₜ[S, algebraMap S T] (betaDR_alg R S n m (s ⊗ₜ[R, algebraMap R S] x))) =
      betaDR_alg R T n m ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  rw [betaDR_alg_tmul, betaDR_alg_tmul, betaDR_alg_tmul,
    coefficientHomologyMap_smul, projectiveTotalCoefficientHomology_composition,
    mul_smul]

theorem betaH_alg_composition (q a : Nat) (s : S) (t : T)
    (x : (ambientStandardCechComplex R n q).homology a) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaH_alg S T n q a
        (t ⊗ₜ[S, algebraMap S T] (betaH_alg R S n q a (s ⊗ₜ[R, algebraMap R S] x))) =
      betaH_alg R T n q a ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  rw [betaH_alg_tmul, betaH_alg_tmul, betaH_alg_tmul,
    coefficientHomologyMap_smul, projectiveCechCoefficientHomology_composition,
    mul_smul]

theorem betaDR_geom_composition (m : Nat) (s : S) (t : T) (x : HdR (toBase R n) m) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaDR_geom S T n m
        (t ⊗ₜ[S, algebraMap S T] (betaDR_geom R S n m (s ⊗ₜ[R, algebraMap R S] x))) =
      betaDR_geom R T n m ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  let : Module.Flat R T := projectiveFlatComposite R S T
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveDeRhamComparison R n m) x
  rw [betaDR_geom_comparison_tmul, betaDR_geom_comparison_tmul,
    betaDR_geom_comparison_tmul, betaDR_alg_composition]

theorem betaH_geom_composition (q a : Nat) (s : S) (t : T)
    (x : HodgeH (toBase R n) q a) :
    letI : Module.Flat R T := projectiveFlatComposite R S T
    betaH_geom S T n q a
        (t ⊗ₜ[S, algebraMap S T] (betaH_geom R S n q a (s ⊗ₜ[R, algebraMap R S] x))) =
      betaH_geom R T n q a ((t * algebraMap S T s) ⊗ₜ[R, algebraMap R T] x) := by
  let : Module.Flat R T := projectiveFlatComposite R S T
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveHodgeComparison R n q a) x
  rw [betaH_geom_comparison_tmul, betaH_geom_comparison_tmul,
    betaH_geom_comparison_tmul, betaH_alg_composition]

end FlatCoefficientComposition

end Projective.GeometricCohomology


/-!
## Coefficient compatibility with the algebraic total product and unit
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
open Projective Projective.Hypersurface Projective.DifferentialForms
namespace Projective.GeometricCohomology

section ProjectiveAlgebraicCoefficientProducts

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

theorem betaDR_alg_cup (a b : Nat) (s t : S)
    (x : (ambientStandardCechTotalComplex R n 0).homology a)
    (y : (ambientStandardCechTotalComplex R n 0).homology b) :
    betaDR_alg R S n (a + b)
      ((s * t) ⊗ₜ[R, algebraMap R S] projectiveTotalCup R n a b x y) =
    projectiveTotalCup S n a b
      (betaDR_alg R S n a (s ⊗ₜ[R, algebraMap R S] x))
      (betaDR_alg R S n b (t ⊗ₜ[R, algebraMap R S] y)) := by
  apply (projectiveDeRhamComparison S n (a + b)).toLinearEquiv.injective
  change (projectiveDeRhamComparison S n (a + b)).hom _ =
    (projectiveDeRhamComparison S n (a + b)).hom _
  rw [← betaDR_geom_comparison_tmul, projectiveDeRhamComparison_cup,
    projectiveDeRhamComparison_cup, betaDR_geom_cup,
    betaDR_geom_comparison_tmul, betaDR_geom_comparison_tmul]

theorem betaDR_alg_unit :
    betaDR_alg R S n 0 ((1 : S) ⊗ₜ[R, algebraMap R S] projectiveTotalUnit R n) =
      projectiveTotalUnit S n := by
  apply (projectiveDeRhamComparison S n 0).toLinearEquiv.injective
  change (projectiveDeRhamComparison S n 0).hom _ =
    (projectiveDeRhamComparison S n 0).hom _
  rw [← betaDR_geom_comparison_tmul, projectiveDeRhamComparison_unit,
    projectiveDeRhamComparison_unit, betaDR_geom_unit]

end ProjectiveAlgebraicCoefficientProducts
end Projective.GeometricCohomology
end


/-!
## Coefficient compatibility with Hodge products and the unit
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct ChangeOfRings
namespace Projective.GeometricCohomology

section ConcentratedSectionProducts
variable {R : Type} [CommRing R] {T : TopCat.{0}}

def degreeZeroSectionPairing {M N P : RSheaf R T} (mu : SectionBilinear M N P) :
    SectionPairing (degreeZero M) (degreeZero N) (degreeZero P) where
  pairing q t := by
    cases q with
    | zero =>
      cases t with
      | zero => exact mu
      | succ t => exact { app := fun _ => 0, naturality := by intros; simp }
    | succ q => exact { app := fun _ => 0, naturality := by intros; simp }
  leibniz q t V x y := by
    have hd (M : RSheaf R T) (a b : Nat) : (degreeZero M).d a b = 0 :=
      HomologicalComplex.single_obj_d _ _ _ _ _
    have hz (M : RSheaf R T) (a b : Nat)
        (z : ((degreeZero M).X a).obj.obj (op V)) :
        (((degreeZero M).d a b).hom.app (op V)) z = 0 := by
      rw [hd M a b]
      rfl
    simp only [hz, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

theorem degreeZeroSection_subsingleton (M : RSheaf R T) (q : Nat) (hq : q ≠ 0)
    (V : Opens T) : Subsingleton (((degreeZero M).X q).obj.obj (op V)) := by
  apply ModuleCat.subsingleton_of_isZero
  let F := TopCat.Sheaf.forget (ModuleCat R) T ⋙
    (evaluation _ (ModuleCat R)).obj (op V)
  let : F.PreservesZeroMorphisms := ⟨by intro M N; rfl⟩
  exact F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ q hq)

def degreeZeroSectionDGA {K : RSheafComplex R T} (A : SectionDGA K) :
    SectionDGA (degreeZero (K.X 0)) where
  toSectionPairing := degreeZeroSectionPairing (A.pairing 0 0)
  unit := A.unit
  unit_naturality := A.unit_naturality
  unit_closed V := by
    rw [show (degreeZero (K.X 0)).d 0 1 = 0 from
      HomologicalComplex.single_obj_d _ _ _ _ _]
    rfl
  unit_left q V x := by
    cases q with
    | zero => exact A.unit_left 0 V x
    | succ q =>
      let := degreeZeroSection_subsingleton (K.X 0) (q + 1) (by omega) V
      exact Subsingleton.elim _ _
  unit_right q V x := by
    cases q with
    | zero => exact A.unit_right 0 V x
    | succ q =>
      let := degreeZeroSection_subsingleton (K.X 0) (q + 1) (by omega) V
      exact Subsingleton.elim _ _
  assoc q t u V x y z := by
    by_cases h : q + (t + u) = 0
    · obtain ⟨rfl, ht⟩ := Nat.add_eq_zero_iff.mp h
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp ht
      exact A.assoc 0 0 0 V x y z
    · let := degreeZeroSection_subsingleton (K.X 0) (q + (t + u)) h V
      exact Subsingleton.elim _ _

end ConcentratedSectionProducts

section IntrinsicHodgeProducts
variable {R : Type} [CommRing R] {X : Scheme}
  (p : X ⟶ Spec (CommRingCat.of R))

/-- The exterior product of forms, viewed as a pairing of concentrated sheaf complexes. -/
def hodgeSectionPairing (q t : Nat) :
    SectionPairing
      (degreeZero ((baseLinear p).obj (omega p q)))
      (degreeZero ((baseLinear p).obj (omega p t)))
      (degreeZero ((baseLinear p).obj (omega p (q + t)))) :=
  degreeZeroSectionPairing ((deRhamSectionDGA p).pairing q t)

@[simp] theorem hodgeSectionPairing_zero (q t : Nat) :
    (hodgeSectionPairing p q t).pairing 0 0 =
      (deRhamSectionDGA p).pairing q t := rfl

/-- Hodge products use the exterior section pairing and the Godement cup construction. -/
def hodgeCup (q t a b : Nat) :
    HodgeH p q a →ₗ[R] HodgeH p t b →ₗ[R] HodgeH p (q + t) (a + b) :=
  hyperHCup (hodgeSectionPairing p q t) a b

/-- The degree-zero exterior algebra supplies the intrinsic Hodge unit. -/
def hodgeSectionDGA :
    SectionDGA (degreeZero ((baseLinear p).obj (omega p 0))) :=
  degreeZeroSectionDGA (deRhamSectionDGA p)

def hodgeUnit : HodgeH p 0 0 := hyperHUnit (hodgeSectionDGA p)

end IntrinsicHodgeProducts

section ProjectiveHodgeCechProducts
variable (R : Type) [CommRing R] (n : Nat)

def projectiveCechHodgeComparison (q a : Nat) :
    (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a ≅
      HodgeH (toBase R n) q a :=
  cechComparison (projectiveOrderedCover R n)
    (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
    (projectiveRow_acyclic R n q) a

theorem projectiveCechHodgeComparison_cup (q t a b : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a)
    (y : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) t)))).homology b) :
    (projectiveCechHodgeComparison R n (q + t) (a + b)).hom
      (cechCup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t) a b x y) =
    hodgeCup (toBase R n) q t a b
      ((projectiveCechHodgeComparison R n q a).hom x)
      ((projectiveCechHodgeComparison R n t b).hom y) :=
  cechComparison_cup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t)
    (projectiveRow_acyclic R n q) (projectiveRow_acyclic R n t)
    (projectiveRow_acyclic R n (q + t)) a b x y

theorem projectiveCechHodgeComparison_unit :
    (projectiveCechHodgeComparison R n 0 0).hom
      (cechHUnit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))) =
      hodgeUnit (toBase R n) :=
  cechComparison_unit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))
    (projectiveRow_acyclic R n 0)

/-- The ordered Cech wedge is transported through the already constructed row isomorphisms. -/
def projectiveHodgeRowCup (q t a b : Nat) :
    (ambientStandardCechComplex R n q).homology a →ₗ[R]
      (ambientStandardCechComplex R n t).homology b →ₗ[R]
        (ambientStandardCechComplex R n (q + t)).homology (a + b) :=
  ((cechCup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t) a b).compl₁₂
    (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n q) a).hom.hom
    (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n t) b).hom.hom).compr₂
      (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n (q + t)) (a + b)).inv.hom

def projectiveHodgeRowUnit : (ambientStandardCechComplex R n 0).homology 0 :=
  (HomologicalComplex.homologyMapIso (projectiveRowCechIso R n 0) 0).inv
    (cechHUnit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n)))

theorem projectiveHodgeComparison_cup (q t a b : Nat)
    (x : (ambientStandardCechComplex R n q).homology a)
    (y : (ambientStandardCechComplex R n t).homology b) :
    (projectiveHodgeComparison R n (q + t) (a + b)).hom (projectiveHodgeRowCup R n q t a b x y) =
      hodgeCup (toBase R n) q t a b
        ((projectiveHodgeComparison R n q a).hom x)
        ((projectiveHodgeComparison R n t b).hom y) := by
  change (projectiveCechHodgeComparison R n (q + t) (a + b)).hom
    ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n (q + t)) (a + b)).hom
      ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n (q + t)) (a + b)).inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact projectiveCechHodgeComparison_cup R n q t a b _ _

theorem projectiveHodgeComparison_unit :
    (projectiveHodgeComparison R n 0 0).hom (projectiveHodgeRowUnit R n) =
      hodgeUnit (toBase R n) := by
  change (projectiveCechHodgeComparison R n 0 0).hom
    ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n 0) 0).hom
      ((HomologicalComplex.homologyMapIso (projectiveRowCechIso R n 0) 0).inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact projectiveCechHodgeComparison_unit R n

end ProjectiveHodgeCechProducts

section HodgeCoefficientCochainProducts
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

private theorem coefficientConcentratedCech_inject
    {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
    {T W : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover T I) (g : W ⟶ T) (V : FinOpenCover W I)
    (hV : ProjectiveCoefficientCech.pullbackCover U g = V)
    {M : RSheaf k T} {N : RSheaf l W}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat k) g).obj
      ((CechCoefficients.forgetSheaf rho W).obj N)) (a : Nat) :
    cechInject U (degreeZero M) a 0 a (Nat.add_zero a) ≫
        (ProjectiveCoefficientCech.coefficientComplexTo rho U g V hV
          (coefficientDegreeZeroComplex rho g alpha)).f a =
      ProjectiveCoefficientCech.coefficientTermTo rho U g V hV alpha a ≫
        (ModuleCat.restrictScalars rho).map
          (cechInject V (degreeZero N) a 0 a (Nat.add_zero a)) := by
  have h := ProjectiveCoefficientCech.coefficientComplexTo_inject rho U g V hV
    (coefficientDegreeZeroComplex rho g alpha) a 0 a (Nat.add_zero a)
  rw [coefficientDegreeZeroComplex_f_zero] at h
  exact h

theorem projectiveGeometricCoefficientHodgeCechComplex_inject (q a : Nat)
    (x : OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) :
    (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a
      (cechInject (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
        a 0 a (by simp) x) =
    cechInject (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      a 0 a (by simp) (projectiveGeometricCoefficientRow R S n q a x) := by
  have hApply
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of k))
      (pX : X ⟶ Spec (CommRingCat.of l))
      {I : Type} [Fintype I] [LinearOrder I]
      (U : FinOpenCover (TopCat.of Y) I) (V : FinOpenCover (TopCat.of X) I)
      (q a : Nat) (ha : a + 0 = a)
      (F : cech U (degreeZero ((baseLinear pY).obj (omega pY q))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX q)))))
      (G : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY q)) a) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX q)) a)))
      (h : cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
          a 0 a ha ≫ F.f a =
        G ≫ (ModuleCat.restrictScalars rho).map
          (cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
            a 0 a ha))
      (x : OrderedSections.cochains U ((baseLinear pY).obj (omega pY q)) a) :
      F.f a (cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
        a 0 a ha x) =
      cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
        a 0 a ha (G x) := by
    as_aux_lemma =>
      exact ConcreteCategory.congr_hom h x
  exact hApply (algebraMap R S) (toBase R n) (toBase S n)
    (projectiveOrderedCover R n) (projectiveOrderedCover S n) q a (by simp)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientRow R S n q a)
    (projectiveCoefficientHodge_inject R S n q a) x


private theorem degreeZeroCech_inject_surjective
    {k : Type} [CommRing k] {T : TopCat.{0}}
    {I : Type} [Fintype I] [LinearOrder I]
    (U : FinOpenCover T I) (M : RSheaf k T) (a : Nat) :
    Function.Surjective (cechInject U (degreeZero M) a 0 a (by simp)) := by
  rw [← OrderedSections.rowTotalIso_hom_f U M a]
  exact (ConcreteCategory.bijective_of_isIso ((OrderedSections.rowTotalIso U M).hom.f a)).2

private theorem coefficientDegreeZeroCechPairing_inject
    {k : Type} [CommRing k] {T : TopCat.{0}}
    {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover T I)
    {M N P : RSheaf k T} (mu : SectionBilinear M N P)
    (a b : Nat) (x : coverTerm U M a) (y : coverTerm U N b) :
    cechPairing U (degreeZeroSectionPairing mu) a b
      (cechInject U (degreeZero M) a 0 a (Nat.add_zero a) x)
      (cechInject U (degreeZero N) b 0 b (Nat.add_zero b) y) =
    cechInject U (degreeZero P) (a + b) 0 (a + b) (Nat.add_zero (a + b))
      (CechProducts.orderedPairing U mu a b x y) := by
  have h := cechPairing_inject U (degreeZeroSectionPairing mu)
    a b a 0 b 0 (Nat.add_zero a) (Nat.add_zero b) x y
  have hzero : cechBidegreePairing U (degreeZeroSectionPairing mu) a 0 b 0 x y =
      CechProducts.orderedPairing U mu a b x y := by
    change (-1 : k) ^ (0 * b) • CechProducts.orderedPairing U mu a b x y = _
    rw [Nat.zero_mul, pow_zero, one_smul]
  exact h.trans (congrArg (fun z : coverTerm U P (a + b) =>
    cechInject U (degreeZero P) (a + b) 0 (a + b) (Nat.add_zero (a + b)) z) hzero)

private theorem hodgeCechPairing_inject
    {k : Type} [CommRing k] {X : Scheme}
    (p : X ⟶ Spec (CommRingCat.of k))
    {I : Type} [Fintype I] [LinearOrder I] (U : FinOpenCover (TopCat.of X) I)
    (q t a b : Nat)
    (x : coverTerm U ((baseLinear p).obj (omega p q)) a)
    (y : coverTerm U ((baseLinear p).obj (omega p t)) b) :
    cechPairing U (hodgeSectionPairing p q t) a b
      (cechInject U (degreeZero ((baseLinear p).obj (omega p q))) a 0 a (by simp) x)
      (cechInject U (degreeZero ((baseLinear p).obj (omega p t))) b 0 b (by simp) y) =
    cechInject U (degreeZero ((baseLinear p).obj (omega p (q + t))))
      (a + b) 0 (a + b) (by simp)
      (CechProducts.orderedPairing U ((deRhamSectionDGA p).pairing q t) a b x y) := by
  exact coefficientDegreeZeroCechPairing_inject U
    ((deRhamSectionDGA p).pairing q t) a b x y


theorem projectiveGeometricCoefficientHodgeCechComplex_pairing (q t a b : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).X a)
    (y : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) t)))).X b) :
    (projectiveGeometricCoefficientHodgeCechComplex R S n (q + t)).f (a + b)
      (cechPairing (projectiveOrderedCover R n)
        (hodgeSectionPairing (toBase R n) q t) a b x y) =
    cechPairing (projectiveOrderedCover S n) (hodgeSectionPairing (toBase S n) q t) a b
      ((projectiveGeometricCoefficientHodgeCechComplex R S n q).f a x)
      ((projectiveGeometricCoefficientHodgeCechComplex R S n t).f b y) := by
  have hScheme
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of k))
      (pX : X ⟶ Spec (CommRingCat.of l))
      {I : Type} [Fintype I] [LinearOrder I]
      (U : FinOpenCover (TopCat.of Y) I) (V : FinOpenCover (TopCat.of X) I)
      (q t a b : Nat)
      (ha : a + 0 = a) (hb : b + 0 = b) (hab : (a + b) + 0 = a + b)
      (Fq : cech U (degreeZero ((baseLinear pY).obj (omega pY q))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX q)))))
      (Ft : cech U (degreeZero ((baseLinear pY).obj (omega pY t))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX t)))))
      (Fqt : cech U (degreeZero ((baseLinear pY).obj (omega pY (q + t)))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX (q + t))))))
      (Gq : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY q)) a) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX q)) a)))
      (Gt : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY t)) b) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX t)) b)))
      (Gqt : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY (q + t))) (a + b)) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX (q + t))) (a + b))))
      (hq : ∀ u : OrderedSections.cochains U ((baseLinear pY).obj (omega pY q)) a,
        Fq.f a (cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
          a 0 a ha u) =
        cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
          a 0 a ha (Gq u))
      (ht : ∀ v : OrderedSections.cochains U ((baseLinear pY).obj (omega pY t)) b,
        Ft.f b (cechInject U (degreeZero ((baseLinear pY).obj (omega pY t)))
          b 0 b hb v) =
        cechInject V (degreeZero ((baseLinear pX).obj (omega pX t)))
          b 0 b hb (Gt v))
      (hqt : ∀ z : OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY (q + t))) (a + b),
        Fqt.f (a + b) (cechInject U
          (degreeZero ((baseLinear pY).obj (omega pY (q + t))))
          (a + b) 0 (a + b) hab z) =
        cechInject V (degreeZero ((baseLinear pX).obj (omega pX (q + t))))
          (a + b) 0 (a + b) hab (Gqt z))
      (hrow : ∀ (u : doubleTerm U (deRham pY) a q)
          (v : doubleTerm U (deRham pY) b t),
        Gqt (CechProducts.orderedPairing U ((deRhamSectionDGA pY).pairing q t)
          a b u v) =
        CechProducts.orderedPairing V ((deRhamSectionDGA pX).pairing q t)
          a b (Gq u) (Gt v))
      (x : (cech U (degreeZero ((baseLinear pY).obj (omega pY q)))).X a)
      (y : (cech U (degreeZero ((baseLinear pY).obj (omega pY t)))).X b) :
      Fqt.f (a + b) (cechPairing U (hodgeSectionPairing pY q t) a b x y) =
      cechPairing V (hodgeSectionPairing pX q t) a b (Fq.f a x) (Ft.f b y) := by
    as_aux_lemma =>
      obtain ⟨x', rfl⟩ := degreeZeroCech_inject_surjective U
        ((baseLinear pY).obj (omega pY q)) a x
      obtain ⟨y', rfl⟩ := degreeZeroCech_inject_surjective U
        ((baseLinear pY).obj (omega pY t)) b y
      rw [hodgeCechPairing_inject, hqt, hq, ht, hodgeCechPairing_inject]
      exact congrArg
        (cechInject V (degreeZero ((baseLinear pX).obj (omega pX (q + t))))
          (a + b) 0 (a + b) hab) (hrow x' y')
  exact hScheme (algebraMap R S) (toBase R n) (toBase S n)
    (projectiveOrderedCover R n) (projectiveOrderedCover S n) q t a b
    (by simp) (by simp)
    (by
      refine (?_ : ∀ i : Nat, i + 0 = i) (a + b)
      intro i
      simp)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n t)
    (projectiveGeometricCoefficientHodgeCechComplex R S n (q + t))
    (projectiveGeometricCoefficientRow R S n q a)
    (projectiveGeometricCoefficientRow R S n t b)
    (projectiveGeometricCoefficientRow R S n (q + t) (a + b))
    (projectiveGeometricCoefficientHodgeCechComplex_inject R S n q a)
    (projectiveGeometricCoefficientHodgeCechComplex_inject R S n t b)
    (projectiveGeometricCoefficientHodgeCechComplex_inject R S n (q + t) (a + b))
    (fun u v => projectiveGeometricCoefficientRow_orderedPairing R S n a q b t u v)
    x y

theorem projectiveGeometricCoefficientHodgeCechComplex_unit :
    (projectiveGeometricCoefficientHodgeCechComplex R S n 0).f 0
      (cechUnitCochain (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))) =
      cechUnitCochain (projectiveOrderedCover S n) (hodgeSectionDGA (toBase S n)) := by
  apply coefficientCechUnit
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientHodgeCechComplex R S n 0)
    (projectiveGeometricCoefficientRow R S n 0 0)
    (hodgeSectionDGA (toBase R n)) (hodgeSectionDGA (toBase S n))
    (projectiveCoefficientHodge_inject R S n 0 0)
  funext J
  exact (projectiveGeometricCoefficientRow_apply R S n 0 0 _ J).trans
    (projectiveCoefficientOrderedSectionMap_unit R S n J.val)


end HodgeCoefficientCochainProducts

section CoefficientHomologyThreeComplexProducts
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientHomologyMap_pairing
    {C₁ C₂ C₃ : CochainComplex (ModuleCat R) Nat}
    {D₁ D₂ D₃ : CochainComplex (ModuleCat S) Nat}
    (F₁ : C₁ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D₁)
    (F₂ : C₂ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D₂)
    (F₃ : C₃ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj D₃)
    (mu : CechProducts.GradedPairing C₁ C₂ C₃)
    (nu : CechProducts.GradedPairing D₁ D₂ D₃)
    (hmu : ∀ a b (x : C₁.X a) (y : C₂.X b),
      F₃.f (a + b) (mu.app a b x y) = nu.app a b (F₁.f a x) (F₂.f b y))
    (a b : Nat) (x : C₁.homology a) (y : C₂.homology b) :
    coefficientHomologyMap R S F₃ (a + b) (CechProducts.gradedCup mu a b x y) =
      CechProducts.gradedCup nu a b
        (coefficientHomologyMap R S F₁ a x) (coefficientHomologyMap R S F₂ b y) := by
  obtain ⟨z, rfl⟩ := CechProducts.cochainClass_surjective C₁ a x
  obtain ⟨w, rfl⟩ := CechProducts.cochainClass_surjective C₂ b y
  rw [CechProducts.gradedCup_cochainClass, coefficientHomologyMap_cochainClass,
    coefficientHomologyMap_cochainClass, coefficientHomologyMap_cochainClass,
    CechProducts.gradedCup_cochainClass]
  apply congrArg (cochainClass D₃ (a + b))
  exact Subtype.ext (hmu a b z.val w.val)

private theorem coefficientCechHomology_pairing
    {T W : TopCat.{0}} {I J : Type}
    [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (U : FinOpenCover T I) (V : FinOpenCover W J)
    {K₁ K₂ K₃ : RSheafComplex R T} {L₁ L₂ L₃ : RSheafComplex S W}
    (F₁ : cech U K₁ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L₁))
    (F₂ : cech U K₂ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L₂))
    (F₃ : cech U K₃ ⟶ (CechCoefficients.resComplex (algebraMap R S)).obj (cech V L₃))
    (mu : SectionPairing K₁ K₂ K₃) (nu : SectionPairing L₁ L₂ L₃)
    (hmu : ∀ a b (x : (cech U K₁).X a) (y : (cech U K₂).X b),
      F₃.f (a + b) (cechPairing U mu a b x y) =
        cechPairing V nu a b (F₁.f a x) (F₂.f b y))
    (a b : Nat) (x : (cech U K₁).homology a) (y : (cech U K₂).homology b) :
    coefficientHomologyMap R S F₃ (a + b) (cechCup U mu a b x y) =
      cechCup V nu a b (coefficientHomologyMap R S F₁ a x)
        (coefficientHomologyMap R S F₂ b y) := by
  exact coefficientHomologyMap_pairing R S F₁ F₂ F₃
    (cechGradedPairing U mu) (cechGradedPairing V nu) hmu a b x y

end CoefficientHomologyThreeComplexProducts

section HodgeCoefficientProducts
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] (n : Nat)

abbrev projectiveHodgeCoefficientHom (q a : Nat) :=
  geometricHodgeCoefficientHom (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) q a

private abbrev coefficientCechHodgeHom (q a : Nat) :=
  coefficientHomologyMap R S (projectiveGeometricCoefficientHodgeCechComplex R S n q) a

private theorem coefficientCechHodgeHom_comparison (q a : Nat) :
    coefficientCechHodgeHom R S n q a ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveCechHodgeComparison S n q a).hom =
      (projectiveCechHodgeComparison R n q a).hom ≫ projectiveHodgeCoefficientHom R S n q a := by
  have h := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (algebraMap R S) (projectiveOrderedCover R n)
    (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientHodgeComplex R S n q) a
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic S n q),
    CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic R n q)] at h
  simpa only [coefficientCechHodgeHom, coefficientHomologyMap,
    projectiveGeometricCoefficientHodgeCechComplex, projectiveCechHodgeComparison,
    projectiveHodgeCoefficientHom, geometricHodgeCoefficientHom,
    coefficientSheafHHom, ProjectiveCoefficientCech.coefficientHyperHHom,
    coefficientHodgeComplex, Category.assoc] using h

private theorem coefficientCechHodgeHom_comparison_apply (q a : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a) :
    (projectiveHodgeCoefficientHom R S n q a).hom
        ((projectiveCechHodgeComparison R n q a).hom x) =
      (projectiveCechHodgeComparison S n q a).hom
        ((coefficientCechHodgeHom R S n q a).hom x) := by
  exact coefficientRestriction_square_apply
    (projectiveCechHodgeComparison R n q a).hom
    (projectiveCechHodgeComparison S n q a).hom
    (coefficientCechHodgeHom R S n q a) (projectiveHodgeCoefficientHom R S n q a)
    (coefficientCechHodgeHom_comparison R S n q a).symm x

private theorem coefficientCechHodgeHom_cup (q t a b : Nat)
    (x : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).homology a)
    (y : (cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) t)))).homology b) :
    coefficientCechHodgeHom R S n (q + t) (a + b)
      (cechCup (projectiveOrderedCover R n) (hodgeSectionPairing (toBase R n) q t) a b x y) =
    cechCup (projectiveOrderedCover S n) (hodgeSectionPairing (toBase S n) q t) a b
      (coefficientCechHodgeHom R S n q a x) (coefficientCechHodgeHom R S n t b y) :=
  coefficientCechHomology_pairing R S
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n t)
    (projectiveGeometricCoefficientHodgeCechComplex R S n (q + t))
    (hodgeSectionPairing (toBase R n) q t)
    (hodgeSectionPairing (toBase S n) q t)
    (projectiveGeometricCoefficientHodgeCechComplex_pairing R S n q t) a b x y

private theorem coefficientCechHodgeHom_unit :
    coefficientCechHodgeHom R S n 0 0
      (cechHUnit (projectiveOrderedCover R n) (hodgeSectionDGA (toBase R n))) =
      cechHUnit (projectiveOrderedCover S n) (hodgeSectionDGA (toBase S n)) := by
  exact coefficientCechHomology_unit R S
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveGeometricCoefficientHodgeCechComplex R S n 0)
    (hodgeSectionDGA (toBase R n)) (hodgeSectionDGA (toBase S n))
    (projectiveGeometricCoefficientHodgeCechComplex_unit R S n)


theorem projectiveHodgeCoefficientHom_cup (q t a b : Nat)
    (x : HodgeH (toBase R n) q a) (y : HodgeH (toBase R n) t b) :
    projectiveHodgeCoefficientHom R S n (q + t) (a + b)
      (hodgeCup (toBase R n) q t a b x y) =
    hodgeCup (toBase S n) q t a b
      (projectiveHodgeCoefficientHom R S n q a x)
      (projectiveHodgeCoefficientHom R S n t b y) := by
  obtain ⟨z, rfl⟩ := coefficientIso_hom_surjective (projectiveCechHodgeComparison R n q a) x
  obtain ⟨w, rfl⟩ := coefficientIso_hom_surjective (projectiveCechHodgeComparison R n t b) y
  have hR := projectiveCechHodgeComparison_cup R n q t a b z w
  have hC := coefficientCechHodgeHom_cup R S n q t a b z w
  have hS := projectiveCechHodgeComparison_cup S n q t a b
    ((coefficientCechHodgeHom R S n q a).hom z)
    ((coefficientCechHodgeHom R S n t b).hom w)
  exact (congrArg (fun u =>
    (projectiveHodgeCoefficientHom R S n (q + t) (a + b)).hom u) hR.symm).trans
    ((coefficientCechHodgeHom_comparison_apply R S n (q + t) (a + b) _).trans
      ((congrArg (projectiveCechHodgeComparison S n (q + t) (a + b)).hom hC).trans
        (hS.trans (congrArg₂
          (fun (u : HodgeH (toBase S n) q a) (v : HodgeH (toBase S n) t b) =>
            hodgeCup (toBase S n) q t a b u v)
          (coefficientCechHodgeHom_comparison_apply R S n q a z).symm
          (coefficientCechHodgeHom_comparison_apply R S n t b w).symm))))

theorem projectiveHodgeCoefficientHom_unit :
    projectiveHodgeCoefficientHom R S n 0 0 (hodgeUnit (toBase R n)) =
      hodgeUnit (toBase S n) := by
  exact (congrArg (fun u => (projectiveHodgeCoefficientHom R S n 0 0).hom u)
    (projectiveCechHodgeComparison_unit R n).symm).trans
    ((coefficientCechHodgeHom_comparison_apply R S n 0 0 _).trans
      ((congrArg (projectiveCechHodgeComparison S n 0 0).hom
        (coefficientCechHodgeHom_unit R S n)).trans
        (projectiveCechHodgeComparison_unit S n)))

theorem betaH_geom_tmul (q a : Nat) (s : S) (x : HodgeH (toBase R n) q a) :
    betaH_geom R S n q a (s ⊗ₜ[R,algebraMap R S] x) =
      s • projectiveHodgeCoefficientHom R S n q a x := by
  have h1 : (betaH_geom R S n q a).hom ((1 : S) ⊗ₜ[R, algebraMap R S] x) =
      (projectiveHodgeCoefficientHom R S n q a).hom x := by
    exact coefficientAdjunction_one (betaH_geom R S n q a)
      (projectiveHodgeCoefficientHom R S n q a)
      (geometricHodgeCoefficientTensor_adjunction (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) q a) x
  exact (coefficientExtend_tmul (betaH_geom R S n q a) s x).trans
    (congrArg (fun z : HodgeH (toBase S n) q a => s • z) h1)

theorem betaH_geom_cup (q t a b : Nat) (s u : S)
    (x : HodgeH (toBase R n) q a) (y : HodgeH (toBase R n) t b) :
    betaH_geom R S n (q + t) (a + b)
      ((s * u) ⊗ₜ[R,algebraMap R S] hodgeCup (toBase R n) q t a b x y) =
    hodgeCup (toBase S n) q t a b
      (betaH_geom R S n q a (s ⊗ₜ[R,algebraMap R S] x))
      (betaH_geom R S n t b (u ⊗ₜ[R,algebraMap R S] y)) := by
  exact (betaH_geom_tmul R S n (q + t) (a + b) (s * u)
    (hodgeCup (toBase R n) q t a b x y)).trans
    ((congrArg (fun z : HodgeH (toBase S n) (q + t) (a + b) => (s * u) • z)
      (projectiveHodgeCoefficientHom_cup R S n q t a b x y)).trans
      ((coefficientBilinear_smul (hodgeCup (toBase S n) q t a b) s u _ _).trans
        (congrArg₂
          (fun (u : HodgeH (toBase S n) q a) (v : HodgeH (toBase S n) t b) =>
            hodgeCup (toBase S n) q t a b u v)
          (betaH_geom_tmul R S n q a s x).symm
          (betaH_geom_tmul R S n t b u y).symm)))

theorem betaH_geom_unit :
    betaH_geom R S n 0 0 ((1 : S) ⊗ₜ[R,algebraMap R S] hodgeUnit (toBase R n)) =
      hodgeUnit (toBase S n) := by
  exact (betaH_geom_tmul R S n 0 0 1 (hodgeUnit (toBase R n))).trans
    ((one_smul S _).trans (projectiveHodgeCoefficientHom_unit R S n))

theorem betaH_alg_cup (q t a b : Nat) (s u : S)
    (x : (ambientStandardCechComplex R n q).homology a)
    (y : (ambientStandardCechComplex R n t).homology b) :
    betaH_alg R S n (q + t) (a + b)
      ((s * u) ⊗ₜ[R,algebraMap R S] projectiveHodgeRowCup R n q t a b x y) =
    projectiveHodgeRowCup S n q t a b
      (betaH_alg R S n q a (s ⊗ₜ[R,algebraMap R S] x))
      (betaH_alg R S n t b (u ⊗ₜ[R,algebraMap R S] y)) := by
  apply (projectiveHodgeComparison S n (q + t) (a + b)).toLinearEquiv.injective
  change (projectiveHodgeComparison S n (q + t) (a + b)).hom _ =
    (projectiveHodgeComparison S n (q + t) (a + b)).hom _
  rw [← betaH_geom_comparison_tmul, projectiveHodgeComparison_cup,
    projectiveHodgeComparison_cup, betaH_geom_cup,
    betaH_geom_comparison_tmul, betaH_geom_comparison_tmul]

theorem betaH_alg_unit :
    betaH_alg R S n 0 0 ((1 : S) ⊗ₜ[R,algebraMap R S] projectiveHodgeRowUnit R n) =
      projectiveHodgeRowUnit S n := by
  apply (projectiveHodgeComparison S n 0 0).toLinearEquiv.injective
  change (projectiveHodgeComparison S n 0 0).hom _ =
    (projectiveHodgeComparison S n 0 0).hom _
  rw [← betaH_geom_comparison_tmul, projectiveHodgeComparison_unit,
    projectiveHodgeComparison_unit, betaH_geom_unit]

end HodgeCoefficientProducts
end Projective.GeometricCohomology
end
