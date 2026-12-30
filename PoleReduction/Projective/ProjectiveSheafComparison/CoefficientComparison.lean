import PoleReduction.Projective.ProjectiveSheafComparison.CoefficientForms
import PoleReduction.Projective.ProjectiveSheafComparison.GeometricCoefficients
import Batteries.Tactic.OpenPrivate

set_option Elab.async false

open private projectiveChartRingIsoInv projectiveTotalTermMap projectiveTotalForward
  projectiveTotalForward_zero projectiveTotalForward_succ projectiveOrderedSections_inv_apply
  projectiveTotalTermMap_apply
  from PoleReduction.Projective.ProjectiveSheafComparison.ProjectiveForms
open private projectiveChartSections_symm_literal omegaSection_restrict_generator
  projectiveAppLE_hom_congr crossSpaceSectionTransport
  from PoleReduction.Projective.ProjectiveSheafComparison.ComplementRestriction
open private projectiveIntersections_cover geometricBaseRestrictionComponent
  geometricBaseRestrictionComponent_generator
  from PoleReduction.Projective.ProjectiveSheafComparison.GeometricCoefficients

open MvPolynomial KaehlerDifferential
open scoped ZeroObject BigOperators ChangeOfRings

/-!
## Projective base change, actual relative coefficient maps, and geometric comparison squares
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Projective Projective.Hypersurface Projective.DifferentialForms
open scoped TensorProduct
namespace Projective.GeometricCohomology
namespace ProjectiveCoefficientCech

set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable {I : Type} [Fintype I] [LinearOrder I]

def pullbackCover {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T) :
    FinOpenCover S I where
  opens i := (Opens.map g).obj (U.opens i)
  covers := by
    ext x
    have hx : g x ∈ iSup U.opens := by rw [U.covers]; trivial
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr ⟨i, hi⟩

theorem pullback_inf {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    (s : Finset I) :
    s.inf (pullbackCover U g).opens = (Opens.map g).obj (s.inf U.opens) :=
  (map_finset_inf g.frameHom s U.opens).symm

def pullbackTerm {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    ModuleCat.of R (coverTerm U M a) ⟶ ModuleCat.of R (coverTerm (pullbackCover U g) N a) :=
  ModuleCat.ofHom (FiniteOrderedCech.map R (OrderedSections.coefficients U M)
    (OrderedSections.coefficients (pullbackCover U g) N)
      (fun s => (f.hom.app (op (s.val.inf U.opens)) ≫
        N.obj.map (eqToHom (pullback_inf U g s.val)).op).hom) a)

theorem pullbackTerm_delta {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (a : Nat) :
    pullbackTerm U g f a ≫ OrderedSections.delta (pullbackCover U g) N a =
      OrderedSections.delta U M a ≫ pullbackTerm U g f (a + 1) := by
  apply ModuleCat.hom_ext
  apply FiniteOrderedCech.delta_map
  intro s t h z
  have hs : ModuleCat.ofHom (OrderedSections.restrict U M h) ≫
      (f.hom.app (op (t.val.inf U.opens)) ≫ N.obj.map (eqToHom (pullback_inf U g t.val)).op) =
    (f.hom.app (op (s.val.inf U.opens)) ≫ N.obj.map (eqToHom (pullback_inf U g s.val)).op) ≫
      ModuleCat.ofHom (OrderedSections.restrict (pullbackCover U g) N h) := by
    change M.obj.map _ ≫ (f.hom.app _ ≫ N.obj.map _) =
      (f.hom.app _ ≫ N.obj.map _) ≫ N.obj.map _
    rw [← Category.assoc, f.hom.naturality]
    simp only [Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs.symm z

theorem pullbackTerm_naturality {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {M M' : RSheaf R T} {N N' : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map c) (a : Nat) :
    OrderedSections.map U b a ≫ pullbackTerm U g f' a =
      pullbackTerm U g f a ≫ OrderedSections.map (pullbackCover U g) c a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have hs := congrArg (fun k => k.hom.app (op (inter U s))) h
  change b.hom.app _ ≫ f'.hom.app _ = f.hom.app _ ≫ c.hom.app _ at hs
  change (b.hom.app _ ≫ f'.hom.app _ ≫ N'.obj.map _) (z s) =
    (f.hom.app _ ≫ N.obj.map _ ≫ c.hom.app _) (z s)
  rw [← Category.assoc]
  erw [hs]
  simp only [Category.assoc]
  erw [← c.hom.naturality]
  rfl

def cechBicomplexPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechBicomplex U K ⟶ cechBicomplex (pullbackCover U g) L :=
  HomologicalComplex₂.homMk
    (fun ⟨a, q⟩ => pullbackTerm U g (alpha.f q) a)
    (by
      rintro a b q rfl
      dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
        OrderedSections.complexFunctor, OrderedSections.complex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact pullbackTerm_delta U g (alpha.f q) a)
    (by
      rintro a q p h
      exact (pullbackTerm_naturality U g _ _ _ _ (alpha.comm q p).symm a).symm)

def cechPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cech U K ⟶ cech (pullbackCover U g) L :=
  HomologicalComplex₂.total.map (cechBicomplexPullback U g alpha) (ComplexShape.up Nat)

def iteratePullback {S : TopCat.{0}} (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (n : Nat) :=
  (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map f ≫
    (Godement.godementPushforwardIterate g n).app N

theorem iteratePullback_naturality {S : TopCat.{0}} (g : S ⟶ T)
    {M M' : RSheaf R T} {N N' : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (f' : M' ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N')
    (b : M ⟶ M') (c : N ⟶ N')
    (h : b ≫ f' = f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map c) (n : Nat) :
    (Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map b ≫
      iteratePullback g f' n = iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) S) n).map c) := by
  unfold iteratePullback
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  erw [(Godement.godementPushforwardIterate g n).naturality]
  simp only [Category.assoc]
  rfl

theorem iteratePullback_differential {S : TopCat.{0}} (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) (n : Nat) :
    (Godement.MonadResolution.differential (Godement.stalkMonad (ModuleCat R) T) n).app M ≫
      iteratePullback g f (n + 1) = iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map
          ((Godement.MonadResolution.differential
            (Godement.stalkMonad (ModuleCat R) S) n).app N) := by
  unfold iteratePullback
  rw [← Category.assoc, ← (Godement.MonadResolution.differential
    (Godement.stalkMonad (ModuleCat R) T) n).naturality f, Category.assoc,
    Godement.godementPushforwardIterate_differential, ← Category.assoc]

def resolvedPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (a : Nat) :
    resolvedColumn U K a ⟶ resolvedColumn (pullbackCover U g) L a :=
  HomologicalComplex₂.homMk
    (fun ⟨r, q⟩ => pullbackTerm U g (iteratePullback g (alpha.f q) (r + 1)) a)
    (by
      rintro r s q rfl
      dsimp only [resolvedColumn, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
        Functor.comp_obj, Godement.MonadResolution.complexFunctor, Godement.MonadResolution.complex]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      exact (pullbackTerm_naturality U g _ _ _ _
        (iteratePullback_differential g (alpha.f q) (r + 1)) a).symm)
    (by
      intro r q p h
      exact (pullbackTerm_naturality U g _ _ _ _
        (iteratePullback_naturality g _ _ _ _ (alpha.comm q p).symm (r + 1)) a).symm)

def triplePullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    tripleBicomplex U K ⟶ tripleBicomplex (pullbackCover U g) L :=
  CochainComplex.ofHom (fun a =>
    HomologicalComplex₂.total.map (resolvedPullback U g alpha a) (ComplexShape.up Nat)) (by
      intro a
      dsimp only [tripleBicomplex, CochainComplex.of]
      erw [CochainComplex.of_d, CochainComplex.of_d]
      rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
      congr 1
      ext r q : 2
      exact pullbackTerm_delta U g (iteratePullback g (alpha.f q) (r + 1)) a)

def tripleTotalPullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechGodement U K ⟶ cechGodement (pullbackCover U g) L :=
  HomologicalComplex₂.total.map (triplePullback U g alpha) (ComplexShape.up Nat)

theorem pullbackTerm_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S) {M : RSheaf R T} {N : RSheaf R S} {P : RSheaf R Z}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (k : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) h).obj P) (a : Nat) :
    pullbackTerm U g f a ≫ pullbackTerm (pullbackCover U g) h k a =
      pullbackTerm U (h ≫ g) (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map k) a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  change (f.hom.app _ ≫ N.obj.map _ ≫ k.hom.app _ ≫ P.obj.map _) (z s) =
    (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _) (z s)
  erw [k.hom.naturality_assoc]
  change (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _ ≫ P.obj.map _) (z s) =
    (f.hom.app _ ≫ k.hom.app _ ≫ P.obj.map _) (z s)
  rw [← P.obj.map_comp]
  rfl

theorem iteratePullback_comp {S Z : TopCat.{0}}
    (g : S ⟶ T) (h : Z ⟶ S) {M : RSheaf R T} {N : RSheaf R S} {P : RSheaf R Z}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N)
    (k : N ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) h).obj P) (n : Nat) :
    iteratePullback (h ≫ g) (f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map k) n =
      iteratePullback g f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (iteratePullback h k n) := by
  unfold iteratePullback
  rw [Functor.map_comp, Godement.godementPushforwardIterate_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Godement.MonadResolution.iterate (Godement.stalkMonad (ModuleCat R) T) n).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).map k))]
  erw [(Godement.godementPushforwardIterate g n).naturality]
  simp only [Category.assoc]
  rfl

theorem cechPullback_inject {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (a q n : Nat) (hn : a + q = n) :
    cechInject U K a q n hn ≫ (cechPullback U g alpha).f n =
      pullbackTerm U g (alpha.f q) a ≫ cechInject (pullbackCover U g) L a q n hn := by
  unfold cechInject cechPullback
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

theorem triplePullback_inject {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (a r q n : Nat) (hn : a + (r + q) = n) :
    tripleInject U K a r q n hn ≫ (tripleTotalPullback U g alpha).f n =
      pullbackTerm U g (iteratePullback g (alpha.f q) (r + 1)) a ≫
        tripleInject (pullbackCover U g) L a r q n hn := by
  unfold tripleInject tripleTotalPullback
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change _ ≫ (HomologicalComplex₂.total.map (resolvedPullback U g alpha a) _).f (r + q) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  rfl

theorem cechPullback_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    cechPullback U g alpha ≫ cechPullback (pullbackCover U g) h beta =
      cechPullback U (h ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _
  rw [← Category.assoc, cechPullback_inject, Category.assoc, cechPullback_inject,
    cechPullback_inject, ← Category.assoc, pullbackTerm_comp]
  rfl

theorem tripleTotalPullback_comp {S Z : TopCat.{0}} (U : FinOpenCover T I)
    (g : S ⟶ T) (h : Z ⟶ S)
    {K : RSheafComplex R T} {L : RSheafComplex R S} {P : RSheafComplex R Z}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L)
    (beta : L ⟶ (rSheafComplexPushforward R h).obj P) :
    tripleTotalPullback U g alpha ≫ tripleTotalPullback (pullbackCover U g) h beta =
      tripleTotalPullback U (h ≫ g) (alpha ≫ (rSheafComplexPushforward R g).map beta) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a s ha
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hr
  change a + s = n at ha
  change r + q = s at hr
  subst s
  simp only [HomologicalComplex.comp_f]
  change tripleInject U K a r q n ha ≫ _ ≫ _ = tripleInject U K a r q n ha ≫ _
  rw [← Category.assoc, triplePullback_inject, Category.assoc, triplePullback_inject,
    triplePullback_inject, ← Category.assoc, pullbackTerm_comp, ← iteratePullback_comp]
  rfl

theorem cechUnit_pullback {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    cechPullback U g alpha ≫ cechUnit (pullbackCover U g) L =
      cechUnit U K ≫ tripleTotalPullback U g alpha := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro a q hn
  simp only [HomologicalComplex.comp_f]
  change cechInject U K a q n hn ≫ _ ≫ _ = cechInject U K a q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  rw [cechPullback_inject, cechInject_unit]
  simp only [Category.assoc]
  rw [cechInject_unit, triplePullback_inject]
  simp only [← Category.assoc]
  congr 1
  exact (pullbackTerm_naturality U g _ _ _ _ (by
    have h := iteratePullback_differential g (alpha.f q) 0
    change (Godement.adjunction (ModuleCat R) T).unit.app (K.X q) ≫ _ =
      alpha.f q ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((Godement.adjunction (ModuleCat R) S).unit.app (L.X q)) at h
    simpa only [Godement.adjunction_unit] using h) a).symm

theorem augment_pullback_generic {S : TopCat.{0}} (U : FinOpenCover T I) (g : S ⟶ T)
    {M : RSheaf R T} {N : RSheaf R S}
    (f : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj N) :
    (rSections R T).map f ≫ (Godement.pushforwardSectionsIso g N).hom ≫
      OrderedSections.augment (pullbackCover U g) N =
        OrderedSections.augment U M ≫ pullbackTerm U g f 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s
  have hs : (rSections R T).map f ≫ (Godement.pushforwardSectionsIso g N).hom ≫
      N.obj.map (homOfLE (le_top : inter (pullbackCover U g) s ≤ ⊤)).op =
    M.obj.map (homOfLE (le_top : inter U s ≤ ⊤)).op ≫
      f.hom.app (op (inter U s)) ≫ N.obj.map (eqToHom (pullback_inf U g s.val.val)).op := by
    change f.hom.app (op ⊤) ≫ N.obj.map _ ≫ N.obj.map _ =
      M.obj.map _ ≫ f.hom.app _ ≫ N.obj.map _
    rw [← Category.assoc (M.obj.map _), f.hom.naturality, Category.assoc]
    congr 1
    change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
    rw [← N.obj.map_comp, ← N.obj.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hs z

theorem godementRestriction_pullback {S : TopCat.{0}}
    (U : FinOpenCover T I) (g : S ⟶ T)
    {K : RSheafComplex R T} {L : RSheafComplex R S}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) :
    Godement.rGammaPullback g alpha ≫ godementRestriction (pullbackCover U g) L =
      godementRestriction U K ≫ tripleTotalPullback U g alpha := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (ComplexShape.up Nat)
  intro r q hn
  simp only [HomologicalComplex.comp_f]
  change rgInject K r q n hn ≫ _ ≫ _ = rgInject K r q n hn ≫ _ ≫ _
  simp only [← Category.assoc]
  change ((godementBicomplex K).ιTotal _ r q n hn ≫
    (HomologicalComplex₂.total.map _ _).f n) ≫ _ = _
  rw [HomologicalComplex₂.ιTotal_map]
  change (((Godement.godementBicomplexPullback g alpha).f r).f q ≫
    rgInject L r q n hn) ≫ _ = _
  rw [Category.assoc, rgInject_restriction, rgInject_restriction,
    Category.assoc, triplePullback_inject]
  rw [Godement.godementBicomplexPullback_f_f]
  simp only [← Category.assoc]
  congr 1
  exact augment_pullback_generic U g (iteratePullback g (alpha.f q) (r + 1))


end ProjectiveCoefficientCech

namespace ProjectiveCoefficientCech

set_option backward.isDefEq.respectTransparency false

variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B)
  {T V : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (g : V ⟶ T)

attribute [local instance] godementRestriction_isQIso

theorem comparison_pullback {K : RSheafComplex R T} {L : RSheafComplex R V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj L) (m : Nat) :
    HomologicalComplex.homologyMap (cechPullback U g alpha) m ≫
        CechCoefficients.comparisonMap (pullbackCover U g) L m =
      CechCoefficients.comparisonMap U K m ≫
        HomologicalComplex.homologyMap (Godement.rGammaPullback g alpha) m := by
  apply (cancel_mono
    (HomologicalComplex.homologyMap (godementRestriction (pullbackCover U g) L) m)).mp
  simp only [CechCoefficients.comparisonMap, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  have hG := congrArg (fun k => HomologicalComplex.homologyMap k m)
    (godementRestriction_pullback U g alpha)
  have hC := congrArg (fun k => HomologicalComplex.homologyMap k m)
    (cechUnit_pullback U g alpha)
  simp only [HomologicalComplex.homologyMap_comp] at hG hC
  rw [hG, IsIso.inv_hom_id_assoc]
  exact hC

def coefficientCechComplex {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) :
    cech U K ⟶ (CechCoefficients.resComplex rho).obj (cech (pullbackCover U g) L) :=
  cechPullback U g alpha ≫ (CechCoefficients.cechIso rho (pullbackCover U g) L).hom

def coefficientCechHom {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    (cech U K).homology m ⟶
      (ModuleCat.restrictScalars rho).obj ((cech (pullbackCover U g) L).homology m) :=
  HomologicalComplex.homologyMap (coefficientCechComplex rho U g alpha) m ≫
    (CechCoefficients.homologyRestrictionIso rho (cech (pullbackCover U g) L) m).hom

def coefficientHyperHHom {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    HyperH K m ⟶ (ModuleCat.restrictScalars rho).obj (HyperH L m) :=
  HomologicalComplex.homologyMap (Godement.rGammaPullback g alpha) m ≫
    (CechCoefficients.hyperHRestrictionIso rho V L m).hom

private theorem coefficientCechHomologyIso_hom
    (L : RSheafComplex B V) (m : Nat) :
    (CechCoefficients.cechHomologyIso rho (pullbackCover U g) L m).hom =
      HomologicalComplex.homologyMap
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom m ≫
      (CechCoefficients.homologyRestrictionIso rho (cech (pullbackCover U g) L) m).hom :=
  rfl

theorem coefficient_comparison {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    coefficientCechHom rho U g alpha m ≫
        (ModuleCat.restrictScalars rho).map
          (CechCoefficients.comparisonMap (pullbackCover U g) L m) =
      CechCoefficients.comparisonMap U K m ≫ coefficientHyperHHom rho g alpha m := by
  calc
    _ = HomologicalComplex.homologyMap (cechPullback U g alpha) m ≫
        ((CechCoefficients.cechHomologyIso rho (pullbackCover U g) L m).hom ≫
          (ModuleCat.restrictScalars rho).map
            (CechCoefficients.comparisonMap (pullbackCover U g) L m)) := by
      simp only [coefficientCechHom, coefficientCechComplex,
        HomologicalComplex.homologyMap_comp, coefficientCechHomologyIso_hom,
        Category.assoc]
    _ = HomologicalComplex.homologyMap (cechPullback U g alpha) m ≫
        (CechCoefficients.comparisonMap (pullbackCover U g)
          ((CechCoefficients.forgetComplex rho V).obj L) m ≫
          (CechCoefficients.hyperHRestrictionIso rho V L m).hom) := by
      rw [CechCoefficients.comparison_square]
    _ = _ := by
      rw [← Category.assoc, comparison_pullback, Category.assoc]
      rfl

def coefficientCechTensor {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    (ModuleCat.extendScalars rho).obj ((cech U K).homology m) ⟶
      (cech (pullbackCover U g) L).homology m :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm
    (coefficientCechHom rho U g alpha m)

def coefficientHyperHTensor {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    (ModuleCat.extendScalars rho).obj (HyperH K m) ⟶ HyperH L m :=
  ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).symm
    (coefficientHyperHHom rho g alpha m)

theorem coefficient_tensor_comparison
    {K : RSheafComplex R T} {L : RSheafComplex B V}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho V).obj L)) (m : Nat) :
    coefficientCechTensor rho U g alpha m ≫
        CechCoefficients.comparisonMap (pullbackCover U g) L m =
      (ModuleCat.extendScalars rho).map (CechCoefficients.comparisonMap U K m) ≫
        coefficientHyperHTensor rho g alpha m := by
  apply ((ModuleCat.extendRestrictScalarsAdj rho).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [coefficientCechTensor, coefficientHyperHTensor, Equiv.apply_symm_apply]
  simpa only [coefficientCechHom, Category.assoc] using
    coefficient_comparison rho U g alpha m

end ProjectiveCoefficientCech

-- Projective coefficient geometry from the affine charts.

section ProjectiveCoefficientGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

private theorem coefficientCover_ext {T : TopCat.{0}} {I : Type}
    [Fintype I] [LinearOrder I] {U V : FinOpenCover T I}
    (h : U.opens = V.opens) : U = V := by
  cases U
  cases V
  cases h
  rfl

theorem projectiveCoefficientMap_preimage_cover (i : Fin (n + 1)) :
    projectiveCoefficientMap R n (algebraMap R S) ⁻¹ᵁ projectiveCover R n i =
      projectiveCover S n i := by
  let I : StandardIntersectionIndex n := ⟨{i}, Finset.singleton_nonempty i⟩
  simpa only [projectiveIntersection, I, Finset.mem_singleton, iInf_iInf_eq_left] using
    projectiveCoefficientMap_preimage_intersection R n (algebraMap R S) I

theorem projectiveCoefficientCover_eq :
    ProjectiveCoefficientCech.pullbackCover (projectiveOrderedCover R n)
      (projectiveCoefficientMap R n (algebraMap R S)).base = projectiveOrderedCover S n := by
  apply coefficientCover_ext
  funext i
  exact projectiveCoefficientMap_preimage_cover R S n i

private theorem projectiveIntersectionCoefficient_pushout (I : StandardIntersectionIndex n) :
    IsPushout
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val)))
      (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val)))
      (CommRingCat.ofHom (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)) := by
  refine (CommRingCat.isPushout_tensorProduct R S
    (StandardIntersectionRing R n I.val)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (projectiveIntersectionTensorIso R S n I).toCommRingCatIso
      (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact (projectiveIntersectionTensorIso R S n I).commutes s
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact projectiveIntersectionTensorIso_right R S n I a

theorem projectiveIntersectionCoefficient_cartesian (I : StandardIntersectionIndex n) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (projectiveIntersectionCoefficient_pushout R S n I)).flip

private theorem projectiveCoefficientIntersection_openSquare (I : StandardIntersectionIndex n) :
    IsPullback (projectiveIntersectionBaseChange R n (algebraMap R S) I)
      (projectiveIntersection S n I).ι (projectiveIntersection R n I).ι
      (projectiveCoefficientMap R n (algebraMap R S)) := by
  apply IsOpenImmersion.isPullback
  · exact (Scheme.Hom.resLE_comp_ι _ _).symm
  · simpa only [Scheme.Opens.opensRange_ι] using
      projectiveCoefficientMap_preimage_intersection R n (algebraMap R S) I

private def projectiveCoefficientIntersectionPullbackIso (I : StandardIntersectionIndex n) :
    pullback (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveIntersection R n I).ι ≅
        Spec (CommRingCat.of (StandardIntersectionRing S n I.val)) :=
  (projectiveCoefficientIntersection_openSquare R S n I).flip.isoPullback.symm ≪≫
    projectiveIntersectionIso S n I

private theorem projectiveCoefficientIntersectionPullbackIso_fst
    (I : StandardIntersectionIndex n) :
    (projectiveCoefficientIntersectionPullbackIso R S n I).hom ≫
        Spec.map (CommRingCat.ofHom
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I)) =
      pullback.snd (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveIntersection R n I).ι ≫ (projectiveIntersectionIso R n I).hom := by
  rw [projectiveCoefficientIntersectionPullbackIso, Iso.trans_hom, Category.assoc,
    projectiveIntersectionIso_baseChange, ← Category.assoc]
  congr 1
  exact (projectiveCoefficientIntersection_openSquare R S n I).flip.isoPullback_inv_snd

private theorem projectiveCoefficientIntersectionPullbackIso_snd
    (I : StandardIntersectionIndex n) :
    (projectiveCoefficientIntersectionPullbackIso R S n I).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val))) =
      pullback.fst (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveIntersection R n I).ι ≫ toBase S n := by
  rw [projectiveCoefficientIntersectionPullbackIso, Iso.trans_hom, Category.assoc]
  have hi : (projectiveIntersectionIso S n I).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (StandardIntersectionRing S n I.val))) =
        (projectiveIntersection S n I).ι ≫ toBase S n := by
    rw [← projectiveIntersectionIso_toBase S n I, Iso.hom_inv_id_assoc]
  rw [hi, ← Category.assoc]
  congr 1
  exact (projectiveCoefficientIntersection_openSquare R S n I).flip.isoPullback_inv_fst

theorem projectiveCoefficientMap_isPullback :
    IsPullback (projectiveCoefficientMap R n (algebraMap R S)) (toBase S n)
      (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let U := (space R n).openCoverOfIsOpenCover
    (projectiveIntersection R n) (projectiveIntersections_cover R n)
  apply Scheme.isPullback_of_openCover _ _ _ _ U
  intro I
  let e := projectiveCoefficientIntersectionPullbackIso R S n I
  have hbase : (projectiveIntersectionIso R n I).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (StandardIntersectionRing R n I.val))) =
      (projectiveIntersection R n I).ι ≫ toBase R n := by
    rw [← projectiveIntersectionIso_toBase R n I, Iso.hom_inv_id_assoc]
  refine (projectiveIntersectionCoefficient_cartesian R S n I).of_iso'
    e (projectiveIntersectionIso R n I) (Iso.refl _) (Iso.refl _)
    (projectiveCoefficientIntersectionPullbackIso_fst R S n I) ?_ ?_ ?_
  · exact (projectiveCoefficientIntersectionPullbackIso_snd R S n I).trans
      (Category.comp_id _).symm
  · exact hbase.trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

def projectiveBaseChangeIso : space S n ≅
    pullback (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (projectiveCoefficientMap_isPullback R S n).isoPullback

@[reassoc] theorem projectiveBaseChangeIso_fst :
    (projectiveBaseChangeIso R S n).hom ≫
        pullback.fst (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      projectiveCoefficientMap R n (algebraMap R S) :=
  (projectiveCoefficientMap_isPullback R S n).isoPullback_hom_fst

@[reassoc] theorem projectiveBaseChangeIso_snd :
    (projectiveBaseChangeIso R S n).hom ≫
        pullback.snd (toBase R n) (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      toBase S n :=
  (projectiveCoefficientMap_isPullback R S n).isoPullback_hom_snd


def betaDR_geom (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR (toBase R n) m) ⟶
      HdR (toBase S n) m :=
  geometricDeRhamCoefficientTensor (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) m

def betaH_geom (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) q a) ⟶
      HodgeH (toBase S n) q a :=
  geometricHodgeCoefficientTensor (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveCoefficientMap_toBase R S n) q a

end ProjectiveCoefficientGeometry

section GeometricCoefficientGenerators

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme}
  (pY : Y ⟶ Spec (CommRingCat.of R))
  (pX : X ⟶ Spec (CommRingCat.of S))
  (g : X ⟶ Y)
  (h : g ≫ pY = pX ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))

attribute [local instance] projectiveSectionModule deRhamSectionModule

theorem geometricOmegaCoefficient_generator (q : Nat) (U : Y.Opens)
    (a : Y.ringCatSheaf.obj.obj (op U))
    (t : Fin q → Y.ringCatSheaf.obj.obj (op U)) :
    ((geometricOmegaCoefficient pY pX g h q).hom.app (op U)).hom
      (show (sheafExterior (cotangentSheaf pY) q).val.obj (op U) from
        a • sheafExteriorSection (cotangentSheaf pY) q (op U)
          (fun k => (cotangentDerivation pY).d (t k))) =
      (show (sheafExterior (cotangentSheaf pX) q).val.obj (op (g ⁻¹ᵁ U)) from
        (g.app U a) • sheafExteriorSection (cotangentSheaf pX) q (op (g ⁻¹ᵁ U))
          (fun k => (cotangentDerivation pX).d (g.app U (t k)))) := by
  change ((geometricBaseRestrictionComponent (g ≫ pY) pX h q).hom.app
      (op (g ⁻¹ᵁ U))).hom
      ((((deRhamPullbackComplex (pY := pY) (pX := g ≫ pY) g rfl).f q).hom.app
        (op U)).hom _) = _
  rw [deRhamPullbackComplex_generator]
  exact geometricBaseRestrictionComponent_generator (g ≫ pY) pX h q
    (g ⁻¹ᵁ U) (g.app U a) (fun k => g.app U (t k))

def geometricCoefficientRelativeForms (q : Nat) :
    (Scheme.Modules.pullback g).obj (omega pY q) ⟶ omega pX q :=
  omegaPullback pY (g ≫ pY) g rfl q ≫ omegaRestrictBase (g ≫ pY) pX h q

theorem geometricCoefficientRelativeForms_wedge (q t : Nat) :
    (Scheme.Modules.pullback g).map (omegaWedge pY q t) ≫
        geometricCoefficientRelativeForms pY pX g h (q + t) =
      (sheafTensorPullbackIso g (omega pY q) (omega pY t)).hom ≫
        sheafTensorMap (geometricCoefficientRelativeForms pY pX g h q)
          (geometricCoefficientRelativeForms pY pX g h t) ≫ omegaWedge pX q t := by
  unfold geometricCoefficientRelativeForms
  rw [← Category.assoc, omegaPullback_wedge]
  simp only [Category.assoc, sheafTensorMap_comp]
  rw [← omegaRestrictBase_wedge]

theorem geometricCoefficientRelativeForms_unit :
    geometricCoefficientRelativeForms pY pX g h 0 ≫ (omegaZeroIso pX).hom =
      (Scheme.Modules.pullback g).map (omegaZeroIso pY).hom ≫ (sheafUnitPullbackIso g).hom := by
  unfold geometricCoefficientRelativeForms
  erw [Category.assoc, omegaRestrictBase_zero, omegaPullback_zero]

theorem geometricOmegaCoefficient_naturality (q : Nat)
    {U V : Y.Opens} (i : V ⟶ U) :
    ((baseLinear pY).obj (omega pY q)).obj.map i.op ≫
        (geometricOmegaCoefficient pY pX g h q).hom.app (op V) =
      (geometricOmegaCoefficient pY pX g h q).hom.app (op U) ≫
        ((CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of X)).obj
          ((baseLinear pX).obj (omega pX q))).obj.map
            ((TopologicalSpace.Opens.map g.base).map i).op :=
  (geometricOmegaCoefficient pY pX g h q).hom.naturality i.op

end GeometricCoefficientGenerators

section ProjectiveCoefficientSectionSquare

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  (n : Nat)
attribute [local instance] projectiveSectionModule deRhamSectionModule
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance]
  instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecOfPresheaf_poleReduction

private abbrev coefficientProjectiveMap := projectiveCoefficientMap R n (algebraMap R S)
private abbrev coefficientProjectiveOmega (q : Nat) :=
  geometricOmegaCoefficient (toBase R n) (toBase S n) (coefficientProjectiveMap R S n)
    (projectiveCoefficientMap_toBase R S n) q
private abbrev coefficientProjectiveSheaf (q : Nat) :=
  (CechCoefficients.forgetSheaf (algebraMap R S) (TopCat.of (space S n))).obj
    ((baseLinear (toBase S n)).obj (omega (toBase S n) q))

private theorem coefficientProjectiveRange_le (I : StandardIntersectionIndex n) :
    (projectiveAffineInclusion S n I).opensRange ≤
      coefficientProjectiveMap R S n ⁻¹ᵁ (projectiveAffineInclusion R n I).opensRange := by
  rw [projectiveAffineInclusion_range, projectiveAffineInclusion_range,
    projectiveCoefficientMap_preimage_intersection]

private theorem coefficientProjectiveChartRing (I : StandardIntersectionIndex n)
    (a : StandardIntersectionRing R n I.val) :
    (coefficientProjectiveMap R S n).appLE
      (projectiveAffineInclusion R n I).opensRange
      (projectiveAffineInclusion S n I).opensRange (coefficientProjectiveRange_le R S n I)
      ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv a)) =
      (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing S n I.val))).inv
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)) := by
  let i := projectiveAffineInclusion R n I
  let j := projectiveAffineInclusion S n I
  let c := projectiveIntersectionCoefficientMap R n (algebraMap R S) I
  have hs : (coefficientProjectiveMap R S n).appLE i.opensRange j.opensRange
        (coefficientProjectiveRange_le R S n I) ≫ (IsOpenImmersion.ΓIsoTop j).inv =
      (IsOpenImmersion.ΓIsoTop i).inv ≫ (Spec.map (CommRingCat.ofHom c)).appTop := by
    rw [projectiveChartRingIsoInv, projectiveChartRingIsoInv]
    change (coefficientProjectiveMap R S n).appLE i.opensRange j.opensRange _ ≫
        j.appLE j.opensRange ⊤ _ =
      i.appLE i.opensRange ⊤ _ ≫ (Spec.map (CommRingCat.ofHom c)).app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact projectiveAppLE_hom_congr
      (projectiveAffineInclusion_coefficientRingHom R S n (algebraMap R S) I).symm
      i.opensRange ⊤ _ _
  apply (ConcreteCategory.bijective_of_isIso (IsOpenImmersion.ΓIsoTop j).inv).injective
  rw [← CommRingCat.comp_apply, hs]
  simp only [CommRingCat.comp_apply]
  rw [show (IsOpenImmersion.ΓIsoTop i).inv
      ((IsOpenImmersion.ΓIsoTop i).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv a)) =
      (Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv a from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop i).hom_inv_id _]
  rw [show (IsOpenImmersion.ΓIsoTop j).inv ((IsOpenImmersion.ΓIsoTop j).hom _) = _ from
    ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop j).hom_inv_id _]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom c)) a).symm

def projectiveCoefficientChartSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    SecR (toBase R n) (omega (toBase R n) q)
        (projectiveAffineInclusion R n I).opensRange →+
      SecR (toBase S n) (omega (toBase S n) q)
        (projectiveAffineInclusion S n I).opensRange :=
  (((coefficientProjectiveSheaf R S n q).obj.map
    (homOfLE (coefficientProjectiveRange_le R S n I)).op).hom.toAddMonoidHom).comp
      (((coefficientProjectiveOmega R S n q).hom.app
        (op (projectiveAffineInclusion R n I).opensRange)).hom.toAddMonoidHom)

set_option maxHeartbeats 600000 in
-- Checking the generator equality unfolds both chart transports and their scalar actions.
theorem projectiveCoefficientChartSectionMap_inv (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveCoefficientChartSectionMap R S n I q
        ((projectiveChartSections R n I q).symm w) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := by
  have he : (projectiveCoefficientChartSectionMap R S n I q).comp
        (projectiveChartSections R n I q).symm.toLinearMap.toAddMonoidHom =
      (projectiveChartSections S n I q).symm.toLinearMap.toAddMonoidHom.comp
        (projectiveChartCoefficientForm R S n I q) := by
    apply forms_addMonoidHom_ext R (StandardIntersectionRing R n I.val) q
    intro a t
    change projectiveCoefficientChartSectionMap R S n I q
        ((projectiveChartSections R n I q).symm
          (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
            (fun i => KaehlerDifferential.D R (StandardIntersectionRing R n I.val) (t i)))) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q
          (a • exteriorPower.ιMulti (StandardIntersectionRing R n I.val) q
            (fun i => KaehlerDifferential.D R (StandardIntersectionRing R n I.val) (t i))))
    rw [projectiveChartSections_symm_literal,
      projectiveChartCoefficientForm_generator, projectiveChartSections_symm_literal,
      omegaChartSections_symm_generator, omegaChartSections_symm_generator]
    have hg := geometricOmegaCoefficient_generator (toBase R n) (toBase S n)
      (coefficientProjectiveMap R S n) (projectiveCoefficientMap_toBase R S n)
      q (projectiveAffineInclusion R n I).opensRange
      ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
        (algebraMap (StandardIntersectionRing R n I.val)
          ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj (op ⊤)) a))
      (fun k => (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
        (algebraMap (StandardIntersectionRing R n I.val)
          ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj (op ⊤)) (t k)))
    have hr := congrArg
      (((coefficientProjectiveSheaf R S n q).obj.map
        (homOfLE (coefficientProjectiveRange_le R S n I)).op).hom) hg
    refine hr.trans ?_
    have hs := omegaSection_restrict_generator (toBase S n) q
      ((coefficientProjectiveMap R S n) ⁻¹ᵁ
        (projectiveAffineInclusion R n I).opensRange)
      (projectiveAffineInclusion S n I).opensRange
      (coefficientProjectiveRange_le R S n I)
      ((coefficientProjectiveMap R S n).app
        (projectiveAffineInclusion R n I).opensRange
        ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
          (algebraMap (StandardIntersectionRing R n I.val)
            ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
              (op ⊤)) a)))
      (fun k => (coefficientProjectiveMap R S n).app
        (projectiveAffineInclusion R n I).opensRange
        ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
          (algebraMap (StandardIntersectionRing R n I.val)
            ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
              (op ⊤)) (t k))))
    refine hs.trans ?_
    have hc (b : StandardIntersectionRing R n I.val) :
        (space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
          ((coefficientProjectiveMap R S n).app
            (projectiveAffineInclusion R n I).opensRange
            ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
              (algebraMap (StandardIntersectionRing R n I.val)
                ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
                  (op ⊤)) b))) =
          (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom
            (algebraMap (StandardIntersectionRing S n I.val)
              ((Spec (CommRingCat.of (StandardIntersectionRing S n I.val))).presheaf.obj
                (op ⊤)) (projectiveIntersectionCoefficientMap R n (algebraMap R S) I b)) := by
      have hleft := congrArg
        (fun z : (Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
            (op ⊤) =>
          (space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
            ((coefficientProjectiveMap R S n).app
              (projectiveAffineInclusion R n I).opensRange
              ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom z)))
        (projectiveTopAlgebraMap (StandardIntersectionRing R n I.val) b)
      have hcomp :
          (space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
            ((coefficientProjectiveMap R S n).app
              (projectiveAffineInclusion R n I).opensRange
              ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
                ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv b))) =
          (coefficientProjectiveMap R S n).appLE
            (projectiveAffineInclusion R n I).opensRange
            (projectiveAffineInclusion S n I).opensRange (coefficientProjectiveRange_le R S n I)
            ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
              ((Scheme.ΓSpecIso (CommRingCat.of (StandardIntersectionRing R n I.val))).inv b)) := by
        rfl
      have hright := congrArg
        (fun z : (Spec (CommRingCat.of (StandardIntersectionRing S n I.val))).presheaf.obj
            (op ⊤) =>
          (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom z)
        (projectiveTopAlgebraMap (StandardIntersectionRing S n I.val)
          (projectiveIntersectionCoefficientMap R n (algebraMap R S) I b))
      exact hleft.trans (hcomp.trans
        ((coefficientProjectiveChartRing R S n I b).trans hright.symm))
    have ht := funext (fun k : Fin q => congrArg
      (fun z : (space S n).presheaf.obj
          (op (projectiveAffineInclusion S n I).opensRange) =>
        (cotangentDerivation (toBase S n)).d z) (hc (t k)))
    have hw := congrArg
      (sheafExteriorSection (cotangentSheaf (toBase S n)) q
        (op (projectiveAffineInclusion S n I).opensRange)) ht
    have hscalar := congrArg
      (fun b : (space S n).presheaf.obj
          (op (projectiveAffineInclusion S n I).opensRange) =>
        (show SecR (toBase S n) (omega (toBase S n) q)
            (projectiveAffineInclusion S n I).opensRange from
          b • sheafExteriorSection (cotangentSheaf (toBase S n)) q
            (op (projectiveAffineInclusion S n I).opensRange)
            (fun k => (cotangentDerivation (toBase S n)).d
              ((space S n).presheaf.map (homOfLE (coefficientProjectiveRange_le R S n I)).op
                ((coefficientProjectiveMap R S n).app
                  (projectiveAffineInclusion R n I).opensRange
                  ((IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion R n I)).hom
                    (algebraMap (StandardIntersectionRing R n I.val)
                      ((Spec (CommRingCat.of (StandardIntersectionRing R n I.val))).presheaf.obj
                        (op ⊤)) (t k)))))))) (hc a)
    have hvector := congrArg
      (fun z : (sheafExterior (cotangentSheaf (toBase S n)) q).val.obj
          (op (projectiveAffineInclusion S n I).opensRange) =>
        (show SecR (toBase S n) (omega (toBase S n) q)
            (projectiveAffineInclusion S n I).opensRange from
          (IsOpenImmersion.ΓIsoTop (projectiveAffineInclusion S n I)).hom
            (algebraMap (StandardIntersectionRing S n I.val)
              ((Spec (CommRingCat.of (StandardIntersectionRing S n I.val))).presheaf.obj
                (op ⊤)) (projectiveIntersectionCoefficientMap R n (algebraMap R S) I a)) • z)) hw
    have hdiag := hscalar.trans hvector
    exact hdiag
  exact DFunLike.congr_fun he w

private theorem coefficientProjectiveOrdered_le (I : StandardIntersectionIndex n) :
    I.val.inf (projectiveOrderedCover S n).opens ≤
      coefficientProjectiveMap R S n ⁻¹ᵁ I.val.inf (projectiveOrderedCover R n).opens := by
  rw [Finset.inf_eq_iInf, Finset.inf_eq_iInf]
  exact (projectiveCoefficientMap_preimage_intersection R n (algebraMap R S) I).ge

def projectiveCoefficientOrderedSectionMap (I : StandardIntersectionIndex n) (q : Nat) :
    OrderedSections.coefficients (R := R) (projectiveOrderedCover R n)
        ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) I →ₗ[R]
      OrderedSections.coefficients (R := R) (projectiveOrderedCover S n)
        (coefficientProjectiveSheaf R S n q) I :=
  (((coefficientProjectiveSheaf R S n q).obj.map
    (homOfLE (coefficientProjectiveOrdered_le R S n I)).op).hom).comp
      (((coefficientProjectiveOmega R S n q).hom.app
        (op (I.val.inf (projectiveOrderedCover R n).opens))).hom)

theorem projectiveCoefficientOrderedSectionMap_inv (I : StandardIntersectionIndex n)
    (q : Nat) (w : Forms R (StandardIntersectionRing R n I.val) q) :
    projectiveCoefficientOrderedSectionMap R S n I q
        ((projectiveOrderedSections R n I q).symm w) =
      (projectiveOrderedSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := by
  let F := (baseLinear (toBase R n)).obj (omega (toBase R n) q)
  let G := coefficientProjectiveSheaf R S n q
  let hR := (projectiveAffineInclusion_range R n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover R n)).symm
  let hS := (projectiveAffineInclusion_range S n I).trans
    (Finset.inf_eq_iInf I.val (projectiveCover S n)).symm
  have ht := crossSpaceSectionTransport (coefficientProjectiveMap R S n).base F G
    (coefficientProjectiveOmega R S n q) hR hS
    (coefficientProjectiveRange_le R S n I)
    (coefficientProjectiveOrdered_le R S n I)
    ((projectiveOrderedSections R n I q).symm w)
  have hh := projectiveCoefficientChartSectionMap_inv R S n I q w
  have hR' : projectiveOrderedTransport R n I q
      ((projectiveOrderedSections R n I q).symm w) =
      (projectiveChartSections R n I q).symm w :=
    (congrArg (projectiveOrderedTransport R n I q)
      (projectiveOrderedSections_inv_apply R n I q w)).trans
        ((projectiveOrderedTransport R n I q).apply_symm_apply _)
  have hS' : projectiveOrderedTransport S n I q
      ((projectiveOrderedSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w)) =
      (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) :=
    (congrArg (projectiveOrderedTransport S n I q)
      (projectiveOrderedSections_inv_apply S n I q
        (projectiveChartCoefficientForm R S n I q w))).trans
        ((projectiveOrderedTransport S n I q).apply_symm_apply _)
  apply (projectiveOrderedTransport S n I q).injective
  calc
    _ = projectiveCoefficientChartSectionMap R S n I q
        ((projectiveOrderedTransport R n I q)
          ((projectiveOrderedSections R n I q).symm w)) :=
      (congrArg (projectiveOrderedTransport S n I q) ht).symm.trans
        ((projectiveOrderedTransport S n I q).apply_symm_apply _)
    _ = projectiveCoefficientChartSectionMap R S n I q
        ((projectiveChartSections R n I q).symm w) :=
      congrArg (projectiveCoefficientChartSectionMap R S n I q) hR'
    _ = (projectiveChartSections S n I q).symm
        (projectiveChartCoefficientForm R S n I q w) := hh
    _ = _ := hS'.symm

end ProjectiveCoefficientSectionSquare

namespace ProjectiveCoefficientCech

set_option backward.isDefEq.respectTransparency false

variable {R B : Type} [CommRing R] [CommRing B] (rho : R →+* B)
  {T W : TopCat.{0}} {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (g : W ⟶ T) (V : FinOpenCover W I)
  (hV : pullbackCover U g = V)

include hV in
theorem inter_to (J : FiniteOrderedCech.NonemptySet I) :
    J.val.inf V.opens = (Opens.map g).obj (J.val.inf U.opens) := by
  cases hV
  exact pullback_inf U g J.val

def coefficientTermTo {M : RSheaf R T} {N : RSheaf B W}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((CechCoefficients.forgetSheaf rho W).obj N)) (a : Nat) :
    ModuleCat.of R (coverTerm U M a) ⟶
      (ModuleCat.restrictScalars rho).obj (ModuleCat.of B (coverTerm V N a)) :=
  pullbackTerm U g alpha a ≫
    (CechCoefficients.orderedTermIso rho (pullbackCover U g) N a).hom ≫
      (ModuleCat.restrictScalars rho).map
        (eqToHom (congrArg (fun V => ModuleCat.of B (coverTerm V N a)) hV))

theorem coefficientTermTo_apply {M : RSheaf R T} {N : RSheaf B W}
    (alpha : M ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj
      ((CechCoefficients.forgetSheaf rho W).obj N)) (a : Nat)
    (x : coverTerm U M a) (J : FiniteOrderedCech.Index I a) :
    coefficientTermTo rho U g V hV alpha a x J =
      N.obj.map (homOfLE (inter_to U g V hV J.val).le).op
        (alpha.hom.app (op (inter U J)) (x J)) := by
  cases hV
  simp only [coefficientTermTo, eqToHom_refl]
  rfl

def coefficientComplexTo {K : RSheafComplex R T} {L : RSheafComplex B W}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho W).obj L)) :
    cech U K ⟶ (CechCoefficients.resComplex rho).obj (cech V L) :=
  coefficientCechComplex rho U g alpha ≫
    (CechCoefficients.resComplex rho).map
      (eqToHom (congrArg (fun V => cech V L) hV))

theorem coefficientComplexTo_inject
    {K : RSheafComplex R T} {L : RSheafComplex B W}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho W).obj L))
    (a q m : Nat) (h : a + q = m) :
    cechInject U K a q m h ≫ (coefficientComplexTo rho U g V hV alpha).f m =
      coefficientTermTo rho U g V hV (alpha.f q) a ≫
        (ModuleCat.restrictScalars rho).map (cechInject V L a q m h) := by
  cases hV
  have hC : coefficientComplexTo rho U g (pullbackCover U g) rfl alpha =
      coefficientCechComplex rho U g alpha := by
    unfold coefficientComplexTo
    rw [eqToHom_refl, (CechCoefficients.resComplex rho).map_id, Category.comp_id]
  have hT : coefficientTermTo rho U g (pullbackCover U g) rfl (alpha.f q) a =
      pullbackTerm U g (alpha.f q) a ≫
        (CechCoefficients.orderedTermIso rho (pullbackCover U g) (L.X q) a).hom := by
    unfold coefficientTermTo
    rw [eqToHom_refl, (ModuleCat.restrictScalars rho).map_id, Category.comp_id]
  rw [hC, hT]
  have hP := cechPullback_inject U g alpha a q m h
  have hE := CechCoefficients.cechIso_inject rho (pullbackCover U g) L a q m h
  dsimp only [coefficientCechComplex, HomologicalComplex.comp_f]
  calc
    _ = (cechInject U K a q m h ≫ (cechPullback U g alpha).f m) ≫
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m :=
      (Category.assoc _ _ _).symm
    _ = (pullbackTerm U g (alpha.f q) a ≫
        cechInject (pullbackCover U g)
          ((CechCoefficients.forgetComplex rho W).obj L) a q m h) ≫
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m :=
      congrArg (fun k => k ≫
        (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m) hP
    _ = pullbackTerm U g (alpha.f q) a ≫
        (cechInject (pullbackCover U g)
          ((CechCoefficients.forgetComplex rho W).obj L) a q m h ≫
          (CechCoefficients.cechIso rho (pullbackCover U g) L).hom.f m) :=
      Category.assoc _ _ _
    _ = pullbackTerm U g (alpha.f q) a ≫
        ((CechCoefficients.orderedTermIso rho (pullbackCover U g) (L.X q) a).hom ≫
          (ModuleCat.restrictScalars rho).map
            (cechInject (pullbackCover U g) L a q m h)) :=
      congrArg (fun k => pullbackTerm U g (alpha.f q) a ≫ k) hE
    _ = _ := (Category.assoc _ _ _).symm

theorem coefficientComplexTo_comparison
    {K : RSheafComplex R T} {L : RSheafComplex B W}
    (alpha : K ⟶ (rSheafComplexPushforward R g).obj
      ((CechCoefficients.forgetComplex rho W).obj L)) (m : Nat) :
    HomologicalComplex.homologyMap (coefficientComplexTo rho U g V hV alpha) m ≫
      (CechCoefficients.homologyRestrictionIso rho (cech V L) m).hom ≫
        (ModuleCat.restrictScalars rho).map (CechCoefficients.comparisonMap V L m) =
      CechCoefficients.comparisonMap U K m ≫ coefficientHyperHHom rho g alpha m := by
  cases hV
  have hid : (CechCoefficients.resComplex rho).map
      (𝟙 (cech (pullbackCover U g) L)) =
      𝟙 ((CechCoefficients.resComplex rho).obj (cech (pullbackCover U g) L)) :=
    (CechCoefficients.resComplex rho).map_id _
  simp only [coefficientComplexTo, eqToHom_refl, hid, Category.comp_id]
  simpa only [coefficientCechHom, Category.assoc] using
    coefficient_comparison rho U g alpha m

end ProjectiveCoefficientCech

section ProjectiveCoefficientCechSquare

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  (n : Nat)

private abbrev coefficientDRComplex :=
  geometricDeRhamCoefficientComplex (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S)) (projectiveCoefficientMap_toBase R S n)

private abbrev coefficientHodgeComplex (q : Nat) :=
  coefficientDegreeZeroComplex (algebraMap R S)
    (projectiveCoefficientMap R n (algebraMap R S)).base
    (geometricOmegaCoefficient (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q)

def projectiveGeometricCoefficientCechComplex :
    cech (projectiveOrderedCover R n) (deRham (toBase R n)) ⟶
      (CechCoefficients.resComplex (algebraMap R S)).obj
        (cech (projectiveOrderedCover S n) (deRham (toBase S n))) :=
  ProjectiveCoefficientCech.coefficientComplexTo (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n)

def projectiveGeometricCoefficientHodgeCechComplex (q : Nat) :
    cech (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q))) ⟶
    (CechCoefficients.resComplex (algebraMap R S)).obj
      (cech (projectiveOrderedCover S n)
        (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))) :=
  ProjectiveCoefficientCech.coefficientComplexTo (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientHodgeComplex R S n q)

def projectiveGeometricCoefficientRow (q a : Nat) :
    ModuleCat.of R (OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a) ⟶
    (ModuleCat.restrictScalars (algebraMap R S)).obj
      (ModuleCat.of S (OrderedSections.cochains (projectiveOrderedCover S n)
        ((baseLinear (toBase S n)).obj (omega (toBase S n) q)) a)) :=
  ProjectiveCoefficientCech.coefficientTermTo (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (geometricOmegaCoefficient (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q) a

theorem projectiveGeometricCoefficientRow_apply (q a : Nat)
    (x : OrderedSections.cochains (projectiveOrderedCover R n)
      ((baseLinear (toBase R n)).obj (omega (toBase R n) q)) a)
    (I : StandardCechIndex n a) :
    projectiveGeometricCoefficientRow R S n q a x I =
      projectiveCoefficientOrderedSectionMap R S n I.val q (x I) := by
  rw [projectiveGeometricCoefficientRow, ProjectiveCoefficientCech.coefficientTermTo_apply]
  rfl

theorem projectiveGeometricCoefficientRow_comparison (q a : Nat)
    (x : AmbientStandardCechForms R n a q) :
    projectiveGeometricCoefficientRow R S n q a (projectiveRowComponents R n q a x) =
      projectiveRowComponents S n q a (projectiveCechCoefficientForm R S n a q x) := by
  funext I
  rw [projectiveGeometricCoefficientRow_apply]
  exact projectiveCoefficientOrderedSectionMap_inv R S n I.val q (x I)

@[reassoc]
theorem projectiveGeometricCoefficientCechComplex_inject
    (a q m : Nat) (h : a + q = m) :
    cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h ≫
        (projectiveGeometricCoefficientCechComplex R S n).f m =
      projectiveGeometricCoefficientRow R S n q a ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (cechInject (projectiveOrderedCover S n) (deRham (toBase S n)) a q m h) :=
  ProjectiveCoefficientCech.coefficientComplexTo_inject (algebraMap R S)
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n (algebraMap R S)).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n) a q m h

private theorem coefficientRestrictedSquare_apply
    {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀] (rho : R₀ →+* S₀)
    {A B : ModuleCat R₀} {C D : ModuleCat S₀}
    (u : A ⟶ B) (f : B ⟶ (ModuleCat.restrictScalars rho).obj D)
    (v : A ⟶ (ModuleCat.restrictScalars rho).obj C) (w : C ⟶ D)
    (h : u ≫ f = v ≫ (ModuleCat.restrictScalars rho).map w) (x : A) :
    f (u x) = w (v x) :=
  ConcreteCategory.congr_hom h x

private theorem projectiveCoefficientTotalTerm (a q m : Nat) (h : a + q = m)
    (x : AmbientStandardCechForms R n a q) :
    (projectiveGeometricCoefficientCechComplex R S n).f m
        (projectiveTotalTermMap R n a q m h x) =
      projectiveTotalTermMap S n a q m h (projectiveCechCoefficientForm R S n a q x) := by
  have h₁ := congrArg
    (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
      (projectiveGeometricCoefficientCechComplex R S n).f m z)
    (projectiveTotalTermMap_apply R n a q m h x)
  have h₂ := coefficientRestrictedSquare_apply (algebraMap R S)
    (cechInject (projectiveOrderedCover R n) (deRham (toBase R n)) a q m h)
    ((projectiveGeometricCoefficientCechComplex R S n).f m)
    (projectiveGeometricCoefficientRow R S n q a)
    (cechInject (projectiveOrderedCover S n) (deRham (toBase S n)) a q m h)
    (projectiveGeometricCoefficientCechComplex_inject R S n a q m h)
    (projectiveRowComponents R n q a x)
  have h₃ := congrArg
    (fun z => (cechInject (projectiveOrderedCover S n) (deRham (toBase S n)) a q m h) z)
    (projectiveGeometricCoefficientRow_comparison R S n q a x)
  have h₄ := projectiveTotalTermMap_apply S n a q m h
    (projectiveCechCoefficientForm R S n a q x)
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

private def coefficientRestrictedAddHom
    {R S : Type} [CommRing R] [CommRing S] (rho : R →+* S)
    {M : ModuleCat R} {N : ModuleCat S}
    (f : M ⟶ (ModuleCat.restrictScalars rho).obj N) : M →+ N :=
  f.hom.toAddMonoidHom

private theorem coefficientForwardFromRows
    (m : Nat)
    (F : ((cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m) →+
      ((cech (projectiveOrderedCover S n) (deRham (toBase S n))).X m))
    (hF : ∀ (a q : Nat) (h : a + q = m) (x : AmbientStandardCechForms R n a q),
      F (projectiveTotalTermMap R n a q m h x) =
        projectiveTotalTermMap S n a q m h (projectiveCechCoefficientForm R S n a q x))
    (a q : Nat) (h : a + q = m) (x : AmbientStandardCechTotalForms R n a q) :
    F (projectiveTotalForward R n a q m h x) =
      projectiveTotalForward S n a q m h (projectiveTotalCoefficientForm R S n a q x) := by
  exact (Nat.rec
    (motive := fun q => ∀ (a : Nat) (h : a + q = m)
      (x : AmbientStandardCechTotalForms R n a q),
      F (projectiveTotalForward R n a q m h x) =
        projectiveTotalForward S n a q m h
          (projectiveTotalCoefficientForm R S n a q x))
    (fun a h x => by
      have h₁ := congrArg
        (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
          F z)
        (projectiveTotalForward_zero R n a m h x)
      have h₂ := hF a 0 h x
      have h₃ := congrArg
        (fun z : AmbientStandardCechForms S n a 0 =>
          projectiveTotalTermMap S n a 0 m h z)
        (projectiveTotalCoefficientForm_zero R S n a x).symm
      have h₄ := projectiveTotalForward_zero S n a m h
        (projectiveTotalCoefficientForm R S n a 0 x)
      exact h₁.trans (h₂.trans (h₃.trans h₄.symm)))
    (fun q ih a h x => by
      have htail : (a + 1) + q = m := by omega
      let y : AmbientStandardCechTotalForms S n a (q + 1) :=
        (projectiveCechCoefficientForm R S n a (q + 1) x.1,
          projectiveTotalCoefficientForm R S n (a + 1) q x.2)
      have h₁ := congrArg
        (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
          F z)
        (projectiveTotalForward_succ R n a q m h x)
      have h₂ := F.map_add
        (projectiveTotalTermMap R n a (q + 1) m h x.1)
        (projectiveTotalForward R n (a + 1) q m htail x.2)
      have h₃ := congrArg₂
        (fun u v : (cech (projectiveOrderedCover S n) (deRham (toBase S n))).X m =>
          u + v)
        (hF a (q + 1) h x.1)
        (ih (a + 1) htail x.2)
      have h₄ := projectiveTotalForward_succ S n a q m h y
      have h₅ := congrArg
        (fun z : AmbientStandardCechTotalForms S n a (q + 1) =>
          projectiveTotalForward S n a (q + 1) m h z)
        (projectiveTotalCoefficientForm_succ R S n a q x).symm
      exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅))))
    q) a h x

private theorem projectiveCoefficientTotalForward
    (a q m : Nat) (h : a + q = m) (x : AmbientStandardCechTotalForms R n a q) :
    (projectiveGeometricCoefficientCechComplex R S n).f m
        (projectiveTotalForward R n a q m h x) =
      projectiveTotalForward S n a q m h (projectiveTotalCoefficientForm R S n a q x) := by
  have hRows : ∀ (a q : Nat) (h : a + q = m)
      (x : AmbientStandardCechForms R n a q),
      (projectiveGeometricCoefficientCechComplex R S n).f m
          (projectiveTotalTermMap R n a q m h x) =
        projectiveTotalTermMap S n a q m h
          (projectiveCechCoefficientForm R S n a q x) :=
    fun a q h x => projectiveCoefficientTotalTerm R S n a q m h x
  generalize (projectiveGeometricCoefficientCechComplex R S n).f m = F at hRows ⊢
  let G := coefficientRestrictedAddHom (algebraMap R S) F
  have hRows' := fun (a q : Nat) (h : a + q = m)
      (x : AmbientStandardCechForms R n a q) =>
    ComparisonEvaluation.restrictedComplexApply_to_native (algebraMap R S)
      (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m F G rfl
      (projectiveTotalTermMap R n a q m h x)
      (projectiveTotalTermMap S n a q m h (projectiveCechCoefficientForm R S n a q x))
      (hRows a q h x)
  have hn := coefficientForwardFromRows R S n m G hRows' a q h x
  exact ComparisonEvaluation.native_to_restrictedComplexApply (algebraMap R S)
    (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m F G rfl
    (projectiveTotalForward R n a q m h x)
    (projectiveTotalForward S n a q m h (projectiveTotalCoefficientForm R S n a q x)) hn

theorem projectiveCoefficientTotal_cech :
    projectiveTotalCoefficientMap R S n ≫
        (CechCoefficients.resComplex (algebraMap R S)).map (projectiveDeRhamCechIso S n).hom =
      (projectiveDeRhamCechIso R n).hom ≫ projectiveGeometricCoefficientCechComplex R S n := by
  have hSquare
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {A B : CochainComplex (ModuleCat k) Nat}
      {C D : CochainComplex (ModuleCat l) Nat}
      (f : A ⟶ ((ModuleCat.restrictScalars rho).mapHomologicalComplex
        (ComplexShape.up Nat)).obj C)
      (g : B ⟶ (CechCoefficients.resComplex rho).obj D)
      (i : A ⟶ B) (j : C ⟶ D)
      (h : ∀ (m : Nat) (x : A.X m), g.f m (i.f m x) = j.f m (f.f m x)) :
      f ≫ (CechCoefficients.resComplex rho).map j = i ≫ g := by
    as_aux_lemma =>
      ext m : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (h m x).symm
  have hIsoApply
      (k : Type) [CommRing k] (N m : Nat)
      (x : AmbientStandardCechTotalForms k N 0 m) :
      (projectiveDeRhamCechIso k N).hom.f m x =
        projectiveTotalForward k N 0 m m (Nat.zero_add m) x := by
    as_aux_lemma =>
      rfl
  have hRestrictEq
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      (C : CochainComplex (ModuleCat l) Nat) (m : Nat)
      (x y : C.X m) (h : x = y) :
      @Eq (((CechCoefficients.resComplex rho).obj C).X m) x y := by
    as_aux_lemma =>
      exact h
  apply hSquare (algebraMap R S)
    (A := ambientStandardCechTotalComplex R n 0)
    (B := cech (projectiveOrderedCover R n) (deRham (toBase R n)))
    (C := ambientStandardCechTotalComplex S n 0)
    (D := cech (projectiveOrderedCover S n) (deRham (toBase S n)))
    (projectiveTotalCoefficientMap R S n)
    (projectiveGeometricCoefficientCechComplex R S n)
    (projectiveDeRhamCechIso R n).hom (projectiveDeRhamCechIso S n).hom
  intro m x
  have hR := congrArg
    (fun z : (cech (projectiveOrderedCover R n) (deRham (toBase R n))).X m =>
      (projectiveGeometricCoefficientCechComplex R S n).f m z)
    (hIsoApply R n m x)
  have hF := projectiveCoefficientTotalForward R S n 0 m m (Nat.zero_add m) x
  have hS₁ := congrArg
    (fun z : AmbientStandardCechTotalForms S n 0 m =>
      (projectiveDeRhamCechIso S n).hom.f m z)
    (projectiveTotalCoefficientMap_f_apply R S n m x)
  have hS₂ := hIsoApply S n m (projectiveTotalCoefficientForm R S n 0 m x)
  have hS := hS₁.trans hS₂
  have hS' := hRestrictEq (algebraMap R S)
    (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m
    ((projectiveDeRhamCechIso S n).hom.f m
      ((projectiveTotalCoefficientMap R S n).f m x))
    (projectiveTotalForward S n 0 m m (Nat.zero_add m)
      (projectiveTotalCoefficientForm R S n 0 m x)) hS
  exact hR.trans (hF.trans hS'.symm)

private theorem coefficientProjectiveRowIso_f
    (R₀ : Type) [CommRing R₀] (n q a : Nat) :
    (projectiveRowCechIso R₀ n q).hom.f a =
      (projectiveRowComponents R₀ n q a).toModuleIso.hom ≫
        cechInject (projectiveOrderedCover R₀ n)
          (degreeZero ((baseLinear (toBase R₀ n)).obj (omega (toBase R₀ n) q)))
          a 0 a (by simp) := by
  rw [projectiveRowCechIso, Iso.trans_hom, HomologicalComplex.comp_f,
    OrderedSections.rowTotalIso_hom_f]
  rfl

private theorem coefficientProjectiveRowIso_apply
    (R₀ : Type) [CommRing R₀] (n q a : Nat)
    (x : AmbientStandardCechForms R₀ n a q) :
    (projectiveRowCechIso R₀ n q).hom.f a x =
      cechInject (projectiveOrderedCover R₀ n)
        (degreeZero ((baseLinear (toBase R₀ n)).obj (omega (toBase R₀ n) q)))
        a 0 a (by simp) (projectiveRowComponents R₀ n q a x) := by
  exact congrArg
    (fun k : (ambientStandardCechComplex R₀ n q).X a ⟶
      (cech (projectiveOrderedCover R₀ n)
        (degreeZero ((baseLinear (toBase R₀ n)).obj (omega (toBase R₀ n) q)))).X a =>
          k.hom x)
    (coefficientProjectiveRowIso_f R₀ n q a)

private theorem coefficientComplexSquare_of_apply
    {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀] (rho : R₀ →+* S₀)
    {A B : CochainComplex (ModuleCat R₀) Nat}
    {C D : CochainComplex (ModuleCat S₀) Nat}
    (f : A ⟶ (CechCoefficients.resComplex rho).obj C)
    (g : B ⟶ (CechCoefficients.resComplex rho).obj D)
    (i : A ⟶ B) (j : C ⟶ D)
    (h : ∀ (a : Nat) (x : A.X a), j.f a (f.f a x) = g.f a (i.f a x)) :
    f ≫ (CechCoefficients.resComplex rho).map j = i ≫ g := by
  ext a : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h a

private theorem projectiveCoefficientHodge_inject (q a : Nat) :
    cechInject (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
        a 0 a (by simp) ≫
      (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a =
    projectiveGeometricCoefficientRow R S n q a ≫
      (ModuleCat.restrictScalars (algebraMap R S)).map
        (cechInject (projectiveOrderedCover S n)
          (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
          a 0 a (by simp)) := by
  have hScheme
      {k l : Type} [CommRing k] [CommRing l] (rho : k →+* l)
      {X Y : Scheme} (pY : Y ⟶ Spec (CommRingCat.of k))
      (pX : X ⟶ Spec (CommRingCat.of l)) (g : X ⟶ Y)
      {I : Type} [Fintype I] [LinearOrder I]
      (U : FinOpenCover (TopCat.of Y) I) (V : FinOpenCover (TopCat.of X) I)
      (hV : ProjectiveCoefficientCech.pullbackCover U g.base = V)
      (q a : Nat)
      (alpha : (baseLinear pY).obj (omega pY q) ⟶
        (TopCat.Sheaf.pushforward (ModuleCat k) g.base).obj
          ((CechCoefficients.forgetSheaf rho (TopCat.of X)).obj
            ((baseLinear pX).obj (omega pX q))))
      (F : cech U (degreeZero ((baseLinear pY).obj (omega pY q))) ⟶
        (CechCoefficients.resComplex rho).obj
          (cech V (degreeZero ((baseLinear pX).obj (omega pX q)))))
      (G : ModuleCat.of k (OrderedSections.cochains U
          ((baseLinear pY).obj (omega pY q)) a) ⟶
        (ModuleCat.restrictScalars rho).obj
          (ModuleCat.of l (OrderedSections.cochains V
            ((baseLinear pX).obj (omega pX q)) a)))
      (hF : F = ProjectiveCoefficientCech.coefficientComplexTo rho U g.base V hV
        (coefficientDegreeZeroComplex rho g.base alpha))
      (hG : G = ProjectiveCoefficientCech.coefficientTermTo rho U g.base V hV alpha a) :
      cechInject U (degreeZero ((baseLinear pY).obj (omega pY q)))
          a 0 a (Nat.add_zero a) ≫ F.f a =
      G ≫
        (ModuleCat.restrictScalars rho).map
          (cechInject V (degreeZero ((baseLinear pX).obj (omega pX q)))
            a 0 a (Nat.add_zero a)) := by
    as_aux_lemma =>
      subst F
      subst G
      have h := ProjectiveCoefficientCech.coefficientComplexTo_inject rho U g.base V hV
        (coefficientDegreeZeroComplex rho g.base alpha) a 0 a (Nat.add_zero a)
      rw [coefficientDegreeZeroComplex_f_zero] at h
      exact h
  exact hScheme (algebraMap R S) (toBase R n) (toBase S n)
    (projectiveCoefficientMap R n (algebraMap R S))
    (projectiveOrderedCover R n) (projectiveOrderedCover S n)
    (projectiveCoefficientCover_eq R S n) q a
    (geometricOmegaCoefficient (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveGeometricCoefficientRow R S n q a) rfl rfl

theorem projectiveCoefficientHodge_cech (q : Nat) :
    projectiveCechCoefficientMap R S n q ≫
        (CechCoefficients.resComplex (algebraMap R S)).map (projectiveRowCechIso S n q).hom =
      (projectiveRowCechIso R n q).hom ≫
        projectiveGeometricCoefficientHodgeCechComplex R S n q := by
  apply coefficientComplexSquare_of_apply (algebraMap R S)
    (projectiveCechCoefficientMap R S n q)
    (projectiveGeometricCoefficientHodgeCechComplex R S n q)
    (projectiveRowCechIso R n q).hom (projectiveRowCechIso S n q).hom
  intro a x
  have hi := coefficientRestrictedSquare_apply (algebraMap R S)
    (cechInject (projectiveOrderedCover R n)
      (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
      a 0 a (by simp))
    ((projectiveGeometricCoefficientHodgeCechComplex R S n q).f a)
    (projectiveGeometricCoefficientRow R S n q a)
    (cechInject (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      a 0 a (by simp))
    (projectiveCoefficientHodge_inject R S n q a)
    (projectiveRowComponents R n q a x)
  let jS := cechInject (projectiveOrderedCover S n)
    (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
    a 0 a (by simp)
  have h₁ := coefficientProjectiveRowIso_apply S n q a
    ((projectiveCechCoefficientMap R S n q).f a x)
  have h₂ := congrArg (fun z => jS (projectiveRowComponents S n q a z))
    (projectiveCechCoefficientMap_f_apply R S n q a x)
  have h₃ := congrArg (fun z => jS z)
    (projectiveGeometricCoefficientRow_comparison R S n q a x).symm
  have h₄ := congrArg
    (fun z : (cech (projectiveOrderedCover R n)
        (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))).X a =>
      (projectiveGeometricCoefficientHodgeCechComplex R S n q).f a z)
    (coefficientProjectiveRowIso_apply R n q a x).symm
  exact h₁.trans (h₂.trans (h₃.trans (hi.symm.trans h₄)))

end ProjectiveCoefficientCechSquare

section ProjectiveCoefficientHomologySquares

set_option backward.isDefEq.respectTransparency false

private theorem coefficientPasteThreeSquares
    {C : Type*} [Category* C]
    {A B C' D E F G H : C}
    (a : A ⟶ B) (b : B ⟶ C') (c : A ⟶ D) (d : D ⟶ C')
    (e : C' ⟶ E) (f : B ⟶ F) (g : F ⟶ E) (h : E ⟶ G)
    (i : D ⟶ H) (j : H ⟶ G)
    (hc : a ≫ b = c ≫ d) (hn : b ≫ e = f ≫ g)
    (ht : d ≫ e ≫ h = i ≫ j) :
    a ≫ f ≫ g ≫ h = (c ≫ i) ≫ j := by
  calc
    _ = a ≫ (f ≫ g) ≫ h := by simp only [Category.assoc]
    _ = a ≫ (b ≫ e) ≫ h := by rw [hn]
    _ = (a ≫ b) ≫ e ≫ h := by simp only [Category.assoc]
    _ = (c ≫ d) ≫ e ≫ h := congrArg (fun k => k ≫ e ≫ h) hc
    _ = c ≫ (d ≫ e ≫ h) := by simp only [Category.assoc]
    _ = c ≫ (i ≫ j) := congrArg (fun k => c ≫ k) ht
    _ = _ := (Category.assoc c i j).symm

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : Nat)

private theorem projectiveCoefficientTotal_homology (m : Nat) :
    HomologicalComplex.homologyMap (projectiveTotalCoefficientMap R S n) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechTotalComplex S n 0) m).hom ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveDeRhamComparison S n m).hom =
      (projectiveDeRhamComparison R n m).hom ≫
        geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
          (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveCoefficientMap_toBase R S n) m := by
  let rho := algebraMap R S
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) m
  let Q := ModuleCat.restrictScalars rho
  have hc := congrArg (fun k => H.map k) (projectiveCoefficientTotal_cech R S n)
  simp only [Functor.map_comp] at hc
  have hn := CechCoefficients.homologyRestriction_naturality rho
    (projectiveDeRhamCechIso S n).hom m
  have ht := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (T := TopCat.of (space R n)) (W := TopCat.of (space S n)) rho
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n rho).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientDRComplex R S n) m
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic S n) m,
    CechCoefficients.comparisonMap_eq _ _ (projectiveDeRham_acyclic R n) m] at ht
  have ht' : H.map (projectiveGeometricCoefficientCechComplex R S n) ≫
      (CechCoefficients.homologyRestrictionIso rho
        (cech (projectiveOrderedCover S n) (deRham (toBase S n))) m).hom ≫
      Q.map (projectiveCechDeRhamComparison S n m).hom =
    (projectiveCechDeRhamComparison R n m).hom ≫
      geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) m := by
    simpa only [rho, H, Q, HomologicalComplex.homologyFunctor_map,
      HomologicalComplex.homologyFunctor_obj, HdR, projectiveGeometricCoefficientCechComplex,
      projectiveCechDeRhamComparison, ProjectiveCoefficientCech.coefficientHyperHHom,
      geometricDeRhamCoefficientHom, coefficientDRComplex, Category.assoc] using ht
  change H.map (projectiveTotalCoefficientMap R S n) ≫
      (CechCoefficients.homologyRestrictionIso rho
        (ambientStandardCechTotalComplex S n 0) m).hom ≫
      Q.map (HomologicalComplex.homologyMap (projectiveDeRhamCechIso S n).hom m ≫
        (projectiveCechDeRhamComparison S n m).hom) =
    (H.map (projectiveDeRhamCechIso R n).hom ≫
      (projectiveCechDeRhamComparison R n m).hom) ≫
        geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
          (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) m
  rw [Q.map_comp]
  exact coefficientPasteThreeSquares _ _ _ _ _ _ _ _ _ _ hc hn ht'

private theorem projectiveCoefficientHodge_homology (q a : Nat) :
    HomologicalComplex.homologyMap (projectiveCechCoefficientMap R S n q) a ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechComplex S n q) a).hom ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map
          (projectiveHodgeComparison S n q a).hom =
      (projectiveHodgeComparison R n q a).hom ≫
        geometricHodgeCoefficientHom (toBase R n) (toBase S n)
          (projectiveCoefficientMap R n (algebraMap R S))
          (projectiveCoefficientMap_toBase R S n) q a := by
  let rho := algebraMap R S
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up Nat) a
  let Q := ModuleCat.restrictScalars rho
  let C : CochainComplex (ModuleCat S) Nat :=
    cech (projectiveOrderedCover S n)
      (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
  let jS := (cechComparison (projectiveOrderedCover S n)
    (degreeZero ((baseLinear (toBase S n)).obj (omega (toBase S n) q)))
      (projectiveRow_acyclic S n q) a).hom
  let jR := (cechComparison (projectiveOrderedCover R n)
    (degreeZero ((baseLinear (toBase R n)).obj (omega (toBase R n) q)))
      (projectiveRow_acyclic R n q) a).hom
  have hc := congrArg (fun k => H.map k) (projectiveCoefficientHodge_cech R S n q)
  simp only [Functor.map_comp] at hc
  have hn := CechCoefficients.homologyRestriction_naturality rho
    (projectiveRowCechIso S n q).hom a
  have ht := ProjectiveCoefficientCech.coefficientComplexTo_comparison
    (T := TopCat.of (space R n)) (W := TopCat.of (space S n)) rho
    (projectiveOrderedCover R n) (projectiveCoefficientMap R n rho).base
    (projectiveOrderedCover S n) (projectiveCoefficientCover_eq R S n)
    (coefficientHodgeComplex R S n q) a
  rw [CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic S n q) a,
    CechCoefficients.comparisonMap_eq _ _ (projectiveRow_acyclic R n q) a] at ht
  have ht' : H.map (projectiveGeometricCoefficientHodgeCechComplex R S n q) ≫
      (CechCoefficients.homologyRestrictionIso rho C a).hom ≫ Q.map jS =
    jR ≫ geometricHodgeCoefficientHom (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) q a := by
    change HomologicalComplex.homologyMap
        (projectiveGeometricCoefficientHodgeCechComplex R S n q) a ≫
      (CechCoefficients.homologyRestrictionIso rho C a).hom ≫ Q.map jS =
      jR ≫ geometricHodgeCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) q a
    dsimp only [rho, Q, C, jS, jR,
      projectiveGeometricCoefficientHodgeCechComplex,
      geometricHodgeCoefficientHom, coefficientSheafHHom, coefficientHodgeComplex]
    dsimp only [rho, ProjectiveCoefficientCech.coefficientHyperHHom,
      coefficientHodgeComplex] at ht
    exact ht
  change H.map (projectiveCechCoefficientMap R S n q) ≫
      (CechCoefficients.homologyRestrictionIso rho
        (ambientStandardCechComplex S n q) a).hom ≫
      Q.map (HomologicalComplex.homologyMap (projectiveRowCechIso S n q).hom a ≫ jS) =
    (H.map (projectiveRowCechIso R n q).hom ≫ jR) ≫
      geometricHodgeCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n rho) (projectiveCoefficientMap_toBase R S n) q a
  rw [Q.map_comp]
  exact coefficientPasteThreeSquares _ _ _ _ _ _ _ _ _ _ hc hn ht'

/-- The coefficient square uses the relative-differential/Godement map on its lower edge. -/
theorem projectiveDeRhamCoefficient_square (m : Nat) :
    betaDR_alg R S n m ≫ (projectiveDeRhamComparison S n m).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveDeRhamComparison R n m).hom ≫ betaDR_geom R S n m := by
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  have ha : adj.homEquiv _ _ (betaDR_alg R S n m) =
      HomologicalComplex.homologyMap (projectiveTotalCoefficientMap R S n) m ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechTotalComplex S n 0) m).hom := by
    rw [Adjunction.homEquiv_unit]
    exact betaDR_alg_adjunction R S n m
  have hg : adj.homEquiv _ _ (betaDR_geom R S n m) =
      geometricDeRhamCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) m :=
    geometricDeRhamCoefficientTensor_adjunction (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) m
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, ha, hg]
  simpa only [Category.assoc] using projectiveCoefficientTotal_homology R S n m

/-- The same section map gives coefficient change for every Hodge row. -/
theorem projectiveHodgeCoefficient_square (q a : Nat) :
    betaH_alg R S n q a ≫ (projectiveHodgeComparison S n q a).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map
        (projectiveHodgeComparison R n q a).hom ≫ betaH_geom R S n q a := by
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  have ha : adj.homEquiv _ _ (betaH_alg R S n q a) =
      HomologicalComplex.homologyMap (projectiveCechCoefficientMap R S n q) a ≫
        (CechCoefficients.homologyRestrictionIso (algebraMap R S)
          (ambientStandardCechComplex S n q) a).hom := by
    rw [Adjunction.homEquiv_unit]
    exact betaH_alg_adjunction R S n q a
  have hg : adj.homEquiv _ _ (betaH_geom R S n q a) =
      geometricHodgeCoefficientHom (toBase R n) (toBase S n)
        (projectiveCoefficientMap R n (algebraMap R S))
        (projectiveCoefficientMap_toBase R S n) q a :=
    geometricHodgeCoefficientTensor_adjunction (toBase R n) (toBase S n)
      (projectiveCoefficientMap R n (algebraMap R S))
      (projectiveCoefficientMap_toBase R S n) q a
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, ha, hg]
  simpa only [Category.assoc] using projectiveCoefficientHodge_homology R S n q a

private instance betaDR_geom_isIso_of_flat [Module.Flat R S] (m : Nat) :
    IsIso (betaDR_geom R S n m) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveDeRhamComparison R n m)
  have he : betaDR_geom R S n m = e.inv ≫ betaDR_alg R S n m ≫
      (projectiveDeRhamComparison S n m).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveDeRhamCoefficient_square R S n m).symm
  rw [he]
  infer_instance

private instance betaH_geom_isIso_of_flat [Module.Flat R S] (q a : Nat) :
    IsIso (betaH_geom R S n q a) := by
  let e := (ModuleCat.extendScalars (algebraMap R S)).mapIso
    (projectiveHodgeComparison R n q a)
  have he : betaH_geom R S n q a = e.inv ≫ betaH_alg R S n q a ≫
      (projectiveHodgeComparison S n q a).hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (projectiveHodgeCoefficient_square R S n q a).symm
  rw [he]
  infer_instance

variable [Module.Flat R S]

def projectiveDeRhamFlatCoefficientIso (m : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HdR (toBase R n) m) ≅
      HdR (toBase S n) m := asIso (betaDR_geom R S n m)

def projectiveHodgeFlatCoefficientIso (q a : Nat) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (HodgeH (toBase R n) q a) ≅
      HodgeH (toBase S n) q a := asIso (betaH_geom R S n q a)

end ProjectiveCoefficientHomologySquares

end Projective.GeometricCohomology
end
