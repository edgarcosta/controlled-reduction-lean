import PoleReduction.DifferentialForms.FiniteAffineAtlas
import PoleReduction.DifferentialForms.CommonResidue.EtaleCoordinates
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Polynomial.Quotient

/-! Labelled etale coordinates give local divisor equations with a regular transverse generator.
Adapted affine charts remain adapted under etale maps and affine restriction,
including nonempty finite intersections on separated schemes. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry
local notation:50 x " IN " s:50 => Membership.mem s x
local infixr:35 " AND " => And
local infixr:30 " OR " => Or
local notation:50 x " NOTIN " s:50 => Not (Membership.mem s x)
local infix:50 " SUBSET " => Set.Subset
namespace Projective.CommonResidue

def evalTwoHom {R P v : Type} [CommRing R] [CommRing P]
    (rho : RingHom R P) (y : v -> P) : RingHom (MvPolynomial v R) P :=
  (MvPolynomial.eval y).comp (MvPolynomial.map rho)
def evalTwo {R P v : Type} [CommRing R] [CommRing P]
    (rho : RingHom R P) (y : v -> P) (g : MvPolynomial v R) : P :=
  evalTwoHom rho y g

structure AdaptedData {R P J : Type} [CommRing R] [CommRing P]
    (rho : RingHom R P) (D : J -> Ideal P) (H : Ideal P) where
  r : Nat
  labels : Function.Embedding (Fin r) J
  y : Fin r -> P
  t : P
  boundaryIdeal : forall i, D (labels i) = Ideal.span {y i}
  omittedIdeal : forall j, Not (j IN Set.range labels) -> D j = Top.top
  transverseIdeal : H = Ideal.span {t}
  transverseRegular : Function.Injective (fun a : P => t * a)
  ambientSmooth : SmoothMap (evalTwoHom rho y)
  transverseSmooth : SmoothMap
    ((Ideal.Quotient.mk (Ideal.span {t})).comp (evalTwoHom rho y))

structure EtaleCoordinateWitness {R P J : Type} [CommRing R] [CommRing P]
    (rho : RingHom R P) (D : J -> Ideal P) (H : Ideal P) (p : PrimeSpectrum P) where
  Q : Type
  [ringQ : CommRing Q]
  toQ : RingHom P Q
  etaleToQ : EtaleMap toQ
  q : PrimeSpectrum Q
  liesOver : PrimeSpectrum.comap toQ q = p
  n : Nat
  z : Fin n -> Q
  etaleCoordinates : EtaleMap (evalTwoHom (toQ.comp rho) z)
  r : Nat
  labels : Function.Embedding (Fin r) J
  boundaryCoord : Function.Embedding (Fin r) (Fin n)
  boundaryIdeal : forall i, Ideal.map toQ (D (labels i)) = Ideal.span {z (boundaryCoord i)}
  boundaryAtPoint : forall i, z (boundaryCoord i) IN q.asIdeal
  omittedIdeal : forall j, Not (j IN Set.range labels) -> Ideal.map toQ (D j) = Top.top
  transverse : Ideal.map toQ H = Top.top  OR
    exists k : Fin n, Not (k IN Set.range boundaryCoord) AND z k IN q.asIdeal  AND
      Ideal.map toQ H = Ideal.span {z k}
attribute [instance] EtaleCoordinateWitness.ringQ

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_basicOpen_subset_etale_image {P Q : Type} [CommRing P] [CommRing Q]
    (phi : RingHom P Q) (het : EtaleMap phi) (q : PrimeSpectrum Q) :
    exists f : P, f NOTIN (PrimeSpectrum.comap phi q).asIdeal AND
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P)) SUBSET
        Set.range (PrimeSpectrum.comap phi) := by
  let : Algebra P Q := phi.toAlgebra
  have : Algebra.Etale P Q := het
  have ho : IsOpen (Set.range (PrimeSpectrum.comap phi)) := by
    simpa only [Set.image_univ, RingHom.algebraMap_toAlgebra] using
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := P) (S := Q)) Set.univ isOpen_univ
  have hbase := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    ho (PrimeSpectrum.comap phi q) (Exists.intro q rfl)
  have hU := hbase.choose_spec
  let f := hU.1.choose
  have hf := hU.1.choose_spec
  have hh := hU.2
  rw [<- hf] at hh
  exact Exists.intro f hh

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem faithfullyFlat_away_of_basicOpen_subset_image {P Q : Type} [CommRing P] [CommRing Q]
    (phi : RingHom P Q) (het : EtaleMap phi) (f : P)
    (hf : (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P)) SUBSET
      Set.range (PrimeSpectrum.comap phi)) :
    let : Algebra (Localization.Away f) (Localization.Away (phi f)) :=
      (IsLocalization.Away.map (Localization.Away f) (Localization.Away (phi f)) phi f).toAlgebra
    Module.FaithfullyFlat (Localization.Away f) (Localization.Away (phi f)) := by
  let psi := IsLocalization.Away.map (Localization.Away f) (Localization.Away (phi f)) phi f
  let : Algebra (Localization.Away f) (Localization.Away (phi f)) := psi.toAlgebra
  have he : RingHom.Etale psi := RingHom.Etale.isStableUnderBaseChange.localizationPreserves.away
    phi f (Localization.Away f) (Localization.Away (phi f)) het
  have : Algebra.Etale (Localization.Away f) (Localization.Away (phi f)) := he
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  have hp : PrimeSpectrum.comap (algebraMap P (Localization.Away f)) p IN
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum P)) := by
    rw [<- PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact Exists.intro p rfl
  let q := (hf hp).choose
  have hq := (hf hp).choose_spec
  have hqf : q IN (PrimeSpectrum.basicOpen (phi f) : Set (PrimeSpectrum Q)) := by
    change phi f NOTIN q.asIdeal
    change f NOTIN (PrimeSpectrum.comap phi q).asIdeal
    rw [hq]
    exact hp
  rw [<- PrimeSpectrum.localization_away_comap_range (Localization.Away (phi f)) (phi f)] at hqf
  let q' := hqf.choose
  have hq' := hqf.choose_spec
  refine Exists.intro q' ?_
  apply PrimeSpectrum.localization_comap_injective (Localization.Away f) (Submonoid.powers f)
  change PrimeSpectrum.comap (algebraMap P (Localization.Away f))
    (PrimeSpectrum.comap psi q') = _
  rw [<- PrimeSpectrum.comap_comp_apply]
  change PrimeSpectrum.comap ((IsLocalization.Away.map (Localization.Away f)
    (Localization.Away (phi f)) phi f).comp (algebraMap P (Localization.Away f))) q' = _
  rw [IsLocalization.Away.map, IsLocalization.map_comp,
    PrimeSpectrum.comap_comp_apply, hq', hq]

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_generator_factor_notMem {P Q : Type} [CommRing P] [CommRing Q]
    (phi : RingHom P Q) (I : Ideal P) (t : Q) (q : PrimeSpectrum Q)
    (hI : Ideal.map phi I = Ideal.span {t})
    (ht : Function.Injective (fun b : Q => t * b)) :
    exists a : P, a IN I AND exists b : Q, b NOTIN q.asIdeal AND phi a = t * b := by
  classical
  have hex (a : I) : exists b : Q, phi a = t * b := by
    apply Ideal.mem_span_singleton.mp
    rw [<- hI]
    exact Ideal.mem_map_of_mem _ a.property
  choose b hb using hex
  have hspan : Ideal.map phi I = Submodule.span Q (Set.range (fun a : I => phi a)) := by
    unfold Ideal.map Ideal.span
    congr 1
    ext x
    simp
  have htmem : t IN Submodule.span Q (Set.range (fun a : I => phi a)) := by
    rw [<- hspan, hI]
    exact Ideal.mem_span_singleton_self _
  have hlift := Finsupp.mem_span_range_iff_exists_finsupp.mp htmem
  let l := hlift.choose
  have hl : l.sum (fun a c => c * phi a) = t := hlift.choose_spec
  have hone : l.support.sum (fun a => l a * b a) = 1 := by
    apply ht
    simpa only [Finset.mul_sum, Finsupp.sum, smul_eq_mul, hb,
      mul_left_comm t, mul_assoc, mul_one] using hl
  have ha : exists a : I, b a NOTIN q.asIdeal := by
    by_contra! ha
    apply q.isPrime.one_notMem
    rw [<- hone]
    exact q.asIdeal.sum_mem fun a _ => q.asIdeal.mul_mem_left _ (ha a)
  let a := ha.choose
  exact Exists.intro a (And.intro a.property
    (Exists.intro (b a) (And.intro ha.choose_spec (hb a))))

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem EtaleCoordinateWitness.coordinate_regular {R P J : Type}
    [CommRing R] [CommRing P]
    {rhoR : RingHom R P} {D : J -> Ideal P} {H : Ideal P} {p : PrimeSpectrum P}
    (w : EtaleCoordinateWitness rhoR D H p) (k : Fin w.n) :
    Function.Injective (fun a : w.Q => w.z k * a) := by
  let psi := evalTwoHom (w.toQ.comp rhoR) w.z
  let : Algebra (MvPolynomial (Fin w.n) R) w.Q := psi.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin w.n) R) w.Q := w.etaleCoordinates
  have hx : IsSMulRegular (MvPolynomial (Fin w.n) R)
      (MvPolynomial.X k : MvPolynomial (Fin w.n) R) :=
    (MvPolynomial.isRegular_X (R := R) (n := k)).left.isSMulRegular
  have hh := IsSMulRegular.of_flat (S := w.Q) hx
  simpa only [IsSMulRegular, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    psi, evalTwoHom, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X,
    RingHom.id_apply] using hh

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem etale_local_principal_regular {P Q I : Type} [CommRing P] [CommRing Q]
    [Finite I] (phi : RingHom P Q) (het : EtaleMap phi) (q : PrimeSpectrum Q)
    (D : I -> Ideal P) (z : I -> Q)
    (hz : forall i, Ideal.map phi (D i) = Ideal.span {z i})
    (hreg : forall i, Function.Injective (fun a : Q => z i * a)) :
    exists f : P, f NOTIN (PrimeSpectrum.comap phi q).asIdeal AND
      (forall K : Ideal P, Ideal.map phi K = Top.top ->
        Ideal.map (algebraMap P (Localization.Away f)) K = Top.top) AND
      exists a : I -> P, forall i,
        Ideal.map (algebraMap P (Localization.Away f)) (D i) =
          Ideal.span {algebraMap P (Localization.Away f) (a i)} AND
        Function.Injective (fun b : Localization.Away f =>
          algebraMap P (Localization.Away f) (a i) * b) := by
  classical
  let := Fintype.ofFinite I
  choose a ha b hb hab using fun i =>
    exists_generator_factor_notMem phi (D i) (z i) q (hz i) (hreg i)
  let g := Finset.univ.prod b
  have hg : g NOTIN q.asIdeal := q.asIdeal.primeCompl.prod_mem fun i _ => hb i
  have hqgExists : exists qg : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap Q (Localization.Away g)) qg = q := by
    have hh : q IN (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum Q)) := hg
    rw [<- PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at hh
    exact hh
  let qg := hqgExists.choose
  have hqg : PrimeSpectrum.comap (algebraMap Q (Localization.Away g)) qg = q :=
    hqgExists.choose_spec
  let phi' := (algebraMap Q (Localization.Away g)).comp phi
  have he' : EtaleMap phi' := RingHom.Etale.stableUnderComposition _ _ het
    ((RingHom.etale_algebraMap (R := Q) (S := Localization.Away g)).mpr inferInstance)
  have hlocal := exists_basicOpen_subset_etale_image phi' he' qg
  let f := hlocal.choose
  have hf : f NOTIN (PrimeSpectrum.comap phi' qg).asIdeal := hlocal.choose_spec.1
  have hsub := hlocal.choose_spec.2
  have hf' : f NOTIN (PrimeSpectrum.comap phi q).asIdeal := by
    simpa only [phi', PrimeSpectrum.comap_comp_apply, hqg] using hf
  let T := Localization.Away (phi' f)
  let psi := IsLocalization.Away.map (Localization.Away f) T phi' f
  let : Algebra (Localization.Away f) T := psi.toAlgebra
  have : Module.FaithfullyFlat (Localization.Away f) T :=
    faithfullyFlat_away_of_basicOpen_subset_image phi' he' f hsub
  let theta := (algebraMap (Localization.Away g) T).comp (algebraMap Q (Localization.Away g))
  have hcomp : psi.comp (algebraMap P (Localization.Away f)) = theta.comp phi := by
    dsimp [psi, theta, phi', T]
    rw [IsLocalization.Away.map, IsLocalization.map_comp, RingHom.comp_assoc]
  have hbunit (i) : IsUnit (theta (b i)) := by
    apply IsUnit.map (algebraMap (Localization.Away g) T)
    exact IsLocalization.Away.isUnit_of_dvd (S := Localization.Away g) g
      (Finset.dvd_prod_of_mem b (Finset.mem_univ i))
  have hregtheta (i) : Function.Injective (fun x : T => theta (z i) * x) := by
    have h1 := IsSMulRegular.of_flat (S := Localization.Away g) (hreg i)
    have h2 := IsSMulRegular.of_flat (S := T) h1
    exact h2
  refine Exists.intro f (And.intro hf'
    (And.intro ?_ (Exists.intro a (fun i => And.intro ?_ ?_))))
  next =>
    intro K hK
    apply Ideal.map_injective_of_faithfullyFlat (B := T)
    change Ideal.map psi (Ideal.map (algebraMap P (Localization.Away f)) K) = Ideal.map psi Top.top
    rw [Ideal.map_map, hcomp, <- Ideal.map_map, hK, Ideal.map_top, Ideal.map_top]
  next =>
    apply Ideal.map_injective_of_faithfullyFlat (B := T)
    change Ideal.map psi (Ideal.map (algebraMap P (Localization.Away f)) (D i)) =
      Ideal.map psi (Ideal.span {algebraMap P (Localization.Away f) (a i)})
    rw [Ideal.map_map, hcomp, <- Ideal.map_map, hz, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    have happ : psi (algebraMap P (Localization.Away f) (a i)) = theta (phi (a i)) :=
      RingHom.congr_fun hcomp (a i)
    rw [happ, hab, map_mul, Ideal.span_singleton_mul_right_unit (hbunit i)]
  next =>
    intro x y hxy
    apply (FaithfulSMul.algebraMap_injective (Localization.Away f) T)
    have hi : Function.Injective (fun c : T => (theta (z i) * theta (b i)) * c) :=
      IsLeftRegular.mul (hregtheta i) (hbunit i).isRegular.left
    apply hi
    have hh := congrArg psi hxy
    have happ : psi (algebraMap P (Localization.Away f) (a i)) = theta (phi (a i)) :=
      RingHom.congr_fun hcomp (a i)
    simpa only [map_mul, happ, hab, RingHom.algebraMap_toAlgebra] using hh

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem EtaleCoordinateWitness.exists_localization_equations {R P J : Type}
    [CommRing R] [CommRing P] {rho : RingHom R P} {D : J -> Ideal P} {H : Ideal P}
    {p : PrimeSpectrum P} (w : EtaleCoordinateWitness rho D H p) :
    exists f : P, f NOTIN p.asIdeal AND
      exists (y : Fin w.r -> Localization.Away f) (t : Localization.Away f),
        (forall i, Ideal.map (algebraMap P (Localization.Away f)) (D (w.labels i)) =
          Ideal.span {y i}) AND
        (forall j, j NOTIN Set.range w.labels ->
          Ideal.map (algebraMap P (Localization.Away f)) (D j) = Top.top) AND
        Ideal.map (algebraMap P (Localization.Away f)) H = Ideal.span {t} AND
        Function.Injective (fun a : Localization.Away f => t * a) := by
  classical
  have hzHExists : exists zH : w.Q,
      Ideal.map w.toQ H = Ideal.span {zH} AND Function.Injective (fun a : w.Q => zH * a) := by
    cases w.transverse with
    | inl hH =>
      refine Exists.intro 1 (And.intro ?_ ?_)
      next =>
        simpa only [Ideal.span_singleton_one] using hH
      next =>
        intro a b h; simpa only [one_mul] using h
    | inr hH =>
      exact Exists.intro (w.z hH.choose)
        (And.intro hH.choose_spec.2.2 (w.coordinate_regular hH.choose))
  let zH := hzHExists.choose
  have hzH := hzHExists.choose_spec.1
  have hregH := hzHExists.choose_spec.2
  let C : Option (Fin w.r) -> Ideal P := fun i => match i with
    | none => H
    | some i => D (w.labels i)
  let z : Option (Fin w.r) -> w.Q := fun i => match i with
    | none => zH
    | some i => w.z (w.boundaryCoord i)
  have hz (i) : Ideal.map w.toQ (C i) = Ideal.span {z i} := by
    cases i with
    | none => exact hzH
    | some i => exact w.boundaryIdeal i
  have hreg (i) : Function.Injective (fun a : w.Q => z i * a) := by
    cases i with
    | none => exact hregH
    | some i => exact w.coordinate_regular (w.boundaryCoord i)
  have hlocal := etale_local_principal_regular w.toQ w.etaleToQ w.q C z hz hreg
  let f := hlocal.choose
  have hf := hlocal.choose_spec.1
  have htop := hlocal.choose_spec.2.1
  let a := hlocal.choose_spec.2.2.choose
  have ha := hlocal.choose_spec.2.2.choose_spec
  change f NOTIN (PrimeSpectrum.comap w.toQ w.q).asIdeal at hf
  rw [w.liesOver] at hf
  have hD (i) : Ideal.map (algebraMap P (Localization.Away f)) (D (w.labels i)) =
      Ideal.span {algebraMap P (Localization.Away f) (a (some i))} := (ha (some i)).1
  have hO (j) (hj : j NOTIN Set.range w.labels) :
      Ideal.map (algebraMap P (Localization.Away f)) (D j) = Top.top := htop _ (w.omittedIdeal j hj)
  by_cases hH : Ideal.map w.toQ H = Top.top
  next =>
    refine Exists.intro f (And.intro hf
      (Exists.intro (fun i => algebraMap P (Localization.Away f) (a (some i)))
        (Exists.intro 1 (And.intro hD (And.intro hO (And.intro ?_ ?_))))))
    next =>
      simpa only [Ideal.span_singleton_one] using htop H hH
    next =>
      intro a b h
      simpa only [one_mul] using h
  next =>
    exact Exists.intro f (And.intro hf
      (Exists.intro (fun i => algebraMap P (Localization.Away f) (a (some i)))
        (Exists.intro (algebraMap P (Localization.Away f) (a none))
          (And.intro hD (And.intro hO (ha none))))))

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem evalTwoHom_comp {R P Q v : Type}
    [CommRing R] [CommRing P] [CommRing Q]
    (rho : RingHom R P) (phi : RingHom P Q) (y : v -> P) :
    evalTwoHom (phi.comp rho) (fun i => phi (y i)) = phi.comp (evalTwoHom rho y) := by
  apply MvPolynomial.ringHom_ext
  next =>
    intro r
    simp [evalTwoHom]
  next =>
    intro i
    simp [evalTwoHom]

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem etale_quotientMap {P Q : Type} [CommRing P] [CommRing Q]
    (phi : RingHom P Q) (hphi : EtaleMap phi) (I : Ideal P)
    {K : Ideal Q} (hK : Ideal.map phi I = K) :
    EtaleMap (Ideal.quotientMap (I := I) K phi (by rw [<- hK]; exact Ideal.le_comap_map)) := by
  subst K
  let : Algebra P Q := phi.toAlgebra
  have : Algebra.Etale P Q := hphi
  have : Algebra.Etale (HasQuotient.Quotient P I)
      (HasQuotient.Quotient Q (Ideal.map (algebraMap P Q) I)) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Q I).symm
  exact (RingHom.etale_algebraMap (R := HasQuotient.Quotient P I)
    (S := HasQuotient.Quotient Q (Ideal.map (algebraMap P Q) I))).mpr inferInstance

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem adaptedData_map_etale {R P Q J : Type}
    [CommRing R] [CommRing P] [CommRing Q]
    (rho : RingHom R P) (D : J -> Ideal P) (H : Ideal P)
    (phi : RingHom P Q) (hphi : EtaleMap phi)
    (h : Nonempty (AdaptedData rho D H)) :
    Nonempty (AdaptedData (phi.comp rho) (fun j => Ideal.map phi (D j)) (Ideal.map phi H)) := by
  let a := Classical.choice h
  let : Algebra P Q := phi.toAlgebra
  have : Algebra.Etale P Q := hphi
  have hsm : RingHom.Smooth phi :=
    (RingHom.etale_iff_formallyUnramified_and_smooth phi).mp hphi |>.2
  refine Nonempty.intro {
    r := a.r
    labels := a.labels
    y := fun i => phi (a.y i)
    t := phi a.t
    boundaryIdeal := ?_
    omittedIdeal := ?_
    transverseIdeal := ?_
    transverseRegular := ?_
    ambientSmooth := ?_
    transverseSmooth := ?_ }
  next =>
    intro i
    rw [a.boundaryIdeal, Ideal.map_span, Set.image_singleton]
  next =>
    intro j hj
    rw [a.omittedIdeal j hj, Ideal.map_top]
  next =>
    simpa only [Ideal.map_span, Set.image_singleton] using
      congrArg (Ideal.map phi) a.transverseIdeal
  next =>
    exact IsSMulRegular.of_flat (S := Q) a.transverseRegular
  next =>
    rw [evalTwoHom_comp]
    exact RingHom.Smooth.comp a.ambientSmooth hsm
  next =>
    rw [evalTwoHom_comp]
    have heq : Ideal.map phi (Ideal.span {a.t}) = Ideal.span {phi a.t} := by
      rw [Ideal.map_span, Set.image_singleton]
    let psi := Ideal.quotientMap (I := Ideal.span {a.t}) (Ideal.span {phi a.t}) phi
      (by rw [<- heq]; exact Ideal.le_comap_map)
    have hpsi : RingHom.Smooth psi :=
      (RingHom.etale_iff_formallyUnramified_and_smooth psi).mp
        (etale_quotientMap phi hphi (Ideal.span {a.t}) heq) |>.2
    have hs := RingHom.Smooth.comp a.transverseSmooth hpsi
    rw [<- RingHom.comp_assoc, Ideal.quotientMap_comp_mk, RingHom.comp_assoc] at hs
    exact hs

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem smooth_quotientMap {P Q : Type} [CommRing P] [CommRing Q]
    (phi : RingHom P Q) (hphi : SmoothMap phi) (I : Ideal P)
    {K : Ideal Q} (hK : Ideal.map phi I = K) :
    SmoothMap (Ideal.quotientMap (I := I) K phi (by rw [<- hK]; exact Ideal.le_comap_map)) := by
  subst K
  let : Algebra P Q := phi.toAlgebra
  have : Algebra.Smooth P Q := hphi
  have : Algebra.Smooth (HasQuotient.Quotient P I)
      (HasQuotient.Quotient Q (Ideal.map (algebraMap P Q) I)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Q I).symm
  exact (RingHom.smooth_algebraMap (R := HasQuotient.Quotient P I)
    (S := HasQuotient.Quotient Q (Ideal.map (algebraMap P Q) I))).mpr inferInstance

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem smooth_polynomial_fiber {S B : Type} [CommRing S] [CommRing B]
    (phi : RingHom (Polynomial S) B) (hphi : SmoothMap phi) :
    SmoothMap ((Ideal.Quotient.mk (Ideal.span {phi Polynomial.X})).comp
      (phi.comp Polynomial.C)) := by
  let I : Ideal (Polynomial S) := Ideal.span {Polynomial.X - Polynomial.C (0 : S)}
  let K := Ideal.span {phi Polynomial.X}
  have hK : Ideal.map phi I = K := by simp [I, K, Ideal.map_span]
  let psi := Ideal.quotientMap (I := I) K phi (by rw [<- hK]; exact Ideal.le_comap_map)
  have hpsi : SmoothMap psi := smooth_quotientMap phi hphi I hK
  let e := (Polynomial.quotientSpanXSubCAlgEquiv (0 : S)).symm
  have he : RingHom.Smooth e.toRingHom := RingHom.Smooth.of_bijective e.bijective
  have hs := RingHom.Smooth.comp he hpsi
  have heq : e.toRingHom = (Ideal.Quotient.mk I).comp Polynomial.C := by
    ext s
    rfl
  rw [heq, <- RingHom.comp_assoc, Ideal.quotientMap_comp_mk, RingHom.comp_assoc] at hs
  exact hs

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem smoothMap_boundary_and_transverse_of_augmented
    {R B : Type} [CommRing R] [CommRing B]
    (rho : RingHom R B) {r : Nat} (y : Fin r -> B) (t : B)
    (hsm : SmoothMap (evalTwoHom rho (Fin.cases t y))) :
    SmoothMap (evalTwoHom rho y) AND
      SmoothMap ((Ideal.Quotient.mk (Ideal.span {t})).comp (evalTwoHom rho y)) := by
  let S := MvPolynomial (Fin r) R
  let e := MvPolynomial.finSuccEquiv R r
  let phi := (evalTwoHom rho (Fin.cases t y)).comp e.symm.toRingHom
  have hphi : SmoothMap phi := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective e.symm.bijective) hsm
  have he0 : e.symm Polynomial.X = MvPolynomial.X 0 := by
    apply e.injective
    simpa only [e, AlgEquiv.apply_symm_apply] using
      (MvPolynomial.finSuccEquiv_X_zero (R := R) (n := r)).symm
  have heS (j : Fin r) : e.symm (Polynomial.C (MvPolynomial.X j)) =
      MvPolynomial.X j.succ := by
    apply e.injective
    simpa only [e, AlgEquiv.apply_symm_apply] using
      (MvPolynomial.finSuccEquiv_X_succ (R := R) (j := j)).symm
  have hcomp : phi.comp Polynomial.C = evalTwoHom rho y := by
    apply MvPolynomial.ringHom_ext
    next =>
      intro c
      change evalTwoHom rho (Fin.cases t y)
        (e.symm (algebraMap R (Polynomial S) c)) = _
      rw [e.symm.commutes]
      simp [evalTwoHom]
    next =>
      intro j
      change evalTwoHom rho (Fin.cases t y) (e.symm (Polynomial.C (MvPolynomial.X j))) = _
      rw [heS]
      simp [evalTwoHom]
  have hX : phi Polynomial.X = t := by simp [phi, he0, evalTwoHom]
  have hC : RingHom.Smooth (Polynomial.C : RingHom S (Polynomial S)) :=
    (RingHom.smooth_algebraMap (R := S) (S := Polynomial S)).mpr
      (Algebra.Smooth.mk inferInstance inferInstance)
  refine And.intro ?_ ?_
  next =>
    have hs := RingHom.Smooth.comp hC hphi
    rwa [hcomp] at hs
  next =>
    have hs := smooth_polynomial_fiber phi hphi
    rwa [hX, hcomp] at hs

abbrev GlobalSections (X : Scheme) :=
  X.presheaf.obj (Opposite.op (Top.top : X.Opens))
abbrev AffineSections (X : Scheme) (U : X.affineOpens) :=
  X.presheaf.obj (Opposite.op U.val)
def baseOn {R : Type} [CommRing R] {X : Scheme}
    (beta : RingHom R (GlobalSections X)) (U : X.affineOpens) :
    RingHom R (AffineSections X U) :=
  ((X.presheaf.map (CategoryTheory.homOfLE
    (show U.val <= (Top.top : X.Opens) from le_top)).op).hom).comp beta

def Good {R J : Type} [CommRing R] {X : Scheme}
    (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData) (U : X.affineOpens) : Prop :=
  Nonempty (AdaptedData (baseOn beta U) (fun j => (D j).ideal U) (H.ideal U))

def SNCAt {R J : Type} [CommRing R] {X : Scheme}
    (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData) (x : X) : Prop :=
  exists U : X.affineOpens, exists hx : x IN U.val,
    Nonempty (EtaleCoordinateWitness (baseOn beta U) (fun j => (D j).ideal U)
      (H.ideal U) (IsAffineOpen.primeIdealOf U.property (Subtype.mk x hx)))

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem good_basicOpen_of_localization {R J : Type} [CommRing R] {X : Scheme}
    (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    (U : X.affineOpens) (f : AffineSections X U)
    (h : Nonempty (AdaptedData
      ((algebraMap (AffineSections X U) (Localization.Away f)).comp (baseOn beta U))
      (fun j => Ideal.map (algebraMap (AffineSections X U) (Localization.Away f))
        ((D j).ideal U))
      (Ideal.map (algebraMap (AffineSections X U) (Localization.Away f)) (H.ideal U)))) :
    Good beta D H (Subtype.mk (X.basicOpen f) (U.property.basicOpen f)) := by
  let V : X.affineOpens := Subtype.mk (X.basicOpen f) (U.property.basicOpen f)
  let phi := (X.presheaf.map (CategoryTheory.homOfLE (X.basicOpen_le f)).op).hom
  let : Algebra (AffineSections X U) (AffineSections X V) := phi.toAlgebra
  have : IsLocalization.Away f (AffineSections X V) := U.property.isLocalization_basicOpen f
  let e : AlgEquiv (AffineSections X U) (Localization.Away f) (AffineSections X V) :=
    IsLocalization.algEquiv (Submonoid.powers f) _ _
  have he : EtaleMap e.toRingHom := RingHom.Etale.of_bijective e.bijective
  have hh := adaptedData_map_etale _ _ _ e.toRingHom he h
  have hecomp : e.toRingHom.comp (algebraMap (AffineSections X U) (Localization.Away f)) = phi :=
    e.toAlgHom.comp_algebraMap
  have hrho : phi.comp (baseOn beta U) = baseOn beta V := by
    dsimp [phi, baseOn]
    rw [<- RingHom.comp_assoc, <- CommRingCat.hom_comp, <- CategoryTheory.Functor.map_comp]
    rfl
  simp only [<- RingHom.comp_assoc, hecomp, hrho, Ideal.map_map] at hh
  have hD (j) : Ideal.map phi ((D j).ideal U) = (D j).ideal V :=
    (D j).map_ideal (U := V) (V := U) (X.basicOpen_le f)
  have hH : Ideal.map phi (H.ideal U) = H.ideal V :=
    H.map_ideal (U := V) (V := U) (X.basicOpen_le f)
  simpa only [hecomp, hD, hH, Good] using hh

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem good_restrict {R J : Type} [CommRing R] {X : Scheme}
    (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    {U V : X.affineOpens} (hVU : V.val <= U.val) (hU : Good beta D H U) :
    Good beta D H V := by
  let phi := (X.presheaf.map (CategoryTheory.homOfLE hVU).op).hom
  have hphi : EtaleMap phi := by
    have hh := Scheme.Hom.etale_appLE (f := CategoryTheory.CategoryStruct.id X)
      U.property V.property hVU
    change RingHom.Etale phi
    simpa only [Scheme.Hom.appLE, Scheme.Hom.id_app, CategoryTheory.Category.id_comp] using hh
  have hrho : phi.comp (baseOn beta U) = baseOn beta V := by
    dsimp [phi, baseOn]
    rw [<- RingHom.comp_assoc, <- CommRingCat.hom_comp, <- CategoryTheory.Functor.map_comp]
    rfl
  have hh := adaptedData_map_etale (baseOn beta U) (fun j => (D j).ideal U)
    (H.ideal U) phi hphi hU
  rw [hrho] at hh
  have hD (j) : Ideal.map phi ((D j).ideal U) = (D j).ideal V :=
    (D j).map_ideal (U := V) (V := U) hVU
  have hH : Ideal.map phi (H.ideal U) = H.ideal V :=
    H.map_ideal (U := V) (V := U) hVU
  simpa only [hD, hH, Good] using hh

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem good_nonempty_intersections {R J : Type} [CommRing R]
    {X : Scheme} [X.IsSeparated] (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    {i : Type} [Finite i] [Nonempty i] (U : i -> X.affineOpens)
    (h : forall j, Good beta D H (U j)) :
    exists V : X.affineOpens, V.val = iInf (fun j => (U j).val) AND Good beta D H V := by
  let V : X.affineOpens := Subtype.mk (iInf (fun j => (U j).val))
    (IsAffineOpen.iInf (fun j => (U j).property))
  refine Exists.intro V (And.intro rfl ?_)
  let j := Classical.choice (inferInstance : Nonempty i)
  exact good_restrict beta D H (iInf_le (fun j => (U j).val) j) (h j)

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_smooth_away_of_etale_point
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (rho : RingHom A B) (phi : RingHom B C)
    (het : EtaleMap phi) (q : PrimeSpectrum C)
    (hcomp : SmoothMap (phi.comp rho)) :
    exists f : B, f NOTIN (PrimeSpectrum.comap phi q).asIdeal AND
      (forall K : Ideal B, Ideal.map phi K = Top.top ->
        Ideal.map (algebraMap B (Localization.Away f)) K = Top.top) AND
      SmoothMap ((algebraMap B (Localization.Away f)).comp rho) := by
  have hloc := exists_basicOpen_subset_etale_image phi het q
  let f := hloc.choose
  have hf := hloc.choose_spec.1
  have hsub := hloc.choose_spec.2
  let T := Localization.Away (phi f)
  let psi := IsLocalization.Away.map (Localization.Away f) T phi f
  let : Algebra (Localization.Away f) T := psi.toAlgebra
  have hff : Module.FaithfullyFlat (Localization.Away f) T :=
    faithfullyFlat_away_of_basicOpen_subset_image phi het f hsub
  have he : EtaleMap psi := RingHom.Etale.isStableUnderBaseChange.localizationPreserves.away
    phi f (Localization.Away f) T het
  have hc : psi.comp (algebraMap B (Localization.Away f)) =
      (algebraMap C T).comp phi := by
    dsimp [psi]
    rw [IsLocalization.Away.map, IsLocalization.map_comp]
  refine Exists.intro f (And.intro hf (And.intro ?_ ?_))
  next =>
    intro K hK
    let := hff
    apply Ideal.map_injective_of_faithfullyFlat (B := T)
    change Ideal.map psi (Ideal.map (algebraMap B (Localization.Away f)) K) =
      Ideal.map psi Top.top
    rw [Ideal.map_map, hc, <- Ideal.map_map, hK, Ideal.map_top, Ideal.map_top]
  next =>
    apply smoothMap_of_faithfullyFlat_etale _ psi he hff
    rw [<- RingHom.comp_assoc, hc, RingHom.comp_assoc]
    exact RingHom.Smooth.comp hcomp
      ((RingHom.smooth_algebraMap (R := C) (S := T)).mpr inferInstance)

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_smooth_coordinates_away
    {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    (rho : RingHom R B) (phi : RingHom B C)
    (q : PrimeSpectrum C) (het : EtaleMap phi)
    {n m : Nat} (z : Fin n -> C)
    (e : Function.Embedding (Fin m) (Fin n)) (a : Fin m -> B)
    (hcoord : EtaleMap (evalTwoHom (phi.comp rho) z))
    (hideal : forall i, Ideal.span {phi (a i)} = Ideal.span {z (e i)})
    (hpoint : forall i, z (e i) IN q.asIdeal) :
    exists f : B, f NOTIN (PrimeSpectrum.comap phi q).asIdeal AND
      (forall K : Ideal B, Ideal.map phi K = Top.top ->
        Ideal.map (algebraMap B (Localization.Away f)) K = Top.top) AND
      SmoothMap (evalTwoHom ((algebraMap B (Localization.Away f)).comp rho)
        (fun i => algebraMap B (Localization.Away f) (a i))) := by
  let : Algebra R C := (phi.comp rho).toAlgebra
  have hev (v : Type) (b : v -> C) :
      (MvPolynomial.aeval b).toRingHom = evalTwoHom (phi.comp rho) b := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [evalTwoHom, RingHom.algebraMap_toAlgebra]
  have het' : let : Algebra (MvPolynomial (Fin n) R) C :=
      (MvPolynomial.aeval z).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) R) C := by
    rw [hev]
    exact hcoord
  have hloc := exists_smooth_away_of_etale_coordinates z het' e
    (fun i => phi (a i)) hideal q.asIdeal hpoint
  let g := hloc.choose
  have hg := hloc.choose_spec.1
  have hsm := hloc.choose_spec.2
  let : Algebra (MvPolynomial (Fin m) R) C :=
    (MvPolynomial.aeval (fun i => phi (a i))).toRingHom.toAlgebra
  have hsm' : SmoothMap ((algebraMap C (Localization.Away g)).comp
      (evalTwoHom (phi.comp rho) (fun i => phi (a i)))) := by
    rw [<- hev]
    exact (RingHom.smooth_algebraMap (R := MvPolynomial (Fin m) R)
      (S := Localization.Away g)).mpr hsm
  have hq : exists q' : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap C (Localization.Away g)) q' = q := by
    have hh : q IN (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C)) := hg
    rwa [<- PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at hh
  let q' := hq.choose
  have hq' : PrimeSpectrum.comap (algebraMap C (Localization.Away g)) q' = q :=
    hq.choose_spec
  let phi' := (algebraMap C (Localization.Away g)).comp phi
  have he' : EtaleMap phi' := RingHom.Etale.stableUnderComposition _ _ het
    ((RingHom.etale_algebraMap (R := C) (S := Localization.Away g)).mpr inferInstance)
  rw [evalTwoHom_comp, <- RingHom.comp_assoc] at hsm'
  have hloc' := exists_smooth_away_of_etale_point
    (evalTwoHom rho a) phi' he' q' hsm'
  let f := hloc'.choose
  have hf := hloc'.choose_spec.1
  have htop := hloc'.choose_spec.2.1
  have hs := hloc'.choose_spec.2.2
  refine Exists.intro f (And.intro ?_ (And.intro ?_ ?_))
  next =>
    change f NOTIN (PrimeSpectrum.comap phi' q').asIdeal at hf
    simpa only [phi', PrimeSpectrum.comap_comp_apply, hq'] using hf
  next =>
    intro K hK
    apply htop
    dsimp only [phi']
    rw [<- Ideal.map_map, hK, Ideal.map_top]
  next =>
    rwa [evalTwoHom_comp]

end Projective.CommonResidue
