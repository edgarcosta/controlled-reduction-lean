import PoleReduction.DifferentialForms.CommonResidue.SNCAdaptedAtlas

/-! Labelled etale coordinates yield adapted data on a principal neighborhood. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry
local notation:50 x " IN " s:50 => Membership.mem s x
local notation:50 x " NOTIN " s:50 => Not (Membership.mem s x)
local infixr:35 " AND " => And

namespace Projective.CommonResidue

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_adapted_away_of_equations
    {R P J : Type} [CommRing R] [CommRing P]
    {rho : RingHom R P} {D : J -> Ideal P} {H : Ideal P} {p : PrimeSpectrum P}
    (w : EtaleCoordinateWitness rho D H p)
    (y : Fin w.r -> P) (t : P)
    (hD : forall i, D (w.labels i) = Ideal.span {y i})
    (hO : forall j, j NOTIN Set.range w.labels -> D j = Top.top)
    (hH : H = Ideal.span {t})
    (hreg : Function.Injective (fun a : P => t * a)) :
    exists f : P, f NOTIN p.asIdeal AND
      Nonempty (AdaptedData ((algebraMap P (Localization.Away f)).comp rho)
        (fun j => Ideal.map (algebraMap P (Localization.Away f)) (D j))
        (Ideal.map (algebraMap P (Localization.Away f)) H)) := by
  classical
  have hy (i) : Ideal.span {w.toQ (y i)} = Ideal.span {w.z (w.boundaryCoord i)} := by
    rw [<- w.boundaryIdeal, hD, Ideal.map_span, Set.image_singleton]
  rcases w.transverse with htop | htr
  next =>
    have hloc := exists_smooth_coordinates_away rho w.toQ w.q
      w.etaleToQ w.z w.boundaryCoord y w.etaleCoordinates hy w.boundaryAtPoint
    let f := hloc.choose
    have hf : f NOTIN (PrimeSpectrum.comap w.toQ w.q).asIdeal := hloc.choose_spec.1
    have htop' := hloc.choose_spec.2.1
    have hs := hloc.choose_spec.2.2
    have hH' : Ideal.map (algebraMap P (Localization.Away f)) H = Top.top := htop' H htop
    refine Exists.intro f (And.intro ?_ (Nonempty.intro {
      r := w.r
      labels := w.labels
      y := fun i => algebraMap P (Localization.Away f) (y i)
      t := 1
      boundaryIdeal := by intro i; rw [hD, Ideal.map_span, Set.image_singleton]
      omittedIdeal := by intro j hj; rw [hO j hj, Ideal.map_top]
      transverseIdeal := by simpa only [Ideal.span_singleton_one] using hH'
      transverseRegular := by intro a b h; simpa only [one_mul] using h
      ambientSmooth := hs
      transverseSmooth := ?_ }))
    next =>
      rwa [w.liesOver] at hf
    next =>
      let T := HasQuotient.Quotient (Localization.Away f) (Ideal.span {(1 : Localization.Away f)})
      let : Algebra (MvPolynomial (Fin w.r) R) T :=
        ((Ideal.Quotient.mk _).comp (evalTwoHom
          ((algebraMap P (Localization.Away f)).comp rho)
          (fun i => algebraMap P (Localization.Away f) (y i)))).toAlgebra
      have : Subsingleton T :=
        Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
      exact (RingHom.smooth_algebraMap (R := MvPolynomial (Fin w.r) R)
        (S := T)).mpr inferInstance
  next =>
    let k := htr.choose
    have hk := htr.choose_spec.1
    have hkp : w.z k IN w.q.asIdeal := htr.choose_spec.2.1
    have hkt := htr.choose_spec.2.2
    let e : Function.Embedding (Fin (w.r + 1)) (Fin w.n) := {
      toFun := Fin.cases k w.boundaryCoord
      inj' := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        next =>
          refine Fin.cases ?_ (fun j => ?_) j
          next =>
            intro _; rfl
          next =>
            intro hij; exact False.elim (hk (Exists.intro j hij.symm))
        next =>
          refine Fin.cases ?_ (fun j => ?_) j
          next =>
            intro hij; exact False.elim (hk (Exists.intro i hij))
          next =>
            intro hij; exact congrArg Fin.succ (w.boundaryCoord.injective hij) }
    let a : Fin (w.r + 1) -> P := Fin.cases t y
    have ha (i) : Ideal.span {w.toQ (a i)} = Ideal.span {w.z (e i)} := by
      refine Fin.cases ?_ (fun i => hy i) i
      change Ideal.span {w.toQ t} = Ideal.span {w.z k}
      have hh := congrArg (Ideal.map w.toQ) hH
      simpa only [Ideal.map_span, Set.image_singleton] using hh.symm.trans hkt
    have hp (i) : w.z (e i) IN w.q.asIdeal :=
      Fin.cases hkp w.boundaryAtPoint i
    have hloc := exists_smooth_coordinates_away
      rho w.toQ w.q w.etaleToQ w.z e a w.etaleCoordinates ha hp
    let f := hloc.choose
    have hf : f NOTIN (PrimeSpectrum.comap w.toQ w.q).asIdeal := hloc.choose_spec.1
    have hs := hloc.choose_spec.2.2
    have hs' : SmoothMap (evalTwoHom ((algebraMap P (Localization.Away f)).comp rho)
        (Fin.cases (algebraMap P (Localization.Away f) t)
          (fun i => algebraMap P (Localization.Away f) (y i)))) := by
      convert hs using 1
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hpair := smoothMap_boundary_and_transverse_of_augmented _ _ _ hs'
    have hamb := hpair.1
    have htr := hpair.2
    refine Exists.intro f (And.intro ?_ (Nonempty.intro {
      r := w.r
      labels := w.labels
      y := fun i => algebraMap P (Localization.Away f) (y i)
      t := algebraMap P (Localization.Away f) t
      boundaryIdeal := by intro i; rw [hD, Ideal.map_span, Set.image_singleton]
      omittedIdeal := by intro j hj; rw [hO j hj, Ideal.map_top]
      transverseIdeal := by rw [hH, Ideal.map_span, Set.image_singleton]
      transverseRegular := IsSMulRegular.of_flat (S := Localization.Away f) hreg
      ambientSmooth := hamb
      transverseSmooth := htr }))
    rwa [w.liesOver] at hf

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
theorem etale_coordinates_give_good_localization
    {R P J : Type} [CommRing R] [CommRing P] [Finite J]
    (rho : RingHom R P) (D : J -> Ideal P) (H : Ideal P) (p : PrimeSpectrum P)
    (h : Nonempty (EtaleCoordinateWitness rho D H p)) :
    exists f : P, f NOTIN p.asIdeal AND
      Nonempty (AdaptedData ((algebraMap P (Localization.Away f)).comp rho)
        (fun j => Ideal.map (algebraMap P (Localization.Away f)) (D j))
        (Ideal.map (algebraMap P (Localization.Away f)) H)) := by
  classical
  let w := Classical.choice h
  have heq := w.exists_localization_equations
  let f := heq.choose
  have hf := heq.choose_spec.1
  let y := heq.choose_spec.2.choose
  let t := heq.choose_spec.2.choose_spec.choose
  have hD := heq.choose_spec.2.choose_spec.choose_spec.1
  have hO := heq.choose_spec.2.choose_spec.choose_spec.2.1
  have hH := heq.choose_spec.2.choose_spec.choose_spec.2.2.1
  have hreg := heq.choose_spec.2.choose_spec.choose_spec.2.2.2
  let B := Localization.Away f
  let C := Localization.Away (w.toQ f)
  let psi := IsLocalization.Away.map B C w.toQ f
  have he : EtaleMap psi := RingHom.Etale.isStableUnderBaseChange.localizationPreserves.away
    w.toQ f B C w.etaleToQ
  have hc : psi.comp (algebraMap P B) = (algebraMap w.Q C).comp w.toQ := by
    dsimp [psi]
    rw [IsLocalization.Away.map, IsLocalization.map_comp]
  have hqf : w.toQ f NOTIN w.q.asIdeal := by
    change f NOTIN (PrimeSpectrum.comap w.toQ w.q).asIdeal
    rwa [w.liesOver]
  have hq : exists q' : PrimeSpectrum C, PrimeSpectrum.comap (algebraMap w.Q C) q' = w.q := by
    have hh : w.q IN (PrimeSpectrum.basicOpen (w.toQ f) : Set (PrimeSpectrum w.Q)) := hqf
    rwa [<- PrimeSpectrum.localization_away_comap_range C (w.toQ f)] at hh
  let q' := hq.choose
  have hq' := hq.choose_spec
  let p' := PrimeSpectrum.comap psi q'
  have hp' : PrimeSpectrum.comap (algebraMap P B) p' = p := by
    change PrimeSpectrum.comap (algebraMap P B) (PrimeSpectrum.comap psi q') = p
    rw [<- PrimeSpectrum.comap_comp_apply, hc, PrimeSpectrum.comap_comp_apply, hq', w.liesOver]
  have hev {v : Type} (b : v -> w.Q) :
      evalTwoHom (psi.comp ((algebraMap P B).comp rho))
        (fun i => algebraMap w.Q C (b i)) =
      (algebraMap w.Q C).comp (evalTwoHom (w.toQ.comp rho) b) := by
    have hc' := RingHom.congr_fun hc
    apply MvPolynomial.ringHom_ext
    next =>
      intro r
      simpa only [evalTwoHom, RingHom.comp_apply, MvPolynomial.map_C,
        MvPolynomial.eval_C] using hc' (rho r)
    next =>
      intro i
      simp [evalTwoHom]
  let w' : EtaleCoordinateWitness ((algebraMap P B).comp rho)
      (fun j => Ideal.map (algebraMap P B) (D j)) (Ideal.map (algebraMap P B) H) p' := {
    Q := C
    toQ := psi
    etaleToQ := he
    q := q'
    liesOver := rfl
    n := w.n
    z := fun i => algebraMap w.Q C (w.z i)
    etaleCoordinates := by
      rw [hev]
      exact RingHom.Etale.stableUnderComposition _ _ w.etaleCoordinates
        ((RingHom.etale_algebraMap (R := w.Q) (S := C)).mpr inferInstance)
    r := w.r
    labels := w.labels
    boundaryCoord := w.boundaryCoord
    boundaryIdeal := by
      intro i
      rw [Ideal.map_map, hc, <- Ideal.map_map, w.boundaryIdeal,
        Ideal.map_span, Set.image_singleton]
    boundaryAtPoint := by
      intro i
      have hh := w.boundaryAtPoint i
      rw [<- hq'] at hh
      exact hh
    omittedIdeal := by
      intro j hj
      rw [Ideal.map_map, hc, <- Ideal.map_map, w.omittedIdeal j hj, Ideal.map_top]
    transverse := by
      rw [Ideal.map_map, hc, <- Ideal.map_map]
      rcases w.transverse with htop | htr
      next =>
        exact Or.inl (by rw [htop, Ideal.map_top])
      next =>
        let k := htr.choose
        have hk := htr.choose_spec.1
        have hkp : w.z k IN w.q.asIdeal := htr.choose_spec.2.1
        have hkt := htr.choose_spec.2.2
        refine Or.inr (Exists.intro k (And.intro hk (And.intro ?_ ?_)))
        next =>
          rw [<- hq'] at hkp
          exact hkp
        next =>
          rw [hkt, Ideal.map_span, Set.image_singleton] }
  have hloc := exists_adapted_away_of_equations w' y t hD hO hH hreg
  let g := hloc.choose
  have hg := hloc.choose_spec.1
  have had : Nonempty (AdaptedData
      ((algebraMap B (Localization.Away g)).comp ((algebraMap P B).comp rho))
      (fun j => Ideal.map (algebraMap B (Localization.Away g))
        (Ideal.map (algebraMap P B) (D j)))
      (Ideal.map (algebraMap B (Localization.Away g))
        (Ideal.map (algebraMap P B) H))) := hloc.choose_spec.2
  have hflat := exists_away_equiv_iterated f g p p' hf hp' hg
  let a := hflat.choose
  have ha := hflat.choose_spec.1
  let e := Classical.choice hflat.choose_spec.2
  have he' : EtaleMap e.toRingHom := RingHom.Etale.of_bijective e.bijective
  have had' := adaptedData_map_etale _ _ _ e.toRingHom he' had
  have hcomp : e.toRingHom.comp ((algebraMap B (Localization.Away g)).comp
      (algebraMap P B)) = algebraMap P (Localization.Away (f * a)) := by
    rw [<- IsScalarTower.algebraMap_eq P B (Localization.Away g)]
    exact e.toAlgHom.comp_algebraMap
  have hcomp' : (e.toRingHom.comp (algebraMap B (Localization.Away g))).comp
      (algebraMap P B) = algebraMap P (Localization.Away (f * a)) := by
    rw [RingHom.comp_assoc]
    exact hcomp
  refine Exists.intro (f * a) (And.intro ha ?_)
  simpa only [Ideal.map_map, <- RingHom.comp_assoc, hcomp'] using had'

end Projective.CommonResidue
