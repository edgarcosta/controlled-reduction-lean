import PoleReduction.DifferentialForms.CommonResidue.SNCGoodLocalization

open Projective.CommonResidue AlgebraicGeometry

local notation:50 x " IN " s:50 => Membership.mem s x
local infixr:35 " AND " => And

example
    {R P J : Type} [CommRing R] [CommRing P] [Finite J]
    (rho : RingHom R P) (D : J -> Ideal P) (H : Ideal P) (p : PrimeSpectrum P)
    (h : Nonempty (EtaleCoordinateWitness rho D H p)) :
    exists f : P, Not (f IN p.asIdeal)  AND
      Nonempty (AdaptedData ((algebraMap P (Localization.Away f)).comp rho)
        (fun j => Ideal.map (algebraMap P (Localization.Away f)) (D j))
        (Ideal.map (algebraMap P (Localization.Away f)) H)) := by
  exact Projective.CommonResidue.etale_coordinates_give_good_localization rho D H p h

example {R P Q J : Type}
    [CommRing R] [CommRing P] [CommRing Q]
    (rho : RingHom R P) (D : J -> Ideal P) (H : Ideal P)
    (phi : RingHom P Q) (hphi : EtaleMap phi)
    (h : Nonempty (AdaptedData rho D H)) :
    Nonempty (AdaptedData (phi.comp rho) (fun j => Ideal.map phi (D j)) (Ideal.map phi H)) := by
  exact Projective.CommonResidue.adaptedData_map_etale rho D H phi hphi h

example {R J : Type} [CommRing R] {X : Scheme}
    (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    {U V : X.affineOpens} (hVU : V.val <= U.val) (hU : Good beta D H U) :
    Good beta D H V := by
  exact Projective.CommonResidue.good_restrict beta D H hVU hU

example {R J : Type} [CommRing R]
    {X : Scheme} [X.IsSeparated] (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    {i : Type} [Finite i] [Nonempty i] (U : i -> X.affineOpens)
    (h : forall j, Good beta D H (U j)) :
    exists V : X.affineOpens, V.val = iInf (fun j => (U j).val)  AND  Good beta D H V := by
  exact Projective.CommonResidue.good_nonempty_intersections beta D H U h

#print axioms etale_coordinates_give_good_localization
#print axioms adaptedData_map_etale
#print axioms good_restrict
#print axioms good_nonempty_intersections
#print axioms good_basicOpen_of_localization
#print axioms EtaleCoordinateWitness.exists_localization_equations
#print axioms exists_smooth_away_of_etale_point
#print axioms exists_smooth_coordinates_away
#print axioms smoothMap_boundary_and_transverse_of_augmented
#print axioms formallySmooth_eval_of_split_differentials
#print axioms isSmoothAt_eval_of_linearIndependent
#print axioms exists_smooth_away_of_linearIndependent
#print axioms linearIndependent_differentials_of_etale_coordinates
#print axioms exists_smooth_away_of_etale_coordinates
#print axioms exists_away_equiv_iterated
