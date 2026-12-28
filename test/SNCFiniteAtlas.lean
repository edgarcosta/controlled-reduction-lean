import PoleReduction.DifferentialForms.CommonResidue.SNCFiniteAtlas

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

example {R J : Type} [CommRing R] [Finite J]
    {X : Scheme} [CompactSpace X] (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    (h : forall x, SNCAt beta D H x) :
    exists s : Finset X.affineOpens,
      (forall x : X, exists U, U IN s AND  x IN U.val)  AND
      (forall U, U IN s ->  Good beta D H U) := by
  exact Projective.CommonResidue.snc_finite_adapted_atlas beta D H h

#print axioms etale_coordinates_give_good_localization
#print axioms adaptedData_map_etale
#print axioms snc_finite_adapted_atlas
#print axioms good_restrict
#print axioms good_nonempty_intersections
#print axioms sncAt_exists_good_affine
