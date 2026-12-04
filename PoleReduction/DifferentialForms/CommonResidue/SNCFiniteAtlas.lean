import PoleReduction.DifferentialForms.CommonResidue.SNCGoodLocalization

/-! Compactness turns labelled SNC neighborhoods into a finite adapted affine atlas. -/

set_option autoImplicit false

open AlgebraicGeometry

local notation:50 x " IN " s:50 => Membership.mem s x
local infixr:35 " AND " => And

namespace Projective.CommonResidue

theorem sncAt_exists_good_affine
    {R J : Type} [CommRing R] [Finite J] {X : Scheme}
    (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    (x : X) (hx : SNCAt beta D H x) :
    exists U : X.affineOpens, x IN U.val AND Good beta D H U := by
  let U := hx.choose
  let hxU := hx.choose_spec.choose
  have hw := hx.choose_spec.choose_spec
  have hlocal := etale_coordinates_give_good_localization
    (baseOn beta U) (fun j => (D j).ideal U) (H.ideal U)
    (U.property.primeIdealOf (Subtype.mk x hxU)) hw
  let f := hlocal.choose
  refine Exists.intro (Subtype.mk (X.basicOpen f) (U.property.basicOpen f))
    (And.intro ?_ (good_basicOpen_of_localization beta D H U f hlocal.choose_spec.2))
  have hp : U.property.primeIdealOf (Subtype.mk x hxU) IN PrimeSpectrum.basicOpen f :=
    hlocal.choose_spec.1
  rw [<- U.property.fromSpec_preimage_basicOpen] at hp
  change U.property.fromSpec (U.property.primeIdealOf (Subtype.mk x hxU)) IN X.basicOpen f at hp
  rwa [U.property.fromSpec_primeIdealOf] at hp

theorem snc_finite_adapted_atlas {R J : Type} [CommRing R] [Finite J]
    {X : Scheme} [CompactSpace X] (beta : RingHom R (GlobalSections X))
    (D : J -> X.IdealSheafData) (H : X.IdealSheafData)
    (h : forall x, SNCAt beta D H x) :
    exists s : Finset X.affineOpens,
      (forall x : X, exists U, U IN s AND x IN U.val) AND
      (forall U, U IN s -> Good beta D H U) := by
  exact X.exists_finite_affine_cover_of_locally_good (Good beta D H)
    (fun x => sncAt_exists_good_affine beta D H x (h x))

end Projective.CommonResidue
