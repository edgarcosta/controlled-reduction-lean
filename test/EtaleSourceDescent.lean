import PoleReduction.Algebra.EtaleSourceDescent

open Projective.CommonResidue

example {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
    (rho : RingHom R P) (phi : RingHom P Q)
    (hphi : EtaleMap phi)
    (hff : letI : Algebra P Q := phi.toAlgebra
      Module.FaithfullyFlat P Q)
    (hcomp : SmoothMap (phi.comp rho)) : SmoothMap rho :=
  smoothMap_of_faithfullyFlat_etale rho phi hphi hff hcomp

example {R P Q : Type} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Module.FaithfullyFlat P Q] [Algebra.Etale P Q]
    [Algebra.FinitePresentation R Q] : Algebra.FinitePresentation R P :=
  finitePresentation_of_faithfullyFlat_etale_comp (Q := Q)

#print axioms faithfullyFlat_tensorProduct_of_range_subset
#print axioms faithfullyFlat_tensorProduct_of_map_span_eq_top
#print axioms exists_finitePresentation_faithfullyFlat_refinement
#print axioms finitePresentation_of_faithfullyFlat_tensor_equiv
#print axioms finitePresentation_of_faithfullyFlat_etale_comp
#print axioms exists_etale_lift_of_surjective
#print axioms nonempty_tensorH1CotangentEquiv_of_etale
#print axioms smooth_of_faithfullyFlat_etale_of_finitePresentation
#print axioms smooth_of_faithfullyFlat_etale
#print axioms smoothMap_of_faithfullyFlat_etale
