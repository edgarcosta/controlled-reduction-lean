import PoleReduction.DifferentialForms.CommonResidue.AdaptedCover

/-!
# Transport of terminal regularity

Degreewise linear equivalences that commute with the differential and preserve
logarithmic forms transfer terminal regularity between adapted covers.
-/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Projective.CommonResidue


variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {ι : Type} [LinearOrder ι]

/-- Linear equivalences commuting with the differential and preserving logarithmic forms
transport terminal regularity. -/
theorem terminalRegularity_of_equiv (C C' : AdaptedCover R K ι)
    (e : ∀ V q, C.Gen V q ≃ₗ[K] C'.Gen V q)
    (hd : ∀ V q x, e V (q+1) (C.d V q x) = C'.d V q (e V q x))
    (hl : ∀ V q x, x ∈ C.log V q <-> e V q x ∈ C'.log V q)
    (h : C'.TerminalRegularity) : C.TerminalRegularity := by
  intro V x hx
  apply (hl V 0 x).mpr
  apply h V (e V 0 x)
  rw [← hd V 0 x]
  exact (hl V 1 (C.d V 0 x)).mp hx

end Projective.CommonResidue
