import PoleReduction.DifferentialForms.CommonResidue.Theorem
import PoleReduction.Projective.StandardAdaptedCover

/-!
# The common residue theorem with empty boundary

On the standard cover of the complement of a smooth hypersurface in projective
space, Lemmas 2.1 and 2.2 hold, so Theorem 2.3 holds with no boundary. The
hypotheses are those of the projective development: a domain `R`, a flat
`R`-algebra `K` of characteristic zero, a nonzero homogeneous equation whose
divisor is smooth, and natural numbers prime to `p` invertible in `R`.
-/

noncomputable section

open AlgebraicGeometry

namespace Projective.CommonResidue

open FiniteOrderedCech Hypersurface

universe u
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K] (n : Nat)
  {d : Nat} (f : Coordinates R (n + 1)) (hf : f.IsHomogeneous d)
  [IsDomain R] [Module.Flat R K] [CharZero K] (hf0 : f ≠ 0)
  [Smooth (divisorToBase R (n + 1) f hf)]

-- The statement only uses the interface, so the cover's fields need not unfold.
attribute [local irreducible] standardAdaptedCover in
/-- Theorem 2.3 on the standard cover of projective space, for a top form of
pole order at most `m` along a smooth hypersurface, with empty boundary. -/
theorem standardCover_commonResidue
    (p : ℕ) [Fact p.Prime] (hunit : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : R))
    (m : ℕ) (hm : 1 ≤ m)
    (omega : Cochains (fun σ => (standardAdaptedCover R K (n + 1) f hf hf0).Int σ (n + 1)) 0)
    (homega : ∀ I, omega I ∈ (standardAdaptedCover R K (n + 1) f hf hf0).pole I.val (n + 1) m)
    (hdelta : (standardAdaptedCover R K (n + 1) f hf hf0).genDelta 0 (n + 1)
      (fun I => (standardAdaptedCover R K (n + 1) f hf hf0).toGen I.val (n + 1) (omega I)) = 0)
    (hd : ∀ I, (standardAdaptedCover R K (n + 1) f hf hf0).d I.val (n + 1)
      ((standardAdaptedCover R K (n + 1) f hf hf0).toGen I.val (n + 1) (omega I)) = 0) :
    ∃ rho : (standardAdaptedCover R K (n + 1) f hf hf0).GenTotal 0 (n + 1),
    ∃ tau : (standardAdaptedCover R K (n + 1) f hf hf0).GenTotal 0 n,
      (standardAdaptedCover R K (n + 1) f hf hf0).TotalLogarithmic 0 (n + 1) rho ∧
      (standardAdaptedCover R K (n + 1) f hf hf0).genDifferential 0 (n + 1) rho = 0 ∧
      rho = (standardAdaptedCover R K (n + 1) f hf hf0).genHead 0 (n + 1)
          (fun I => (standardAdaptedCover R K (n + 1) f hf hf0).toGen I.val (n + 1) (omega I)) -
        (standardAdaptedCover R K (n + 1) f hf hf0).genDifferential 0 n tau ∧
      ∃ z : (standardAdaptedCover R K (n + 1) f hf hf0).DivTotal 0 n,
        (standardAdaptedCover R K (n + 1) f hf hf0).divTotalToK 0 n z =
          (p : K) ^ poleExponent p (n + 1) m •
            (standardAdaptedCover R K (n + 1) f hf hf0).signedResidue 0 n rho ∧
        (standardAdaptedCover R K (n + 1) f hf hf0).divDifferential 0 n z = 0 := by
  obtain ⟨rho, tau, hlog, hclosed, heq, hres, -⟩ :=
    (standardAdaptedCover R K (n + 1) f hf hf0).commonResidue
      (standardAdaptedCover_isAdapted R K (n + 1) f hf hf0)
      (standardAdaptedCover_mixedDenominatorReduction R K (n + 1) f hf hf0)
      (standardAdaptedCover_terminalRegularity R K (n + 1) f hf hf0)
      p hunit n m hm omega homega hdelta hd
  exact ⟨rho, tau, hlog, hclosed, heq, hres⟩

end Projective.CommonResidue
