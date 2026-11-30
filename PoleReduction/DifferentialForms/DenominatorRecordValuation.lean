import PoleReduction.DifferentialForms.DecreasingDenominatorRecords
import PoleReduction.Arithmetic.PoleDenominators

/-!
# The valuation bound for retained denominator histories

The distinct positive weights of an existing finite path satisfy the
projective denominator bound. The length bound is an explicit premise;
its geometric Cech-degree justification belongs to the actual descent
induction, not to this arithmetic lemma.
-/

namespace Projective.DecreasingDenominatorRecords.Path

/-- A retained path with at most `N - 1` weights has the projective valuation bound. -/
theorem padicValNat_product_le_poleExponent {source current : Nat}
    (r : Path source current) (p N : Nat) (hp : p.Prime)
    (hlen : r.weights.length ≤ N - 1) :
    padicValNat p r.weights.prod ≤ Projective.poleExponent p N source := by
  have h := Projective.padicValNat_prod_le_poleExponent p N source r.weights.toFinset hp
    (by
      intro k hk
      have hk' : k ∈ r.weights := List.mem_toFinset.mp hk
      exact ⟨r.weight_pos k hk', r.weight_lt_source k hk'⟩)
    (r.weights.toFinset_card_le.trans hlen)
  simpa only [List.prod_toFinset _ r.weights_nodup, List.map_id'] using h

end Projective.DecreasingDenominatorRecords.Path
