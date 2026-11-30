import PoleReduction.DifferentialForms.ControlledProjectiveReduction

/-! # Integral controlled splittings at the exact seed degree

The subtraction of the coordinate-product degree takes place after adding
both numerator degrees. This also covers degrees below the size of `T`.
-/

set_option autoImplicit false
noncomputable section
universe u
open MvPolynomial
open scoped BigOperators
namespace Projective.DifferentialForms.Remark116

theorem exact_degree_balance (n d : Nat) :
    2 ≤ d → ∀ T : Finset (Fin (n + 2)),
      ((n + 1) * (d - 1) + d - T.card) + T.card = (n + 1) * (d - 1) + d := by
  intro hd T
  have hcard : T.card ≤ n + 2 := by simpa using Finset.card_le_univ T
  apply Nat.sub_add_cancel
  have : 1 ≤ d - 1 := by omega
  nlinarith

theorem witt_exact_controlledSplitting (p : Nat) [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (n d : Nat) :
  MacaulayCutoff k →
    ∀ (f : MvPolynomial (Fin (n + 2)) (WittVector p k)), f.IsHomogeneous d → 2 ≤ d →
      ∀ T : Finset (Fin (n + 2)),
        IsControlledSmooth (map (WittVector.constantCoeff : RingHom (WittVector p k) k) f) T →
        Nonempty (ControlledSplitting f d T ((n + 1) * (d - 1) + d - T.card)) := by
  classical
  intro hmac f hf hd2 T hT
  apply controlledSplitting_nonempty_of_residue f hf (by omega) T
  intro q hq
  let e (i : Fin (n + 2)) : Nat := if i ∈ T then d - 1 else d
  have he (i : Fin (n + 2)) :
      (controlledGenerator
        (map (WittVector.constantCoeff : WittVector p k →+* k) f) T i).IsHomogeneous (e i) := by
    dsimp [controlledGenerator, e]
    split_ifs
    · exact (hf.map _).pderiv
    · convert (isHomogeneous_X k i).mul
        (hf.map (WittVector.constantCoeff : WittVector p k →+* k)).pderiv using 1
      omega
  have hsum : (∑ i, (e i - 1)) + T.card = (n + 2) * (d - 1) := by
    calc
      _ = ∑ i : Fin (n + 2), ((e i - 1) + if i ∈ T then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ _ : Fin (n + 2), (d - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [e]
        split_ifs <;> omega
      _ = _ := by simp
  have hcut : (∑ i, (e i - 1)) < (n + 1) * (d - 1) + d - T.card := by
    have hbalance := exact_degree_balance n d hd2 T
    have hd : d - 1 + 1 = d := by omega
    nlinarith
  exact hmac (n + 2) _ e he (fun i => by dsimp [e]; split_ifs <;> omega) hT
    q _ hq hcut

end Projective.DifferentialForms.Remark116
