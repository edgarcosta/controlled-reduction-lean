import PoleReduction.Algorithm.CompactResidueComparison
import PoleReduction.Algorithm.FiniteCutoffs
import PoleReduction.Algorithm.AllCoefficientBudget
import PoleReduction.Algorithm.ToricOutputContract
import PoleReduction.DifferentialForms.ControlledRemark116
import PoleReduction.Toric.CompactLatticeTransfer
import PoleReduction.Toric.CartierCharacterData
import PoleReduction.Toric.NewtonVertices
import PoleReduction.Toric.FanConstruction.SignRefinement
import PoleReduction.Toric.FanConstruction.GlobalDescent
import PoleReduction.Toric.FanConstruction.WeightDescent
import PoleReduction.Arithmetic
import PoleReduction.Arithmetic.IntegerReconstruction
import PoleReduction.Toric.FanConstruction.Basic
import PoleReduction.Toric.FanConstruction.LocalStar
import PoleReduction.Toric.FanConstruction.StarIntersections
import PoleReduction.Toric.FanConstruction.StarCover
import PoleReduction.DifferentialForms.FrobeniusColumnPrecision
import PoleReduction.DifferentialForms.PaperSheafEndpoints

/-! # Boundary cases and Frobenius precision -/

open Projective

example (p m : Nat) : poleExponent p 1 m = 0 :=
  poleExponent_eq_zero_of_dim_le_one (by omega)

example (p n : Nat) : poleExponent p n 1 = 0 := by
  simp [poleExponent]

example {p n : Nat} (hp : p.Prime) (hn : 1 <= n) (hnp : n < p) :
    And (poleExponent p n (n * p + 1) = n - 1)
      (padicValNat p (Nat.factorial (n * p)) = n) :=
  poleExponent_first_improvement hp hn hnp

example : And (poleExponent 5 3 16 = 2)
    (padicValNat 5 (Nat.factorial 15) = 3) := by
  simpa using poleExponent_first_improvement (p := 5) (n := 3)
    (by decide) (by decide) (by decide)

example {t : ℕ} (ht : 1 ≤ t) :
    poleExponent 5 3 (5 * t) = min 2 (t - 1) + poleExponent 5 3 t := by
  simpa using poleExponent_prime_mul (p := 5) (n := 3) (by decide) ht

example {t : ℕ} (ht : 1 ≤ t) : poleExponent 5 3 (5 * t) ≤ t - 1 :=
  poleExponent_prime_mul_le (by decide) (by decide) ht

example : frobeniusGap 5 3 3 = 0 ∧ frobeniusGap 5 3 4 = 1 := by decide

example : frobeniusGap 5 3 5 = frobeniusGap 5 3 6 ∧
    frobeniusGap 5 3 7 = frobeniusGap 5 3 6 + 1 := by decide

example {s t : ℕ} (hst : s ≤ t) : frobeniusGap 5 3 s ≤ frobeniusGap 5 3 t :=
  frobeniusGap_monotone (by decide) (by decide) hst

example {r t : ℕ} (ht : 5 ^ r ≤ t) : r ≤ frobeniusGap 5 3 t :=
  frobeniusGap_ge_of_pow_le (by decide) (by decide) ht

example (p t : ℕ) : frobeniusGap p 0 t = t - 1 := by
  rw [frobeniusGap, poleExponent_eq_zero_of_dim_le_one (by omega), Nat.sub_zero]

example {i : ℕ} (hi : 6 ≤ i) : 5 ≤ 3 - 1 + i - poleExponent 5 3 (5 * (3 + i)) := by
  exact frobenius_precision_tail (p := 5) (n := 3) (m := 3) (k := 6)
    (by decide) (by decide) (by decide) (by decide) i hi

open Projective.FrobeniusPrecision

example (A : Matrix (Fin 2) (Fin 2) ℤ) : frobeniusProduct (RingHom.id ℤ) A 0 = 1 := rfl

example (A : Matrix (Fin 2) (Fin 2) ℤ) : frobeniusProduct (RingHom.id ℤ) A 1 = A :=
  frobeniusProduct_one _ _

example {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ∀ i j, (125 : ℤ) ∣ A i j - B i j) :
    ColumnCongruent (5 : ℤ) (fun _ => 3)
      (frobeniusProduct (RingHom.id ℤ) A 7) (frobeniusProduct (RingHom.id ℤ) B 7) := by
  apply frobeniusProduct_uniform_precision (RingHom.id ℤ) rfl
    (c := fun _ => 3) (fun _ => le_rfl)
  simpa [ColumnCongruent] using h

example : ColumnCongruent (3 : ℤ) (fun _ => 4)
    (frobeniusProduct (RingHom.id ℤ) (Matrix.diagonal (fun _ : Fin 2 => (3 : ℤ))) 3)
    (frobeniusProduct (RingHom.id ℤ) (Matrix.diagonal (fun _ : Fin 2 => (12 : ℤ))) 3) := by
  simpa using frobeniusProduct_uniform_weighted_precision (p := (3 : ℤ))
    (w := fun _ : Fin 2 => 1) (c := fun _ => 2) (d := 1) (e := 2)
    (A := Matrix.diagonal (fun _ => (3 : ℤ)))
    (B := Matrix.diagonal (fun _ => (12 : ℤ))) (RingHom.id ℤ) rfl
    (by decide) (by decide) (by decide)
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij])
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij]) 2

example : (2 : ℤ) ^ 4 ∣
    (Matrix.diagonal (fun _ : Fin 2 => (2 : ℤ))).charpolyRev.coeff 2 -
      (Matrix.diagonal (fun _ : Fin 2 => (10 : ℤ))).charpolyRev.coeff 2 := by
  simpa using charpolyRev_coeff_congr_uniform_weight (p := (2 : ℤ)) (d := 1) (c := 3)
    (A := Matrix.diagonal (fun _ : Fin 2 => (2 : ℤ)))
    (B := Matrix.diagonal (fun _ : Fin 2 => (10 : ℤ)))
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij])
    (by decide)
    (by intro i j; by_cases hij : i = j <;> norm_num [Matrix.diagonal_apply, hij]) 1

example : (2 : ℤ) ^ 6 ∣
    (Matrix.diagonal (fun j : Fin 2 => if j = 0 then (2 : ℤ) else 4)).charpolyRev.coeff 2 -
      (Matrix.diagonal (fun j : Fin 2 => if j = 0 then (18 : ℤ) else 4)).charpolyRev.coeff 2 := by
  apply charpolyRev_coeff_congr_weighted
    (w := fun j : Fin 2 => if j = 0 then 1 else 2)
    (c := fun j : Fin 2 => if j = 0 then 4 else 5)
    (by
      intro i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = 0 <;> norm_num [Matrix.diagonal_apply, hi]
      · norm_num [Matrix.diagonal_apply, hij])
    (by intro j; by_cases hj : j = 0 <;> norm_num [hj])
    (by
      intro i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = 0 <;> norm_num [Matrix.diagonal_apply, hi]
      · norm_num [Matrix.diagonal_apply, hij])
  decide

example {x y : ℤ} (hx : |x| ≤ 12) (hy : |y| ≤ 12)
    (hxy : (5 : ℤ) ^ 2 ∣ x - y) : x = y :=
  int_eq_of_pow_dvd_sub_of_abs_le 5 2 hx hy (by decide) hxy

example : |(2 : ℤ)| ≤ 2 ∧ |(-2 : ℤ)| ≤ 2 ∧
    (4 : ℤ) ∣ 2 - (-2) ∧ (2 : ℤ) ≠ -2 := by decide

open Projective.ToricChart.FanConstruction

example : Nonempty (Fan (Fin 0)) := orthants_exist (Fin 0)

example : (orthantFan (Fin 0)).cones.card = 1 := by
  classical
  simp [orthantFan, Finset.univ_unique]

example (w : Fin 0 -> Int) :
    exists b, Membership.mem (orthantFan (Fin 0)).cones b /\ InCone b w :=
  (orthantFan (Fin 0)).complete w

namespace LocalStarBoundary

private noncomputable abbrev coordinateBasis : LatticeBasis (Fin 3) := Pi.basisFun Int (Fin 3)

example : InCone (addRay coordinateBasis 0 1) ![2, 5, 7] /\
    Not (InCone (addRay coordinateBasis 1 0) ![2, 5, 7]) := by
  constructor
  next =>
    intro k
    rw [(addRay_coordinates (Fin 3) coordinateBasis 0 1 (by decide)).2]
    fin_cases k <;> norm_num [coordinateBasis]
  next =>
    intro h
    have h0 := h 0
    rw [(addRay_coordinates (Fin 3) coordinateBasis 1 0 (by decide)).2] at h0
    norm_num [coordinateBasis] at h0

example : InCone (addRay coordinateBasis 1 0) ![5, 2, 7] /\
    Not (InCone (addRay coordinateBasis 0 1) ![5, 2, 7]) := by
  constructor
  next =>
    intro k
    rw [(addRay_coordinates (Fin 3) coordinateBasis 1 0 (by decide)).2]
    fin_cases k <;> norm_num [coordinateBasis]
  next =>
    intro h
    have h1 := h 1
    rw [(addRay_coordinates (Fin 3) coordinateBasis 0 1 (by decide)).2] at h1
    norm_num [coordinateBasis] at h1

example : InCone (addRay coordinateBasis 0 1) ![3, 3, 7] /\
    InCone (addRay coordinateBasis 1 0) ![3, 3, 7] := by
  constructor <;> intro k
  next =>
    rw [(addRay_coordinates (Fin 3) coordinateBasis 0 1 (by decide)).2]
    fin_cases k <;> norm_num [coordinateBasis]
  next =>
    rw [(addRay_coordinates (Fin 3) coordinateBasis 1 0 (by decide)).2]
    fin_cases k <;> norm_num [coordinateBasis]

example : (addRay coordinateBasis 0 1).repr ![2, 5, -1] 2 = -1 /\
    Not (InCone (addRay coordinateBasis 0 1) ![2, 5, -1]) /\
    Not (InCone (addRay coordinateBasis 1 0) ![2, 5, -1]) := by
  have hcover := local_star_cover (Fin 3) coordinateBasis 0 1 (by decide) ![2, 5, -1]
  have hout : Not (InCone coordinateBasis ![2, 5, -1]) := by
    intro h
    have h2 := h 2
    norm_num [coordinateBasis] at h2
  refine And.intro ?_ (And.intro (fun h => hout (hcover.mpr (Or.inl h)))
    (fun h => hout (hcover.mpr (Or.inr h))))
  rw [(addRay_coordinates (Fin 3) coordinateBasis 0 1 (by decide)).2]
  norm_num [coordinateBasis]

end LocalStarBoundary

namespace StarIntersectionsBoundary

private noncomputable abbrev upper : LatticeBasis (Fin 3) :=
  orthantBasis (fun _ => true)

private noncomputable abbrev lower : LatticeBasis (Fin 3) :=
  orthantBasis (fun k => decide (Not (k = 2)))

example : Not (upper = lower) := by
  intro h
  have he := congrArg (fun b : LatticeBasis (Fin 3) => b 2 2) h
  norm_num [upper, lower, orthantBasis, Module.Basis.unitsSMul_apply,
    Units.smul_def] at he

example :
    let F := orthantFan (Fin 3)
    let r := upper 0
    let s := upper 1
    (forall b, b = upper \/ b = lower ->
      Membership.mem (starCones F r s) (addRay b 0 1) /\
      Membership.mem (starCones F r s) (addRay b 1 0)) /\
    Compatible (addRay upper 0 1) (addRay lower 1 0) := by
  classical
  dsimp
  have h0 : lower 0 = upper 0 := by
    simp [lower, upper, orthantBasis, Module.Basis.unitsSMul_apply]
  have h1 : lower 1 = upper 1 := by
    simp [lower, upper, orthantBasis, Module.Basis.unitsSMul_apply]
  have hne : Not (upper 0 = upper 1) := upper.injective.ne (by decide)
  have hmem (b : LatticeBasis (Fin 3)) (hb : b = upper \/ b = lower) :
      Membership.mem (orthantFan (Fin 3)).cones b /\ b 0 = upper 0 /\ b 1 = upper 1 := by
    rcases hb with rfl | rfl
    next =>
      exact And.intro (Finset.mem_image.mpr
        (Exists.intro _ (And.intro (Finset.mem_univ _) rfl))) (And.intro rfl rfl)
    next =>
      exact And.intro (Finset.mem_image.mpr
        (Exists.intro _ (And.intro (Finset.mem_univ _) rfl))) (And.intro h0 h1)
  have hchildren (b : LatticeBasis (Fin 3)) (hb : b = upper \/ b = lower) :
      Membership.mem (starCones (orthantFan (Fin 3)) (upper 0) (upper 1)) (addRay b 0 1) /\
      Membership.mem (starCones (orthantFan (Fin 3)) (upper 0) (upper 1)) (addRay b 1 0) := by
    have hparent := hmem b hb
    have hhas : HasRays b (upper 0) (upper 1) :=
      And.intro (Exists.intro 0 hparent.2.1) (And.intro (Exists.intro 1 hparent.2.2) hne)
    have hpair : Membership.mem ((Finset.univ : Finset (Prod (Fin 3) (Fin 3))).filter
        (fun ij => b ij.1 = upper 0 /\ b ij.2 = upper 1 /\ Not (ij.1 = ij.2))) (0, 1) := by
      simp [hparent.2.1, hparent.2.2]
    constructor <;> apply Finset.mem_biUnion.mpr <;>
      apply Exists.intro b <;> apply And.intro hparent.1
    all_goals
      rw [children, ite_eq_left hhas]
      apply Finset.mem_biUnion.mpr
      exact Exists.intro (0, 1) (And.intro hpair (by simp))
  apply And.intro hchildren
  apply star_intersections (Fin 3) (orthantFan (Fin 3)) (upper 0) (upper 1)
    (Exists.intro upper (And.intro (hmem upper (Or.inl rfl)).1
      (And.intro (Exists.intro 0 rfl) (And.intro (Exists.intro 1 rfl) hne))))
  next => exact (hchildren upper (Or.inl rfl)).1
  next => exact (hchildren lower (Or.inr rfl)).2

end StarIntersectionsBoundary
example (r s w : Fin 0 -> Int) :
    exists b, Membership.mem (starCones (orthantFan (Fin 0)) r s) b /\ InCone b w :=
  star_cover (Fin 0) (orthantFan (Fin 0)) r s w
example :
    (width (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 0 0) =
      width (![2, 2, -2, -2] : Fin 4 -> Int) /\
    width (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 2 0) =
      width (![2, 2, -2, -2] : Fin 4 -> Int)) /\
    (score (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 0 0) <
      score (![2, 2, -2, -2] : Fin 4 -> Int) /\
    score (Function.update (![2, 2, -2, -2] : Fin 4 -> Int) 2 0) <
      score (![2, 2, -2, -2] : Fin 4 -> Int)) := by
  refine And.intro (by decide) ?_
  apply score_decreases (Fin 4) _ 0 2
  all_goals decide

namespace GlobalDescentBoundary

private noncomputable abbrev b : LatticeBasis (Fin 4) := orthantBasis (fun _ => true)
private abbrev u : Fin 4 -> Int := ![2, 2, -2, -2]

private theorem orthant_pairing (v : Fin 4 -> Int) (s : Fin 4 -> Bool) (k : Fin 4) :
    dotProduct v (orthantBasis s k) = if s k then v k else -v k := by
  cases h : s k <;>
    simp [orthantBasis, Module.Basis.unitsSMul_apply, Pi.basisFun_apply,
      Units.smul_def, h, dotProduct_single]

private theorem selected_pair : MaximalPair (orthantFan (Fin 4)) u (b 0) (b 2) := by
  classical
  have hmem : Membership.mem (orthantFan (Fin 4)).cones b :=
    Finset.mem_image.mpr (Exists.intro (fun _ => true) (And.intro (Finset.mem_univ _) rfl))
  refine And.intro (Exists.intro b (And.intro hmem ?_)) (And.intro ?_ (And.intro ?_ ?_))
  next =>
    exact And.intro (Exists.intro 0 rfl) (And.intro (Exists.intro 2 rfl)
      (b.injective.ne (by decide)))
  next => simp only [b, orthant_pairing]; norm_num [u]
  next => simp only [b, orthant_pairing]; norm_num [u]
  next =>
    intro c hc _
    have hm := Finset.mem_image.mp hc
    cases hm
    rename_i s hs
    rw [<- hs.2]
    have hp : positivePeak (weights (orthantBasis s) u) <= 2 := by
      apply Finset.sup_le
      intro k _
      simp only [weights, orthant_pairing]
      fin_cases k <;> cases s _ <;> norm_num [u]
    have hn : negativePeak (weights (orthantBasis s) u) <= 2 := by
      apply Finset.sup_le
      intro k _
      simp only [weights, orthant_pairing]
      fin_cases k <;> cases s _ <;> norm_num [u]
    have hr : dotProduct u (b 0) = 2 := by
      simp only [b, orthant_pairing]
      norm_num [u]
    have hs : dotProduct u (b 2) = -2 := by
      simp only [b, orthant_pairing]
      norm_num [u]
    rw [hr, hs]
    change positivePeak (weights (orthantBasis s) u) +
      negativePeak (weights (orthantBasis s) u) <= 4
    omega

example : width (weights (addRay b 0 2) u) = width (weights b u) /\
    (starCones (orthantFan (Fin 4)) (b 0) (b 2)).sum
      (fun c => 3 ^ score (weights c u)) < cost (orthantFan (Fin 4)) u := by
  constructor
  next =>
    have hw : weights (addRay b 0 2) u = ![0, 2, -2, -2] := by
      funext k
      rw [weights, (addRay_coordinates (Fin 4) b 0 2 (by decide)).1]
      split_ifs <;> simp only [dotProduct_add, b, orthant_pairing] <;>
        fin_cases k <;> norm_num [u] at *
    have hb : weights b u = ![2, 2, -2, -2] := by
      funext k
      simp only [weights, b, orthant_pairing]
      simp [u]
    rw [hw, hb]
    decide
  next => exact star_cost_decreases (Fin 4) _ _ _ _ selected_pair

example : exists G : Fan (Fin 4), Refines G (orthantFan (Fin 4)) /\
    cost G u < cost (orthantFan (Fin 4)) u := by
  classical
  apply improving_refinement (Fin 4)
  refine Exists.intro b (And.intro ?_ ?_)
  next =>
    exact Finset.mem_image.mpr (Exists.intro (fun _ => true)
      (And.intro (Finset.mem_univ _) rfl))
  next =>
    intro h
    rcases h with h | h
    next =>
      have := h 2
      simp only [b, orthant_pairing] at this
      norm_num [u] at this
    next =>
      have := h 0
      simp only [b, orthant_pairing] at this
      norm_num [u] at this

end GlobalDescentBoundary

namespace SignRefinementBoundary

example (U : Finset (Fin 0 -> Int)) :
    exists G : Fan (Fin 0), Refines G (orthantFan (Fin 0)) /\ Adapted G U /\
      G.cones.Nonempty := by
  obtain hG := finite_sign_refinement (Fin 0) (orthantFan (Fin 0)) U
  cases hG
  rename_i G hG
  obtain hb := G.complete 0
  cases hb
  rename_i b hb
  exact Exists.intro G (And.intro hG.1 (And.intro hG.2 (Exists.intro b hb.1)))

example {I : Type*} [Fintype I] [DecidableEq I] (v : I -> Int)
    (b : LatticeBasis I) :
    exists w, Membership.mem ({v} : Finset (I -> Int)) w /\
      forall u, Membership.mem ({v} : Finset (I -> Int)) u ->
        forall i, 0 <= dotProduct (u - w) (b i) := by
  classical
  apply common_minimizer I {v} (Finset.singleton_nonempty v) b
  intro u hu
  have hu : u = 0 := by simpa [Differences] using hu
  subst u
  left
  intro i
  simp

example (S : Finset (Fin 0 -> Int)) (hS : S.Nonempty)
    (b : LatticeBasis (Fin 0)) :
    exists v, Membership.mem S v /\
      forall u, Membership.mem S u -> forall i, 0 <= dotProduct (u - v) (b i) := by
  apply common_minimizer (Fin 0) S hS b
  intro u _
  left
  exact fun i => Fin.elim0 i

example :
    let S : Finset (Fin 2 -> Int) := {![0, 2], ![1, 1], ![2, 0]}
    exists G : Fan (Fin 2), Refines G (orthantFan (Fin 2)) /\
      forall b, Membership.mem G.cones b ->
        exists v, Membership.mem S v /\
          forall u, Membership.mem S u -> forall i, 0 <= dotProduct (u - v) (b i) := by
  classical
  dsimp
  let S : Finset (Fin 2 -> Int) := {![0, 2], ![1, 1], ![2, 0]}
  obtain hG := finite_sign_refinement (Fin 2) (orthantFan (Fin 2)) (Differences S)
  cases hG
  rename_i G hG
  refine Exists.intro G (And.intro hG.1 ?_)
  intro b hb
  exact common_minimizer (Fin 2) S (by simp [S]) b (hG.2 b hb)

end SignRefinementBoundary

namespace NewtonVertexBoundary

open Projective.Toric Projective.ToricChart

example {I : Type} [Fintype I] [DecidableEq I] (v : I -> Int) :
    let f : AddMonoidAlgebra Int (I -> Int) := AddMonoidAlgebra.single v 1
    forall u, Membership.mem f.coeff.support u ->
      Membership.mem ((newtonPolytope f).extremePoints Real) (exponentPoint u) ->
      IsUnit (f.coeff u) := by
  classical
  intro f u hu _
  have huv : u = v := by simpa [f] using hu
  subst u
  simp [f]

end NewtonVertexBoundary

namespace SmoothFanExistenceBoundary

open Projective.ToricChart
open Projective.Toric

example {I : Type} [Fintype I] [DecidableEq I] (v : I -> Int) :
    exists F : SmoothFan (AddMonoidAlgebra.single v (2 : Int)),
      Nonempty F.Cone /\ forall c, F.vertex c = v := by
  classical
  obtain hF := smoothFan_exists Int I (AddMonoidAlgebra.single v 2) (by simp)
  cases hF
  rename_i F
  refine Exists.intro F (And.intro ?_ ?_)
  next =>
    obtain hc := F.complete 0
    cases hc
    rename_i c hc
    exact Nonempty.intro c
  next =>
    intro c
    simpa using F.vertex_mem c

example : Nonempty (SmoothFan (1 : AddMonoidAlgebra Int (Fin 0 -> Int))) := by
  apply smoothFan_fullDimensional Int (Fin 0)
  apply (affineSpan_eq_top_iff_nonempty_of_subsingleton Real).mpr
  apply (convexHull_nonempty_iff).mpr
  refine Set.Nonempty.image exponentPoint ?_
  exact Exists.intro 0 (by simp)

example :
    Not (affineSpan Real (newtonPolytope (0 : AddMonoidAlgebra Int (Fin 0 -> Int))) =
      (Top.top : AffineSubspace Real (Fin 0 -> Real))) := by
  simp [newtonPolytope, AffineSubspace.span_empty]

private noncomputable def segmentPolynomial : AddMonoidAlgebra Int (Fin 1 -> Int) :=
  AddMonoidAlgebra.single (fun _ => -2) 1 +
    AddMonoidAlgebra.single (fun _ => 2) 1

example (F : SmoothFan segmentPolynomial) (c : F.Cone) :
    0 <= dotProduct ((0 : Fin 1 -> Real) - exponentPoint (F.vertex c))
      (Finset.univ.sum (fun i =>
        HSMul.hSMul (1 / 2 : Real) (exponentPoint (F.basis c i)))) := by
  apply newton_minimum_on_real_cone Int (Fin 1) segmentPolynomial F c
    (fun _ => 1 / 2) (by intro i; norm_num)
  have hne : Not ((fun _ : Fin 1 => (2 : Int)) = (fun _ => -2)) := by decide
  have hleft : Membership.mem segmentPolynomial.coeff.support (fun _ => -2) := by
    simp [segmentPolynomial, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, Ne.symm hne]
  have hright : Membership.mem segmentPolynomial.coeff.support (fun _ => 2) := by
    simp [segmentPolynomial, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, hne]
  have hmid := (convex_convexHull Real
    (exponentPoint '' (segmentPolynomial.coeff.support : Set (Fin 1 -> Int))))
      (subset_convexHull Real _ (Set.mem_image_of_mem exponentPoint hleft))
      (subset_convexHull Real _ (Set.mem_image_of_mem exponentPoint hright))
      (show (0 : Real) <= 1 / 2 by norm_num)
      (show (0 : Real) <= 1 / 2 by norm_num)
      (show (1 / 2 : Real) + 1 / 2 = 1 by norm_num)
  have hmidpoint :
      HSMul.hSMul (1 / 2 : Real) (exponentPoint (fun _ : Fin 1 => (-2 : Int))) +
        HSMul.hSMul (1 / 2 : Real) (exponentPoint (fun _ : Fin 1 => (2 : Int))) = 0 := by
    funext i
    norm_num [exponentPoint, Pi.smul_apply, smul_eq_mul]
  rw [hmidpoint] at hmid
  exact hmid

end SmoothFanExistenceBoundary
open Projective.FrobeniusColumn
open scoped BigOperators

/-- An exact clearing exponent can admit a cutoff rejected by the pole-exponent bound. -/
example {x : ℤ} {omega : ℕ → ℤ}
    (hexp : Expansion (fun _ => (⊤ : Submodule ℤ ℤ)) ⊤ 5 2 x omega) (u v : ℕ → ℤ)
    (hregroup : (∑ i ∈ Finset.range 1, u i) = ∑ i ∈ Finset.range 1, omega i)
    (herr : ∀ i, i < 1 → u i - v i ∈ powerLattice (⊤ : Submodule ℤ ℤ) 5 2) :
    (¬1 ≤ frobeniusGap 5 3 (2 + 1)) ∧
      x - ∑ i ∈ Finset.range 1, v i ∈ powerLattice (⊤ : Submodule ℤ ℤ) 5 1 := by
  constructor
  · decide
  · exact coefficient_truncation_of_tail (by decide) (by decide) (fun _ => 0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => Submodule.mem_top)
      hexp (by intro i hi; omega) u v hregroup herr

example : frobeniusGap 2 5 17 < frobeniusGap 2 5 16 := by decide

example (L LV : Submodule Int Rat) (V : Submodule Rat Rat)
    (hcomp : forall x, x ∈ L -> x ∈ V -> x ∈ LV)
    (x : Rat) (hx : x ∈ V) (hclear : x ∈ L) : x ∈ LV := by
  simpa using Submodule.pow_smul_mem_of_lattice_comparison L LV V 0 0 0
    (by simpa using hcomp) x hx (by simpa using hclear)

namespace IntegerReconstructionBoundary

example : Projective.FrobeniusPrecision.centeredRepresentative 5 8 = -2 := by
  exact Projective.FrobeniusPrecision.centeredRepresentative_eq_of_congr_of_abs_le 5 (by decide) 8 (-2) 2
    (by decide) (by decide) (by decide) (by decide)

example : Projective.FrobeniusPrecision.centeredRepresentative 4 (-7) = 1 := by
  exact Projective.FrobeniusPrecision.centeredRepresentative_eq_of_congr_of_abs_le 4 (by decide) (-7) 1 1
    (by decide) (by decide) (by decide) (by decide)

example : Projective.FrobeniusPrecision.centeredRepresentative 1 (-11) = 0 := by
  exact Projective.FrobeniusPrecision.centeredRepresentative_eq_of_congr_of_abs_le 1 (by decide) (-11) 0 0
    (by decide) (by decide) (by decide) (by decide)

end IntegerReconstructionBoundary
namespace CartierCharacterBoundary

open Projective.ToricChart

variable {R : Type} [CommRing R] {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra R (s -> Int)} (F : SmoothFan f)

example (c : F.Cone) :
    F.equationCharacter c c (fun _ => (0 : R)) *
      F.equationCharacter c c (F.transitionPoint c c (fun _ => (0 : R))) =
        F.equationCharacter c c (fun _ => (0 : R)) := by
  apply F.equationCharacter_cocycle
  intro i hi
  have hm : Membership.mem (F.commonRays c c) i :=
    F.mem_commonRays.mpr (Exists.intro i rfl)
  exact False.elim (hi.elim (fun h => h hm) (fun h => h hm))

example (m : Nat) :
    F.CartierSupportData (f.coeff.support.image (fun u => (fun _ => (m : Int)) * u)) := by
  refine {
    q := fun c => (fun _ => (m : Int)) * F.vertex c
    q_mem := fun c =>
      Finset.mem_image.mpr (Exists.intro (F.vertex c) (And.intro (F.vertex_mem c) rfl))
    q_le := ?_
  }
  intro c u hu i
  cases Finset.mem_image.mp hu with
  | intro v hv =>
    cases hv with
    | intro hv heq =>
      rw [<- heq, <- mul_sub]
      simp only [dotProduct, Pi.mul_apply, mul_assoc, <- Finset.mul_sum]
      exact mul_nonneg (Int.natCast_nonneg m) (F.vertex_le c v hv i)

end CartierCharacterBoundary

open Projective.DifferentialForms Projective.DifferentialForms.Remark116 MvPolynomial

example (R : Type*) [CommRing R] (g : Polynomial R 1) :
    (monomial (controlledShift Finset.univ) (1 : R) ∣
        monomial (Finsupp.single 0 2) 1 * g ↔
        monomial (controlledShift ({1, 2} : Finset (Vars 1))) (1 : R) ∣ g) := by
  have hm : missing (Finset.univ : Finset (Vars 1)) (Finsupp.single 0 2) = {1, 2} := by
    ext i
    fin_cases i <;> simp [missing]
  simpa [hm] using polynomial_domain_iff R 1 Finset.univ (Finsupp.single 0 2) g

example (u : Exponent 1) :
    (∀ i ∈ missing Finset.univ (Finsupp.single 0 2 : Exponent 1), u i = 0) ↔
      u 1 = 0 ∧ u 2 = 0 := by
  have hm : missing (Finset.univ : Finset (Vars 1)) (Finsupp.single 0 2) = {1, 2} := by
    ext i
    fin_cases i <;> simp [missing]
  simp [hm]

example (R : Type*) [CommRing R]
    (g : Numerators R 0 1 Finset.univ (Finsupp.single 0 1)) : g = 0 :=
  linear_degree_domain_zero R 0 Finset.univ (Finsupp.single 0 1)
    (Finsupp.degree_single _ _) (by decide) g

example (p : Nat) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (hmac : MacaulayCutoff k) (f : Polynomial (WittVector p k) 1)
    (hf : f.IsHomogeneous 2)
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : WittVector p k →+* k) f)
      Finset.univ) : Nonempty (ControlledSplitting f 2 Finset.univ 1) := by
  simpa using witt_exact_controlledSplitting p k 1 2 hmac f hf (by decide) Finset.univ hT

example (R : Type*) [CommRing R] (f : Polynomial R 1)
    (s : ControlledSplitting f 2 Finset.univ 1)
    (q : SeedMap R 1 2 1 Finset.univ (Finsupp.single 0 2))
    (c : Vars 1 → R) (h1 : c 1 = 0) (h2 : c 2 = 0)
    (g : Numerators R 1 2 Finset.univ (Finsupp.single 0 2)) :
    monomial (controlledShift ({1, 2} : Finset (Vars 1))) (1 : R) ∣ rawMatrix s q c g := by
  have hm : missing (Finset.univ : Finset (Vars 1)) (Finsupp.single 0 2) = {1, 2} := by
    ext i
    fin_cases i <;> simp [missing]
  have hmem := rawMatrix_mem s q (by simp [baseDegree]) c (by simpa [hm] using And.intro h1 h2) g
  simpa [hm] using domain_dvd (⟨rawMatrix s q c g, hmem⟩ :
    Numerators R 1 2 Finset.univ (Finsupp.single 0 2))

section Remark116Boundary

universe uRemark
variable (p : Nat) [Fact p.Prime] (k S : Type uRemark) [Field k] [CharP k p] [PerfectRing k p]
  [CommRing S] [Algebra (WittVector p k) S]
local notation "W" => WittVector p k

example (hmac : MacaulayCutoff k) (f : Polynomial W 1) (hf : f.IsHomogeneous 2)
    (hT : IsControlledSmooth (map (WittVector.constantCoeff : W →+* k) f) Finset.univ) :
    ∃ (A : Module.End W (Numerators W 1 2 Finset.univ (Finsupp.single 0 2)))
      (B : Vars 1 → Module.End W (Numerators W 1 2 Finset.univ (Finsupp.single 0 2))),
      ∀ u : Exponent 1, u 1 = 0 → u 2 = 0 → ∀ m : Nat,
      u.degree + 4 = (m + 1) * 2 →
      ∀ (g : Numerators W 1 2 Finset.univ (Finsupp.single 0 2))
        (b : complementNumeratorSpace W 1 2 (m + 1)),
      b.val * monomial (controlledShift Finset.univ) 1 =
        monomial (u + Finsupp.single 0 2) 1 * g.val →
      ∃ b' : complementNumeratorSpace W 1 2 m,
        b'.val * monomial (controlledShift Finset.univ) 1 =
          monomial u 1 * (A g + ∑ i, (u i : W) • B i g).val ∧
        m • complementNumeratorClass W S f hf (by decide) (m + 1) b =
          complementNumeratorClass W S f hf (by decide) m b' := by
  obtain ⟨A, B, h⟩ := witt_remark116 p k S 1 2 hmac f hf (by decide) Finset.univ hT
    (Finsupp.single 0 2) (Finsupp.degree_single _ _) (by decide)
  refine ⟨A, B, ?_⟩
  intro u h1 h2 m hm g b hb
  apply h u ?_ m ?_ g b hb
  · intro i hi
    fin_cases i <;> simp_all [missing]
  · simpa [baseDegree, Nat.add_assoc] using hm

end Remark116Boundary

namespace ToricOutputBoundary
open Projective.VerifiedAlgorithm

local instance {C : CoefficientInput} : CharZero (FractionRing (WittVector C.p C.k)) :=
  Projective.wittFractionField_charZero (p := C.p) (k := C.k) _

theorem conjugation_does_not_supply_dwork {C : CoefficientInput} (I : ToricInput C)
    (T : ToricOutputContract I)
    (G : Module.End (FractionRing (WittVector C.p C.k)) (ToricOpenCohomology I))
    {V : Type} [AddCommGroup V] [Module (FractionRing (WittVector C.p C.k)) V]
    (e : ToricOpenCohomology I ≃ₗ[FractionRing (WittVector C.p C.k)] V)
    (x : ToricOpenCohomology I) (hx : x ∈ toricInteriorSpace I)
    (hne : T.openFrobenius x ≠ G x) :
    (forall y, e (G y) = (e.conj G) (e y)) /\ Not (ToricDworkComparison I G) := by
  refine ⟨?_, ?_⟩
  · intro y
    simp
  · intro hG
    exact hne (toricDworkComparison_interior_unique I T.dwork_separated
      T.dwork_frobenius hG x hx)

open scoped RatFunc

theorem one_is_not_zeta_when_has_point {C : CoefficientInput} (I : ToricInput C)
    (hcount : 0 < toricCompactPointCount I C.k (RingHom.id C.k)) :
    Not (ToricZetaFunction I 1) := by
  intro hZ
  have h := hZ.2.2 0 C.k (RingHom.id C.k) (by simpa using C.card)
  have hz : (toricCompactPointCount I C.k (RingHom.id C.k) :
      FractionRing (WittVector C.p C.k)) = 0 := by
    simpa [LaurentSeries.derivative, LaurentSeries.hasseDeriv_coeff] using h.symm
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcount)) hz

end ToricOutputBoundary

namespace AllCoefficientBudgetBoundary

open Projective.VerifiedAlgorithm

theorem zero_bound_needs_one_digit {p : Nat} (hp : 2 ≤ p) :
    coefficientPrecision p 0 = 1 := by
  obtain ⟨hpos, hle, _⟩ := coefficientPrecision_valid (c := 0) hp
  omega

theorem exact_threshold_needs_more_digits {p c s : Nat} (hp : 2 ≤ p)
    (heq : p ^ s = 2 * c) : s < coefficientPrecision p c := by
  by_contra h
  have hle := Nat.pow_le_pow_right (by omega : 0 < p) (Nat.le_of_not_gt h)
  have hstrict := (coefficientPrecision_valid (c := c) hp).2.2
  omega

theorem odd_weight_rounds_up (N k q i t : Nat) (hodd : (N - 1) * i = 2 * t + 1) :
    coefficientBound N k q i = k.choose i * q ^ (t + 1) := by
  have he : ((N - 1) * i + 1) / 2 = t + 1 := by omega
  simp only [coefficientBound, he]

end AllCoefficientBudgetBoundary

namespace FiniteCutoffsBoundary

open Projective.VerifiedAlgorithm

theorem zero_relative_cutoff {p N : Nat} (hp : p.Prime) (hNp : N < p) (m : Nat) :
    columnCutoff p N 0 m = 1 := by
  obtain ⟨hpos, hbound, _⟩ := columnCutoff_spec (R := 0) hp hNp m
  simp only [pow_zero] at hbound
  omega

theorem cutoff_at_search_endpoint : columnCutoff 3 2 1 0 = 3 := by decide

theorem cutoff_before_search_endpoint : columnCutoff 5 3 1 1 = 3 := by decide

end FiniteCutoffsBoundary

namespace ControlledRankBoundary

open Projective.VerifiedAlgorithm Projective.Koszul MvPolynomial

theorem zero_generators_fail (C : CoefficientInput) :
    homogeneousRankCheck C (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) (WittVector C.p C.k)))
      (fun _ => 1) 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := (homogeneousRankCheck_iff C (fun _ : Fin 1 => 0) (fun _ => 1)
    (fun _ => isHomogeneous_zero _ _ _) 0).mp h
      ⟨1, by simpa using homogeneous_int_of_nat (isHomogeneous_one (Fin 1) C.k)⟩
  simp [map_zero, Set.range_const] at hm

theorem constant_generator_passes (C : CoefficientInput) :
    homogeneousRankCheck C (fun _ : Fin 1 => (1 : MvPolynomial (Fin 1) (WittVector C.p C.k)))
      (fun _ => 0) 0 = true := by
  apply (homogeneousRankCheck_iff C _ _ (fun _ => isHomogeneous_one _ _) _).mpr
  intro b
  have htop : Ideal.span (Set.range fun _ : Fin 1 =>
      map WittVector.constantCoeff (1 : MvPolynomial (Fin 1) (WittVector C.p C.k))) = ⊤ := by
    simp [Ideal.span_singleton_one]
  rw [htop]
  trivial

theorem negative_degree_passes (C : CoefficientInput) :
    homogeneousRankCheck C (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) (WittVector C.p C.k)))
      (fun _ => 1) (-1) = true := by
  apply (homogeneousRankCheck_iff C _ _ (fun _ => isHomogeneous_zero _ _ _) _).mpr
  intro b
  have hz : b.val = 0 := by
    ext u
    by_contra h
    have hd := b.property h
    rw [weight_one_int] at hd
    omega
  rw [hz]
  exact Ideal.zero_mem _

end ControlledRankBoundary

namespace CompactInteriorBoundary

open Projective.VerifiedAlgorithm

theorem zero_pole_map {C : CoefficientInput} (I : ToricInput C)
    (c : Fin (interiorMonomials I 0).length -> FractionRing (WittVector C.p C.k)) :
    compactInteriorPoleMap I 0 c = 0 := by
  rw [compactInteriorPoleMap_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hj := j.isLt
  simp [interiorMonomials] at hj

end CompactInteriorBoundary

section ToricNefVanishing

open Projective.GeometricCohomology Projective.ToricChart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra (WittVector p k) (s → ℤ)} (F : SmoothFan f)

example :
    let a : F.CartierSupportData {0} :=
      { q := fun _ => 0
        q_mem := fun _ => Finset.mem_singleton_self _
        q_le := by
          intro c u hu i
          have hu' : u = 0 := Finset.mem_singleton.mp hu
          simp [hu'] }
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj (F.lineSheaf a)) 1) := by
  intro a
  exact (paper_toric_vanishing p k F a).2 1 (by decide)

end ToricNefVanishing

section ToricBoundedRows

open Projective.GeometricCohomology Projective.ToricChart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  {s : Type} [Fintype s] [DecidableEq s]
  {f : AddMonoidAlgebra (WittVector p k) (s → ℤ)} (F : SmoothFan f)

example (hn : 1 ≤ Fintype.card s) (hΔ : affineSpan ℝ (Toric.newtonPolytope f) = ⊤)
    (hv : ∀ v ∈ f.coeff.support,
      Toric.exponentPoint v ∈ (Toric.newtonPolytope f).extremePoints ℝ → IsUnit (f.coeff v))
    (hK : FaceNondegenerateOver f (AlgebraicClosure (FractionRing (WittVector p k))))
    (hk : FaceNondegenerateOver f (AlgebraicClosure (IsLocalRing.ResidueField (WittVector p k)))) :
    Subsingleton (SheafH ((baseLinear F.schemeBase).obj
      (sheafTensor (omegaLog F.schemeBase F.toricLogBoundary 0)
        (cartierTwist F.toricTwistData 0))) 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, vanish⟩ := F.paper_toric_sections hn hΔ hv hK hk
  exact vanish 0 1 (by decide)

end ToricBoundedRows
