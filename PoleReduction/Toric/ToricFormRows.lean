import PoleReduction.Toric.ToricLogFrames
import PoleReduction.Toric.ToricRefinementComparison
import PoleReduction.DifferentialForms.CommonResidue.BoundedDescent

/-! # Bounded logarithmic form rows on the effective toric cover

Over a domain, character frames identify bounded forms with scalar numerator sections.
The equation character makes these coordinates compatible with restriction.
Face nondegeneracy then gives positive Cech exactness and Newton-support global sections.
-/

noncomputable section
set_option maxSynthPendingDepth 8
open scoped BigOperators
open MvPolynomial

namespace Projective.ToricChart.SmoothFan
open CommonResidue FiniteOrderedCech
universe u
variable {R : Type u} [CommRing R] [IsDomain R]
  {σ : Type u} [Fintype σ] [LinearOrder σ]
  {f : AddMonoidAlgebra R (σ → ℤ)} (F : SmoothFan f)

abbrev effectiveData (V : NonemptySet F.EffectivePiece) := F.chartData (F.effectiveInter V)
abbrev effectiveInt (q : ℕ) (V : NonemptySet F.EffectivePiece) : Type u := (F.effectiveData V).IntForms q

def effectiveRes {V W : NonemptySet F.EffectivePiece} (h : V.val ⊆ W.val) (q : ℕ) :
    F.effectiveInt q V →ₗ[R] F.effectiveInt q W :=
  (F.restriction (Finset.image_subset_image h)).intMap q

def effectiveD (V : NonemptySet F.EffectivePiece) (q : ℕ) :
    F.effectiveInt q V →ₗ[R] F.effectiveInt (q + 1) V :=
  let D := F.effectiveData V
  dE R D.A (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q

def effectivePole (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Submodule R (F.effectiveInt q V) :=
  let D := F.effectiveData V
  (pole R D.P D.A D.y D.t q m).restrictScalars R

def effectiveLog (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Submodule R (F.effectiveInt q V) :=
  let D := F.effectiveData V
  (L R D.P D.A D.y D.t q).restrictScalars R

def effectiveFrame (V : NonemptySet F.EffectivePiece) (q : ℕ) :
    Module.Basis (Set.powersetCard σ q) (F.effectiveData V).P
      ((F.effectiveData V).RegForms q) :=
  (characterBasis (F.rep (F.effectiveInter V)).J
    (F.interElement (F.effectiveInter V))
    (F.isUnit_inter_nonboundary (F.effectiveInter V))
    (F.basis (F.rep (F.effectiveInter V)).cone)).exteriorPower q

def effectiveDivide (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    (F.effectiveData V).RegForms q →ₗ[R] F.effectivePole m q V :=
  let D := F.effectiveData V
  ((divide R D.P D.A D.y D.t q m).restrictScalars R).rangeRestrict

omit [IsDomain R] in
private theorem formRowsDivide_injective (D : LogChartData R) (q m : ℕ) :
    Function.Injective (divide R D.P D.A D.y D.t q m) := by
  intro x y h
  apply logRestriction_injective R D.P D.A D.y D.t D.f D.e D.hy D.ht q
  rw [← divide_denom R D.P D.A D.y D.t q m x,
    ← divide_denom R D.P D.A D.y D.t q m y, h]

private def formRowsDivideEquiv (m q : ℕ)
    (V : NonemptySet F.EffectivePiece) :
    (F.effectiveData V).RegForms q ≃ₗ[R] F.effectivePole m q V := by
  let D := F.effectiveData V
  exact LinearEquiv.ofInjective
    ((divide R D.P D.A D.y D.t q m).restrictScalars R)
    (formRowsDivide_injective D q m)

private def formRowsNumeratorMap (m : ℕ)
    (V : NonemptySet F.EffectivePiece) :
    (F.effectiveData V).P →ₗ[R] RationalFunctions (R := R) (σ := σ) :=
  (LinearMap.mulLeft R
    (algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single
        (fun i => (m : ℤ) * F.vertex (F.rep (F.effectiveInter V)).cone i) 1))).comp
    (F.chartToFraction (F.rep (F.effectiveInter V)).cone
      (F.interElement (F.effectiveInter V))
      (F.effectiveInterElement_ne_zero V)).toLinearMap

private theorem formRowsNumeratorMap_injective (m : ℕ)
    (V : NonemptySet F.EffectivePiece) :
    Function.Injective (F.formRowsNumeratorMap m V) := by
  let c := (F.rep (F.effectiveInter V)).cone
  let g := F.interElement (F.effectiveInter V)
  let hg : g ≠ 0 := F.effectiveInterElement_ne_zero V
  let v : σ → ℤ := fun i => (m : ℤ) * F.vertex c i
  let chi : RationalFunctions (R := R) (σ := σ) :=
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single v (1 : R))
  let chiInv : RationalFunctions (R := R) (σ := σ) :=
    algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
      (AddMonoidAlgebra.single (-v) (1 : R))
  have hsingle :
      AddMonoidAlgebra.single (-v) (1 : R) *
          AddMonoidAlgebra.single v (1 : R) =
        (1 : AddMonoidAlgebra R (σ → ℤ)) := by
    change _ = AddMonoidAlgebra.single 0 (1 : R)
    simp
  have hleft : chiInv * chi = 1 := by
    dsimp only [chiInv, chi]
    rw [← map_mul, hsingle, map_one]
  intro x y h
  apply F.chartToFraction_injective c g hg
  change chi * F.chartToFraction c g hg x =
    chi * F.chartToFraction c g hg y at h
  have hh := congrArg
    (fun z : RationalFunctions (R := R) (σ := σ) => chiInv * z) h
  simpa only [← mul_assoc, hleft, one_mul] using hh

private def formRowsNumeratorEquiv (m : ℕ)
    (V : NonemptySet F.EffectivePiece) :
    (F.effectiveData V).P ≃ₗ[R] F.effectiveNumeratorSections m V := by
  change (F.effectiveData V).P ≃ₗ[R]
    LinearMap.range (F.formRowsNumeratorMap m V)
  exact LinearEquiv.ofInjective (F.formRowsNumeratorMap m V)
    (F.formRowsNumeratorMap_injective m V)

def effectivePoleEquiv (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    F.effectivePole m q V ≃ₗ[R]
      (Set.powersetCard σ q →₀ F.effectiveNumeratorSections m V) := by
  exact (F.formRowsDivideEquiv m q V).symm.trans
    (((F.effectiveFrame V q).repr.restrictScalars R).trans
      (Finsupp.mapRange.linearEquiv (F.formRowsNumeratorEquiv m V)))

theorem effectivePoleEquiv_divide (m q : ℕ) (V : NonemptySet F.EffectivePiece)
    (w : (F.effectiveData V).RegForms q) (s : Set.powersetCard σ q) :
    ((F.effectivePoleEquiv m q V (F.effectiveDivide m q V w)) s).val =
      algebraMap (AddMonoidAlgebra R (σ → ℤ)) _
        (AddMonoidAlgebra.single
          (fun i => (m : ℤ) * F.vertex (F.rep (F.effectiveInter V)).cone i) 1) *
      F.chartToFraction (F.rep (F.effectiveInter V)).cone
        (F.interElement (F.effectiveInter V)) (F.effectiveInterElement_ne_zero V)
          ((F.effectiveFrame V q).repr w s) := by
  have h :
      (F.formRowsDivideEquiv m q V).symm
        (F.effectiveDivide m q V w) = w :=
    (F.formRowsDivideEquiv m q V).symm_apply_apply w
  change
    (F.formRowsNumeratorEquiv m V
      ((F.effectiveFrame V q).repr
        ((F.formRowsDivideEquiv m q V).symm
          (F.effectiveDivide m q V w)) s)).val = _
  rw [h]
  rfl

theorem effectiveRes_comp {U V W : NonemptySet F.EffectivePiece}
    (h : U.val ⊆ V.val) (h' : V.val ⊆ W.val) (q : ℕ) :
    (F.effectiveRes h' q).comp (F.effectiveRes h q) = F.effectiveRes (h.trans h') q := by
  let h1 : (F.effectiveInter U).val ⊆ (F.effectiveInter V).val :=
    Finset.image_subset_image h
  let h2 : (F.effectiveInter V).val ⊆ (F.effectiveInter W).val :=
    Finset.image_subset_image h'
  simpa only [effectiveRes] using
    (LogChartHom.intMap_comp
      (F.restriction h1)
      (F.restriction h2)
      (F.restriction (h1.trans h2))
      (F.restriction_comp h1 h2) q)

theorem effectiveD_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (q : ℕ) (x : F.effectiveInt q V) :
    F.effectiveD W q (F.effectiveRes h q x) =
      F.effectiveRes h (q + 1) (F.effectiveD V q x) := by
  let D := F.effectiveData V
  let D' := F.effectiveData W
  let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
    (Finset.image_subset_image h)
  exact logExteriorDerivative_logPullback R D.A D'.A
    (fun i => algebraMap D.P D.A (D.y i))
    (fun i => algebraMap D'.P D'.A (D'.y i))
    D.g D'.g D.eA D'.eA D.hyA D'.hyA φ.toAlgHomA φ.map_yA
    D'.isSMulRegular_boundary q x

theorem effectiveD_sq (V : NonemptySet F.EffectivePiece) (q : ℕ)
    (x : F.effectiveInt q V) : F.effectiveD V (q + 1) (F.effectiveD V q x) = 0 := by
  let D := F.effectiveData V
  exact logExteriorDerivative_sq R D.A
    (fun i => algebraMap D.P D.A (D.y i)) D.g D.eA D.hyA q x

theorem effectiveD_pole (m q : ℕ) (V : NonemptySet F.EffectivePiece)
    (x : F.effectiveInt q V) (hx : x ∈ F.effectivePole m q V) :
    F.effectiveD V q x ∈ F.effectivePole (m + 1) (q + 1) V := by
  let D := F.effectiveData V
  change x ∈ pole R D.P D.A D.y D.t q m at hx
  rcases hx with ⟨w, rfl⟩
  change dE R D.A (fun i => algebraMap D.P D.A (D.y i))
      D.g D.eA D.hyA q (divide R D.P D.A D.y D.t q m w) ∈
    pole R D.P D.A D.y D.t (q + 1) (m + 1)
  exact ⟨differentialNumerator R D.P D.y D.f D.e D.hy D.t q m w,
    (dE_divide R D.P D.A D.y D.f D.g
      D.e D.eA D.hy D.hyA D.t q m w).symm⟩

omit [IsDomain R] in
private theorem formRowsPoleOrderAdd (D : LogChartData R) (q m n : ℕ) :
    pole R D.P D.A D.y D.t q m ≤
      pole R D.P D.A D.y D.t q (m + n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      intro x hx
      rcases ih hx with ⟨w, hw⟩
      exact ⟨D.t • w,
        (divide_succ_mul R D.P D.A D.y D.t q (m + n) w).trans hw⟩

theorem effectiveLog_le_bounded (q : ℕ) (V : NonemptySet F.EffectivePiece) :
    F.effectiveLog q V ≤ F.effectivePole q q V := by
  let D := F.effectiveData V
  cases q with
  | zero => exact le_rfl
  | succ q =>
      change (L R D.P D.A D.y D.t (q + 1)).restrictScalars R ≤
        (pole R D.P D.A D.y D.t (q + 1) (q + 1)).restrictScalars R
      have hreg :
          LinearMap.range (reg R D.P D.A D.y (q + 1)) ≤
            pole R D.P D.A D.y D.t (q + 1) 0 := by
        rintro w ⟨v, rfl⟩
        exact ⟨v, by simp [divide]⟩
      have hwedge :
          LinearMap.range (logWedge R D.P D.A D.y D.t q) ≤
            pole R D.P D.A D.y D.t (q + 1) 1 := by
        rintro w ⟨v, rfl⟩
        exact ⟨logWedgeLeft R D.P D.y q
          (LogCotangent.d R D.P D.y D.t) v, rfl⟩
      have hreg' :
          LinearMap.range (reg R D.P D.A D.y (q + 1)) ≤
            pole R D.P D.A D.y D.t (q + 1) (q + 1) :=
        hreg.trans (by
          simpa only [Nat.zero_add] using
            formRowsPoleOrderAdd D (q + 1) 0 (q + 1))
      have hwedge' :
          LinearMap.range (logWedge R D.P D.A D.y D.t q) ≤
            pole R D.P D.A D.y D.t (q + 1) (q + 1) :=
        hwedge.trans (by
          simpa only [Nat.add_comm 1 q] using
            formRowsPoleOrderAdd D (q + 1) 1 q)
      intro x hx
      exact (sup_le hreg' hwedge') hx

private theorem effectiveFrame_regMap {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (q : ℕ) (w : (F.effectiveData V).RegForms q) :
    (F.effectiveFrame W q).repr
      ((F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
        (Finset.image_subset_image h)).regMap q w) =
      Finsupp.mapRange (F.restrictionAlgHom (Finset.image_subset_image h))
        (map_zero _) ((F.effectiveFrame V q).repr w) := by
  let U := F.effectiveInter V
  let T := F.effectiveInter W
  have hUT : U.val ⊆ T.val := Finset.image_subset_image h
  have hx := (F.inter_piece_data T (F.rep U) (hUT (F.rep_mem U))).1
  apply characterFormsEquiv_pullback
    (F.rep U).J (F.rep T).J (F.interElement U) (F.interElement T)
    (F.isUnit_inter_nonboundary U) (F.isUnit_inter_nonboundary T)
    (F.basis (F.rep U).cone) (F.basis (F.rep T).cone)
    (F.restrictionAlgHom hUT) (F.restriction_map_y hUT)
  · exact F.restrictionAlgHom_interPoint hUT
  · intro i j hneg
    apply hx j
    intro hj
    obtain ⟨k, hk⟩ := F.mem_commonRays.mp hj
    have he := F.transitionExponent_common (F.rep T).cone (F.rep U).cone j k hk i
    change F.transitionExponent (F.rep T).cone (F.rep U).cone j i < 0 at hneg
    rw [he] at hneg
    split_ifs at hneg <;> omega

private theorem effectiveFraction_restriction {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) :
    (F.chartToFraction (F.rep (F.effectiveInter W)).cone
      (F.interElement (F.effectiveInter W)) (F.effectiveInterElement_ne_zero W)).comp
      (F.restrictionAlgHom (Finset.image_subset_image h)) =
    F.chartToFraction (F.rep (F.effectiveInter V)).cone
      (F.interElement (F.effectiveInter V)) (F.effectiveInterElement_ne_zero V) := by
  let U := F.effectiveInter V
  let T := F.effectiveInter W
  have hUT : U.val ⊆ T.val := Finset.image_subset_image h
  have hx := (F.inter_piece_data T (F.rep U) (hUT (F.rep_mem U))).1
  apply IsLocalization.algHom_ext (Submonoid.powers (F.interElement U))
  apply AlgHom.ext
  intro p
  change F.chartToFraction (F.rep T).cone (F.interElement T)
    (F.effectiveInterElement_ne_zero W)
    (F.restrictionAlgHom hUT (algebraMap _ _ p)) =
      F.chartToFraction (F.rep U).cone (F.interElement U)
        (F.effectiveInterElement_ne_zero V) (algebraMap _ _ p)
  rw [F.restrictionAlgHom_map hUT, F.comparison_chartToFraction_algebraMap]
  exact F.comparison_chartToFraction_transition (F.rep U).cone (F.rep T).cone
    (F.interElement T) (F.effectiveInterElement_ne_zero W) hx p

set_option maxHeartbeats 400000 in
-- Reserve a larger budget for scalar-tower comparisons in localized logarithmic forms.
omit [IsDomain R] in
private theorem logDivide_pullback (D D' : LogChartData R) (φ : LogChartHom D D')
    (c : D'.P) (hc : IsUnit c) (ht : φ.toAlgHom D.t = c * D'.t)
    (m q : ℕ) (w : D.RegForms q) :
    φ.intMap q (divide R D.P D.A D.y D.t q m w) =
      divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w) := by
  have hci : c ^ m * (Ring.inverse c) ^ m = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ hc, one_pow]
  have hu : IsUnit (algebraMap D'.P D'.A ((φ.toAlgHom D.t) ^ m)) := by
    rw [map_pow]
    exact φ.isUnit_map_t.pow m
  have hcancel : Function.Injective
      (fun z : D'.IntForms q => (φ.toAlgHom D.t) ^ m • z) := by
    intro z z' he
    apply hu.isSMulRegular (D'.IntForms q)
    simpa only [IsScalarTower.algebraMap_smul] using he
  apply hcancel
  change (φ.toAlgHom D.t) ^ m • φ.intMap q (divide R D.P D.A D.y D.t q m w) =
    (φ.toAlgHom D.t) ^ m •
      divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w)
  calc
    (φ.toAlgHom D.t) ^ m • φ.intMap q (divide R D.P D.A D.y D.t q m w) =
        φ.intMap q (D.t ^ m • divide R D.P D.A D.y D.t q m w) := by
      rw [φ.intMap_smul, map_pow]
    _ = reg R D'.P D'.A D'.y q (φ.regMap q w) := by
      rw [divide_denom, φ.intMap_reg]
    _ = (φ.toAlgHom D.t) ^ m •
        divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w) := by
      rw [ht, mul_pow, mul_smul, divide_denom, map_smul, smul_smul,
        hci]
      exact (one_smul D'.P (reg R D'.P D'.A D'.y q (φ.regMap q w))).symm

private theorem effectiveDivide_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ)
    (w : (F.effectiveData V).RegForms q) :
    let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)
    let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
      (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
    F.effectiveRes h q (F.effectiveDivide m q V w) =
      F.effectiveDivide m q W ((Ring.inverse c) ^ m • φ.regMap q w) := by
  let D := F.effectiveData V
  let D' := F.effectiveData W
  let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
    (Finset.image_subset_image h)
  let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
    (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
  have hx := (F.inter_piece_data (F.effectiveInter W) (F.rep (F.effectiveInter V))
    (Finset.image_subset_image h (F.rep_mem (F.effectiveInter V)))).1
  have hc : IsUnit c := F.isUnit_equationCharacter _ _ _ hx
  have ht : φ.toAlgHom D.t = c * D'.t := by
    change F.restrictionAlgHom (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h) (algebraMap _ _ (F.equation _)) = _
    erw [F.restrictionAlgHom_map,
      F.aeval_transitionPoint_equation _ _ _ hx, F.aeval_interPoint]
    rfl
  change φ.intMap q (divide R D.P D.A D.y D.t q m w) =
    divide R D'.P D'.A D'.y D'.t q m ((Ring.inverse c) ^ m • φ.regMap q w)
  exact logDivide_pullback D D' φ c hc ht m q w

-- Cache the induced structures to keep dependent cochain synthesis within the heartbeat budget.
local instance (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    AddCommGroup (F.effectivePole m q V) := inferInstance

local instance (m q : ℕ) (V : NonemptySet F.EffectivePiece) :
    Module R (F.effectivePole m q V) := inferInstance

private def effectivePoleRes {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) :
    F.effectivePole m q V →ₗ[R] F.effectivePole m q W :=
  ((F.effectiveRes h q).comp (F.effectivePole m q V).subtype).codRestrict (F.effectivePole m q W)
    (fun x => (F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)).intMap_mem_pole q m x x.property)

set_option backward.isDefEq.respectTransparency false in
private theorem effectiveNumeratorMap_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m : ℕ) (a : (F.effectiveData V).P) :
    let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
      (Finset.image_subset_image h)
    let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
      (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
    F.formRowsNumeratorMap m W ((Ring.inverse c) ^ m * φ.toAlgHom a) =
      F.formRowsNumeratorMap m V a := by
  let U := F.effectiveInter V
  let T := F.effectiveInter W
  have hUT : U.val ⊆ T.val := Finset.image_subset_image h
  have hx := (F.inter_piece_data T (F.rep U) (hUT (F.rep_mem U))).1
  exact F.comparison_fraction_numerator m (F.rep U).cone (F.rep T).cone
    (F.interElement U) (F.interElement T)
    (F.effectiveInterElement_ne_zero V) (F.effectiveInterElement_ne_zero W)
    hx (F.restrictionAlgHom hUT) (F.effectiveFraction_restriction h) a

private theorem effectivePoleEquiv_res_divide {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) (w : (F.effectiveData V).RegForms q)
    (s : Set.powersetCard σ q) :
    ((F.effectivePoleEquiv m q W
      (F.effectivePoleRes h m q (F.effectiveDivide m q V w))) s).val =
      ((F.effectivePoleEquiv m q V (F.effectiveDivide m q V w)) s).val := by
  let φ := F.restriction (V := F.effectiveInter V) (W := F.effectiveInter W)
    (Finset.image_subset_image h)
  let c : (F.effectiveData W).P := F.equationCharacter (F.rep (F.effectiveInter W)).cone
    (F.rep (F.effectiveInter V)).cone (F.interPoint (F.effectiveInter W))
  let w' := (Ring.inverse c) ^ m • φ.regMap q w
  have hd : F.effectivePoleRes h m q (F.effectiveDivide m q V w) =
      F.effectiveDivide m q W w' := Subtype.ext (F.effectiveDivide_res h m q w)
  have hc : (F.effectiveFrame W q).repr w' s =
      (Ring.inverse c) ^ m * φ.toAlgHom ((F.effectiveFrame V q).repr w s) := by
    dsimp only [w']
    rw [map_smul, Finsupp.smul_apply, F.effectiveFrame_regMap h q w]
    rfl
  calc
    _ = ((F.effectivePoleEquiv m q W (F.effectiveDivide m q W w')) s).val :=
      congrArg (fun z : F.effectivePole m q W => ((F.effectivePoleEquiv m q W z) s).val) hd
    _ = F.formRowsNumeratorMap m W ((F.effectiveFrame W q).repr w' s) :=
      F.effectivePoleEquiv_divide m q W w' s
    _ = F.formRowsNumeratorMap m W
        ((Ring.inverse c) ^ m * φ.toAlgHom ((F.effectiveFrame V q).repr w s)) :=
      congrArg (F.formRowsNumeratorMap m W) hc
    _ = F.formRowsNumeratorMap m V ((F.effectiveFrame V q).repr w s) :=
      F.effectiveNumeratorMap_res h m _
    _ = _ := (F.effectivePoleEquiv_divide m q V w s).symm

private theorem effectivePoleEquiv_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) (x : F.effectivePole m q V)
    (s : Set.powersetCard σ q) :
    ((F.effectivePoleEquiv m q W (F.effectivePoleRes h m q x)) s).val =
      ((F.effectivePoleEquiv m q V x) s).val := by
  obtain ⟨w, hw⟩ := x.property
  have hx : x = F.effectiveDivide m q V w := Subtype.ext hw.symm
  rw [hx]
  exact F.effectivePoleEquiv_res_divide h m q w s

private def effectiveCoefficient (m q : ℕ) (V : NonemptySet F.EffectivePiece)
    (s : Set.powersetCard σ q) :
    F.effectivePole m q V →ₗ[R] RationalFunctions (R := R) (σ := σ) :=
  (F.effectiveNumeratorSections m V).subtype.comp
    ((Finsupp.lapply s).comp (F.effectivePoleEquiv m q V).toLinearMap)

private theorem effectiveCoefficient_res {V W : NonemptySet F.EffectivePiece}
    (h : V.val ⊆ W.val) (m q : ℕ) (x : F.effectivePole m q V)
    (s : Set.powersetCard σ q) :
    F.effectiveCoefficient m q W s (F.effectivePoleRes h m q x) =
      F.effectiveCoefficient m q V s x :=
  F.effectivePoleEquiv_res h m q x s

private theorem effectivePole_delta_val (m a q : ℕ)
    (x : Cochains (fun V => F.effectivePole m q V) a) (I : Index F.EffectivePiece (a + 1)) :
    (delta R (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q) a x I).val =
      CechTotal.delta R F.effectiveInt F.effectiveRes a q (fun I => (x I).val) I := by
  simp only [delta_apply, Submodule.coe_sum, Submodule.coe_smul]
  rfl

set_option maxHeartbeats 400000 in
-- Reserve a larger budget for comparing maps on dependent cochains.
private theorem effectiveCoefficient_delta (m a q : ℕ)
    (x : Cochains (fun V => F.effectivePole m q V) a) (s : Set.powersetCard σ q) :
    commonDelta R (RationalFunctions (R := R) (σ := σ)) a
      (fun I => F.effectiveCoefficient m q I.val s (x I)) =
    fun (I : Index F.EffectivePiece (a + 1)) => F.effectiveCoefficient m q I.val s
      (delta R (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q) a x I) := by
  exact LinearMap.congr_fun
    (delta_map R (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q)
      (fun _ => RationalFunctions (R := R) (σ := σ)) (fun _ => LinearMap.id)
      (fun V => F.effectiveCoefficient m q V s)
      (fun h x => (F.effectiveCoefficient_res h m q x s).symm) a) x

private theorem effectivePole_closed (m a q : ℕ)
    (x : CechTotal.Cochain F.effectiveInt a q)
    (hx : ∀ I, x I ∈ F.effectivePole m q I.val)
    (hclosed : CechTotal.delta R F.effectiveInt F.effectiveRes a q x = 0) :
    delta R (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q) a
      (fun I => ⟨x I, hx I⟩) = 0 := by
  funext I
  apply Subtype.ext
  exact (F.effectivePole_delta_val m a q _ I).trans (congrFun hclosed I)

variable [LinearOrder F.Cone] [Nonempty F.Cone] [Nonempty F.EffectivePiece]

set_option maxHeartbeats 400000 in
-- Reserve a larger budget for reassembling the exterior coordinates of a cochain.
private theorem effectivePole_rows_exact (hf : FaceNondegenerate f) (m a q : ℕ)
    (xp : Cochains (fun V => F.effectivePole m q V) (a + 1))
    (hxp : delta R (fun V => F.effectivePole m q V)
      (fun h => F.effectivePoleRes h m q) (a + 1) xp = 0) :
    ∃ yp : Cochains (fun V => F.effectivePole m q V) a,
      delta R (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q) a yp = xp := by
  classical
  have hs (s : Set.powersetCard σ q) :
      ∃ y : CommonCochains (ι := F.EffectivePiece) (RationalFunctions (R := R) (σ := σ)) a,
        commonDelta R (RationalFunctions (R := R) (σ := σ)) a y =
          (fun (I : Index F.EffectivePiece (a + 1)) =>
          F.effectiveCoefficient m q I.val s (xp I)) ∧
        ∀ I, y I ∈ F.effectiveNumeratorSections m I.val := by
    apply F.effectiveNumeratorSections_exact hf m a
    · rw [F.effectiveCoefficient_delta, hxp]
      funext I
      exact map_zero _
    · intro I
      exact ((F.effectivePoleEquiv m q I.val (xp I)) s).property
  choose y hy hmem using hs
  let yp : Cochains (fun V => F.effectivePole m q V) a := fun I =>
    (F.effectivePoleEquiv m q I.val).symm
      (Finsupp.equivFunOnFinite.symm (fun s => ⟨y s I, hmem s I⟩))
  have hcoef (I : Index F.EffectivePiece a) (s : Set.powersetCard σ q) :
      F.effectiveCoefficient m q I.val s (yp I) = y s I := by
    simp [effectiveCoefficient, yp]
  have hyp : delta R (fun V => F.effectivePole m q V)
      (fun h => F.effectivePoleRes h m q) a yp = xp := by
    funext I
    apply (F.effectivePoleEquiv m q I.val).injective
    apply Finsupp.ext
    intro s
    apply Subtype.ext
    change F.effectiveCoefficient m q I.val s
      (delta R (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q) a yp I) =
      F.effectiveCoefficient m q I.val s (xp I)
    have hd := congrFun (F.effectiveCoefficient_delta m a q yp s) I
    simp only [hcoef] at hd
    exact hd.symm.trans (congrFun (hy s) I)
  exact ⟨yp, hyp⟩

theorem effective_form_rows_exact (hf : FaceNondegenerate f) (m a q : ℕ)
    (x : CechTotal.Cochain F.effectiveInt (a + 1) q)
    (hx : ∀ I, x I ∈ F.effectivePole m q I.val)
    (hclosed : CechTotal.delta R F.effectiveInt F.effectiveRes (a + 1) q x = 0) :
    ∃ y : CechTotal.Cochain F.effectiveInt a q,
      (∀ I, y I ∈ F.effectivePole m q I.val) ∧
      CechTotal.delta R F.effectiveInt F.effectiveRes a q y = x := by
  classical
  let xp : Cochains (fun V => F.effectivePole m q V) (a + 1) := fun I => ⟨x I, hx I⟩
  have hxp : delta R (fun V => F.effectivePole m q V)
      (fun h => F.effectivePoleRes h m q) (a + 1) xp = 0 :=
    F.effectivePole_closed m (a + 1) q x hx hclosed
  obtain ⟨yp, hyp⟩ := F.effectivePole_rows_exact hf m a q xp hxp
  refine ⟨fun I => (yp I).val, fun I => (yp I).property, ?_⟩
  funext I
  exact (F.effectivePole_delta_val m a q yp I).symm.trans
    (congrArg Subtype.val (congrFun hyp I))

theorem effective_form_global_sections (hf : FaceNondegenerate f) (m q : ℕ)
    (x : CechTotal.Cochain F.effectiveInt 0 q)
    (hx : ∀ I, x I ∈ F.effectivePole m q I.val)
    (hclosed : CechTotal.delta R F.effectiveInt F.effectiveRes 0 q x = 0) :
    ∃! z : Set.powersetCard σ q →₀ AddMonoidAlgebra R (σ → ℤ),
      (∀ s, Toric.SupportedIn (Toric.newtonPolytope f) m (z s)) ∧
      ∀ (I : Index F.EffectivePiece 0) (s : Set.powersetCard σ q), ((F.effectivePoleEquiv m q I.val ⟨x I, hx I⟩) s).val =
        algebraMap (AddMonoidAlgebra R (σ → ℤ)) (RationalFunctions (R := R) (σ := σ)) (z s) := by
  classical
  let xp : Cochains (fun V => F.effectivePole m q V) 0 := fun I => ⟨x I, hx I⟩
  have hxp : delta R (fun V => F.effectivePole m q V)
      (fun h => F.effectivePoleRes h m q) 0 xp = 0 :=
    F.effectivePole_closed m 0 q x hx hclosed
  let I₀ : Index F.EffectivePiece 0 := Index.singleton (Classical.arbitrary F.EffectivePiece)
  have heq (s : Set.powersetCard σ q) (I J : Index F.EffectivePiece 0) :
      F.effectiveCoefficient m q I.val s (xp I) =
        F.effectiveCoefficient m q J.val s (xp J) :=
    embedded_zero_cocycle_values_eq R (RationalFunctions (R := R) (σ := σ))
      (fun V => F.effectivePole m q V) (fun h => F.effectivePoleRes h m q)
      (fun V => F.effectiveCoefficient m q V s)
      (fun h x => F.effectiveCoefficient_res h m q x s) xp hxp I J
  have hs (s : Set.powersetCard σ q) :
      ∃ g : AddMonoidAlgebra R (σ → ℤ),
        Toric.SupportedIn (Toric.newtonPolytope f) m g ∧
          algebraMap _ (RationalFunctions (R := R) (σ := σ)) g =
            F.effectiveCoefficient m q I₀.val s (xp I₀) := by
    apply (F.effective_global_sections hf m _).mp
    intro b
    rw [← heq s (Index.singleton b) I₀]
    exact ((F.effectivePoleEquiv m q (Index.singleton b).val (xp (Index.singleton b))) s).property
  choose g hsupport hg using hs
  let z : Set.powersetCard σ q →₀ AddMonoidAlgebra R (σ → ℤ) :=
    Finsupp.equivFunOnFinite.symm g
  have hz : (∀ s, Toric.SupportedIn (Toric.newtonPolytope f) m (z s)) ∧
      ∀ (I : Index F.EffectivePiece 0) (s : Set.powersetCard σ q),
        ((F.effectivePoleEquiv m q I.val ⟨x I, hx I⟩) s).val =
          algebraMap _ (RationalFunctions (R := R) (σ := σ)) (z s) := by
    constructor
    · intro s
      exact hsupport s
    · intro I s
      exact (heq s I I₀).trans (hg s).symm
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  apply Finsupp.ext
  intro s
  apply IsFractionRing.injective (AddMonoidAlgebra R (σ → ℤ))
    (RationalFunctions (R := R) (σ := σ))
  exact (hz'.2 I₀ s).symm.trans (hz.2 I₀ s)

end Projective.ToricChart.SmoothFan
