import PoleReduction.Projective.ConeHomogeneousCoefficients
import PoleReduction.Projective.CofactorExteriorBasis

/-! # Homogeneous coefficients of projective forms on the cone

The spaces below are spans of literal coordinate wedges with homogeneous
fraction coefficients. Global degree-q forms have coefficient weight -q.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial KaehlerDifferential

namespace Projective.DifferentialForms

open Hypersurface
variable (R : Type*) [CommRing R] {n d : ℕ}
variable (f : Coordinates R n) (hf : f.IsHomogeneous d)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Submodule.module

/-- Coordinate q-forms whose coefficients have the specified integer weight. -/
def coneHomogeneousForms (q : ℕ) (z : ℤ) :
    Submodule R (Forms R (Localization.Away f) q) :=
  Submodule.span R {w | ∃ a ∈ coneHomogeneousPiece R (d := d) f z,
    ∃ v : Fin q → Fin (n + 1),
      a • exteriorPower.ιMulti (Localization.Away f) q
        (localizedCoordinateBasis R (Localization.Away f) f ∘ v) = w}

/-- A displayed homogeneous coordinate wedge belongs to the form piece. -/
theorem coneHomogeneousForms_generator (q : ℕ) (z : ℤ)
    (a : Localization.Away f) (ha : a ∈ coneHomogeneousPiece R (d := d) f z)
    (v : Fin q → Fin (n + 1)) :
    a • exteriorPower.ιMulti (Localization.Away f) q
        (localizedCoordinateBasis R (Localization.Away f) f ∘ v) ∈
      coneHomogeneousForms R (d := d) f q z :=
  Submodule.subset_span ⟨a, ha, v, rfl⟩

include hf in
/-- Multiplying a homogeneous form by a homogeneous fraction adds coefficient weights. -/
theorem coneHomogeneousForms_smul (q : ℕ) {z t : ℤ}
    {a : Localization.Away f} (ha : a ∈ coneHomogeneousPiece R (d := d) f t)
    {w : Forms R (Localization.Away f) q}
    (hw : w ∈ coneHomogeneousForms R (d := d) f q z) :
    a • w ∈ coneHomogeneousForms R (d := d) f q (t + z) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨b, hb, v, rfl⟩ := hw
      rw [smul_smul]
      exact coneHomogeneousForms_generator R f q (t + z) _
        (coneHomogeneousPiece_mul R f hf ha hb) v
  | zero => simpa only [smul_zero] using Submodule.zero_mem _
  | add x y _ _ hx hy =>
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      change a • ((algebraMap R (Localization.Away f) c) • x) ∈ _
      rw [smul_comm a (algebraMap R (Localization.Away f) c)]
      exact Submodule.smul_mem _ c hx

include hf in
/-- Wedging with a one-form adds its coordinate coefficient weight. -/
theorem coneHomogeneousForms_wedgeLeft (q : ℕ) {z t : ℤ}
    (v : Ω[Localization.Away f⁄R])
    (hv : ∀ i, (localizedCoordinateBasis R (Localization.Away f) f).repr v i ∈
      coneHomogeneousPiece R (d := d) f t)
    {w : Forms R (Localization.Away f) q}
    (hw : w ∈ coneHomogeneousForms R (d := d) f q z) :
    wedgeLeft R (Localization.Away f) q v w ∈
      coneHomogeneousForms R (d := d) f (q + 1) (t + z) := by
  change wedgeLeftBase R (Localization.Away f) q v w ∈ _
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨a, ha, u, rfl⟩ := hw
      change wedgeLeft R (Localization.Away f) q v (a • _) ∈ _
      rw [← (localizedCoordinateBasis R (Localization.Away f) f).sum_repr v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul, mul_comm a]
      apply Submodule.sum_mem
      intro i _
      rw [wedgeLeft_coordinateWedge R (Localization.Away f) f]
      exact coneHomogeneousForms_generator R f (q + 1) (t + z) _
        (coneHomogeneousPiece_mul R f hf (hv i) ha) (Fin.cons i u)
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

include hf in
/-- Exact wedges of global functions have the expected negative coefficient weight. -/
theorem complementCone_exactWedge_homogeneous (q : ℕ)
    (t : Fin q → ComplementRing R n f) :
    exteriorPower.ιMulti (Localization.Away f) q
        (fun i => D R (Localization.Away f) (complementConeInclusion R f (t i))) ∈
      coneHomogeneousForms R (d := d) f q (-(q : ℤ)) := by
  induction q with
  | zero =>
      have h1 : (1 : Localization.Away f) ∈ coneHomogeneousPiece R (d := d) f 0 := by
        simpa only [map_one] using complementConeInclusion_mem R f hf 1
      have h := coneHomogeneousForms_generator R f 0 0 1 h1 (fun i => Fin.elim0 i)
      have ht : localizedCoordinateBasis R (Localization.Away f) f ∘
          (fun i : Fin 0 => Fin.elim0 i) =
          (fun i => D R (Localization.Away f) (complementConeInclusion R f (t i))) := by
        funext i
        exact Fin.elim0 i
      simpa only [Nat.cast_zero, neg_zero, one_smul, ht] using h
  | succ q ih =>
      have hv : ∀ i,
          (localizedCoordinateBasis R (Localization.Away f) f).repr
            (D R (Localization.Away f) (complementConeInclusion R f (t 0))) i ∈
              coneHomogeneousPiece R (d := d) f (-1) := by
        intro i
        exact coneHomogeneousPiece_partial R f hf (complementConeInclusion_mem R f hf (t 0)) i
      have h := coneHomogeneousForms_wedgeLeft R f hf q _ hv (ih (fun i => t i.succ))
      rw [wedgeLeft_ιMulti] at h
      have ht : Fin.cons
          (D R (Localization.Away f) (complementConeInclusion R f (t 0)))
          (fun i => D R (Localization.Away f) (complementConeInclusion R f (t i.succ))) =
            (fun i => D R (Localization.Away f) (complementConeInclusion R f (t i))) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [ht] at h
      simpa only [Nat.cast_add, Nat.cast_one, neg_add_rev] using h

include hf in
/-- Every actual global q-form has homogeneous cone coefficients of weight -q. -/
theorem complementConeForm_homogeneous (q : ℕ)
    (w : Forms R (ComplementRing R n f) q) :
    complementConeForm R f q w ∈ coneHomogeneousForms R (d := d) f q (-(q : ℤ)) := by
  have hw : w ∈ Submodule.span (ComplementRing R n f)
      (Set.range (fun t : Fin q → ComplementRing R n f =>
        exteriorPower.ιMulti (ComplementRing R n f) q
          (fun i => D R (ComplementRing R n f) (t i)))) := by
    rw [span_exactWedges R (ComplementRing R n f)]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      simp only [complementConeForm, formMapOfHom_exact_wedge]
      exact complementCone_exactWedge_homogeneous R f hf q t
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
      simp only [complementConeForm, formMapOfHom_smul] at hx ⊢
      simpa only [zero_add] using coneHomogeneousForms_smul R f hf q
        (complementConeInclusion_mem R f hf a) hx

include hf in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 250000 in
-- Homogeneous cone coefficients use nested scalar towers on actual exterior powers.
/-- The explicit Euler lift retains the required homogeneous coefficient weights. -/
theorem complementConeEulerLift_homogeneous (c : R) (q : ℕ)
    (w : Forms R (ComplementRing R n f) q) :
    complementConeEulerLift R f c q w ∈
      coneHomogeneousForms R (d := d) f (q + 1) (-((q + 1 : ℕ) : ℤ)) := by
  have hv : ∀ i,
      (localizedCoordinateBasis R (Localization.Away f) f).repr
        (D R (Localization.Away f)
          (algebraMap (Coordinates R n) (Localization.Away f) f)) i ∈
        coneHomogeneousPiece R (d := d) f ((d : ℤ) - 1) := by
    intro i
    change localizedPartial R (Localization.Away f) f i
      (algebraMap (Coordinates R n) (Localization.Away f) f) ∈ _
    rw [localizedPartial_polynomial]
    exact coneHomogeneousPiece_polynomial R f hf _ _
      (pderiv_weighted_homogeneous R (Koszul.homogeneous_int_of_nat hf) i)
  have ha : algebraMap R (Localization.Away f) c *
      IsLocalization.Away.invSelf (S := Localization.Away f) f ∈
      coneHomogeneousPiece R (d := d) f (-(d : ℤ)) := by
    simpa only [zero_add] using coneHomogeneousPiece_mul R f hf
      (coneHomogeneousPiece_algebraMap R f hf c) (coneHomogeneousPiece_invSelf R f hf)
  have hw := complementConeForm_homogeneous R f hf q w
  have hvw := coneHomogeneousForms_wedgeLeft R f hf q
    (z := -(q : ℤ)) (t := (d : ℤ) - 1) _ hv hw
  have h := coneHomogeneousForms_smul R f hf (q + 1)
    (z := (d : ℤ) - 1 + -(q : ℤ)) (t := -(d : ℤ)) ha hvw
  have hz : -(d : ℤ) + ((d : ℤ) - 1 + -(q : ℤ)) = -((q + 1 : ℕ) : ℤ) := by omega
  have hmem := (congrArg (fun z : ℤ => coneHomogeneousForms R (d := d) f (q + 1) z) hz).le h
  exact hmem

/-- Taking any actual exterior-basis coefficient preserves the homogeneous weight. -/
theorem coneHomogeneousForms_coefficient (q : ℕ) (z : ℤ)
    {w : Forms R (Localization.Away f) q}
    (hw : w ∈ coneHomogeneousForms R (d := d) f q z)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    ((localizedCoordinateBasis R (Localization.Away f) f).exteriorPower q).repr w s ∈
      coneHomogeneousPiece R (d := d) f z := by
  classical
  let b := localizedCoordinateBasis R (Localization.Away f) f
  let P := coneHomogeneousPiece R (d := d) f z
  change (b.exteriorPower q).repr w s ∈ P
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨a, ha, v, rfl⟩ := hw
      by_cases hv : Function.Injective v
      · have hc : (Finset.image v Finset.univ).card = q :=
          (Finset.card_image_of_injective Finset.univ hv).trans (Finset.card_fin q)
        let t : Set.powersetCard (Fin (n + 1)) q := ⟨Finset.image v Finset.univ, hc⟩
        let e : Equiv.Perm (Fin q) :=
          (Finset.orderIsoOfFin (Finset.image v Finset.univ) hc).toEquiv.trans
            ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
        have ht : exteriorPower.ιMulti (Localization.Away f) q ((b ∘ v) ∘ e) =
            b.exteriorPower q t := by
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_assoc]
          congr 1
          ext i
          simp [e, t, Equiv.apply_ofInjective_symm]
          rfl
        have he := (exteriorPower.ιMulti (Localization.Away f) q).map_congr_perm (b ∘ v) e
        rw [ht] at he
        change (b.exteriorPower q).repr (a • exteriorPower.ιMulti _ q (b ∘ v)) s ∈ P
        rw [he, smul_comm a (Equiv.Perm.sign e), map_zsmul_unit, map_smul,
          Module.Basis.repr_self]
        change ((Equiv.Perm.sign e : ℤ) • (a * (Finsupp.single t 1) s)) ∈ P
        by_cases hts : t = s
        · simp only [Finsupp.single_apply, hts, ite_true, mul_one]
          exact P.toAddSubgroup.zsmul_mem ha _
        · simp only [Finsupp.single_apply, hts, ite_false, mul_zero]
          exact P.toAddSubgroup.zsmul_mem (P.zero_mem) _
      · have hz : exteriorPower.ιMulti (Localization.Away f) q (b ∘ v) = 0 :=
          AlternatingMap.map_eq_zero_of_not_injective _ _
            (fun h => hv (Function.Injective.of_comp h))
        change (b.exteriorPower q).repr (a • exteriorPower.ιMulti _ q (b ∘ v)) s ∈ P
        simp only [hz, smul_zero, map_zero, Finsupp.zero_apply]
        exact P.zero_mem
  | zero => simpa only [map_zero, Finsupp.zero_apply] using P.zero_mem
  | add x y _ _ hx hy =>
      simp only [map_add, Finsupp.add_apply]
      exact P.add_mem hx hy
  | smul a x _ hx =>
      change (b.exteriorPower q).repr ((algebraMap R (Localization.Away f) a) • x) s ∈ P
      simp only [map_smul, Finsupp.smul_apply]
      simpa only [Algebra.smul_def, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
        using P.smul_mem a hx

end Projective.DifferentialForms
