import PoleReduction.Projective.StandardIntersectionZeroWeightImage
import PoleReduction.Projective.FiniteOrderedCechWeightContraction

/-!
# Cech acyclicity of supported constant logarithmic exterior coefficients

This is the middle term of the actual zero-weight Euler sequence. Project
onto each literal logarithmic exterior basis subset. A chart outside that
subset supplies a signed insertion primitive that keeps the indicated
support and integral constant coefficients.
-/

noncomputable section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Projective.Hypersurface

open DifferentialForms
universe u
variable (R : Type u) [CommRing R] (n : Nat)
attribute [local instance 100] formsScalarModule formsScalarTower formsTower
attribute [local instance 2000] Submodule.module

local notation "L" => CHK.LaurentRing (ι := Fin (n + 1)) R

/-- Retain one literal logarithmic exterior coefficient. -/
def standardLaurentExteriorProjection (q : Nat) (s : Set.powersetCard (Fin (n + 1)) q) :
    Forms R L q →ₗ[R] Forms R L q where
  toFun w := (standardLaurentExteriorBasis R n q).repr w s •
    standardLaurentExteriorBasis R n q s
  map_add' w v := by simp only [map_add, Finsupp.add_apply, add_smul]
  map_smul' r w := by
    change (standardLaurentExteriorBasis R n q).repr
      ((algebraMap R L r) • w) s • standardLaurentExteriorBasis R n q s =
        (algebraMap R L r) • ((standardLaurentExteriorBasis R n q).repr w s •
          standardLaurentExteriorBasis R n q s)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]

@[simp]
theorem standardLaurentExteriorProjection_apply (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) (w : Forms R L q) :
    standardLaurentExteriorProjection R n q s w =
      (standardLaurentExteriorBasis R n q).repr w s • standardLaurentExteriorBasis R n q s := rfl

/-- Projection changes no other actual exterior coefficient. -/
theorem standardLaurentExteriorProjection_repr (q : Nat)
    (s t : Set.powersetCard (Fin (n + 1)) q) (w : Forms R L q) :
    (standardLaurentExteriorBasis R n q).repr
        (standardLaurentExteriorProjection R n q s w) t =
      if s = t then (standardLaurentExteriorBasis R n q).repr w s else 0 := by
  classical
  simp only [standardLaurentExteriorProjection_apply, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Each logarithmic basis wedge has literal Laurent weight zero. -/
theorem standardLaurentExteriorBasis_mem_weight_zero (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) :
    standardLaurentExteriorBasis R n q s ∈ standardLaurentFormWeight R n q 0 := by
  classical
  refine ⟨standardLaurentExteriorBasis R n q s, ?_⟩
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro t
  rw [standardLaurentFormWeightProjection_repr]
  by_cases h : s = t
  · subst t
    simp [standardLaurentWeightProjection_apply, AddMonoidAlgebra.one_def]
  · simp [h]

/-- Exterior-coordinate projection preserves the original integral constant weights. -/
theorem standardLaurentExteriorProjection_mem_weight_zero (q : Nat)
    (s : Set.powersetCard (Fin (n + 1)) q) (w : Forms R L q)
    (hw : w ∈ standardLaurentFormWeight R n q 0) :
    standardLaurentExteriorProjection R n q s w ∈ standardLaurentFormWeight R n q 0 := by
  rw [standardLaurentExteriorProjection_apply,
    standardLaurentFormWeight_zero_coefficient R n q hw s]
  exact Submodule.smul_mem _ _ (standardLaurentExteriorBasis_mem_weight_zero R n q s)

/-- Exterior-coordinate projection preserves literal support on an intersection. -/
theorem standardLaurentExteriorProjection_mem_supported
    (I : Finset (Fin (n + 1))) (q : Nat) (s : Set.powersetCard (Fin (n + 1)) q)
    (w : Forms R L q) (hw : w ∈ standardLaurentExteriorSupported R n I q) :
    standardLaurentExteriorProjection R n q s w ∈ standardLaurentExteriorSupported R n I q := by
  classical
  intro t ht
  rw [standardLaurentExteriorProjection_repr]
  split_ifs with he
  · subst t; exact hw s ht
  · rfl

/-- A projected wedge cannot use a newly inserted chart outside its exterior subset. -/
theorem standardLaurentExteriorProjection_mem_supported_erase
    (I : Finset (Fin (n + 1))) (q : Nat) (s : Set.powersetCard (Fin (n + 1)) q)
    (j : Fin (n + 1)) (hjs : j ∉ s.val) (w : Forms R L q)
    (hw : w ∈ standardLaurentExteriorSupported R n (Insert.insert j I) q) :
    standardLaurentExteriorProjection R n q s w ∈ standardLaurentExteriorSupported R n I q := by
  classical
  intro t ht
  rw [standardLaurentExteriorProjection_repr]
  split_ifs with he
  · subst t
    apply hw s
    intro hs
    apply ht
    intro i hi
    rcases Finset.mem_insert.mp (hs hi) with hij | hiI
    · subst i; exact (hjs hi).elim
    · exact hiI
  · rfl

/-- Every exterior subset of size at most the projective dimension omits a chart. -/
theorem standardExteriorSubset_exists_notMem (q : Nat) (hq : q ≤ n)
    (s : Set.powersetCard (Fin (n + 1)) q) : ∃ j : Fin (n + 1), j ∉ s.val := by
  classical
  by_contra h
  push Not at h
  have hs : s.val = Finset.univ := Finset.eq_univ_of_forall h
  have hc : s.val.card = q := s.property
  rw [hs, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- The actual zero-weight supported middle modules and their literal inclusions. -/
def standardLaurentSupportedRestriction (q : Nat)
    {I J : StandardIntersectionIndex n} (hIJ : I.val ⊆ J.val) :
    ↥(standardLaurentFormWeight R n q 0 ⊓ standardLaurentExteriorSupported R n I.val q) →ₗ[R]
      ↥(standardLaurentFormWeight R n q 0 ⊓ standardLaurentExteriorSupported R n J.val q) :=
  Submodule.inclusion (by
    intro w hw
    exact ⟨hw.1, fun s hs => hw.2 s (fun h => hs (h.trans hIJ))⟩)

/-- Actual supported zero-weight Cech cochains. -/
abbrev StandardLaurentSupportedCechForms (a q : Nat) :=
  FiniteOrderedCech.Cochains
    (fun I : StandardIntersectionIndex n =>
      ↥(standardLaurentFormWeight R n q 0 ⊓ standardLaurentExteriorSupported R n I.val q)) a

/-- Their alternating differential is the existing ordered Cech differential. -/
def standardLaurentSupportedCechDelta (a q : Nat) :
    StandardLaurentSupportedCechForms R n a q →ₗ[R]
      StandardLaurentSupportedCechForms R n (a + 1) q :=
  FiniteOrderedCech.delta R _ (fun hIJ => standardLaurentSupportedRestriction R n q hIJ) a

/-- Positive Cech degrees of the supported zero-weight Euler middle term are integrally exact. -/
theorem standardLaurentSupportedCech_exact (q : Nat) (hq : q ≤ n) (a : Nat)
    (x : StandardLaurentSupportedCechForms R n (a + 1) q)
    (hx : standardLaurentSupportedCechDelta R n (a + 1) q x = 0) :
    ∃ y : StandardLaurentSupportedCechForms R n a q,
      standardLaurentSupportedCechDelta R n a q y = x := by
  classical
  choose j hj using standardExteriorSubset_exists_notMem n q hq
  apply FiniteOrderedCech.exists_primitive_of_finite_projected_extensions R (Forms R L q)
    (fun I : StandardIntersectionIndex n =>
      ↥(standardLaurentFormWeight R n q 0 ⊓ standardLaurentExteriorSupported R n I.val q))
    (fun hIJ => standardLaurentSupportedRestriction R n q hIJ)
    (fun I => (standardLaurentFormWeight R n q 0 ⊓
      standardLaurentExteriorSupported R n I.val q).subtype)
    (fun _ _ => rfl) (fun _ => Subtype.val_injective)
    (Set.powersetCard (Fin (n + 1)) q)
    (standardLaurentExteriorProjection R n q) j a x hx
  · intro s I
    exact ⟨⟨_, standardLaurentExteriorProjection_mem_weight_zero R n q s _ (x I).property.1,
      standardLaurentExteriorProjection_mem_supported R n I.val.val q s _ (x I).property.2⟩,
      rfl⟩
  · intro s I hjI
    exact ⟨⟨_, standardLaurentExteriorProjection_mem_weight_zero R n q s _
      (x (I.insert (j s) hjI)).property.1,
      standardLaurentExteriorProjection_mem_supported_erase R n I.val.val q s (j s) (hj s) _
        (x (I.insert (j s) hjI)).property.2⟩, rfl⟩
  · intro I
    exact (standardLaurentExteriorBasis R n q).sum_repr (x I).val

/-- A compatible positive-degree supported constant exterior family is zero. -/
theorem standardLaurentSupportedCech_zero_closed_eq_zero
    (q : Nat) (hq : 1 ≤ q) (hqn : q ≤ n)
    (x : StandardLaurentSupportedCechForms R n 0 q)
    (hx : standardLaurentSupportedCechDelta R n 0 q x = 0) : x = 0 := by
  classical
  have hcompare (i j : Fin (n + 1)) :
      (x (FiniteOrderedCech.Index.singleton i)).val =
        (x (FiniteOrderedCech.Index.singleton j)).val := by
    by_cases hij : i = j
    · subst j; rfl
    rcases lt_or_gt_of_ne hij with hij | hji
    · have h := congrFun hx (FiniteOrderedCech.Index.pair i j hij)
      change FiniteOrderedCech.delta R _
        (fun hIJ => standardLaurentSupportedRestriction R n q hIJ) 0 x
          (FiniteOrderedCech.Index.pair i j hij) = 0 at h
      rw [FiniteOrderedCech.delta_zero_pair] at h
      exact (congrArg Subtype.val (sub_eq_zero.mp h)).symm
    · have h := congrFun hx (FiniteOrderedCech.Index.pair j i hji)
      change FiniteOrderedCech.delta R _
        (fun hIJ => standardLaurentSupportedRestriction R n q hIJ) 0 x
          (FiniteOrderedCech.Index.pair j i hji) = 0 at h
      rw [FiniteOrderedCech.delta_zero_pair] at h
      exact congrArg Subtype.val (sub_eq_zero.mp h)
  funext I
  apply Subtype.ext
  apply (standardLaurentExteriorBasis R n q).repr.injective
  apply Finsupp.ext
  intro s
  obtain ⟨i, hi⟩ := I.val.property
  have hI : I = FiniteOrderedCech.Index.singleton i :=
    FiniteOrderedCech.Index.eq_singleton_of_mem I i hi
  obtain ⟨j, hj⟩ := standardExteriorSubset_exists_notMem n q hqn s
  have hs : ¬s.val ⊆ ({j} : Finset (Fin (n + 1))) := by
    intro hs
    have hn : s.val.Nonempty := Finset.card_pos.mp (by
      have hc : s.val.card = q := s.property
      omega)
    obtain ⟨k, hk⟩ := hn
    have hkj : k = j := Finset.mem_singleton.mp (hs hk)
    exact hj (hkj ▸ hk)
  rw [hI, hcompare i j]
  exact ((x (FiniteOrderedCech.Index.singleton j)).property.2 s hs).trans (by simp)

end Projective.Hypersurface
