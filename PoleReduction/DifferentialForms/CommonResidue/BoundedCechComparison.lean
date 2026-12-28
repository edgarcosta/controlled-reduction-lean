import PoleReduction.DifferentialForms.CommonResidue.SheafBoundedDescent
import PoleReduction.DifferentialForms.SheafCechComparison

/-! # Comparison of the recursive and categorical Cech totals -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Projective.CommonResidue Projective.CommonResidue.CechTotal

namespace Projective.GeometricCohomology.OrderedSections

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  {I : Type} [Fintype I] [LinearOrder I]
  (U : FinOpenCover T I) (C : RSheafComplex R T)

private def toCech (a q n : Nat) (h : a + q = n) :
    Total (complexCoefficients U C) a q →ₗ[R] (cech U C).X n :=
  match q with
  | 0 => (cechInject U C a 0 n h).hom
  | q + 1 => (cechInject U C a (q + 1) n h).hom.coprod
      (toCech (a + 1) q n (by omega))

private theorem toCech_zero (a n : Nat) (h : a + 0 = n)
    (x : Total (complexCoefficients U C) a 0) :
    toCech U C a 0 n h x = cechInject U C a 0 n h x := rfl

private theorem toCech_succ (a q n : Nat) (h : a + (q + 1) = n)
    (x : Total (complexCoefficients U C) a (q + 1)) :
    toCech U C a (q + 1) n h x =
      cechInject U C a (q + 1) n h x.1 + toCech U C (a + 1) q n (by omega) x.2 := rfl

private theorem toCech_head (a q n : Nat) (h : a + q = n)
    (x : Cochain (complexCoefficients U C) a q) :
    toCech U C a q n h (head R (complexCoefficients U C) a q x) =
      cechInject U C a q n h x := by
  cases q with
  | zero => rfl
  | succ q => rw [head_succ, toCech_succ, Prod.fst, Prod.snd, map_zero, add_zero]

private theorem toCech_projection_below (a q n i j : Nat) (h : a + q = n) (hi : i < a)
    (x : Total (complexCoefficients U C) a q) :
    Godement.totalProjection (cechBicomplex U C) i j n (toCech U C a q n h x) = 0 := by
  have hzero {r t : Nat} (he : r + t = n) (hir : i < r)
      (y : Cochain (complexCoefficients U C) r t) :
      Godement.totalProjection (cechBicomplex U C) i j n (cechInject U C r t n he y) = 0 := by
    have hh := Godement.totalProjection_ne (cechBicomplex U C) r t i j n he
      (fun hp => (Nat.ne_of_lt hir) hp.1.symm)
    exact ConcreteCategory.congr_hom hh y
  induction q generalizing a with
  | zero => rw [toCech_zero, hzero h hi]
  | succ q ih =>
    rw [toCech_succ, map_add, hzero h hi, ih (a + 1) (by omega) (by omega), add_zero]

private theorem toCech_injective (a q n : Nat) (h : a + q = n) :
    Function.Injective (toCech U C a q n h) := by
  have hproj (a q : Nat) (h : a + q = n) (x : Cochain (complexCoefficients U C) a q) :
      Godement.totalProjection (cechBicomplex U C) a q n (cechInject U C a q n h x) = x :=
    ConcreteCategory.congr_hom (Godement.totalProjection_same (cechBicomplex U C) a q n h) x
  induction q generalizing a with
  | zero =>
    intro x y hxy
    simpa only [toCech_zero, hproj] using
      congrArg (Godement.totalProjection (cechBicomplex U C) a 0 n) hxy
  | succ q ih =>
    intro x y hxy
    have hh := congrArg (Godement.totalProjection (cechBicomplex U C) a (q + 1) n) hxy
    simp only [toCech_succ, map_add, hproj,
      toCech_projection_below U C (a + 1) q n a (q + 1) (by omega) (Nat.lt_succ_self a),
      add_zero] at hh
    rw [toCech_succ, toCech_succ, hh, add_right_inj] at hxy
    exact Prod.ext hh (ih (a + 1) (by omega) hxy)

private theorem cechInject_mem_range (a q n i j : Nat) (h : a + q = n)
    (hij : i + j = n) (hai : a ≤ i) (x : Cochain (complexCoefficients U C) i j) :
    cechInject U C i j n hij x ∈ LinearMap.range (toCech U C a q n h) := by
  induction q generalizing a with
  | zero =>
    have hi : i = a := by omega
    have hj : j = 0 := by omega
    subst i j
    exact ⟨x, rfl⟩
  | succ q ih =>
    by_cases hi : i = a
    · have hj : j = q + 1 := by omega
      subst i j
      exact ⟨_, toCech_head U C a (q + 1) n h x⟩
    · obtain ⟨y, hy⟩ := ih (a + 1) (by omega) (by omega)
      refine ⟨(0, y), ?_⟩
      rw [toCech_succ, Prod.fst, Prod.snd, map_zero, zero_add, hy]

private theorem toCech_surjective (n : Nat) : Function.Surjective (toCech U C 0 n n (by simp)) := by
  let P := LinearMap.range (toCech U C 0 n n (by simp))
  let π : (cech U C).X n ⟶ ModuleCat.of R P := (cechBicomplex U C).totalDesc
    (fun i j h => ModuleCat.ofHom ((cechInject U C i j n h).hom.codRestrict P
      (cechInject_mem_range U C 0 n n i j (by simp) h (Nat.zero_le i))))
  have hπ : π ≫ ModuleCat.ofHom P.subtype = 𝟙 _ := by
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    dsimp only [π]
    rw [HomologicalComplex₂.ι_totalDesc_assoc]
    exact (ModuleCat.hom_ext rfl).trans (Category.comp_id _).symm
  intro z
  have hz : (π z : (cech U C).X n) = z := ConcreteCategory.congr_hom hπ z
  exact hz ▸ (π z).property

private theorem cechInject_diff (a q n : Nat) (h : a + q = n)
    (x : Cochain (complexCoefficients U C) a q) :
    (cech U C).d n (n + 1) (cechInject U C a q n h x) =
      cechInject U C (a + 1) q (n + 1) (by omega) (OrderedSections.delta U (C.X q) a x) +
      (-1 : R) ^ a • cechInject U C a (q + 1) (n + 1) (by omega)
        (derivative R (complexCoefficients U C) (complexDerivative U C) a q x) := by
  have hd : ((cechBicomplex U C).d a (a + 1)).f q = OrderedSections.delta U (C.X q) a := by
    dsimp only [cechBicomplex, HomologicalComplex₂.flip, Functor.mapHomologicalComplex,
      OrderedSections.complexFunctor, OrderedSections.complex, CochainComplex.of]
    erw [CochainComplex.of_d]
  have hv : ((cechBicomplex U C).X a).d q (q + 1) = OrderedSections.map U (C.d q (q + 1)) a := rfl
  have hh := cechTotal_d_ι U C a q n h x
  erw [hd, hv] at hh
  exact hh

private theorem toCech_diff (a q n : Nat) (h : a + q = n)
    (x : Total (complexCoefficients U C) a q) :
    toCech U C a (q + 1) (n + 1) (by omega) (totalDifferential U C a q x) =
      (cech U C).d n (n + 1) (toCech U C a q n h x) := by
  induction q generalizing a with
  | zero =>
    change Cochain (complexCoefficients U C) a 0 at x
    rw [totalDifferential, differential_zero, toCech_succ, toCech_zero U C (a + 1),
      toCech_zero U C a, cechInject_diff U C a 0 n h]
    change cechInject U C a 1 (n + 1) _
        ((-1 : R) ^ a • derivative R (complexCoefficients U C) (complexDerivative U C) a 0 x) +
      cechInject U C (a + 1) 0 (n + 1) _ (OrderedSections.delta U (C.X 0) a x) = _
    rw [map_smul]
    exact add_comm _ _
  | succ q ih =>
    rw [totalDifferential, differential_succ, toCech_succ U C a (q + 1), Prod.fst, Prod.snd,
      map_add, toCech_head, ih (a + 1) (by omega) x.2, toCech_succ U C a q n h,
      map_add, cechInject_diff U C a (q + 1) n h, map_smul]
    let u : (cech U C).X (n + 1) :=
      cechInject U C (a + 1) (q + 1) (n + 1) (by omega)
        (OrderedSections.delta U (C.X (q + 1)) a x.1)
    let v : (cech U C).X (n + 1) :=
      (cech U C).d n (n + 1) (toCech U C (a + 1) q n (by omega) x.2)
    let w : (cech U C).X (n + 1) :=
      (-1 : R) ^ a • cechInject U C a (q + 1 + 1) (n + 1) (by omega)
        (derivative R (complexCoefficients U C) (complexDerivative U C) a (q + 1) x.1)
    change w + (u + v) = (u + w) + v
    rw [← add_assoc, add_comm w u]

/-- The recursive Cech diagonal is the same total complex as the categorical Cech construction. -/
def totalCechIso (n : Nat) : Total (complexCoefficients U C) 0 n ≃ₗ[R] (cech U C).X n :=
  LinearEquiv.ofBijective (toCech U C 0 n n (by simp))
    ⟨toCech_injective U C 0 n n (by simp), toCech_surjective U C n⟩

/-- The comparison intertwines the total differentials. -/
theorem totalCechIso_d (n : Nat) (x : Total (complexCoefficients U C) 0 n) :
    totalCechIso U C (n + 1) (totalDifferential U C 0 n x) =
      (cech U C).d n (n + 1) (totalCechIso U C n x) :=
  toCech_diff U C 0 n n (by simp) x

/-- A head cochain maps to the bidegree with Cech degree zero. -/
theorem totalCechIso_head (n : Nat) (x : Cochain (complexCoefficients U C) 0 n) :
    totalCechIso U C n (head R (complexCoefficients U C) 0 n x) =
      cechInject U C 0 n n (by simp) x :=
  toCech_head U C 0 n n (by simp) x

/-- A cocycle in the Cech total differs from a global section by a total boundary. -/
theorem exists_global_representative_in_cech (hU : AcyclicOn U C) (q : Nat)
    (hC : ∀ i < q + 1, ∀ a > 0, Subsingleton (SheafH (C.X i) a))
    (z : (cech U C).X (q + 1)) (hz : (cech U C).d (q + 1) (q + 2) z = 0) :
    ∃ eta : sections (C.X (q + 1)) ⊤, ∃ nu : (cech U C).X q,
      z = cechInject U C 0 (q + 1) (q + 1) (by simp) (augment U (C.X (q + 1)) eta) +
        (cech U C).d q (q + 1) nu := by
  obtain ⟨x, rfl⟩ := (totalCechIso U C (q + 1)).surjective z
  have hx : totalDifferential U C 0 (q + 1) x = 0 := by
    apply (totalCechIso U C (q + 2)).injective
    rw [totalCechIso_d, hz, map_zero]
  obtain ⟨eta, nu, h⟩ := exists_global_representative U C hU q hC x hx
  have he := congrArg (totalCechIso U C (q + 1)) h
  rw [map_add, totalCechIso_head, totalCechIso_d] at he
  exact ⟨eta, totalCechIso U C q nu, he⟩

end Projective.GeometricCohomology.OrderedSections

namespace Projective.GeometricCohomology

variable {R : Type} [CommRing R] {Y : Scheme.{0}}
  {I : Type} [Fintype I] [LinearOrder I]

/-- If a global form on an affine scheme has zero Cech de Rham class, it has a global primitive. -/
theorem affine_deRham_exists_global_primitive_of_class_zero [IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of R)) (U : FinOpenCover (TopCat.of Y) I)
    (hU : ∀ a (J : FiniteOrderedCech.Index I a), IsAffineOpen (inter U J))
    (q : Nat) (w : SecR pY (omega pY (q + 1)) ⊤) (z : (cech U (deRham pY)).cycles (q + 1))
    (hz : (cech U (deRham pY)).iCycles (q + 1) z =
      cechInject U (deRham pY) 0 (q + 1) (q + 1) (by simp)
        (OrderedSections.augment U ((deRham pY).X (q + 1)) w))
    (hclass : (cechComparison U (deRham pY) (deRham_acyclicOn_affine pY U hU) (q + 1)).hom
      ((cech U (deRham pY)).homologyπ (q + 1) z) = 0) :
    ∃ xi : SecR pY (omega pY q) ⊤, ((omegaDifferential pY q).hom.app (op ⊤)) xi = w := by
  let C := cech U (deRham pY)
  have hπ : C.homologyπ (q + 1) z = 0 := by
    let comparison := cechComparison U (deRham pY) (deRham_acyclicOn_affine pY U hU) (q + 1)
    apply comparison.toLinearEquiv.injective
    exact hclass.trans (map_zero _).symm
  have hzero : C.pOpcycles (q + 1) (C.iCycles (q + 1) z) = 0 := by
    have h := ConcreteCategory.congr_hom (C.homology_π_ι (q + 1)) z
    change C.homologyι (q + 1) (C.homologyπ (q + 1) z) =
      C.pOpcycles (q + 1) (C.iCycles (q + 1) z) at h
    rw [hπ, map_zero] at h
    exact h.symm
  let S := C.sc' q (q + 1) (q + 2)
  let e := C.opcyclesIsoSc' q (q + 1) (q + 2) (by simp) (by simp)
  have hS := ConcreteCategory.congr_hom
    (C.pOpcycles_opcyclesIsoSc'_hom q (q + 1) (q + 2) (by simp) (by simp))
    (C.iCycles (q + 1) z)
  change e.hom (C.pOpcycles (q + 1) (C.iCycles (q + 1) z)) =
    S.pOpcycles (C.iCycles (q + 1) z) at hS
  rw [hzero, map_zero] at hS
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_pOpcycles_eq_zero_iff S _).mp hS.symm
  change C.d q (q + 1) y = C.iCycles (q + 1) z at hy
  obtain ⟨tau, htau⟩ := (OrderedSections.totalCechIso U (deRham pY) q).surjective y
  apply affine_deRham_exists_global_primitive pY U hU q w tau
  apply (OrderedSections.totalCechIso U (deRham pY) (q + 1)).injective
  rw [OrderedSections.totalCechIso_d, htau, OrderedSections.totalCechIso_head]
  exact hy.trans hz

end Projective.GeometricCohomology
