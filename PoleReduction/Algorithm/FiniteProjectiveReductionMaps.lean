import PoleReduction.Algorithm.CheckedProjectiveSplittings
import PoleReduction.DifferentialForms.ControlledRemark116

/-!
# Finite controlled reduction matrices

Use the computed generator coefficients in the controlled differential relation.
The matrices use the ordered ambient monomials. On the restricted polynomial
domain, zero exponents at missing coordinates preserve that domain.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency true

namespace Projective.VerifiedAlgorithm

open MvPolynomial Koszul DifferentialForms DifferentialForms.Remark116
open scoped BigOperators

variable {R : Type*} [CommRing R] {n d D : Nat}
attribute [local instance 2000] Submodule.module
attribute [local instance] baseChangeModuleCatModule baseChangeModuleCatTower

/-- Divide the shifted numerator by the prescribed coordinate product. -/
def controlledSeedMap (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat)
    (hv : v.degree = d) (hD : D + T.card = baseDegree n d + d) :
    coefficientSpace R (Fin (n + 2)) (baseDegree n d : Int) →ₗ[R]
      coefficientSpace R (Fin (n + 2)) (D : Int) where
  toFun g := ⟨divMonomial (monomial v 1 * g.val) (controlledShift T), by
    have hm : (monomial v (1 : R)).IsWeightedHomogeneous (1 : Fin (n + 2) → Int)
        (d : Int) := by
      rw [← hv, ← weight_one_int]
      exact isWeightedHomogeneous_monomial _ _ _ rfl
    have hh := hm.mul g.property
    intro b hb
    have he := hh (show (monomial v (1 : R) * g.val).coeff
      (controlledShift T + b) ≠ 0 from hb)
    rw [map_add, weight_one_int, controlledShift_degree] at he
    have hDz : (D : Int) + T.card = (baseDegree n d : Int) + d := by exact_mod_cast hD
    omega⟩
  map_add' g h := by
    apply Subtype.ext
    simp [mul_add, add_divMonomial]
  map_smul' r g := by
    apply Subtype.ext
    ext b
    simp

/-- Apply the controlled formula to the displayed generator coefficient maps. -/
def controlledCoefficientMap (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat)
    (hv : v.degree = d) (hD : D + T.card = baseDegree n d + d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T) D)
    (c : Fin (n + 2) → R) :
    coefficientSpace R (Fin (n + 2)) (baseDegree n d : Int) →ₗ[R]
      MvPolynomial (Fin (n + 2)) R :=
  ∑ i, (LinearMap.mulRight R
      (monomial (controlledShift (if i ∈ T then T.erase i else T)) 1) ∘ₗ
    ((if i ∈ T then c i else c i + 1) • LinearMap.id +
      LinearMap.mulLeft R (X i) ∘ₗ (pderiv i).toLinearMap)) ∘ₗ
    (coefficientSpace R (Fin (n + 2))
      ((D : Int) - (controlledGeneratorDegree d T i : Int))).subtype ∘ₗ
      s.2 i ∘ₗ controlledSeedMap T v hv hD

/-- The ordered coefficient matrix of the controlled numerator formula. -/
def controlledCoefficientMatrix (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat)
    (hv : v.degree = d) (hD : D + T.card = baseDegree n d + d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T) D)
    (c : Fin (n + 2) → R) :
    Matrix (Fin (homogeneousMonomials (n + 1) (baseDegree n d)).length)
      (Fin (homogeneousMonomials (n + 1) (baseDegree n d)).length) R :=
  fun i j => (controlledCoefficientMap T v hv hD s c
    (homogeneousSynthesis R (n + 1) (baseDegree n d) (Pi.single j 1))).coeff
      (homogeneousMonomialIndex (n + 1) (baseDegree n d) i).val

theorem controlledCoefficientMatrix_apply (T : Finset (Fin (n + 2)))
    (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T) D)
    (c : Fin (n + 2) → R)
    (a : Fin (homogeneousMonomials (n + 1) (baseDegree n d)).length → R) :
    (controlledCoefficientMatrix T v hv hD s c).mulVec a =
      fun i => (controlledCoefficientMap T v hv hD s c
        (homogeneousSynthesis R (n + 1) (baseDegree n d) a)).coeff
          (homogeneousMonomialIndex (n + 1) (baseDegree n d) i).val := by
  classical
  ext i
  simp [controlledCoefficientMatrix, Matrix.mulVec, dotProduct, homogeneousSynthesis,
    Pi.single_apply, map_sum, mul_comm]

theorem controlledSeedMap_map {S : Type*} [CommRing S] (φ : R →+* S)
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d)
    (g : coefficientSpace R (Fin (n + 2)) (baseDegree n d : Int)) :
    controlledSeedMap T v hv hD (mapHomogeneous φ _ g) =
      mapHomogeneous φ _ (controlledSeedMap T v hv hD g) := by
  apply Subtype.ext
  ext b
  change (divMonomial (monomial v 1 * map φ g.val) _).coeff b =
    (map φ (divMonomial (monomial v 1 * g.val) _)).coeff b
  rw [coeff_divMonomial, coeff_map, coeff_divMonomial]
  rw [← coeff_map]
  simp only [map_mul, MvPolynomial.map_monomial, map_one]

theorem controlledCoefficientMap_map {S : Type*} [CommRing S] (φ : R →+* S)
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T) D)
    (t : PolynomialSplittingMaps S (n + 1) (controlledGeneratorDegree d T) D)
    (hst : ∀ b i, (t.2 i (mapHomogeneous φ _ b)).val = map φ (s.2 i b).val)
    (c : Fin (n + 2) → R)
    (g : coefficientSpace R (Fin (n + 2)) (baseDegree n d : Int)) :
    controlledCoefficientMap T v hv hD t (fun i => φ (c i)) (mapHomogeneous φ _ g) =
      map φ (controlledCoefficientMap T v hv hD s c g) := by
  classical
  simp only [controlledCoefficientMap, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Submodule.subtype_apply, controlledSeedMap_map, hst, smul_eq_C_mul,
    map_sum, map_mul, map_add, MvPolynomial.map_C,
    MvPolynomial.map_monomial, map_one, pderiv_map, MvPolynomial.map_X]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp only [map_add, map_one]

theorem controlledCoefficientMatrix_map {S : Type*} [CommRing S] (φ : R →+* S)
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d)
    (s : PolynomialSplittingMaps R (n + 1) (controlledGeneratorDegree d T) D)
    (t : PolynomialSplittingMaps S (n + 1) (controlledGeneratorDegree d T) D)
    (hst : ∀ b i, (t.2 i (mapHomogeneous φ _ b)).val = map φ (s.2 i b).val)
    (c : Fin (n + 2) → R) :
    controlledCoefficientMatrix T v hv hD t (fun i => φ (c i)) =
      (controlledCoefficientMatrix T v hv hD s c).map φ := by
  classical
  ext i j
  have hb : homogeneousSynthesis S (n + 1) (baseDegree n d) (Pi.single j 1) =
      mapHomogeneous φ _ (homogeneousSynthesis R (n + 1) (baseDegree n d)
        (Pi.single j 1)) := by
    apply Subtype.ext
    change _ = map φ _
    rw [← homogeneousSynthesis_map]
    have hs : (fun k => φ ((Pi.single j (1 : R) :
        Fin (homogeneousMonomials (n + 1) (baseDegree n d)).length → R) k)) =
          Pi.single j (1 : S) := by
      ext k
      by_cases h : k = j <;> simp [h]
    rw [hs]
  simp only [controlledCoefficientMatrix, Matrix.map_apply, hb,
    controlledCoefficientMap_map φ T v hv hD s t hst, coeff_map]

variable (C : CoefficientInput)

/-- The exact matrix uses the computed integral splitting at the seed degree. -/
def exactProjectiveReductionMap
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d) (u : Fin (n + 2) →₀ Nat) :=
  controlledCoefficientMatrix T v hv hD
    (computedProjectiveSplittings C (controlledGenerator f T)
      (controlledGeneratorDegree d T) D) (fun i => (u i : WittVector C.p C.k))

/-- The finite matrix uses the same pivots and the finite splitting modulo `p^j`. -/
def finiteProjectiveReductionMap
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d) (u : Fin (n + 2) →₀ Nat) (j : Nat) :=
  controlledCoefficientMatrix T v hv hD
    (computedFiniteProjectiveSplittings C (controlledGenerator f T)
      (controlledGeneratorDegree d T) D j) (fun i => (u i : A C j))

/-- Finite reduction agrees with the exact matrix at every precision, including zero. -/
theorem finiteProjectiveReductionMap_truncate
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d) (u : Fin (n + 2) →₀ Nat) (j : Nat) :
    finiteProjectiveReductionMap C f T v hv hD u j =
      (exactProjectiveReductionMap C f T v hv hD u).map (WittVector.truncate j) := by
  simpa only [finiteProjectiveReductionMap, exactProjectiveReductionMap, map_natCast] using
    controlledCoefficientMatrix_map (WittVector.truncate j) T v hv hD
      (computedProjectiveSplittings C (controlledGenerator f T) (controlledGeneratorDegree d T) D)
      (computedFiniteProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) D j)
      (fun b i => (computedProjectiveSplittings_eq_truncate C (controlledGenerator f T)
        (controlledGeneratorDegree d T) D j b).2 i) (fun i => (u i : WittVector C.p C.k))

/-- The single residue rank check used by the controlled schedule. -/
def controlledRankCheck
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (d : Nat) : Bool :=
  homogeneousRankCheck C (controlledGenerator f T) (controlledGeneratorDegree d T)
    (baseDegree n d + d - T.card : Nat)

/-- A passing check puts every seed in the controlled ideal. -/
theorem controlledSeed_residue_mem
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (T : Finset (Fin (n + 2)))
    (hcheck : homogeneousRankCheck C (controlledGenerator f T)
      (controlledGeneratorDegree d T) D = true)
    (b : coefficientSpace C.k (Fin (n + 2)) D) :
    b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff
      (controlledGenerator f T i)) :=
  (homogeneousRankCheck_iff C _ _ (controlledGeneratorDegree_homogeneous f hf T) D).mp hcheck b

/-- A passing check also supplies the coordinate powers expressing controlled smoothness. -/
theorem controlledRankCheck_smooth
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (T : Finset (Fin (n + 2))) (hcheck : controlledRankCheck C f T d = true) :
    IsControlledSmooth (map WittVector.constantCoeff f) T := by
  have hg : (fun i => map WittVector.constantCoeff (controlledGenerator f T i)) =
      controlledGenerator (map WittVector.constantCoeff f) T := by
    funext i
    simp only [controlledGenerator]
    split_ifs <;> simp only [pderiv_map, map_mul, map_X]
  intro i
  let q := baseDegree n d + d - T.card
  refine ⟨q, ?_⟩
  rw [← hg]
  exact controlledSeed_residue_mem C f hf T hcheck
    ⟨X i ^ q, homogeneous_int_of_nat (by simpa only [one_mul] using (isHomogeneous_X C.k i).pow q)⟩

/-- S-smoothness and the cited cutoff prove completeness of the rank check. -/
theorem controlledSeed_residue_mem_of_macaulay (hmac : MacaulayCutoff C.k)
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth (map WittVector.constantCoeff f) T)
    (hD : D + T.card = baseDegree n d + d)
    (b : coefficientSpace C.k (Fin (n + 2)) D) :
    b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff
      (controlledGenerator f T i)) := by
  classical
  have hmap (i) : map WittVector.constantCoeff (controlledGenerator f T i) =
      controlledGenerator (map WittVector.constantCoeff f) T i := by
    simp only [controlledGenerator]
    split_ifs <;> simp only [pderiv_map, map_mul, map_X]
  simp_rw [hmap]
  by_cases hlin : d = 1 ∧ T.Nonempty
  · rw [controlledIdeal_eq_top_of_linear _ (hlin.1 ▸ hf.map _) T hlin.2 hT]
    trivial
  · let e := controlledGeneratorDegree d T
    have he : ∀ i, 1 ≤ e i := by
      intro i
      dsimp [e, controlledGeneratorDegree]
      split_ifs with hi
      · have : 2 ≤ d := by
          by_contra h
          exact hlin ⟨by omega, ⟨i, hi⟩⟩
        omega
      · exact hd
    have hsum : (∑ i, (e i - 1)) + T.card = (n + 2) * (d - 1) := by
      calc
        _ = ∑ i : Fin (n + 2), ((e i - 1) + if i ∈ T then 1 else 0) := by
          simp [Finset.sum_add_distrib]
        _ = ∑ _ : Fin (n + 2), (d - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          have hi := he i
          dsimp [e, controlledGeneratorDegree] at hi ⊢
          split_ifs at hi ⊢ <;> omega
        _ = _ := by simp
    apply hmac (n + 2) _ e
      (controlledGeneratorDegree_homogeneous _ (hf.map _) T) he hT b.val D
      (homogeneous_nat_of_int b.property)
    dsimp [baseDegree] at hD
    have : d - 1 + 1 = d := by omega
    nlinarith

/-- The cited cutoff ensures that every controlled row receives a pivot. -/
theorem controlledRankCheck_of_smooth (hmac : MacaulayCutoff C.k)
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 2 ≤ d) (T : Finset (Fin (n + 2)))
    (hT : IsControlledSmooth (map WittVector.constantCoeff f) T) :
    controlledRankCheck C f T d = true := by
  apply (homogeneousRankCheck_iff C _ _ (controlledGeneratorDegree_homogeneous f hf T) _).mpr
  exact controlledSeed_residue_mem_of_macaulay C hmac f hf (by omega) T hT
    (exact_degree_balance n d hd T)

/-- With all coordinates controlled, the proved equal-degree cutoff suffices. -/
theorem controlledRankCheck_univ_of_smooth
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 2 ≤ d)
    (hT : IsControlledSmooth (map WittVector.constantCoeff f) Finset.univ) :
    controlledRankCheck C f Finset.univ d = true := by
  apply (homogeneousRankCheck_iff C _ _
    (controlledGeneratorDegree_homogeneous f hf Finset.univ) _).mpr
  intro b
  have hg (i : Fin (n + 2)) : map WittVector.constantCoeff
      (controlledGenerator f Finset.univ i) = pderiv i (map WittVector.constantCoeff f) := by
    simp [controlledGenerator, pderiv_map]
  simp_rw [hg]
  apply homogeneous_mem_ideal_above (fun i => pderiv i (map WittVector.constantCoeff f))
    (by
      have he : controlledGenerator (map WittVector.constantCoeff f) Finset.univ =
          fun i => pderiv i (map WittVector.constantCoeff f) := by
        funext i
        simp [controlledGenerator]
      change ∀ i, ∃ t, X i ^ t ∈ Ideal.span (Set.range
        (controlledGenerator (map WittVector.constantCoeff f) Finset.univ)) at hT
      rwa [he] at hT)
    (d - 1) (fun _ => (hf.map WittVector.constantCoeff).pderiv) b.val _
    (homogeneous_nat_of_int b.property)
  have hb := exact_degree_balance n d hd (Finset.univ : Finset (Fin (n + 2)))
  simp only [Finset.card_univ, Fintype.card_fin] at hb ⊢
  have hd' : d - 1 + 1 = d := by omega
  have hd'' : d - 1 - 1 + 2 = d := by omega
  dsimp only [baseDegree]
  nlinarith

/-- The checked controlled decompositions hold integrally and modulo every power of p. -/
theorem controlledRankCheck_decompositions
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (T : Finset (Fin (n + 2))) (hcheck : controlledRankCheck C f T d = true)
    (m : Nat) (hm : baseDegree n d + d - T.card ≤ m) :
    (∀ b : coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) m,
      ∑ i, ((computedProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) m).2 i b).val * controlledGenerator f T i = b.val) ∧
    ∀ M (b : coefficientSpace (A C M) (Fin (n + 2)) m),
      ∑ i, ((computedFiniteProjectiveSplittings C (controlledGenerator f T)
        (controlledGeneratorDegree d T) m M).2 i b).val *
        map (WittVector.truncate M) (controlledGenerator f T i) = b.val :=
  homogeneousRankCheck_decompositions C _ _ (controlledGeneratorDegree_homogeneous f hf T)
    _ hcheck m hm

/-- The exact matrix represents the raw controlled differential on its polynomial domain. -/
theorem exactProjectiveReductionMap_apply
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat)
    (hv : v.degree = d) (hD : D + T.card = baseDegree n d + d)
    (hmem : ∀ b : coefficientSpace C.k (Fin (n + 2)) D,
      b.val ∈ Ideal.span (Set.range fun i => map WittVector.constantCoeff
        (controlledGenerator f T i)))
    (u : Fin (n + 2) →₀ Nat) (g : Numerators (WittVector C.p C.k) n d T v) :
    (homogeneousSynthesis (WittVector C.p C.k) (n + 1) (baseDegree n d)
      ((exactProjectiveReductionMap C f T v hv hD u).mulVec
        ((homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1)
          (baseDegree n d)).symm ⟨g.val, g.property.1⟩))).val =
      rawMatrix (computedControlledSplitting C f hf hd T D hmem)
        (controlledSeedMap T v hv hD ∘ₗ
          (Submodule.inclusion (show domain (WittVector C.p C.k) n d T v ≤
            coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) (baseDegree n d : Int)
            from inf_le_left))) (fun i => (u i : WittVector C.p C.k)) g := by
  let q := controlledSeedMap (R := WittVector C.p C.k) T v hv hD ∘ₗ
    Submodule.inclusion (show domain (WittVector C.p C.k) n d T v ≤
      coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) (baseDegree n d : Int)
      from inf_le_left)
  let σ := computedControlledSplitting C f hf hd T D hmem
  have hraw : controlledCoefficientMap T v hv hD
      (computedProjectiveSplittings C (controlledGenerator f T) (controlledGeneratorDegree d T) D)
      (fun i => (u i : WittVector C.p C.k)) ⟨g.val, g.property.1⟩ =
        rawMatrix σ q (fun i => (u i : WittVector C.p C.k)) g := by
    simp only [controlledCoefficientMap, rawMatrix, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, Submodule.subtype_apply, smul_eq_C_mul]
    rfl
  have hhom := rawMatrix_homogeneous σ q hD (fun i => (u i : WittVector C.p C.k)) g
  change _ = rawMatrix σ q _ g
  rw [exactProjectiveReductionMap, controlledCoefficientMatrix_apply]
  rw [show homogeneousSynthesis (WittVector C.p C.k) (n + 1) (baseDegree n d)
      ((homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1)
        (baseDegree n d)).symm ⟨g.val, g.property.1⟩) = ⟨g.val, g.property.1⟩ from
          (homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1)
            (baseDegree n d)).apply_symm_apply _, hraw]
  exact congrArg Subtype.val ((homogeneousCoefficientCoordinates (WittVector C.p C.k)
    (n + 1) (baseDegree n d)).apply_symm_apply
      ⟨rawMatrix σ q (fun i => (u i : WittVector C.p C.k)) g, hhom⟩)

/-- The finite matrix acts on truncated coefficients by truncating the exact output. -/
theorem finiteProjectiveReductionMap_apply
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k))
    (T : Finset (Fin (n + 2))) (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d) (u : Fin (n + 2) →₀ Nat) (j : Nat)
    (a : Fin (homogeneousMonomials (n + 1) (baseDegree n d)).length → WittVector C.p C.k) :
    (homogeneousSynthesis (A C j) (n + 1) (baseDegree n d)
      ((finiteProjectiveReductionMap C f T v hv hD u j).mulVec
        (fun i => WittVector.truncate j (a i)))).val =
      map (WittVector.truncate j)
        (homogeneousSynthesis (WittVector C.p C.k) (n + 1) (baseDegree n d)
          ((exactProjectiveReductionMap C f T v hv hD u).mulVec a)).val := by
  rw [finiteProjectiveReductionMap_truncate]
  simpa only [RingHom.map_mulVec, Function.comp_def] using
    homogeneousSynthesis_map (WittVector.truncate j) (baseDegree n d)
      ((exactProjectiveReductionMap C f T v hv hD u).mulVec a)

/-- Admissible exponents give the exact class relation, retaining the pole factor `m`. -/
theorem finiteProjectiveReductionMap_spec
    (S : Type*) [CommRing S] [Algebra (WittVector C.p C.k) S]
    (f : MvPolynomial (Fin (n + 2)) (WittVector C.p C.k)) (hf : f.IsHomogeneous d)
    (hd : 0 < d) (T : Finset (Fin (n + 2)))
    (hcheck : homogeneousRankCheck C (controlledGenerator f T)
      (controlledGeneratorDegree d T) D = true)
    (v : Fin (n + 2) →₀ Nat) (hv : v.degree = d)
    (hD : D + T.card = baseDegree n d + d)
    (u : Fin (n + 2) →₀ Nat) (hu : ∀ i, i ∈ missing T v → u i = 0)
    (m j : Nat)
    (hm : u.degree + d + baseDegree n d + (n + 2) = (m + 1) * d + T.card)
    (g : Numerators (WittVector C.p C.k) n d T v)
    (b : complementNumeratorSpace (WittVector C.p C.k) n d (m + 1))
    (hb : b.val * monomial (controlledShift T) 1 = monomial (u + v) 1 * g.val) :
    let a := (homogeneousCoefficientCoordinates (WittVector C.p C.k) (n + 1)
      (baseDegree n d)).symm ⟨g.val, g.property.1⟩
    let out := (homogeneousSynthesis (WittVector C.p C.k) (n + 1) (baseDegree n d)
      ((exactProjectiveReductionMap C f T v hv hD u).mulVec a)).val
    out ∈ domain (WittVector C.p C.k) n d T v ∧
      (homogeneousSynthesis (A C j) (n + 1) (baseDegree n d)
        ((finiteProjectiveReductionMap C f T v hv hD u j).mulVec
          (fun i => WittVector.truncate j (a i)))).val = map (WittVector.truncate j) out ∧
      ∃ b' : complementNumeratorSpace (WittVector C.p C.k) n d m,
        b'.val * monomial (controlledShift T) 1 = monomial u 1 * out ∧
          m • complementNumeratorClass (WittVector C.p C.k) S f hf hd (m + 1) b =
            complementNumeratorClass (WittVector C.p C.k) S f hf hd m b' := by
  let hmem := controlledSeed_residue_mem C f hf T hcheck
  let σ := computedControlledSplitting C f hf hd T D hmem
  let q := controlledSeedMap (R := WittVector C.p C.k) T v hv hD ∘ₗ
    Submodule.inclusion (show domain (WittVector C.p C.k) n d T v ≤
      coefficientSpace (WittVector C.p C.k) (Fin (n + 2)) (baseDegree n d : Int)
      from inf_le_left)
  have hq (g : Numerators (WittVector C.p C.k) n d T v) :
      (q g).val * monomial (controlledShift T) 1 = monomial v 1 * g.val := seed_mul T v g
  dsimp only
  refine ⟨?_, finiteProjectiveReductionMap_apply C f T v hv hD u j _, ?_⟩
  · rw [exactProjectiveReductionMap_apply C f hf hd T v hv hD hmem]
    exact rawMatrix_mem σ q hD _ (fun i hi => by simp [hu i hi]) g
  · obtain ⟨b', hval, hclass⟩ := controlled_polynomial_reduction (WittVector C.p C.k) S
      f hf hd σ q hq hD u m hm g b hb
    refine ⟨b', ?_, hclass⟩
    rw [exactProjectiveReductionMap_apply C f hf hd T v hv hD hmem]
    exact hval

end Projective.VerifiedAlgorithm
