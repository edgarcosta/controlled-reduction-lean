import PoleReduction.Toric.ToricChartPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Transversality and the principal-open refinement of a toric chart

Face nondegeneracy controls the stratum through each geometric point.
The equation and the non-boundary partial derivatives then give a principal-open cover.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
universe u
namespace Projective.ToricChart
variable {R : Type u} [CommRing R] {σ : Type u}

/-! ## Transversality at geometric points -/

/-- The divisor `V(s)` is smooth and transverse to the coordinate strata at
every geometric point of the chart: at a zero `x` of `s`, some partial
derivative of `s` in a direction whose coordinate does not vanish at `x` is
nonzero. The coordinates vanishing at `x` are the boundary equations through
`x`. -/
def ChartTransverse (s : MvPolynomial σ R) : Prop :=
  ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L] (x : σ → L),
    aeval x s = 0 → ∃ k, x k ≠ 0 ∧ aeval x (pderiv k s) ≠ 0

/-- The rays through a boundary stratum cut out the terms that survive there. -/
private theorem mem_faceSupport_sum_basis [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ) (hv' : v ∈ f.coeff.support)
    (hv : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - v) (b i))
    (J : Finset σ) (u : σ → ℤ) :
    u ∈ faceSupport f (∑ i ∈ J, b i) ↔
      u ∈ f.coeff.support ∧ ∀ i ∈ J, dotProduct (u - v) (b i) = 0 := by
  classical
  have hd (a : σ → ℤ) :
      dotProduct (a - v) (∑ i ∈ J, b i) = ∑ i ∈ J, dotProduct (a - v) (b i) :=
    dotProduct_sum _ _ _
  have hmin (a : σ → ℤ) (ha : a ∈ f.coeff.support) :
      dotProduct v (∑ i ∈ J, b i) ≤ dotProduct a (∑ i ∈ J, b i) := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ J) => hv a ha i)
    rw [← hd, sub_dotProduct] at this
    exact sub_nonneg.mp this
  simp only [faceSupport, Finset.mem_filter]
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, ?_⟩
    have hz : ∑ i ∈ J, dotProduct (u - v) (b i) = 0 := by
      rw [← hd, sub_dotProduct, sub_eq_zero]
      exact le_antisymm (h v hv') (hmin u hu)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ J) => hv u hu i)).mp hz
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun a ha => ?_⟩
    have hz : dotProduct u (∑ i ∈ J, b i) = dotProduct v (∑ i ∈ J, b i) := by
      apply sub_eq_zero.mp
      rw [← sub_dotProduct, hd]
      exact Finset.sum_eq_zero h
    rw [hz]
    exact hmin a ha

/-- Coordinates are integral linear combinations of pairings with a lattice basis. -/
private theorem coordinate_eq_sum_pairings [Fintype σ] [DecidableEq σ]
    (b : Module.Basis σ ℤ (σ → ℤ)) (u : σ → ℤ) (j : σ) :
    u j = ∑ i, b.repr (Pi.single j 1) i * dotProduct u (b i) := by
  classical
  rw [← dotProduct_single_one u j]
  conv_lhs => rw [← b.sum_repr (Pi.single j 1)]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- Initial-form coefficients are the original coefficients restricted to the face. -/
private theorem coeff_initialForm [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (w u : σ → ℤ) :
    (initialForm f w).coeff u = if u ∈ faceSupport f w then f.coeff u else 0 := by
  classical
  simp [initialForm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Logarithmic differentiation of an initial form weights each surviving coefficient. -/
private theorem logDeriv_initialForm [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (w : σ → ℤ) (j : σ) :
    logDeriv j (initialForm f w) =
      ∑ u ∈ faceSupport f w, AddMonoidAlgebra.single u ((u j : R) * f.coeff u) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext u
  simp [logDeriv, CHKToricRow.weighted, coeff_initialForm,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite]

/-- Lemma `lem:toric-model`, transversality, on one smooth cone chart: face
nondegeneracy of `f` makes the chart equation transverse. The face used at a
point `x` is the one cut out by the sum of the rays `b i` with `x i = 0`. -/
theorem chartTransverse_of_faceNondegenerate [Fintype σ] (f : AddMonoidAlgebra R (σ → ℤ))
    (b : Module.Basis σ ℤ (σ → ℤ)) (v : σ → ℤ) (hvmem : v ∈ f.coeff.support)
    (hv : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ dotProduct (u - v) (b i))
    (hf : FaceNondegenerate f) :
    ChartTransverse (chartPolynomial f b v) := by
  classical
  intro L _ _ _ x hx
  by_contra htrans
  have hderiv : ∀ i, x i ≠ 0 → aeval x (pderiv i (chartPolynomial f b v)) = 0 := by
    simpa only [not_exists, not_and, not_not] using htrans
  let J : Finset σ := Finset.univ.filter (fun i => x i = 0)
  let w : σ → ℤ := ∑ i ∈ J, b i
  let F := faceSupport f w
  have hF (u : σ → ℤ) : u ∈ F ↔
      u ∈ f.coeff.support ∧ ∀ i ∈ J, dotProduct (u - v) (b i) = 0 :=
    mem_faceSupport_sum_basis f b v hvmem hv J u
  have hsub : F ⊆ f.coeff.support := fun u hu => (hF u).mp hu |>.1
  let y : σ → Lˣ := fun i => if hi : x i = 0 then 1 else Units.mk0 (x i) hi
  let z := torusPoint b y
  let T : (σ → ℤ) → L := fun u => aeval x (monomial (chartExponent b v u) (f.coeff u))
  have hout (u : σ → ℤ) (hu : u ∈ f.coeff.support) (hnu : u ∉ F) : T u = 0 := by
    have hn : ¬ ∀ i ∈ J, dotProduct (u - v) (b i) = 0 :=
      fun h => hnu ((hF u).mpr ⟨hu, h⟩)
    obtain ⟨i, hJi⟩ : ∃ i, i ∈ J ∧ dotProduct (u - v) (b i) ≠ 0 := by
      simpa only [not_forall, exists_prop] using hn
    have hxi : x i = 0 := (Finset.mem_filter.mp hJi.1).2
    have he : chartExponent b v u i ≠ 0 := by
      simp only [chartExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
        ne_eq, Int.toNat_eq_zero]
      have := hv u hu i
      omega
    dsimp [T]
    rw [aeval_monomial, Finsupp.prod_pow,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxi]; exact zero_pow he), mul_zero]
  have hface (u : σ → ℤ) (hu : u ∈ F) :
      T u = algebraMap R L (f.coeff u) * CHK.monomial L z (u - v) := by
    rw [← aeval_chartMonomial b v u (hv u (hsub hu)) y]
    simp only [T, aeval_monomial, Finsupp.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hxi : x i = 0
    · have he : chartExponent b v u i = 0 := by
        simp only [chartExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
          ((hF u).mp hu).2 i (by simp [J, hxi]), Int.toNat_zero]
      simp [he]
    · simp [y, hxi]
  have hsum : ∑ u ∈ F, T u = 0 := by
    rw [Finset.sum_subset hsub (fun u hu hnu => hout u hu hnu)]
    simpa only [chartPolynomial, map_sum] using hx
  have hweighted (i : σ) : ∑ u ∈ F, ((dotProduct (u - v) (b i) : ℤ) : L) * T u = 0 := by
    have heuler : x i * aeval x (pderiv i (chartPolynomial f b v)) =
        ∑ u ∈ f.coeff.support, ((dotProduct (u - v) (b i) : ℤ) : L) * T u := by
      rw [← aeval_X (R := R) x i, ← map_mul]
      simp only [chartPolynomial, map_sum, Finset.mul_sum, X_mul_pderiv_monomial,
        nsmul_eq_mul, map_mul, map_natCast]
      apply Finset.sum_congr rfl
      intro u hu
      dsimp [T]
      congr 1
      simp only [chartExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hv u hu i)]
    rw [Finset.sum_subset hsub (fun u hu hnu => by rw [hout u hu hnu, mul_zero])]
    rw [← heuler]
    by_cases hi : x i = 0
    · rw [hi, zero_mul]
    · rw [hderiv i hi, mul_zero]
  have hcoord (j : σ) : ∑ u ∈ F, ((u - v) j : L) * T u = 0 := by
    simp_rw [coordinate_eq_sum_pairings b _ j, Int.cast_sum, Int.cast_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hweighted, mul_zero]
    exact Finset.sum_const_zero
  have hucoord (j : σ) : ∑ u ∈ F, (u j : L) * T u = 0 := by
    have he (u : σ → ℤ) : (u j : L) = ((u - v) j : L) + (v j : L) := by
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    calc
      _ = ∑ u ∈ F, (((u - v) j : L) + (v j : L)) * T u :=
        Finset.sum_congr rfl fun u _ => congrArg (· * T u) (he u)
      _ = 0 := by
        simp only [add_mul, Finset.sum_add_distrib, hcoord, ← Finset.mul_sum, hsum]
        ring
  have heval : CHK.evalAlgHom R L z (initialForm f w) = 0 := by
    have ht : CHK.monomial L z v * (∑ u ∈ F, T u) =
        CHK.evalAlgHom R L z (initialForm f w) := by
      simp only [initialForm, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [hface u hu]
      have hm : CHK.monomial L z v * CHK.monomial L z (u - v) =
          CHK.monomial L z u := by
        rw [← CHK.monomial_add, show v + (u - v) = u by abel]
      simp only [CHK.evalAlgHom, AddMonoidAlgebra.lift_single, CHK.monomialHom,
        Algebra.smul_def]
      rw [mul_left_comm, hm]
      rfl
    rw [← ht, hsum, mul_zero]
  obtain ⟨j, hj⟩ := hf w L z heval
  apply hj
  have ht : CHK.monomial L z v * (∑ u ∈ F, (u j : L) * T u) =
      CHK.evalAlgHom R L z (logDeriv j (initialForm f w)) := by
    rw [logDeriv_initialForm]
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hface u hu]
    have hm : CHK.monomial L z v * CHK.monomial L z (u - v) =
        CHK.monomial L z u := by
      rw [← CHK.monomial_add, show v + (u - v) = u by abel]
    simp only [CHK.evalAlgHom, AddMonoidAlgebra.lift_single, CHK.monomialHom,
      Algebra.smul_def, map_mul, map_intCast]
    calc
      _ = ((u j : L) * algebraMap R L (f.coeff u)) *
          (CHK.monomial L z v * CHK.monomial L z (u - v)) := by ring
      _ = _ := by rw [hm]; rfl
  rw [← ht, hucoord, mul_zero]

/-! ## The principal-open refinement -/

/-- A piece of the refinement: the boundary coordinates `J`, together with
`none` (the equation is inverted) or `some k` for a direction `k` outside `J`
(that partial derivative is inverted). -/
abbrev CoverIndex (σ : Type u) := {p : Finset σ × Option σ // ∀ k, p.2 = some k → k ∉ p.1}

/-- The element whose principal open is a piece of the refinement. The
coordinates outside `J` are always inverted. -/
def coverElement [Fintype σ] [DecidableEq σ] (s : MvPolynomial σ R) (J : Finset σ) :
    Option σ → MvPolynomial σ R
  | none => (∏ k ∈ Jᶜ, X k) * s
  | some k => (∏ k' ∈ Jᶜ, X k') * pderiv k s

/-- The fixed neighborhood `W = D(s)` of the paper is the piece with every
coordinate a boundary coordinate and the equation inverted. -/
theorem coverElement_univ_none [Fintype σ] [DecidableEq σ] (s : MvPolynomial σ R) :
    coverElement s Finset.univ none = s := by
  simp [coverElement]

/-- The pieces cover the chart: their elements generate the unit ideal. -/
theorem span_coverElement_eq_top [Fintype σ] [DecidableEq σ] (s : MvPolynomial σ R)
    (hs : ChartTransverse s) :
    Ideal.span (Set.range (fun a : CoverIndex σ => coverElement s a.1.1 a.1.2)) = ⊤ := by
  classical
  by_contra hproper
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
  let : m.IsMaximal := hm
  let Q := MvPolynomial σ R ⧸ m
  let : Field Q := Ideal.Quotient.field m
  let L := AlgebraicClosure Q
  let φ : MvPolynomial σ R →ₐ[R] L :=
    (IsScalarTower.toAlgHom R Q L).comp (Ideal.Quotient.mkₐ R m)
  let x : σ → L := fun i => φ (X i)
  have hφ : φ = aeval x := MvPolynomial.aeval_unique φ
  have hz (a : CoverIndex σ) : aeval x (coverElement s a.1.1 a.1.2) = 0 := by
    rw [← hφ]
    change algebraMap Q L (Ideal.Quotient.mk m _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨a, rfl⟩)), map_zero]
  let J : Finset σ := Finset.univ.filter (fun i => x i = 0)
  have hprod : (∏ i ∈ Jᶜ, x i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simpa [J] using hi
  have hs0 : aeval x s = 0 := by
    have hn := hz ⟨(J, none), by simp⟩
    simpa only [coverElement, map_mul, map_prod, aeval_X, mul_eq_zero_iff_left hprod] using hn
  obtain ⟨k, hk, hdk⟩ := hs L x hs0
  have hkJ : k ∉ J := by simpa [J] using hk
  have hd := hz ⟨(J, some k), by simpa using hkJ⟩
  simp only [coverElement, map_mul, map_prod, aeval_X] at hd
  exact (mul_ne_zero hprod hdk) hd

/-- On every piece, the coordinates outside `J` are units. -/
theorem isUnit_X_coverElement [Fintype σ] [DecidableEq σ] (s : MvPolynomial σ R)
    (J : Finset σ) (c : Option σ) (k : σ) (hk : k ∉ J) :
    IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away (coverElement s J c)) (X k)) := by
  refine isUnit_of_dvd_unit (map_dvd _ ?_)
    (IsLocalization.Away.algebraMap_isUnit (coverElement s J c))
  have hX : X k ∣ ∏ k' ∈ Jᶜ, (X k' : MvPolynomial σ R) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_compl.mpr hk)
  cases c with
  | none => exact dvd_mul_of_dvd_left hX _
  | some j => exact dvd_mul_of_dvd_left hX _

/-- The pieces of the first kind miss the divisor. -/
theorem isUnit_coverElement_none [Fintype σ] [DecidableEq σ] (s : MvPolynomial σ R)
    (J : Finset σ) :
    IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away (coverElement s J none)) s) := by
  exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left s _))
    (IsLocalization.Away.algebraMap_isUnit (coverElement s J none))

/-- On a piece of the second kind, the chosen partial derivative is a unit. -/
theorem isUnit_pderiv_coverElement_some [Fintype σ] [DecidableEq σ] (s : MvPolynomial σ R)
    (J : Finset σ) (k : σ) :
    IsUnit (algebraMap (MvPolynomial σ R) (Localization.Away (coverElement s J (some k)))
      (pderiv k s)) := by
  exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left _ _))
    (IsLocalization.Away.algebraMap_isUnit (coverElement s J (some k)))

end Projective.ToricChart
