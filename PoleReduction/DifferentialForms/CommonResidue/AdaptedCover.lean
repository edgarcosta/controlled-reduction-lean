import PoleReduction.DifferentialForms.FiniteOrderedCech.Basic

/-!
# Adapted covers for the common residue theorem

An adapted cover records, on every nonempty finite intersection of a finite
ordered affine cover, the modules that Section 2 of `text/main.tex` uses:

* integral forms with poles along `D`, filtered by the ordinary `D`-pole;
* forms over `K` with arbitrary `D`-poles, their exterior derivative, and the
  submodule of forms logarithmic along `D`;
* integral and generic forms on the divisor, and the residue of a
  logarithmic form, valued in the generic divisor forms.

The structure `AdaptedCover` holds only the modules and maps.
`AdaptedCover.IsAdapted` lists the compatibilities with restriction, the
differentials, and the residue that hold for actual sheaves.
`AdaptedCover.MixedDenominatorReduction` is Lemma 2.1 of the paper and
`AdaptedCover.TerminalRegularity` is Lemma 2.2. The descent theorem takes
the last two as explicit hypotheses, so that each geometric instance must
prove them on its own charts.
-/

namespace Projective.CommonResidue

open FiniteOrderedCech

universe u v w

/-- The modules and maps of the common residue calculation on a finite
ordered cover indexed by `ι`. The index `q` is the exterior degree. -/
structure AdaptedCover (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (ι : Type v) [LinearOrder ι] where
  /-- Integral forms with arbitrary poles along `D`. -/
  Int : NonemptySet ι → ℕ → Type w
  [intAddCommGroup : ∀ σ q, AddCommGroup (Int σ q)]
  [intModule : ∀ σ q, Module R (Int σ q)]
  /-- Integral forms of ordinary `D`-pole at most `s`. -/
  pole : ∀ σ q, ℕ → Submodule R (Int σ q)
  /-- Forms over `K` with arbitrary poles along `D`. -/
  Gen : NonemptySet ι → ℕ → Type w
  [genAddCommGroup : ∀ σ q, AddCommGroup (Gen σ q)]
  [genModule : ∀ σ q, Module K (Gen σ q)]
  /-- Base change of integral forms to `K`. -/
  toGen : ∀ σ q, Int σ q →ₛₗ[algebraMap R K] Gen σ q
  /-- The exterior derivative over `K`. -/
  d : ∀ σ q, Gen σ q →ₗ[K] Gen σ (q + 1)
  /-- Forms logarithmic along `D` (and along the boundary). -/
  log : ∀ σ q, Submodule K (Gen σ q)
  /-- Integral logarithmic forms on the divisor. -/
  Div : NonemptySet ι → ℕ → Type w
  [divAddCommGroup : ∀ σ q, AddCommGroup (Div σ q)]
  [divModule : ∀ σ q, Module R (Div σ q)]
  /-- Logarithmic forms on the divisor over `K`. -/
  DivK : NonemptySet ι → ℕ → Type w
  [divKAddCommGroup : ∀ σ q, AddCommGroup (DivK σ q)]
  [divKModule : ∀ σ q, Module K (DivK σ q)]
  /-- Base change of integral divisor forms to `K`. -/
  divToK : ∀ σ q, Div σ q →ₛₗ[algebraMap R K] DivK σ q
  /-- The integral exterior derivative on the divisor. -/
  dDiv : ∀ σ q, Div σ q →ₗ[R] Div σ (q + 1)
  /-- The exterior derivative on the divisor over `K`. -/
  dDivK : ∀ σ q, DivK σ q →ₗ[K] DivK σ (q + 1)
  /-- The residue along `D` of a logarithmic form. -/
  res : ∀ σ q, log σ (q + 1) →ₗ[K] DivK σ q
  /-- Restriction of integral forms to a smaller open. -/
  restrictInt : ∀ {σ τ : NonemptySet ι}, σ.val ⊆ τ.val → ∀ q, Int σ q →ₗ[R] Int τ q
  /-- Restriction of forms over `K`. -/
  restrictGen : ∀ {σ τ : NonemptySet ι}, σ.val ⊆ τ.val → ∀ q, Gen σ q →ₗ[K] Gen τ q
  /-- Restriction of integral divisor forms. -/
  restrictDiv : ∀ {σ τ : NonemptySet ι}, σ.val ⊆ τ.val → ∀ q, Div σ q →ₗ[R] Div τ q
  /-- Restriction of divisor forms over `K`. -/
  restrictDivK : ∀ {σ τ : NonemptySet ι}, σ.val ⊆ τ.val → ∀ q, DivK σ q →ₗ[K] DivK τ q
  /-- The intersections that do not meet `D`. -/
  missesDivisor : NonemptySet ι → Prop

namespace AdaptedCover

attribute [instance] intAddCommGroup intModule genAddCommGroup genModule
  divAddCommGroup divModule divKAddCommGroup divKModule

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {ι : Type v} [LinearOrder ι] (C : AdaptedCover.{u, v, w} R K ι)

/-- The compatibilities of an actual adapted cover: restrictions compose,
and they commute with base change, the differentials, and the residue.
Restriction keeps the ordinary pole bound, which is where a change of the
local equation of `D` by a unit enters. -/
structure IsAdapted : Prop where
  restrictGen_comp : ∀ {σ τ υ : NonemptySet ι} (hστ : σ.val ⊆ τ.val)
    (hτυ : τ.val ⊆ υ.val) q,
    (C.restrictGen hτυ q).comp (C.restrictGen hστ q) = C.restrictGen (hστ.trans hτυ) q
  restrictDiv_comp : ∀ {σ τ υ : NonemptySet ι} (hστ : σ.val ⊆ τ.val)
    (hτυ : τ.val ⊆ υ.val) q,
    (C.restrictDiv hτυ q).comp (C.restrictDiv hστ q) = C.restrictDiv (hστ.trans hτυ) q
  restrictDivK_comp : ∀ {σ τ υ : NonemptySet ι} (hστ : σ.val ⊆ τ.val)
    (hτυ : τ.val ⊆ υ.val) q,
    (C.restrictDivK hτυ q).comp (C.restrictDivK hστ q) = C.restrictDivK (hστ.trans hτυ) q
  toGen_restrict : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : C.Int σ q),
    C.toGen τ q (C.restrictInt h q x) = C.restrictGen h q (C.toGen σ q x)
  restrict_pole : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q s x,
    x ∈ C.pole σ q s → C.restrictInt h q x ∈ C.pole τ q s
  d_restrict : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : C.Gen σ q),
    C.d τ q (C.restrictGen h q x) = C.restrictGen h (q + 1) (C.d σ q x)
  d_d : ∀ σ q (x : C.Gen σ q), C.d σ (q + 1) (C.d σ q x) = 0
  restrict_log : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q x,
    x ∈ C.log σ q → C.restrictGen h q x ∈ C.log τ q
  d_log : ∀ σ q x, x ∈ C.log σ q → C.d σ q x ∈ C.log σ (q + 1)
  res_restrict : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : C.log σ (q + 1)),
    C.res τ q ⟨C.restrictGen h (q + 1) x, restrict_log h (q + 1) x x.2⟩ =
      C.restrictDivK h q (C.res σ q x)
  /-- `Res d = -d Res`: the differential of the quotient complex is `-d`. -/
  res_d : ∀ σ q (x : C.log σ (q + 1)),
    C.res σ (q + 1) ⟨C.d σ (q + 1) x, d_log σ (q + 1) x x.2⟩ = -C.dDivK σ q (C.res σ q x)
  /-- A logarithmic function is regular along `D`, so its differential has no residue. -/
  res_d_zero : ∀ σ (x : C.log σ 0), C.res σ 0 ⟨C.d σ 0 x, d_log σ 0 x x.2⟩ = 0
  divToK_injective : ∀ σ q, Function.Injective (C.divToK σ q)
  divToK_restrict : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : C.Div σ q),
    C.divToK τ q (C.restrictDiv h q x) = C.restrictDivK h q (C.divToK σ q x)
  divToK_d : ∀ σ q (x : C.Div σ q), C.divToK σ (q + 1) (C.dDiv σ q x) = C.dDivK σ q (C.divToK σ q x)
  dDivK_restrict : ∀ {σ τ : NonemptySet ι} (h : σ.val ⊆ τ.val) q (x : C.DivK σ q),
    C.dDivK τ q (C.restrictDivK h q x) = C.restrictDivK h (q + 1) (C.dDivK σ q x)
  /-- Every form on an intersection missing `D` is logarithmic. -/
  log_of_missesDivisor : ∀ σ, C.missesDivisor σ → ∀ q x, x ∈ C.log σ q
  /-- An intersection missing `D` carries no residue. -/
  res_of_missesDivisor : ∀ σ, C.missesDivisor σ → ∀ q (x : C.log σ (q + 1)), C.res σ q x = 0

/-- Lemma 2.1 (`lem:common-local-reduction`): mixed denominators in one normal
coordinate. Integral inputs `eta j` of `D`-pole at most `s j`, divided by
nonzero scalars `c j`, whose *sum* has logarithmic differential, are reduced
to a logarithmic form by integral primitives `beta j k` of pole at most
`k + 1` divided by `c j * (k + 1)`, for `k + 1 < s j`. The residue of the
remainder is `∑ j, z j / c j` with integral `z j`. -/
def MixedDenominatorReduction : Prop :=
  ∀ (σ : NonemptySet ι) (q : ℕ) {J : Type} [Fintype J] (c : J → R)
    (_hc : ∀ j, algebraMap R K (c j) ≠ 0) (s : J → ℕ) (eta : J → C.Int σ (q + 1))
    (_heta : ∀ j, eta j ∈ C.pole σ (q + 1) (s j)),
    C.d σ (q + 1) (∑ j, (algebraMap R K (c j))⁻¹ • C.toGen σ (q + 1) (eta j)) ∈
        C.log σ (q + 2) →
      ∃ beta : ∀ j, Fin (s j - 1) → C.Int σ q, ∃ z : J → C.Div σ q,
        (∀ j k, beta j k ∈ C.pole σ q (k.val + 1)) ∧
        ∃ hlog : (∑ j, (algebraMap R K (c j))⁻¹ • C.toGen σ (q + 1) (eta j)) -
            C.d σ q (∑ j, ∑ k : Fin (s j - 1),
              (algebraMap R K (c j) * ((k.val + 1 : ℕ) : K))⁻¹ • C.toGen σ q (beta j k)) ∈
            C.log σ (q + 1),
          C.res σ q ⟨_, hlog⟩ = ∑ j, (algebraMap R K (c j))⁻¹ • C.divToK σ q (z j)

/-- Lemma 2.2 (`lem:common-terminal-function`): a function over `K` whose
differential is logarithmic is itself logarithmic, that is, regular along `D`. -/
def TerminalRegularity : Prop :=
  ∀ σ (x : C.Gen σ 0), C.d σ 0 x ∈ C.log σ 1 → x ∈ C.log σ 0

end AdaptedCover

end Projective.CommonResidue
