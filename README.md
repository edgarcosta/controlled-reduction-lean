# Pole denominators for smooth projective hypersurfaces

How many powers of $p$ clear the denominators when we reduce a differential form of high pole order? This Lean library proves a uniform upper bound for smooth projective hypersurfaces, for every pole order. [Read the paper proof](paper/appendix.tex) or [open the main Lean theorem](Projective/WittAllPolePrecision.lean).

This is the starting library for the unified proof. The projective statement below is proved. The [toric paper draft](paper/toric-pole-denominators.md) states the general toric target in Theorem 1.1; its Lean formalization remains open. The two toric checks currently cover one CHK reduction step and evaluation on a principal neighborhood.

## The theorem

Let $W=W(k)$ for a perfect field $k$ of characteristic $p$, and let $F$ be its fraction field. Let $D$ be a smooth hypersurface in $\mathbf P^N_W$, with $N\ge1$, defined by a nonzero homogeneous polynomial of positive degree $d$. Put $U=\mathbf P^N_W\setminus D$. For $m\ge1$, set

$$
e_N(m)=\sum_{j\ge1}\min\left(N-1,\left\lfloor\frac{m-1}{p^j}\right\rfloor\right).
$$

For every integral top form $\omega$ of pole order at most $m$, there are an integral top form $\eta$ of pole order at most $N$ and a regular $(N-1)$-form $\xi$ on $U_F$ such that

$$
p^{e_N(m)}\omega_F=\eta_F+d\xi.
$$

The equality is between actual forms over $F$. The representative $\eta$ is integral. The theorem imposes no restriction on $p$ relative to $N$ or $d$. The Lean files write `n + 1` for $N$.

If $d\ge2$, $p\nmid d$ and $p>N$, multiplying by this same power clears all coordinates in the selected Griffiths basis, for every $m$. Thus the least clearing exponent $\varphi(m)$ is at most $e_N(m)$. The geometric and homogeneous-numerator versions appear in [GeometricPoleBounds](Projective/GeometricPoleBounds.lean) and [InitialNumeratorPoleBound](Projective/InitialNumeratorPoleBound.lean). The identification with coordinates is in [GriffithsCohomologyBasis](Projective/GriffithsCohomologyBasis.lean).

For a quartic surface with $N=3$, $p=5$ and $m=16$, the bound gives $e_3(16)=2$ while $v_5(15!)=3$. The coordinate theorem gives two powers of 5 as a sufficient denominator allowance for that pole order. It does not assert that every quartic requires both.

## How the proof fits together

| Step in the paper | What Lean constructs or proves |
|---|---|
| 1. Reduce locally | A logarithmic cocycle representing the input form, with a record of the strictly decreasing pole indices introduced during integration. [Čech descent](Projective/WittStandardCechGlobalDescent.lean) |
| 2. Clear residues | At most $N-1$ distinct indices contribute to each residue, so $p^{e_N(m)}$ clears it. [Valuation bound](Projective/PoleDenominators.lean) and [integral residues](Projective/WittStandardCechGlobalDescent.lean) |
| 3. Lift each residue | Integral logarithmic forms lift the scaled residues on the actual chart intersections. [Local lifts](Projective/WittStandardIntersectionIntegralLift.lean) |
| 4. Correct the lifts | The ambient obstruction has an integral primitive. The remaining generic ambient class restricts to a boundary on the complement. [Integral exactness](Projective/AmbientStandardCechIntegralExactness.lean), [closed lift](Projective/WittStandardCechClosedIntegralLift.lean), [restriction](Projective/AmbientStandardCechGenericRestrictionBoundary.lean) |
| 5. Recover global forms | Bounded descent produces $\eta$; the affine comparison gives one global $\xi$. [Bounded representative](Projective/StandardCechBoundedRepresentative.lean), [primitive](Projective/ComplementGenericActualPrimitive.lean), [theorem](Projective/WittAllPolePrecision.lean) |

```mermaid
flowchart TD
    A["Local reduction and overlap descent"] --> R["Integral scaled residues"]
    V["Valuations of distinct pole indices"] --> R
    R --> L["Integral logarithmic lifts"]
    L --> C["Closed integral cocycle"]
    H["Ambient exactness and restriction"] --> C
    C --> G["Global integral form and generic primitive"]
    B["Bounded descent and affine comparison"] --> G
    G --> P["All-pole coordinate bound"]
    J["Griffiths basis and integral lattice"] --> P
```

## Scope

This is an upper bound. Optimality for each hypersurface and pole order is a different assertion. Example A.4 of the paper gives an explicit sharp family at $m=Np+1$ for $p>N$; the general family is presented as a paper calculation. The formal precision theorem concerns pole reduction. The end-to-end Frobenius algorithm, its AKR complexity comparison, the precision of characteristic-polynomial recovery, and extensions to general toric hypersurfaces and cyclic covers are outside this library's stated result.

## Build and check

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The toolchain and manifest pin Lean and mathlib 4.34.1.

```sh
lake exe cache get
lake build
lake env lean test/Endpoints.lean
```

The last command checks the transitive axioms of ten named results, including the representative, the two inclusions and their least-exponent corollaries. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. To compile the paper, run `latexmk -pdf appendix.tex` in `paper/`.

## Source and conventions

The 385 modules of the standalone projective baseline come from release `23565ce6e4216787810b0ef89d753a5cb1691d3d` (frozen proof revision `95e8b41d1cb95b7c79340c4ffb82f28294ba66dd`). This handoff adds the ten modules required for Projective.TorusCHKPrecision and one new fixed-section lemma. This includes a small group of Laurent-polynomial modules shared with the toric calculations. Historical bundles, build products and audit transcripts are omitted.

The Lake configuration enables mathlib's standard linters. The imported sources retain their original declaration names and predate the current module-header convention. This is a downstream library. Use the [mathlib style guide](https://mathlib.org/contribute/style.html) and [naming conventions](https://mathlib.org/contribute/naming.html) for future changes.
