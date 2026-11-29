---
title: "Precision in toric pole reduction"
subtitle: "Laurent forms and the controlled reduction of Costa, Harvey and Kedlaya"
lang: en
bibliography: chk-toric.bib
---

For a Laurent form of pole order $m$, the uniform loss of precision is bounded by the sum of the largest $n-1$ valuations among $1,\ldots,m-1$, taking all of them if fewer are available. This bound concerns the final cohomology class. In a single controlled reduction one can also locate divisibility in the stored coefficient vector. We prove both statements and give a two-variable example where the same step preserves one coefficient and loses a digit in another.

# The pole bound on the torus complement

Let $R=W(\mathbf F_q)$, where $q$ is a power of $p$, and let $K=R[1/p]$.
On the split torus $T=\operatorname{Spec} R[x_1^{\pm1},\ldots,x_n^{\pm1}]$ put
$\tau=d\log x_1\wedge\cdots\wedge d\log x_n$, with $n\ge1$.
We ask how many powers of $p$ suffice to replace a form $(g/f^m)\tau$
by an integral form with pole order at most $n$, up to an exact form.
Only the pole along $f=0$ is being reduced. Along the toric boundary we allow logarithmic poles.

**Theorem 1.1 (pole reduction).** Let $f$ be a Laurent polynomial over $R$ with
full-dimensional Newton polytope $\Delta$ and unit vertex coefficients. Assume
$f$ is nondegenerate on every face, including $\Delta$, over both geometric
fibers of $R$. This means that for each face $F$, the face polynomial $f_F$
and its logarithmic derivatives $x_i\partial f_F/\partial x_i$ have no common
zero on the geometric torus. Write $U=T_K\setminus V(f)$ and let $m\ge1$.
For every integral Laurent polynomial $g$ supported on $m\Delta$, there are
an integral Laurent polynomial $h$ supported on $n\Delta$ and a regular
$(n-1)$-form $\xi$ on $U$ such that
$$
 p^{e_n(m)}\frac{g}{f^m}\tau=\frac{h}{f^n}\tau+d\xi,
$$
where
$$
 e_n(m)=\sum_{j\ge1}\min\left(n-1,\left\lfloor\frac{m-1}{p^j}\right\rfloor\right).
$$
The primitive $\xi$ is over $K$. The integrality assertion concerns $h$.


The exponent is zero if $n=1$ or $m=1$. Sections 2-4 prove the theorem for every prime, using logarithmic forms on a smooth refinement of the toric compactification. Sections 5-6 use it in the Laurent polynomial notation of Costa, Harvey and Kedlaya (CHK) [@chk, section 3]. The coordinate corollary and the controlled matrix statements specify the integral splittings they use. The geometric argument follows the residue approach to projective precision [@akr, section 3.4].

# A toric model and its integral sections

**Construction 2.1 (a smooth model).** Use the convention that normal cones minimize linear
functionals on $\Delta$. Take a smooth complete fan refining the normal fan
and let $X$ be its split toric scheme over $R$. Equivalently one may start
with any such fan; a unimodular subdivision of a rational fan gives a smooth
refinement [@cls, chapter 11]. Write $B=X\setminus T$ and let $D$ be the closure of $V(f)$.
On the chart of a maximal cone with minimizing vertex $v$, the local
equation of $D$ is $x^{-v}f$. Its exponents lie in the dual cone. At the fixed
section only its unit constant coefficient survives. On each orbit its
restriction is the corresponding face polynomial times a unit.
At a zero the nondegeneracy assumption gives a nonzero derivative along that
orbit: after dividing by the face monomial the polynomial depends only on
orbit coordinates. Hence $D$ is smooth over $R$ and meets the boundary strata
transversely. In particular an equation of $D$ and equations for the boundary
components there are part of a relative smooth coordinate system.

**Lemma 2.2 (the toric vanishing used in the proof).** Let $Q$ be a lattice
polytope, possibly a point. Suppose $\psi(w)=\min_{v\in Q}\langle v,w\rangle$
is linear on each cone of the smooth complete fan of $X$. Let $\mathcal L_Q$
be the line bundle whose chart generator on a maximal cone is $x^{v}$ for a
minimizer $v$ there. Its global sections have basis the characters $x^u$ with
$u\in Q\cap\mathbf Z^n$, and $H^a(X,\mathcal L_Q)=0$ for $a>0$.

*Proof.* Take the standard cover by the affine maximal-cone charts. Their
intersections are the affine charts of the intersected cones. In character
weight $u$, a section on the chart of $\sigma$ is a multiple of $x^u$ exactly
when $\langle u,w\rangle\ge\psi(w)$ on $\sigma$. This proves the assertion
about global sections since the fan is complete. For the higher groups,
let $S$ be the simplex on the maximal cones. Its faces on which the weight
is absent form a subcomplex $F_u$. The weight-$u$ Cech row is the relative
cochain complex of $(S,F_u)$ over $R$, because every nonzero restriction
in that weight is the identity.

If $u\in Q$, then $F_u$ is empty and $S$ is a simplex. Otherwise consider
the nonempty convex polyhedron
$$
 P_u=\{w:\langle v-u,w\rangle\ge1\text{ for every vertex }v\text{ of }Q\}.
$$
It is nonempty by strict separation of $u$ from $Q$ and rescaling. A face
$I$ belongs to $F_u$ exactly when $P_u$ meets the intersection of its cones:
a strict failure of the weight inequality can likewise be rescaled.
Thus $F_u$ is the nerve of the cover of $P_u$ by its intersections with
the maximal cones. To see why it is acyclic over $R$, cut $P_u$ by a large
box containing one witness for every nonempty intersection, then triangulate
the bounded polyhedron compatibly with the cones. The nerve is unchanged.
In the double chain complex of intersections and their simplices, fixing
a simplex gives the augmented chain complex of the simplex on the sets
which contain it. Fixing an intersection gives the chains of a convex
polytope. Both augmented complexes contract, so the nerve and the union
have the same homology, also integrally. The union is convex. Equivalently the
same argument with cochains gives the reduced cohomology of $F_u$ equal to
zero. Since $S$ is a simplex, the relative complex has zero positive-degree
cohomology. Summing the weights proves the lemma. $\square$


This is the nef case of toric vanishing; compare [@mustata].

# Removing the poles along the hypersurface

For an affine cover, a degree-$n$ logarithmic cocycle consists of
an $(n-a)$-form $\rho_a$ on each intersection of $a+1$ charts. Its allowed
poles are logarithmic along $B+D$: in adapted coordinates the forms are generated
by regular differentials and $dt/t$ for local boundary equations $t$.
With $\delta$ the alternating restriction, the differential on a component
of intersection degree $a$ is $L=\delta+(-1)^a d$. A cocycle satisfies
$L\rho=0$. The image of the integral cocycles in $H^n_{\mathrm{dR}}(U/K)$
is the logarithmic lattice. Indeed restrictions of our affine charts to the
complement can be taken affine, and $U$ is affine. Exactness of the augmented
Cech rows for quasi-coherent sheaves on an affine scheme identifies the
cohomology on $U$ with that of its global forms.

**Lemma 3.1 (integral logarithmic representative).** Let $X$ be a smooth
complete split toric scheme of relative dimension $n$ over $R$, with full
boundary $B$. Let $D$ be a smooth relative divisor transverse to the boundary
strata and disjoint from a torus-fixed section $z$. Every integral section
$\omega$ of $\Omega^n_X(\log B)(mD)$ has $p^{e_n(m)}[\omega]$ in the
logarithmic lattice of $T_K\setminus D_K$.

*Proof.* First take the residue along $D$. It records everything except the
coefficient of the ambient torus volume form. The fixed section will determine
that coefficient.

**Reduction near the divisor.** Take an affine open cover adapted to the divisor
and boundary. On a chart meeting $D$, write $A$ for the coordinate ring,
$t$ for an equation of $D$, $C=A/(t)$, and $y_1,\dots,y_s$ for equations
of the boundary components. Shrink the charts so that $C$ is smooth over
$R[y_1,\ldots,y_s]$. On an affine intersection the quotient ring is again smooth over this polynomial ring, since smoothness is local on the source. Formal smoothness lifts the identity
of $C$ successively to $A/(t^h)$ over $R[y_1,\dots,y_s]$. Since $t$ is a
nonzerodivisor this identifies the completion with $C[[t]]$, keeping the
$y_i$ fixed. Thus the tangential coefficients of a form may have logarithmic
poles along the $y_i=0$. The tangential differential $d_C$ preserves these forms.

Suppose that $d\alpha$ is logarithmic and that $\alpha$ has finite pole order
along $D$. Modulo logarithmic forms its expansion has terms
$t^{-k}(a_k+(dt/t)\wedge b_k)$ for $k>0$. Over $K$, the coefficient of
$t^{-k}dt/t$ in $d\alpha$ gives $d_C b_k=-k a_k$. Thus the entire term of this expansion of the sum is
$d(-t^{-k}b_k/k)$. A summand of $\alpha$ whose ordinary pole order along $D$
is at most $s'$ contributes to $b_k$ only when $k<s'$. Its primitive has
pole at most $k$ and acquires just the divisor $k$. In the splitting the differential of this primitive has only terms of negative weight. Hence the residue of the logarithmic remainder is the original $b_0$. An algebraic lift changes the primitive by a regular tangential or normal form, whose differential has zero residue. This observation saves the last possible division.

These assertions hold on the algebraic chart. Indeed the principal part of
$t^{-k} b_k$ lifts with its pole bound and its coefficient denominators:
$t^{-k}\Omega^i_X(\log B)/\Omega^i_X(\log B)$ is killed by $t^k$,
so completion leaves this module unchanged. Different lifts differ by forms
regular along $D$ with logarithmic poles along $B$. For a sum with different
denominators lift the principal parts of the integral numerators separately,
using one choice of splitting on each intersection.

**Counting the divisions.** In the alternating Cech complex of the cover,
start with $\omega$ on the single charts. Subtract the total differential of
the local primitives just constructed. The component on each single chart becomes
logarithmic, and signed differences of the primitives appear on double
intersections. Their differentials are logarithmic by the cocycle identity.
Repeat on successive intersections. In degree $a$ subtract $L$ of $(-1)^a$ times the primitive, so that its ordinary differential cancels the polar part. On opens missing $D$ choose the primitive
zero. Subtracting a total coboundary in Cech degree $a$ changes only components
$a$ and $a+1$. Closedness modulo logarithmic forms is required only for the sum. The formula extracting each $b_k$ is linear, so its coefficient denominators can be counted on the incoming summands separately. A summand arriving in degree $a$ has acquired a product
$k_1\cdots k_a$ with $m>k_1>\cdots>k_a\ge1$, since each new pole bound is
strictly smaller. In degree $n$ the component is a function. Its differential
can be logarithmic only if its negative Laurent coefficients vanish in $K$.
It therefore has no residue. This constructs a rational logarithmic cocycle
$\rho$ representing $[\omega]$.

Residues in degrees $0,\ldots,n-1$ use only the incoming denominators.
The largest valuation of a product of at most $n-1$ distinct integers
below $m$ is $e_n(m)$: take the largest valuations and count how many
are at least $j$ for each $j\ge1$. Hence $p^{e_n(m)}\operatorname{Res}_D\rho$
is an integral cocycle.

**The ambient coefficient.** The residue sequence for the extra component $D$
has kernel $\Omega^\bullet_X(\log B)$ and quotient
$\Omega_D^{\bullet-1}(\log(B|_D))$ with the shifted differential. Exactness
follows in the coordinates above by taking the coefficient of $dt/t$ on $D$.
If $M$ is the character lattice of $T$, the forms $d\log\chi^u$, $u\in M$,
give $\Omega^i_X(\log B)=\mathcal O_X\otimes_{\mathbf Z}\bigwedge^i M$.
On a smooth maximal cone these are the exterior powers of the basis
$d\log x_1,\dots,d\log x_n$. Lemma 2.2, with polytope $\{0\}$, gives $H^0(X,\mathcal O_X)=R$ and
$H^{a>0}(X,\mathcal O_X)=0$. Consequently any ambient cocycle reduces to a
global invariant form: remove its component of largest positive intersection
degree by subtracting $L$ of an integral cochain, using exactness of the
corresponding Cech row. The remaining chart sections agree. The same
elimination applied to a primitive shows that exact global forms are the
differentials of global forms. Invariant forms are closed. Thus the
ambient groups in degrees $n+1$ and $n$ are respectively zero and $R\tau$.

Write $e=e_n(m)$. Lift $p^e\operatorname{Res}_D\rho$ cochainwise on the
affine intersections. The total differential of this integral lift is an
ambient cocycle of degree $n+1$. Subtract an integral ambient cochain with
that differential, obtaining an integral logarithmic cocycle $\lambda$ with the same residue. This lift exists on affine intersections because the residue sequence is an exact sequence of quasi-coherent modules there.
Then $\lambda-p^e\rho$ is an ambient cocycle over $K$, with class $c\tau$
for some $c\in K$.

Include in the cover an affine neighborhood $W$ of $z$ in the maximal-cone
chart, disjoint from $D$. On $W$ the chart component of $\rho$ is $\omega$.
Use smooth cone coordinates $y_1,\ldots,y_n$ at $z$. Their invariant volume form agrees with $\tau$ up to a unit sign because the cone basis is unimodular. Evaluation $h\tau\mapsto h(z)$ kills exact logarithmic top forms
on this chart: their coefficients are sums of terms $\pm y_i\partial h_i/\partial y_i$,
each vanishing at $z$. Since $W$ is affine, the chart component computes the
restriction of a class to $W$. Evaluating the integral top form
$\lambda|_W-p^e\omega|_W$ therefore gives $c\in R$ up to that sign. The integral cocycle $\lambda-c\tau$ represents
$p^e[\omega]$, as required. $\square$


# Returning to one Laurent form

*Proof of Theorem 1.1.* The chart equations $x^{-v}f$ identify $\mathcal O_X(iD)$
with $\mathcal L_{i\Delta}$ by multiplying rational sections by $f^i$.
Thus $(g/f^m)\tau$ satisfies Lemma 3.1. Let $\lambda$ be its scaled integral
logarithmic representative. Include logarithmic $i$-forms in
$C^i=\Omega_X^i(\log B)(iD)$. Differentiation takes $C^i$ into $C^{i+1}$.
Each $C^i$ is a sum of copies of $\mathcal O_X(iD)$, so every positive-degree
Cech row for $C^i$ is exact by Lemma 2.2 and affine-intersection comparison.
In the largest positive intersection degree of $\lambda$ its component is
$\delta$-closed. Write it as $\delta\mu$ integrally, subtract $L\mu$, and
repeat. The remaining top forms on single charts agree. They define a global
section of $C^n$, necessarily $(h/f^n)\tau$ with $h$ integral and supported
on $n\Delta$. On $U=\operatorname{Spec}K[x_1^{\pm1},\ldots,x_n^{\pm1},1/f]$
this form and $p^{e_n(m)}(g/f^m)\tau$ differ by the differential of a global
regular form since $U$ is affine. $\square$


# Denominators of individual Laurent monomials

**Corollary 5.1 (coordinates on the open complement).** Suppose $p\ge n$.
Write $P_k$ for the integral Laurent polynomials supported on $k\Delta$ and
$\partial_i=x_i\partial/\partial x_i$. Suppose integral complements have been
chosen through pole $n$ that give the rational graded bases of
CHK [@chk, section 3]: in degree one a complement to $Rf$ in $P_1$, and in
each degree $2\le k\le n$ a complement to
$fP_{k-1}+\sum_i(\partial_i f)P_{k-1}$ in $P_k$. Include $\tau$ in degree zero.
In this basis the coordinates of $p^{e_n(m)}[(g/f^m)\tau]$ are integral.

*Proof.* Apply Theorem 1.1. For $k\ge2$ write the numerator
$r+fg_0+\sum_i g_i\partial_i f$ using the integral splitting.
Differentiating $g_i/f^{k-1}$ times the signed invariant $(n-1)$-form omitting
$d\log x_i$ replaces the last two terms, in cohomology, by
$g_0+\sum_i\partial_i g_i/(k-1)$ at pole $k-1$. Division by $k-1$ is integral
because $1\le k-1<p$. Iterate, then split off $Rf$ in degree one. $\square$

Write $C_k(g)=[(g/f^k)\tau]$ and $L=C_n(P_n)$, the module of cohomology classes with integral representatives at pole $n$. The next result uses this module as its reference for integrality at every prime. Normalize $v_p(p)=1$ and set $v_p(0)=+\infty$.

**Theorem 5.2 (denominator of a Laurent monomial).** Let $k\ge1$ and $u\in k\Delta\cap\mathbf Z^n$. Set $s=v_p(k)$ and $a=\min(s,v_p(u_1),\ldots,v_p(u_n))$. Then

$$ C_k(x^u)\in p^{\max\{-e_n(k),\;s-a-e_n(k+1)\}}L. $$

*Proof.* Theorem 1.1 gives the first bound. Put $\tau_i=(-1)^{i-1}d\log x_1\wedge\cdots\widehat{d\log x_i}\cdots\wedge d\log x_n$. Differentiating $(x^u/f^k)\tau_i$ gives

$$ u_i C_k(x^u)=k C_{k+1}(x^u\partial_i f). $$

Here $\partial_i=x_i\partial/\partial x_i$, so the multiplier is the signed exponent $u_i$. The numerator on the right is supported on $(k+1)\Delta$. If $a<s$, choose $i$ with $v_p(u_i)=a$ and apply Theorem 1.1 at pole $k+1$. Multiplication by $k/u_i$ gives the second bound. If $a=s$, that bound already follows from $e_n(k)\le e_n(k+1)$. This includes $u=0$. $\square$

**Corollary 5.3 (the pole $np$).** For $n\ge2$ and $p>n$, only exponents in $p\mathbf Z^n$ can attain the loss of $n-1$ digits relative to $L$ at pole $np$. Indeed $np<p^2$, so $e_n(np)=e_n(np+1)=n-1$. If a coordinate of $u$ is a unit, Theorem 5.2 gives $p^{n-2}C_{np}(x^u)\in L$. $\square$

**Compact primitive coordinates.** CHK use interior monomials to describe the compact primitive part over $K$ [@batyrevmixed; @chk, section 3]. To apply a precision bound in a prescribed basis, identify its rational space $W$ in the open cohomology as in CHK, and let $B_W$ be the $R$-span of that basis. If $p^b(L\cap W)\subseteq B_W$, any class in $W\cap p^{-h}L$ has coordinates in $p^{-h-b}R$: multiply it by $p^h$, then by $p^b$. Thus $b=0$ suffices to transfer the bound unchanged. For a given interior basis the index requires a separate integral comparison.

# A row of the CHK controlled matrix

Let $\Delta$ be normal, as in CHK: every lattice point of $t\Delta$ is a sum of $t$ lattice points of $\Delta$ for $t\ge1$. Fix integral linear maps $A_0,\ldots,A_n:P_{n+1}\to P_n$ giving the CHK splitting in degree $n+1$,

$$ h=A_0(h)f+\sum_{i=1}^n A_i(h)\partial_i f. $$

Their existence is the splitting hypothesis here. The row calculation needs only the displayed identity and integrality of these maps. Choose $\nu\in\Delta\cap\mathbf Z^n$, $\mu\in d\Delta\cap\mathbf Z^n$ with $d\ge0$, and $j\ge0$. For $g\in P_n$ put $H_i=A_i(x^\nu g)$, $k=d+n+j$ and $w=\mu+j\nu$. Store the output polynomial in $P_n$, with the factor $x^w$ kept separately.

**Theorem 6.1 (precision of a controlled row).** Define the integral numerator operator

$$ M_j g=k H_0+\sum_{i=1}^n(\partial_i+w_i)H_i. $$

Then $C_{k+1}(x^{w+\nu}g)=C_k(x^wM_jg/k)$. In the row indexed by $v\in n\Delta\cap\mathbf Z^n$, the coefficient before division is

$$ [x^v]M_j g=k[x^v]H_0+\sum_{i=1}^n (v_i+w_i)[x^v]H_i. $$

Set $s=v_p(k)$ and $a_v=\min(s,v_p(v_1+w_1),\ldots,v_p(v_n+w_n))$. If $g$ is known modulo $p^N P_n$ and the splitting is fixed exactly, then $[x^v]M_j g/k$ is known modulo $p^{N+a_v-s}R$. Negative exponents here denote fractional ideals. In particular, a row preserves all $N$ digits when $v+w\in p^s\mathbf Z^n$.

*Proof.* Substitute the splitting for $x^\nu g$, multiply by $x^w$, and differentiate $(x^w H_i/f^k)\tau_i$ as in Theorem 5.2. The product rule gives $\partial_i(x^wH_i)=x^w(\partial_i+w_i)H_i$. This proves the cohomology identity, which is CHK Proposition 3.1 written with $M_j=R_{\mu,\nu}+jS_\nu$. On the monomial $x^v$, $\partial_i+w_i$ acts by $v_i+w_i$. Every multiplier in the displayed row has valuation at least $a_v$. An error in $p^N P_n$ produces an error in $p^N P_n$ in each $H_i$ by integral linearity. Division by $k$ proves the claim. $\square$

**Proposition 6.2 (exact precision for a fixed splitting).** Let $m_{v,t}=[x^v]M_j(x^t)$ for $t\in n\Delta\cap\mathbf Z^n$. If the row is nonzero, set $b_v=\min_t v_p(m_{v,t})$. For input errors ranging over $p^NP_n$, the possible errors in output row $v$ are exactly $p^{N+b_v-s}R$. A zero row has zero error.

*Proof.* The possible errors are the ideal generated by the entries $p^N m_{v,t}/k$. In the discrete valuation ring $R$, an entry of smallest valuation generates this fractional ideal. It is attained on one monomial input. Theorem 6.1 implies $b_v\ge a_v$; a particular splitting can give extra cancellation. $\square$

Theorem 6.1 concerns a single matrix with a specified input error. CHK Corollary 3.2 composes such matrices. The errors in the rows after one step can be correlated. A sharp estimate for the whole product would require controlling those correlations or computing the product itself.

# Two examples

**Example 7.1 (the ambient coefficient).** On the toric line take $f=1-x$, $g=1$. The exponent $e_1(m)$
is zero for every prime and every $m\ge1$. The equality of Theorem 1.1 reads
$$
 \frac{dx}{x(1-x)^m}=\frac{dx}{x(1-x)}
 +d\left(\sum_{j=1}^{m-1}\frac{1}{j(1-x)^j}\right).
$$
It follows by summing the finite geometric series after differentiation.
At $m=p+1$ the displayed primitive contains $1/p$, while the reduced form
is integral. At the fixed point $x=0$ the coefficient of $d\log x$ in the
original form is $1$, illustrating the ambient coefficient in Lemma 3.1.

**Example 7.2 (two rows of one controlled matrix).** Let $n=2$, $p=5$, $\Delta=\operatorname{conv}(0,e_1,e_2)$ and $f=1+x+y$. This simplex is normal. On every face containing a zero, a logarithmic derivative is a unit at that zero, so $f$ is nondegenerate. In degree three, assign every monomial divisible by $x$ to $A_1$ after removing a factor of $x=\partial_1 f$. Assign the remaining nonconstant monomials to $A_2$ after removing $y=\partial_2 f$. For the constant monomial use $1=f-x-y$. This defines an integral splitting on the entire monomial basis.

Choose $d=0$, $\mu=0$, $\nu=e_1$ and $j=3$. Every monomial of $x^\nu g$ is assigned to $A_1$, hence $M_3 g=(\partial_1+3)g$ and $k=5$. On the six monomials $1,x,y,x^2,xy,y^2$, the numerator matrix is diagonal with entries $3,4,3,5,4,3$. The $x^2$ row keeps all its digits because its full exponent is $(2,0)+(3,0)=(5,0)$. Every other row can lose one digit. These are coefficients of the stored polynomial; the example makes no sharpness assertion for its cohomology class.

# Bibliography {.unnumbered}

::: {#refs}
:::
