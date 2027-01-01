# The induced character and the degree over a real orbit

[JAMS, Appendix A.1, pp. 92–93](https://doi.org/10.1090/jams/1082) · [Single action](limit.md) · [#709](https://github.com/jiajunma/unipotentrepn/issues/709) · [#286](https://github.com/jiajunma/unipotentrepn/issues/286)

There is a qualification to the generality of Definition A.2.
Over a real orbit we must count **all** the flags. The
stabilizer index counts one orbit of flags. This distinction
can affect A.3 even for a full parabolic normalizer meeting
every component. We give the general proof first, then a
family showing the difference. The single-plane calculations
for Proposition 9.5 admit the simpler coefficient as stated.

Write $P=MU$. Use the real reductive groups and given actions
of [T1–T7](trace.md) with any form as in (A.1). Here lower
case Gothic letters are real Lie algebras, with a complex
subscript for complexification. For a real nilpotent
$M$-orbit $S$ of dimension $2d$ and $b=\dim U$ put
$$
 \begin{split}
  Y(S)&=G\times_P(S+\mathfrak u),&
  q([g,z])&=\operatorname{Ad}(g)z,\\
  F_S(x)&=\{gP:\operatorname{Ad}(g^{-1})x\in S+\mathfrak u\}.
 \end{split}                                                     \tag{M1}
$$
Keep the full prescribed components. For normalized induction
from a given action $\sigma$ of $M$ with wavefront cycle
$\sum_S c_S S$ in the convention (L2), the answer is
$$
 \sum_S c_S \sum_{\substack{O:\ \dim O=2(d+b)\\
                          F_S(x_O)\ne\varnothing}}
                 |F_S(x_O)|\,O,\qquad x_O\in O.                 \tag{M2}
$$
Here $O$ runs through full real $G$-orbits. Only top $S$
occur on the input. No existence theorem for a smooth
realization or equivalence of categories is used.

## M1. The real parabolic chart

In the derived algebra use the Killing form and its
positive metric obtained by pairing with the negative
Cartan involution. The complex root description gives
$\mathfrak p^\perp=\mathfrak u$ on the derived part.
Thus $\mathfrak p=\mathfrak l\oplus\mathfrak u$ with
$\mathfrak l=\mathfrak p\cap\theta\mathfrak p$, by
taking the metric complement of $\mathfrak u$ inside
$\mathfrak p$ and restoring the centre. The intersection
is a Lie subalgebra projecting isomorphically to the
Levi quotient. Its adjoint algebra is stable under metric
adjoints.

Let $Z$ be the element of this Levi on the ambient derived
part dual by the Killing form to the functional
$\operatorname{tr}_{\mathfrak u}\operatorname{ad}$.
It is central in the Levi and real. It has strictly
positive eigenvalues on $\mathfrak u$. Indeed in the
quotient Levi its Cartan coordinate is dual to the sum
of the radical roots, twice the difference of ambient
and Levi half-sums. Pairings of this sum with simple
coroots are zero in the Levi and strictly positive
outside, since the Levi positives there have nonpositive
pairings. The Killing form used on the quotient is
well defined since the radical pairs to zero with
the parabolic. On the successive levels by root height
outside the Levi the action depends only on the Levi
projection. It is semisimple since the operator commutes
with its metric adjoint. The opposite levels have
negative weights by duality. The centralizer Lie
algebra is exactly $\mathfrak l$. The involution
negates $Z$ by the trace definition on the opposite
radical, which is the dual Levi module.

Every lift of the same element of the Levi quotient
in $\mathfrak p$ is conjugate to $Z$ by a unique
element of $U$. Solve in order of increasing positive
weight. In weight $r$ the new conjugating coordinate
enters with coefficient $-r$ and all other terms use
lower weights only. Exponential coordinates on the
parabolic radical give triangular multiplication by
the finite upper triangular exponential and logarithm,
also on its canonical lift through a cover. Since
the trace functional and quotient form are invariant
by $P$, this proves $Z_P(Z)\simeq P/U$. A different
Levi has the central lift of the same element, so
conjugate and transport $\sigma$ to use $M=Z_P(Z)$.

In the polar decomposition of an element centralizing
$Z$, the metric adjoint of its adjoint action also
fixes $Z$ by $\theta Z=-Z$. Both polar factors then
fix $Z$, and the noncompact factor belongs to the
identity component of the centralizer by taking
positive powers. Thus $M$ has compact group
$K_M=K\cap M=K\cap P$. The last equality follows
since $K\cap P$ preserves the metric Levi and the
trace element. Also
$\mathfrak g=\mathfrak k+\mathfrak p$ by adding the
Cartan transform to each negative weight vector.
Hence the compact orbit of the identity flag in
$G/P$ is open, closed by compactness, and meets
every component by the polar decomposition of $G$.
It is all of $G/P$. Multiplication has smooth local
sections by the tangent sum. Every invariant
nondegenerate form pairs opposite weights perfectly,
so restricts nondegenerately to $\mathfrak m$ and
identifies $\mathfrak u=(\mathfrak g/\mathfrak p)^*$.

## M2. The dense complex orbit with a prescribed Levi orbit

Take the connected complex adjoint groups on the derived
parts and one connected complex Levi orbit $S_c$ through
a point of $S$. Use the complex partial flag of
[O3](../joseph/orbits.md#o3-the-upper-bound-and-a-dense-parabolic-orbit).
For $t\in\mathbb C$ take the incidence with fibre
$$
                 tZ+\overline{S_c}+\mathfrak u_{\mathbb C}.
$$
It is stable under the parabolic and closed by the
opposite charts. Its image in the parameter line times
the Lie algebra is closed by projectivity. Indeed at an
empty projective fibre all monomials of high enough common
degree belong to the homogeneous ideal by the radical
test. The matrix expressing generation in that degree
still has full row rank on a neighbourhood. At fixed
$t$ the source dimension is $2d+2b$ by
[O1](../joseph/orbits.md#o1-dimension-and-images)
and real tangent complexification. The part with Levi
coordinate on the boundary has smaller dimension.

For $t\ne0$, $e\in S_c$, the centralizer algebra of
$tZ+e$ is the Levi centralizer of $e$, since on each
nonzero weight space the adjoint operator is an
invertible scalar plus a nilpotent. The orbit has
dimension $2d+2b$. The closure of these orbits with
the parameter is an irreducible cone of dimension
$1+2d+2b$ by O1 and scaling by a triple on the Levi.
Its coordinate ring $A$ is a standard graded domain.
Multiplication by $t$ is injective, so the cumulative
Hilbert function of $A/tA$ through degree $j$ is
$\dim A_j$. Summing once more gives the cumulative
function of $A$. By the two-sided growth bounds of
[O7](../joseph/orbits.md#o7-dimension-of-a-good-symbol-and-growth)
the cut at zero has dimension $2d+2b$, including
when that number is zero.

The cut lies in the closed image at zero. This image
is irreducible of dimension at most $2d+2b$ and consists
of nilpotents by triangularity in the levels with
nilpotent diagonal and zero central coordinate. By
finiteness of the nilpotent list it has a single dense
orbit of dimension $2d+2b$, meeting
$S_c+\mathfrak u_{\mathbb C}$. The boundary of $S_c$
contributes no point of this orbit by equivariance and
dimension. Over the orbit the fibres are finite by O1
since all have the same dimension and the source and
target dimensions agree. The centralizer Lie algebra
fixes each such flag by finiteness. Hence for a point
$z$ in the standard slice on this orbit
$$
    \mathfrak g_{\mathbb C}^z\subset\mathfrak p_{\mathbb C},
 \quad [\mathfrak p_{\mathbb C},z]
   =T_{z\bmod\mathfrak u_{\mathbb C}} S_c+\mathfrak u_{\mathbb C}.
                                                                  \tag{M3}
$$
The second equality follows by containment and dimension
$2d+b$. This argument applies separately after any
component change of the Levi data.

## M3. All top real flags

On each connected real Levi orbit plus $\mathfrak u$
the maximal rank condition of M2 holds on a dense
relatively open set of full measure. Its complex version
holds on a nonempty Zariski open of the irreducible
smooth slice. The real orbit has full real tangent
in its real form by L1. A holomorphic function vanishing
on a real open patch vanishes in a complex neighbourhood
by Taylor expansion in real coordinates. Such a patch
is Zariski dense by the dimension drop in O1. The omitted
analytic zero sets have measure zero. In a box use a
nonzero Taylor coefficient in one variable, apply
induction to the coefficient function and use isolated
zeros on the remaining lines, then take a countable
cover. These arguments include a point.

At each such top point (M3) holds over the reals by
taking real parts. Thus each $P$-orbit there is open
in the slice by the differential of the action. This
proves that the orbits of Definition A.1 are precisely
those in (M2), since a smaller orbit cannot meet the
slice in a relatively open subset. Over each top $x$
the real flags are finite. On each component of
$G/P$ send a real flag to the complex adjoint flag
of its Lie parabolic, first using a representative
of the component to identify the complex flag type.
The map has injective differential since the
parabolic Lie algebra is its own normalizer by
bracketing with $Z$. Each fibre is closed and
discrete on the compact component and hence finite.
The relevant complex flags are among the finite
fibres of M2 for a finite list of complex Levi orbits.
This proves finiteness also on covers.

The orbit set of $Z_G(x)$ on $F_S(x)$ identifies
with the orbit set of $P$ on $O\cap(S+\mathfrak u)$
via $gP\mapsto P\cdot\operatorname{Ad}(g^{-1})x$.
Equality means exactly that representatives differ
by left multiplication by a centralizer element and
right multiplication by $P$. The stabilizer of $gP$
is conjugate by $g$ to
$Z_P(\operatorname{Ad}(g^{-1})x)$. Hence
$$
           |F_S(x)|=\sum_{[z]\in P\backslash
                        (O\cap(S+\mathfrak u))}
                           [Z_G(z):Z_P(z)].                     \tag{M4}
$$
Each term is the cardinality of a coset space. No
normality or equality between the terms is required.
Full preimages through central covers leave the
flags and indices unchanged.

## M4. The normalized section trace

Use probability $dk$ on $K$, hence probability $d\dot k$
on $K/K_M$. Write $dB$ for its tangent density on
$\mathfrak g/\mathfrak p$. Fix Haar measures on $M,U$
with tangent measures $dY,dR$. Normalize Haar measure
$dg$ on $G$ by tangent product $dB\,dY\,dR$. The two
reductive groups are unimodular by the invariant form.
For $\Delta(m)=|\det(\operatorname{Ad}(m)|_{\mathfrak u})|$
the formula on $g=kmn$, $m\in M,n\in U$, is
$$
 dg=dk\,\Delta(m)\,dm\,dn.                                      \tag{M5}
$$
Indeed $dm\,dn$ is left Haar in the order $mn$, since
left multiplication acts on the radical by translations
depending on $m$. The displayed weight gives right Haar
by the Jacobian of conjugation on $U$. Both sides are
left $K$- and right $P$-invariant with the same density
at the identity by tangent normalization, integrating
out $K_M$ with probability.

Use the Hilbert space of T2 for $\sigma$. On square
integrable compact sections take left translation after
extending by
$$
             F(kmn)=\Delta(m)^{-1/2}\sigma(m)^{-1} F(k).
$$
It is locally bounded and strongly continuous. For a
compact translating set the fibre factors and Jacobians
of base changes are bounded by M1 and compactness.
Continuous sections are dense by compact convolution.
A copy of compact type $E$ is determined by its evaluation
$E\to\sigma$ at one, a $K_M$-map. Projecting first on $E$
gives continuous matrix functions, and the inverse rule
sends $v$ to $k\mapsto A(k^{-1}v)$ for such a map $A$.
Thus the multiplicity is at most $C\dim E$ by (T1)
on the constituents of $E|_{K_M}$. These are the same
finite sections as for the given smooth action since
the finite vectors in the fibre are unchanged and
smooth. Hence (T2) and its trace estimates hold on
the induced space independently of a length argument.

For $f$ smooth and compactly supported on $G$ this gives
$$
 \Theta_I(f\,dg)=\int_K
   \Theta_\sigma\left(\left[
   \Delta(m)^{1/2}\int_U f(kmnk^{-1})\,dn
                                      \right] dm\right)\,dk .   \tag{M6}
$$
Indeed in $g^{-1}k=k'p^{-1}$, $g=kp{k'}^{-1}$, inversion
in (M5) gives $dk'\,dm\,dn$ for $p=mn$. The kernel from
$k'$ to $k$ is the integral of
$f(kmn{k'}^{-1})\Delta(m)^{1/2}\sigma(m)$ against these
last two measures. First take $f$ finite under both
compact translations. The kernel then has finitely
many scalar matrix entries as functions of $k,k'$ on
a fixed finite list of $K_M$-types in the fibre. Indeed
left and right $K_M$ translations of the $m$ test move
onto $k,k'$, conjugating $n$ with absolute determinant
one when needed. The kernel factors through the
covariance projection
$F(k)\mapsto\int_{K_M}\sigma(l) F(kl)\,dl$ and has image
in its range by the same changes of variables. Expanding
in rank-one kernels gives the integral of the diagonal
trace also on that range. This proves (M6). It is a
continuous distribution identity, since the $M\times U$
integrals have common compact support for fixed compact
support in $G$, and derivatives there are controlled.
Compact approximation as in T2 proves it for all $f$.
No pointwise character values enter.

## M5. Scaling and the missing Fourier variables

In (M6) use the test for $Q_h(f)$ in (T3) with Schwartz
symbol $f$ on $\mathfrak g^*$. The group test relative
to Haar measure is
$h^{-\dim G}\chi(X)\check f(X/h)/j_G(X)$ at $\exp X$
with $j_G(0)=1$. Choose $\chi$ invariant under $K$
and so small that $mn$ lies in a fixed product chart
at one. Substitute $m=\exp hY$, $n=\exp hR$. The power
outside the scaled Levi trace is
$h^{-\dim G+\dim M+b}=h^{-b}$. Precisely,
$$
    h^b L_h^I(f)=\int_K L_h^\sigma(f_{h,k})\,dk,
   \qquad
    \check f_{0,k}(Y)=\int_{\mathfrak u}
                            \check f(\operatorname{Ad}(k)(Y+R))\,dR .
                                                                  \tag{M7}
$$
Here $\check f_{h,k}$ is the integral in $R$ of the
same transform with $Y+R$ replaced by
$W=h^{-1}\log(\exp hY\exp hR)$, multiplied by
$$
 \chi(hW)\,j_M(hY)j_U(hR)\Delta(\exp hY)^{1/2}/j_G(hW).
$$
Insert smooth cutoffs identically one on the preimage
in this chart, and take the cutoff in $L_h^\sigma$
equal to one over its $m$ support. The map to $W$
has linear part the sum and comparable norms on the
chart. Derivatives of fixed positive order of the
rescaling are uniformly bounded by the chain rule.
Thus the integrands converge in Schwartz topology
uniformly on $K$, by convergence on bounded sets
and rapid tails in $(Y,R)$. Integration over $R$ and
Fourier transformation preserve the convergence.

Use coordinates from a complement of $\mathfrak p$,
$\mathfrak m$ and $\mathfrak u$. Integration in $R$
and the positive-sign transform in $Y$ give by
Fourier inversion
$$
 f_{0,k}(\eta)=(2\pi)^{-b}\int_{\mathfrak u}
       f(\operatorname{Ad}(k)(\eta+v))\,dv,                     \tag{M8}
$$
with $dv$ dual to $dB$ by M1. Extension of the Levi
functional by the form kills $\mathfrak u$. An ambiguity
of extension from $\mathfrak p$ is translation in $v$.
The tangent Haar factor is one in these bases and
$\operatorname{Ad}(k)$ has absolute determinant one.
The sole untransformed dual integral has dimension
$b$, giving the power in (M8).

Apply (L1) to the Levi with its equicontinuity. Then
$h^{d+b}L_h^I(f)$ tends to the sum with coefficients
$c_S$ of the pushforwards by $q$ of
$$
       d\dot k\ d\beta_S(\eta)\ (2\pi)^{-b}\,dv                 \tag{M9}
$$
in the compact presentation of (M1). The densities are
well defined by invariance under $K_M$. All the integrals
are absolutely convergent by L5 and rapid decay, since
the linear embeddings of $\mathfrak m\oplus\mathfrak u$
are uniformly bounded below over $K$.

## M6. The exact density and the coefficient

At a top point $z=\eta+v$ of the standard slice every
vertical tangent is $[B,z]$ with $B\in\mathfrak p$
by (M3). Every tangent $[X,z]$ to the orbit is reached,
by varying the flag with the compact part of $X$ and
using the remaining parabolic variation in the fibre.
The differential of $q$ is therefore an isomorphism
there by dimension. On two vertical tangents the
Kirillov form is
$$
            \langle z,[B,B']\rangle
              =\langle\eta,[\bar B,\bar B']\rangle,
$$
where the bars denote Levi projection. Its restriction
is pulled back from the Levi orbit. In particular a
pure $r\in\mathfrak u$ pairs to zero with the vertical
space. Its pairing with a flag tangent represented by
$X\in\mathfrak k$ is, in the order flag first,
$\omega_z([X,z],r)=\langle X,r\rangle$, by writing
$r=[B,z]$ and using invariance.

In a basis of flag directions, tangents to $S$ and
radical directions, the top exterior power divided by
the factorial must therefore use all $b$ flag-radical
pairs. The remaining factor is the divided top power
on $S$. In absolute value the first factor is the
product of the dual densities $dB\,dv$. This proves
$q^*\beta_O=(\mathrm{M9})$ by (L2), since
$(2\pi)^{-d-b}=(2\pi)^{-d}(2\pi)^{-b}$, also at all
other flags by compact translation. The complement
is null by M3 on each fibre. On the top set integrate
on injective charts with a partition of unity, or
use disjoint measurable pieces from a countable chart
cover. Every point contributes exactly $|F_S(x)|$
times by change of variables, independent of the
representative $x$ by equivariance.

This proves (M2), the corrected form of Theorem A.3,
for every given inducing action in the stated range.
It is the leading character cycle since M2–M3 give
at least one top orbit per nonempty input and L4
gives positive coefficients, so the limit is nonzero
for a nonzero action. The leading expansion in
physical variables follows as in L6, using the
uniform estimates of M5. For the zero action both
sides vanish. For $P=G$ the flag is a point and
the same calculation gives the identity. With one
$P$-orbit in each intersection (M4) gives exactly
the index of Definition A.2. This proof of the
induction formula has not used an associated-cycle
comparison.

## M7. Why the sum in (M4) can matter

Here is a counterexample to the single-index assertion
in unrestricted generality. We use real algebraic matrix
groups extended by permutation of two isomorphic factors.
For any $a\ge2,b'\ge1$ let
$$
 H=\mathrm{GL}_{2a}(\mathbb R)\times\mathrm{Sp}_{2b'}(\mathbb R),
 \quad Q=Q_{a,a}\times Q_{\rm Siegel},
 \quad G=(H\times H)\rtimes\langle s\rangle,\quad
 P=(Q\times Q)\rtimes\langle s\rangle ,
$$
where $s$ interchanges the copies and $Q$ stabilizes an
$a$-plane and a Lagrangian. This is a real reductive group
with a Cartan involution preserving the interchange,
an invariant sum of trace pairings and compact polar
decomposition. The subgroup is the full parabolic
normalizer. In each factor the block Lie algebra preserves
only the indicated nonzero proper member of the flag,
by the diagonal blocks and the whole upper radical.
The interchange normalizes both the grading and the
standard Levi. Use $A$ for the Levi orbit with regular
nilpotent, zero on the two successive linear blocks and
zero on the Siegel Levi. Use $B$ with the two linear
entries reversed. In the full Levi $M$ of $P$ take the
single orbit
$$
                     S=(A\times B)\ \cup\ (B\times A).
$$

In the linear factor the top orbit for either choice
has one block of size $a+1$ and $a-1$ blocks of size
one. To verify this directly, for choice $A$ the image
is in the $a$-plane and the restriction to the plane
is regular. If $x^a\ne0$, its chain of length $a+1$
already accounts for all possible rank, so the plane
is $\operatorname{im}x$ and is unique. Conversely
on this Jordan shape that plane works. For $B$ the
plane must be $\ker x$ by the same rank calculation
on the quotient, and conversely that plane works.
In each case $x^a\ne0$ is open and dense in the
slice, since the last link can be chosen in the
off-diagonal block. A real Jordan chain gives the
same full linear orbit in both cases.

In the symplectic factor the radical is the space of
real symmetric blocks from the dual Lagrangian to
the Lagrangian. Invertibility is open dense. The
Lagrangian must then be both image and kernel, and
conjugacy is precisely congruence of this block by
the induced linear change on the Lagrangian. In
particular positive and negative definite blocks
give distinct real orbits. Take $x=(x_+,x_-)$ with
the indicated common linear shape in each copy and
oppositely definite symplectic blocks. This is a top
point by the open intersections just proved. There
are two possible assignments of $A,B$ to these
copies. Each gives a unique pair of flags in
$G/P=(H/Q)^2$. They differ since
$\operatorname{im}x_{\rm lin}\ne\ker x_{\rm lin}$
when $a\ge2$. No element centralizing $x$ can
interchange the copies, since the definiteness
signs differ. The remaining centralizer fixes both
flags by their descriptions as images and kernels.
Hence $|F_S(x)|=2$ and **both indices in (M4) equal
one**. Even equality of the indices does not suffice.

## M8. This difference occurs for a character

For the regular entry use the normalized real linear
principal series induced from the trivial representation
of the full diagonal subgroup along the upper Borel.
Use the trivial representation on each zero entry.
Here are details about the input for this application.
Use smooth compact sections on the real complete flags.
These are a smooth Fréchet action of moderate growth.
For the linear group the covariance is given by
orthogonal triangular factorization of $g^{-1}k$.
The successive diagonal absolute values are the ratios
of consecutive volumes of its initial columns. Those
volumes and their inverses are bounded by powers of
$1+\|g\|+\|g^{-1}\|$, by the exterior powers of the
map and its inverse. The successive normalized columns
are obtained by projections and divisions by these
positive diagonal values. Thus the entries, the
normalizing weight and every fixed compact derivative
have polynomial bounds, by the product rule and the
same bounds for inverse volumes. This proves the
claim with the usual smooth seminorms, also for the
finite products and permutations below.

The compact-finite pair is admissible by M4 and in
one central block. For the latter assertion evaluate
a central word at one after PBW ordering with the
upper radical on the left, then the diagonal and
the opposite radical. The first factors from the
upper radical vanish by the section covariance on
differentiating left translation at one. The weight
under the diagonal is zero, so a surviving word
has only diagonal letters. These act at one by
the fixed scalar differential including the half
trace. Compact translation commutes with the
central word since the complex linear group is
connected, giving the assertion everywhere.
By [the finite detector](../../src/chapters/written_detector.tex#L207)
and (FT3), the finitely many types for this block
detect every nonzero subquotient. Indeed any nonzero
such subquotient contains one generated by a finite
compact span to which the finite-generation version
applies. Exact projection and admissibility then
bound the length of every strict chain, so this
pair has finite length. The argument works on the
product before adjoining the interchange, with
one block per summand, by using the central words
in each factor. The two summands are exchanged
by $s$, and the length cannot increase by adding
this action.

For the linear principal series the calculation M1–M6
from the torus gives exactly the regular orbit with
coefficient one. A nilpotent with a single Jordan
chain is in the strictly upper radical and is open
there by the nonvanishing of its highest power.
The flag is uniquely its sequence of kernels. A
trivial representation has the mass one at zero
by direct evaluation. On the product use the two
assignments, taking the direct sum with interchange
acting by permutation of the factors. The character
near one is the sum of the two products by traces
on tensor products. For clarity, on product tests
the leading limits multiply. On coordinate boxes a
smooth compact test is a rapidly summable series
of such tests, by extending periodically in a larger
box and multiplying the Fourier series by separate
cutoffs. Integration by parts gives arbitrary inverse
powers of the indices and the uniform seminorm bounds
of L6 cost only a polynomial. This gives the same
leading distributions on all compact physical tests.
The divided Kirillov measures multiply by the block
form. Therefore the full Levi character has the
single leading orbit $S$ with coefficient one.
Equation (M2) gives coefficient two on $Gx$ while
the literal single-index prescription gives one.
The correction concerns the stated general range
including these disconnected groups. It does not
infer a failure for connected groups or change the
single-intersection computations below.
