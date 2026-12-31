# Cell comparison for pairs by tensoring at the top degree

[Counting v4, pp. 34–37](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=34) · [Tensor chapter, (C1)–(C5)](../../src/chapters/written_cells.tex) · [#801](https://github.com/jiajunma/unipotentrepn/issues/801) · [Regular comparison](families.md) · [The polynomial label](../joseph/special.md)

We apply the tensor chapter to the actual pairs. Its equations
and the arguments below are included together in the SHEAF
nodes. Only the coherent parametrization by simple classes is
used here. In particular the calculation does not use either
a classification by Cartan data or a count of representations
to establish the comparison on cells.

## V1. Objects and the two regular points

Take the tuple of Counting §4.1 with $U=U(\mathfrak g)$,
$K$ the given maximal compact, and $V$ the coherent space
of admissible finitely generated pairs for the given $Q_\iota$.
Write $H$ for the integral reflection group, denoted $H_0$
in R1. Work on one root-lattice coset in $\Lambda$.
Restriction identifies the coherent representations by T3
and identifies their bases by R1 at a common regular dominant
point. In particular the action used throughout is that of
$H$, even when the original coset stabilizer is bigger.
The pair category is closed under subquotients, finite
tensors and primary projections. Finite generation on
submodules follows by PBW and admissibility on tensors by
compact adjunction. Exactness of projections and finite
length are T2 and the pair length argument. T1 gives the
adjoint action on every component of the finite root-lattice
tensors. We retain the entire compact action on the pair.
The coherent space is finite by the Casian injection and
the Cartan finiteness calculation. Its basis consists of the
lifts $b_i$ of all simple classes by C-4.1 and R1.

For a real cell $C$ let $D$ be the double cell from R4,
and $\sigma_C=\sigma_D$ as in C-4.13. Existence and
uniqueness of this special type are X3. For every $b_i$
in $C$ we have a representative $k\in H$ of the left
cell in R1–R2. In particular at any regular dominant
$\eta$ on this root coset the simple pair $X=b_i(\eta)$
and the simple highest weight module $L(k\eta)$ have
exactly the same annihilator $I$. The degree of the word
filtration of $R=U/I$ is
$$
                 t=2(N-m_D),
$$
where $N$ counts the positive ambient roots and $m_D$ is
the first polynomial degree of $\sigma_D$. Indeed X5 gives
the variety and its dimension, and degree of cumulative
word growth equals dimension of the associated graded
support by L5. Thus $t$ is constant across $C$ and across
the regular dominant parameters. Strictly reached double
cells have strictly smaller $t$ by L9. These assertions
concern the annihilator quotient and impose no hypothesis
about a strict drop in the dimension of a simple pair
along real arrows.

Choose the separated regular output $\xi$ of (C1) on
the same root coset. We may vary both points. The
calculation of (C1) applies to every finite tensor used
below by T1–T4. The coordinates on the highest weight
side are $c_g$ for $g\in H$ in the integral part of the
ambient space. The integral part of the span and of the
strict lower span of $D$ give exactly the integral double
cell quotient by L9. Its right types are precisely the
family of $\sigma_D$ by X3. This justifies computing with
$\mathbf C H$ in (C1)–(C5).

## V2. Exact and generalized characters in the bimodule test

Use the category in (C2). A module has finite adjoint
generators, locally finite adjoint group action agreeing
with the commutator, exact right character $\chi_\eta$
and generalized left character $\chi_\xi$. The adjoint
group here is connected. Maps commuting with the two
algebra actions intertwine its action by differentiating
on finite submodules. No new action is required on $X$.
On the free modules $Q_E$ allow other generalized left
characters as well. The right module structure is always
through $A_\eta=U/U\ker\chi_\eta$. For subbimodules one
may take generators over the right Noetherian algebra
and enlarge them by their finite adjoint spans. They
generate on the left as well since commuting a Lie
generator through the adjoint span introduces only a
term in that span. Thus all presentations used in (C2)
have two finite free terms of the indicated kind.

For $M=M(\eta)$, projectivity comes from D6 and
the dominant Verma calculation. The category for
$\operatorname{Hom}(M,-)$ in (C2) consists of actual
Cartan weight modules in the indicated root coset, with
locally finite Borel action and finite generation. The
generalized block is allowed. Its projection followed
by taking the $\eta-\rho$ weight is exact since the
weight is maximal in that block. D6 identifies the
adjoint finite endomorphisms with $A_\eta$. Every tensor
image in (C2) has the required weight property since it
is a quotient of $E\otimes M$. The separation in the
reverse direction uses regularity of $\xi$ and the
same finite adjoint tensors. In particular the test
detects subobjects throughout the generalized left
block and does not require an exact left character on
the free terms.

In (C3) the submodule $I'B$ for a two-sided ideal is
an object of the same category. Indeed the ideal is
stable under the adjoint Lie algebra, hence under the
connected group on each finite PBW piece. The right
quotient condition is closed under subobjects and
quotients, so exactness and detection restrict to
modules killed on the right by $I$. Distinct simple
bimodules there have distinct simple images even if their
left annihilators coincide. It is this assertion, stronger
than equality of annihilators, that allows virtual
cancellation coefficient by coefficient.

## V3. Lower-degree errors and the ordinary action

For clarity, the leading coefficient $e$ used in (C4)
is computed separately on each side in degree $t$.
For any finite module over $U$ of degree at most $t$,
it is zero below that degree and additive in exact
sequences. Intersect a good word filtration with the
submodule and project it onto the quotient. These are
good since the associated graded algebra is Noetherian.
Changing finite generators shifts inclusions by bounded
amounts both ways and leaves the coefficient unchanged.
The Hilbert polynomial gives $t!e$ a nonnegative integer.
The same argument works for right modules and the
essential-ideal calculation in L5 applies on either side
of a prime quotient. The right module injection used
in (C4) is constructed solely with right coefficients.
Once in the far right term of (C4), right multiplication
by a regular element is a left linear injection from
a finite left module to **itself**. Its left cokernel
is small by additivity. No identification of left
and right leading coefficients of an arbitrary
one-sided submodule is being used.

The kernel after tensoring $S\hookrightarrow B$ with
$X$ is stable under the left action even though the
extension of multiplication by $u$ in (C4) is merely
right linear. Tensoring the composite into $S^a$ gives
multiplication by $u$ on every copy. Thus $u$ belongs
to the two-sided annihilator of the entire kernel,
as does $\operatorname{Ann}_{\rm left} S$. The quotient
by that larger ideal has smaller word degree. In (C5)
all module maps before and after tensoring are pair
maps except for the auxiliary extension, which is used
only to detect this annihilator. Compact admissibility
and finite length of $B\otimes_R X$ follow from the
surjection of $E\otimes X$ for finite adjoint generators
$E$. The diagonal compact action descends by covariance,
including on components acting trivially on the adjoint
factor. In particular a covering character of $X$ is
unchanged.

For the application put $B_F=\operatorname{pr}_\xi(F\otimes R)$.
The one projector works on the free tensor and on both
test modules. To see this first take the product of
central maximal ideals with the repetitions of the
Verma filtration. Each element of this product acts by
a matrix vanishing on $F\otimes M$. Its entries therefore
vanish in $A_\eta$ by D6. The polynomial projectors for
these finitely many primary parts work on reduction to
$R$ and on either balanced tensor. Thus (C1) and the
two exact identities following (C5) use precisely the
same list of coefficients at the two regular points.

## V4. The family and the stated ranges

Explicitly take a central matrix-block idempotent $z$
of $\mathbf C H$ outside the family attached to $C$.
It vanishes on the right of the integral quotient
for $D$ by X3. In the calculation using (C1)–(C5)
each simple constituent of $M/IM$ is in the integral
root coset, has annihilator containing $I$ and hence
lies in the left span of $k$ by T7. The output
$z[M/IM]$ is supported entirely on the strict lower
span. V1 bounds all those degrees strictly below $t$.
Exactness, distinctness and (C3) therefore kill the
coefficient of each degree-$t$ bimodule simple in
$B_z$. By (C5), $z b_i$ has zero coordinates of
annihilator degree $t$ for every $b_i$ in $C$.
The reachable span modulo its strict lower span just
retains the coordinates in $C$, all of degree $t$.
Thus no outside idempotent acts there. The matrix
decomposition of the finite group algebra proves
$$
        [E:V(C)]>0\quad\Longrightarrow\quad
                           E\approx\sigma_C .                 \tag{6}
$$

This proves the assertion called Conjecture 4.14 for
the pair classes under consideration. It applies to the
full range of C-4.24, including linear groups and the
real metaplectic groups with no integral factor of type
$F_4,E_6,E_7,E_8$. The proof of (6) uses neither those
exclusions nor a dual real group. In particular it is
independent of C-4.23 and supplies its conclusion for
all tuples satisfying its hypotheses. It leaves the
construction of a weak dual tuple in C-4.22 as a separate
question.

## V5. Distinct surviving pairs

For a dominant wall point $\nu$ in the permitted coset,
the nonzero values of the regular basis are **distinct**.
Choose a regular dominant $\eta$ and the isolating tensor
$F$ from T5, so projection at $\nu$ acts on the class of
a lifted simple $X$ by evaluation of its family. Put
$A=\operatorname{End}(F)\otimes U$, and use the tensor
action $\Delta$ and the common projection $p$ of T5 on
all such inputs. In the quotient at the right character
$\chi_\eta$, $p$ is idempotent and for every $a\in A$
$$
                         pap=\Delta(u)p
$$
for some $u$ independent of $X$. This is the corner
identity obtained first on the Verma and then modulo
its annihilator by D6. The diagonal compact action
preserves $p$ and acts covariantly on $A$.

Let $Y=F\otimes X$. If $pY\ne0$, then $A pY=Y$.
In fact any nonzero compact-stable $A$-submodule
of $Y$ is $F\otimes X_0$ by matrix units, with
$X_0$ a nonzero compact-stable submodule of $X$.
Also $pAy=0$ implies $y=0$, since the set of such
$y$ is a compact-stable $A$-submodule missing $pY$.
If $f:pY\to pY'$ is a pair isomorphism for two
such nonzero images, it commutes with $pAp$ by
the displayed formula. Therefore
$$
           \sum a_i v_i\longmapsto\sum a_i f(v_i)
                       \qquad (v_i\in pY)
$$
is well defined. Indeed a zero input gives an output
killed by every $pa$, by applying $f$ to the original
relation after $pa$ and using $v_i=pv_i$. Use the
detection just proved on $Y'$. The inverse extends
likewise, and the extensions commute with $A$ and
with the whole compact group by covariance. Matrix
units now give an isomorphism $1_F\otimes f_0$
with $f_0$ a pair isomorphism. Thus the original
simple classes were equal. Surjectivity of evaluation
and R2 show that the surviving classes give exactly
the simple basis at $\nu$, including at intersections
of several walls.

## V6. Negative spaces in the cell basis

We need a coordinate statement even for an integral
simple reflection $s$ whose wall misses the parameter
coset. The following auxiliary finite cover lets us
test this without changing the original compact action.

Let $A_0$ be the connected complex adjoint group. For
each simple vertex of the ambient semisimple root system
take a finite simple module $F_i$ of its fundamental
highest weight, with action $\rho_i$, as in W2 and the
orbit-sum construction. Take the identity component
$A_1$ of the group of tuples
$$
 (a,(u_i))\in A_0\times\prod_i\operatorname{SL}(F_i),
 \qquad u_i\rho_i(X)u_i^{-1}=\rho_i(aX)
$$
for all $X$ in the derived Lie algebra. This is a finite
cover of $A_0$. The graph of the Lie algebra acts by
exponentials in the component, with determinant one by
vanishing of trace on brackets. It maps onto $A_0$
since exponentials generate the connected group.
The kernel consists of scalars of determinant one by
simplicity, hence is finite. In particular $A_1$ is
connected complex semisimple and all the fundamental
weights occur as analytic Cartan characters. Pull
$G$ back over $A_0$ along this finite cover to get
$G_1$ with maximal compact $K_1$ the full inverse
image of $K$. Indeed this preimage is compact and any
compact enlargement projects to one of $K$. The
adjoint action is still inner, components remain finite,
and the analytic derived subgroup has finite center
because it maps onto the original analytic derived
subgroup with finite kernel. Thus this is again a
group in Harish-Chandra's class. The projection to
$A_1$ has central differential kernel and real-form
image at the Lie algebra level. Its weight group
contains all semisimple integral weights with zero
central coordinate.

Pull back the simple pair classes at the fixed regular
$\eta$ to $K_1$. These are still simple and distinct
by surjectivity $K_1\to K$. On the root coset the
coherent lifts pull back as well, since all adjoint
finite tensors pull back and primary projection is
unchanged. By C-4.4 for both groups, this identifies
the original integral action with that on the
corresponding subset of the enlarged regular basis.
In the enlarged coset the construction in T5 gives
a dominant point with stabilizer exactly $\{1,s\}$.
The initial weight correction and the subsequent
parabolic-face displacement there can both have zero
central coordinate. At this point the kernel of
evaluation is the negative space by averaging, and
it is the span of killed basis elements by V5 and R2.
Their indices are exactly the ones with $s b_i=-b_i$
by R3. Intersect with the indicated subspace to get
the coordinate assertion in $V$.

The assertion passes to a reachable coordinate
span and its cell quotient. Indeed $(1-s)/2$
projects onto the negative space, so the quotient
negative space is precisely the image of that of
the span. By Y6 we conclude
$$
                   \tau_{V(C)}=\{\tau_{b_i}:b_i\in C\}.
$$
In particular occurrence of $\sigma_C$ suffices
for $\tau_C=\tau_D$ as asserted in C-4.16. The
tests of a subrepresentation also succeed on the
ambient representation, C-3.36 gives the tests of
$\sigma_C$, and the reverse inclusion follows from
R3–R4. This implication uses no strict inequality
between growth degrees of real simples.

## V7. All left cells and the two projected tensors

Apply the argument in the tensor chapter after (C5),
in the section on reaching all the left cells.
The separated points and their successors are on the
root coset of V1. The multiplicity and positivity
statements for $T_y=\sum_g d(g,y)g$ are T4–T6 and R1.
Every column occurs on some actual adjoint tensor,
by the full row rank in T4 with the minimal tensor
lattice. In particular the matrices are common to
both simple inputs. In a second projected tensor
the first image may have generalized character.
The lift of the second idempotent by central filtration
in that section works simultaneously on both images
by taking the larger exponent. To see that the
sandwich is a matrix on the initial simple, extend
the second entries in $U$ to the whole first tensor
by its diagonal action. They commute with the first
projector because it is a module endomorphism. The
second output projector is a polynomial on the finite
common list of generalized characters by T2. This
verifies the two-test comparison for the given
compact action without any simultaneous splitting
assumption on the generalized block.

The span of the $T_y$ is the acting algebra, by
unitriangularity on $H$. The passage to a return path
uses the image of the composite **inside** the two
finite factors tensored with $X$. Its inclusion
gives the nonzero adjunction map in the tensor chapter.
Projecting the dual tensors to the initial block
preserves their map onto $X$. Each simple constituent
of the composite image represents a regular basis
vector at the output by R1, so (C1) applies to the
return even when the image is not semisimple.
A path through a nonzero matrix coefficient of a
group algebra element is a path for the group,
by choosing a group term with a nonzero coefficient.
Thus both the intermediate and the final real labels
used there are in $C$.

In the terminal comparison one can use C-3.29 or
L7 for strict left steps and V1 for constancy of
degree in the double cell. It follows that every
left cell of $D$ is represented in $C$, hence
$\tau_C=\tau_D$ by R3. This proves C-4.17, in fact
for every integral type. It proves the needed
surjectivity by arbitrary right coefficients. The
assertion in C-4.18 about the smaller prescribed
set of edge operations is distinct.

## V8. The weak-dual implication

Suppose given the tuple in C-4.20, so there is a
Coxeter identification and an isomorphism
$V(C^*)\simeq V(C)\otimes\varepsilon$. For $S$
a set of simple generators, the test $Q_{S'}R_S$
on the twist becomes $R_{S'}Q_S$ on the original
module, with $S'$ its complement. By averaging a
positive definite Hermitian product, both factors
are self-adjoint. The operator is nonzero exactly
when its adjoint $Q_S R_{S'}$ is nonzero. By V6
this makes the cell collections complementary,
proving C-4.21.

For completeness we derive C-4.23 using this duality
without (6). The real cell module is a subquotient
of the real cutoff at $D$. By C-4.10 the latter
embeds in copies of the two-sided span of $D$, so
every constituent $E$ belongs to a double cell in
that span. Indeed filter it by whole double cells
and apply X3. In the order of C-3.20 this says
$\sigma_D\le_{LR} E$. Apply the same argument on
the dual tuple to obtain
$\sigma_{D^*}\le_{LR}E\otimes\varepsilon$.
The sign reversal in C-3.21 gives
$$
          \sigma_D\le_{LR} E\le_{LR}
                            \sigma_{D^*}\otimes\varepsilon .
$$
By V7 on both tuples and the preceding complementary
tests, $D^*$ has exactly the dual collection of $D$.
C-3.38 therefore identifies the family of the right
endpoint with that of the left endpoint. The two
bounds give $E\approx\sigma_D$. This proves the
theorem with the stated four exclusions, and the
calculation itself permits those factors. The only
hypothesis about a second group here is the actual
weak-dual datum. For C-4.24 use V4 directly.
