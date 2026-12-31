# From the parity split to a simple induction

[Counting v4, Theorem 2.20 and Proposition 9.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=63) ·
[JAMS 2.1, 2.3 and 12.1](https://doi.org/10.1090/jams/1082) ·
[Separation](../../src/chapters/written_separation.tex) ·
[A common constituent](../../src/chapters/written_overlap.tex) ·
[#802](https://github.com/jiajunma/unipotentrepn/issues/802)

## S0. The two selections in C-2.28

The specified parameter $(3,1,1)$ is an orthogonal diagram
of size five with good parity for $C$. The only brace of
[I3](labels.md) has $(a_1,a_2)=(1,0)$ and the final $a_3$
is zero, so $(1,2)$ is primitive. With no selection the
two columns have height one. Common dots give one painting.
Otherwise the right letter has to be $s$ and the left one
can be $r,c,d$. Selecting the pair exchanges the increments
before the extra unit on the left. This gives a left column
of height two and no right cells, hence no dots. The letters
are weakly increasing, with $c,d$ individually allowed at
most once, so the column from top to bottom is $rr,rc,rd$
or $cd$. Conversely these all obey the prefix and strip
rules. Both sides of the signature equal total size two.
The two selections are distinct, and [C-2.27](paintings.md)
therefore counts $2\cdot4=8$ actual simple pairs.

## S1. The two sets in the count

Here first use the six groups of **Counting**. In particular
in $B,D$ keep the whole determinant-one compact subgroup.
Split the dual rows into $g,b,b$ as in [M2](../parabolic/mixed.md).
Write $b=(k_1,\ldots,k_l)$ in decreasing order and $m=\sum k_i$.
In the relevant case fix the stabilizer of the prescribed real
plane of size $m$. Take the residual group on the hyperbolic
quotient, subtracting $m$ from each ordered signature index
in the paper's doubled units. Thus in $B$ an empty good dual
diagram leaves a line. Include both possibilities for which
index of this line is positive, at their respective signatures.
At zero metaplectic size the group is still the kernel.

By [P12](../parabolic/ideals.md) the parabolic exists exactly
under the test of 2.19 and is unique up to conjugacy. This
is also transitivity under the compact group on the indicated
flags by the compact sections of N1. Its Levi acts on a
paired decomposition by the chosen linear map, the residual
isometry and the inverse adjoint. Hence for the special group
the residual isometry has determinant one. In the real and
quaternionic rows use the linear group of size $m$ and $m/2$
respectively, the latter integral since all $k_i$ are even.
In $M$ the quotient of the two covering factors by the common
diagonal kernel has the genuine product because both kernels
act by $-1$. On the linear inverse image the coordinate is
$w^2=\operatorname{sgn}\det$ and its character is $w$. It
has zero derivative and restricts on products as the product
of coordinates. These are the compact Levi identifications
of [J5](linear.md) and the lift in C1.

Use all columns $c$ consisting of a linear packet member
and a good packet member $N_c$. By C-2.12 and C-9.2 the
linear choices are determinant sign bits on the real
$k_i$ blocks, one suffix of signed copies in each run of
equal heights, with the common character just described
in $M$. In the two starred types there is exactly the
trivial character on each quaternionic scalar block. The
empty product denotes the prescribed scalar. There are
$P_b$ choices. By [C-8.7](paintings.md) the good choices
number $P_g$, with the given ordered signature and with
all primitive selections. The target contains exactly
$P_bP_g$ simple classes by the same corollary. In a
non-relevant case the target is empty, including the
other positive very even $D^*$ branch. The count uses
coherent multiplicities computed from the Cartan action.
It needs neither simplicity of an induced pair nor a
comparison of the standard and simple bases.

## S2. Nonzero columns and positive completions

For each $c$ form the normalized induction $J_c$ from
the two actual pairs. By N2 it is also the flag induction
with successive sizes $k_1,\ldots,k_l$ inside the plane.
The modulus on the refined stabilizer is the product
of the two moduli because the two radicals give
successive invariant quotients. On the good factor
use [A-2.4 and 5.2](../lifts/classification.md). In
positive orthogonal dimension every special simple
extends, and a full simple restricts simply, so carry
its positive form to the special simple. Restricting
that full unitary action realizes this pair since
compact finiteness is unchanged at finite index.
Its trace and its top support are invariant under the
outer reflection by the extension. On the other good
groups the indicated actions already give these positive
forms. The full and exact ideals agree on a nonempty
good $D$ or $D^*$ list by P11, since two odd rows
supply a zero coordinate. On the empty good space
read the prescribed scalar directly.

All scalar blocks are unitary. Thus normalized Hilbert
induction on the flag realizes $J_c$, by the compact
calculation of UH5. The same applies in two stages,
and the evaluation of N2 on compact-finite vectors
gives the same pair in either realization. A local
section with a nonzero fibre and a scalar bump has
positive norm, and compact-finite convolution detects
it by V1. Hence $J_c\ne0$. N6 gives admissibility
and finite length. By UH1–UH4 every subpair splits
orthogonally, its Hilbert closure is invariant and
the orthogonal projection intertwines the full group.

## S3. Rank, membership and non-merging

J1 for the refined flag gives the union of the strings
$\rho_{k_i}$ with the residual parameter. These are
exactly the target coordinates by half-neutrality,
with the correct Pfaffian value by P11 at a positive
very even end. All compact elements of the Counting
groups act by complex inner automorphisms and fix this
character. The hypotheses of [M6](../parabolic/mixed.md)
hold. The good factor is in its packet with nonempty
top by A-5.2 and A-5.3, and rank one at each point
in that support. On restriction to a special group
the same filtration gives the same fibre at each
point, so this assertion holds on every special piece.
At a scalar seed the assertion follows from dimension
one.

By P12 the corresponding induced pair and every
subquotient have the connected bound at this exact
central character. By [J2](linear.md) every simple
factor belongs to the target packet and has a nonempty
signed top. In the successive insertions M3 gives
zero excess. M6 says that a signed output in the
permitted orientation occurs exactly for a feasible
insertion from a supported signed predecessor, with
the same rank. Its predecessor is unique, since the
two added levels and their primitive pair can be
read at the cut length plus two. Iteration uses
$k_l,\ldots,k_1$ and does not distinguish two flags
by relabeling equal heights. In particular every
signed coefficient in $J_c$ is zero or one. Its set
of nonzero coefficients depends only on the residual
signed support and the common heights and orientation.

Use additivity of ranks under a composition series.
A repeated simple factor would give coefficient at
least two at any one of its top points. Two distinct
factors sharing a top point would do the same. This
proves (S1) including the disjointness assertion.
It does not yet bound the number of different factors
of the column by one.

## S4. The two quaternionic series

In $C^*,D^*$ A-5.3 gives one signed orbit per good
simple, with different orbits for different simples.
The linear factor is unique. Hence different columns
have disjoint supports by S3, and cannot even share
a simple factor. Each has at least one simple factor
by S2, and by S1 the number of columns equals the
number of target simples. The nonempty disjoint
sets of factors must thus be singletons covering the
target. S3 makes the multiplicity one. The same argument
uses the empty partition of the empty set when there
is no good choice. At positive very even $D^*$ this
argument applies to the unique relevant component.
At zero dimension it uses just the trivial group.

## S5. Length one and the actual inducing pair

Use [separation](../../src/chapters/written_separation.tex)
on the selected ordinary groups with a split axis. In $D$
use it only for positive residual dimension. The proof of (S2)
tests the actual compact kernel by finite matrices before
passing to arbitrary tests. In (S3) integrate the local
frame only after pairing against the invariant distribution.
On the separated open the equation (S5) holds in any one
of the specified axes, by the projected central word on the
line and the test pullback. In the flag incidence a pair of
eigenlines either stays inside the good factor or supplies
one linear line. In the former case differentiation eliminates
the term. Even when staying inside consumes the last
hyperbolic plane of a special good group, one can work on
each ordered-line component there. The invariant word is
the square of the single line coordinate. For a scalar
assignment the leftover determinant is just the internal
one of (S6). The leading absolute exponent and the sign
monomial recover every signed multiplicity. Finite compact
interpolation then separates the good trace. Thus distinct
columns are independent.

The dimension comparison S1 makes the column map an
isomorphism, so every target row is nonzero. For the
[common-constituent test](../../src/chapters/written_overlap.tex)
take a partial isometry between the two copies of a
shared constituent and zero on its orthogonal complement.
An intertwiner between the smooth Hilbert sections can be
tested at one flag. Its leading normal term gives (O5).
A residual line crossing a scalar block forces
$\gamma+h_j$ integral by the jets but strictly half-integral
by the squared central words. The remaining finite tensor
gives a surjection in one direction and an injection into
the dual tensor in the other. Thus sharing a simple implies
equality of the sets $R_c$ of residual signed top orbits.
This is immediate if the residual is zero or the flag is
empty.

Group columns by $R_c$ and rows by the group in which they
occur. Independence in each group and equality of the totals
give a square invertible matrix on each group. By S3 all
its columns have the same nonempty signed support. Each
supported orbit gives the all-ones row on the columns.
Therefore all these orbits have the same rank row on the
simples of the group. Each simple contributes on at least
one of the orbits, with coefficient one, so the common row
has all entries one. Every column consequently has sum
one. The matrix permutes the two bases.

If $D$ has zero residual and positive size, the real form
must be split by 2.19. Every dual row is even, the chosen
maximal plane gives the prescribed Pfaffian, and the flag
is exactly [C-9.3](bad.md) for the selected orientation.
The good factor is the scalar on the zero space. Thus its
length and multiplicity matrix are already known, separately
on each branch. For the starred groups use S4. For no
bad rows use the identity functor. In the metaplectic
case at $m=0$ the quotient of the product with the linear
kernel acts on the indicated genuine line times $N_c$
as the original genuine representation. This covers all
possibilities.

The module throughout is the actual normalized induction
of C-9.5 by S2. It is simple by the unit column and belongs
to the target by S3. Its strong class is still the one
calculated by [M6](../parabolic/mixed.md). Every term is
kept, even when more than one orbit occurs. The proof does
not need the separate assertion (9.4) about coherent families.

## S6. Classification on the specified group

Label the inputs by the actual pair classes. The above
permutation assigns exactly one output to each input and
has an inverse on the simple basis. Changing the adapted
basis inside a chosen plane acts on the factors by
conjugation. Compact changes act by the compact action.
Other inner changes act on the positive Hilbert realization
and carry compact types to the conjugate compact model.
In detail, for an acting element $a$ this is
$U(a)v$ with Lie action transported by $\operatorname{Ad}(a)$
and compact action by $aKa^{-1}$. Returning to the original
compact group uses the inverse transport. Thus a change of
coordinates introduces no new equivalence. In special even
dimension with a nonzero remainder, an outer change of
residual coordinates also preserves the good class by A-5.2.
With zero remainder use the prescribed maximal component.
For a different conjugate flag choose a compact transporter
as in S1. In the function model right translation of the
argument by the transporter identifies the two covariances
using the transported Levi action, commuting with left
translations. The root characters are unchanged under this
transport. This proves the same assertion for every relevant
parabolic. Outside that range S1 proves emptiness.

This proves C-2.20, including the four counts after it.
In $B,D$ the count is the linear count times the good count
under the two signature inequalities, zero otherwise. In
$C,M$ the count is that product without any signature
inequality. In $C^*$ the linear count is one, leaving the
good count precisely under the two inequalities. In $D^*$
one similarly obtains the good count exactly on a relevant
branch and zero on the other one.

## S7. Reading the normalized smooth action

For the comparison with a given smooth normalized induction
use the compact picture. Suppose the given smooth Levi action
has exactly the admitted pair on its compact-finite vectors.
This includes the smooth vectors of the completions in S2.
The compact-finite vectors of the smooth sections are exactly
the regular covariants of N1. Indeed a finite compact span
is evaluated at the identity in the given fibre. This
evaluation intertwines the compact Levi and therefore has
compact-finite image there. Translating recovers every
section as a finite sum of compact coefficients with values
in this image. Conversely such covariants extend by the
local compact and parabolic sections to smooth sections
since their finitely many fibre values have smooth orbit
maps. The same substitution differentiates to N1. In a
completed tensor of given smooth actions the compact-finite
fibre is the algebraic product on the finite types. Each
product projection has finite-dimensional range on the dense
algebraic tensor, closed in the completion, so retains
exactly that range. Central quotients keep just the matching
kernel types.

Compact-finite convolution converges in the smooth section
topology by V1. Any nonzero closed invariant subspace has
nonzero compact-finite vectors by the same convolution in
that subspace. They are Lie stable by differentiation and
closedness, since the compact span of a derivative is
contained in the image of the adjoint span times the old
compact span. For a simple induced pair this forces all
finite vectors, hence the whole representation. Each word
in the ideal kills all sections by continuity and density.
The unitary compact picture realizes the same pair with
the indicated sheet. These comparisons concern the actual
induced actions on hand. They require no globalization
theorem.
