# Recovering a classical label from parabolic tests

[Counting v4, p. 27](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=27) · [#731](https://github.com/jiajunma/unipotentrepn/issues/731) · [#732](https://github.com/jiajunma/unipotentrepn/issues/732) · [The two projections](maximal.md)

We follow the recovery principle of
[Folz-Donahue, Jackson, Milev and Noël, §§2–5](https://arxiv.org/abs/1810.05556).
Only partial-sum bounds and their equality cases are needed.
We derive them from two permutation modules. In type $D$,
an initial mismatch fixes the order of the two partitions
and one additional list of tests recovers the remaining entries.

## B1. Reduction to factors and the sign test

A reduced finite crystallographic system is an orthogonal
sum of irreducible ones. By I3–I4 the complete nonempty
list of diagrams consists of $A,B,C,D$ and
$G_2,F_4,E_6,E_7,E_8$, with the rank-one diagram included
in $A$. Use $D$ for the branched diagrams of rank at
least four. The empty diagram gives one representation
and the test at the empty subset is nonzero.

Every irreducible of a direct product is a tensor product
of irreducibles, uniquely, by the matrix blocks of L9.
The identity trace, length polynomial and normalized
Hecke presentation also tensor. Concretely $H_{(x,y)}$
is the tensor of the two standard elements by the simple
rule, so the block traces show that the Schur elements
multiply with the ordinary specialization labels. Least
symmetric degrees add by expanding the symmetric power
of a direct sum. Thus a product is special exactly when
each factor is, by the individual inequalities in X3
and the equality test U5. For any subset of generators
the two averages of Y6 tensor over the factors, so
the collections $\tau$ form their Cartesian product.

Here is a general way to read the parabolic sign tests.
For a module $V$ let $N_r$ be its negative space for a
simple $r$. There is a simultaneous coordinate basis for
the $N_r$. First take the regular module, with basis
$c_u$ by Y4. For a direct summand $V$ of a sum of
regular modules, choose a commuting projection onto $V$.
It preserves each $N_r$ and hence all sums and intersections
built from them. On $V$ these subspaces are their projected
images, because they split under the idempotent and its
complement. In particular the distributive law for the
lattice of coordinate spans persists. More explicitly,
set $M_S=\bigcap_{r\in S}N_r$ with $M_\varnothing=V$.
In order of decreasing cardinality choose in $M_S$ a
basis of a complement to $\sum_{r\notin S}M_{S\cup\{r\}}$.
These choices give a basis of $V$ in which $M_S$ is spanned
by the choices indexed by supersets of $S$. Indeed they
span by descending induction. At the time $S$ is processed
its intersection with the sum of all previously processed
$M_T$ is $\sum_T M_{S\cup T}$ by distributivity, exactly
the sum being complemented. This proves independence.
Every finite module is such a summand by L9.

By Y6, $\tau_V$ consists of the indices of the nonzero
complements. Equivalently, if $n_S$ counts the chosen
vectors for $S$ then
$$
 \dim\operatorname{Hom}_{H_I}(\operatorname{sgn},V)
           =\dim M_I=\sum_{S\supseteq I} n_S,\qquad
                         \tau_V=\{S:n_S>0\}.                \tag{T}
$$
Thus $\tau$ determines which parabolic sign multiplicities
are nonzero. Conversely the full multiplicities determine
$\tau$ by subtraction in descending order. Every nonzero
module has nonempty $\tau$, so projection of a product
collection recovers the individual ones. The sign test
is unchanged on conjugating the subgroup, because the
determinant restricts to its sign.

## B2. Symmetric groups from two permutation modules

For a partition $\lambda$ of $m$ write $\lambda'$ for
the column lengths. With rows of size $\lambda_i$ let
$M_\lambda$ be the representation on ordered decompositions
of the letters into sets of those sizes, and $N_\lambda$
its sign twist. These are induced from the trivial and
sign characters of the row subgroup. For partitions
$\lambda,\kappa$,
$$
 \dim\operatorname{Hom}(M_\lambda,N_\kappa)
     =\#\{\text{zero-one matrices with row sums }\lambda
                              \text{ and column sums }\kappa\}.
$$
Indeed a map is given by a row-subgroup invariant in
the signed permutation space. Each orbit contributes
one if its stabilizer has trivial sign and zero otherwise,
by transporting the coefficient of one basis vector.
The orbits are the matrices of intersection sizes:
bijections of the intersections give the required
row permutations. The stabilizer is the product of the
symmetric groups on the intersections, giving the claim.

For any $j$ columns their sum is at most
$\sum_i\min(j,\lambda_i)=\sum_{i\le j}\lambda'_i$.
In particular for $\kappa=\lambda'$ all initial bounds
are saturated. Each row must have its ones as far left
as possible and this gives one matrix. Semisimplicity
gives a unique common constituent $S^\lambda$ of
$M_\lambda,N_{\lambda'}$, once in both. If the same
constituent arose for another partition then the two
crossed matrices would imply the opposite partial-sum
bounds between the column partitions and hence equality.
There are as many partitions as cycle types, hence as
many as simple modules by the dimension of the center
in L9 and its basis of class sums. This proves exhaustion.
Sign twist gives $S^{\lambda'}$ by interchanging the
two permutation modules. The empty partition gives
the unit at $m=0$.

It follows that for $S^\lambda$ a sign test on disjoint
blocks of sizes $a_i$ can succeed only if the size sum
of **any** $j$ blocks is at most $\sum_{i\le j}\lambda'_i$,
by the cross calculation with $M_\lambda$. It succeeds
with multiplicity one for the list $\lambda'$ in any
order, including zero padding. All such lists give
parabolics up to conjugacy by using consecutive intervals.
Thus $\lambda'$ is the largest list in lexicographic
order among successful decreasing lists. This proves
separation for $A$ without requiring a formula for
general tableau multiplicities.

## B3. Labels for the two signed groups

Use the permutation and sign-change models of I4.
The normal diagonal subgroup of the full signed group
$B_m$ has characters indexed by subsets $J$ of the
letters, taking the product of the signs on $J$.
Write $a,b$ for the sizes of the complement and $J$.
Every simple has one orbit of weights for this subgroup,
by splitting into simultaneous eigenspaces. Its weight
space at $J$ is simple under the permutation stabilizer
$\mathfrak S_a\times\mathfrak S_b$: a proper submodule
would give a proper sum of translates. Conversely a
simple of that stabilizer, extended by the indicated
diagonal character, induces a simple, since any submodule
splits by weights and its intersection with each weight
space is either zero or full. This proves existence,
uniqueness and exhaustion with labels $(\lambda,\mu)$
where the two permutation factors are $S^{\lambda'}$
and $S^{\mu'}$. We use **column** partitions for these
labels. Letters in $J$ have the second color.

Let $D_m$ be the subgroup of even sign changes, of
index two with quotient character $\delta$ equal to
the product of all signs. Twisting by $\delta$ interchanges
the colors. The inner product of two restrictions to
$D_m$ is the sum of the original inner product and
the one with the second module twisted by $\delta$.
This follows by writing the subgroup indicator as
$(1+\delta)/2$ in the character average. Thus a pair
of distinct partitions gives one simple indexed by
the unordered pair. A pair of equal partitions gives
two distinct simples once each, interchanged by any
odd sign change since otherwise a proper summand would
be stable under the whole group. No further coincidences
are possible by the same inner product, and restrictions
exhaust because the regular representation restricts to
copies of the regular representation.

## B4. Tests and recovery with ordered colors

Consider disjoint ordinary permutation blocks of sizes
$a_i$ with a last signed block of size $k$, summing
to $m$. The signed block can be $B_k$ in type $B,C$
or $D_k$ in type $D$. They give standard parabolics:
order the ordinary blocks first and take the terminal
chain or fork on the last $k$ letters. Size zero means
omission, and $D_1$ means an unused singleton. For
$D_2$ use the two fork tips and for $D_3$ the last
three vertices. When there is no signed block use
the ordinary chain in $D_m$ and also its conjugate
by a sign change on the last coordinate, obtained
by exchanging the two tips. Zero ordinary blocks have
no effect. These conventions allow ordered lists,
not necessarily decreasing.

For $B_m$ restrict the module of B3 to these blocks.
To see a sign on the $B_k$ block its letters must all
be of the second color by diagonal weights. On a
$D_k$ block all letters must have one common color
because the character must be trivial on every pair
of sign changes there. Both choices are possible at
this stage, including for $k=1$. For a chosen orbit
of colorings, with $a_i=l_i+r_i$ letters of the two
colors in each ordinary block, the sign space is the
corresponding sign space at one coloring for its
stabilizer. Indeed determine a vector by that component,
transporting it to every other component with the
permutation signs. The consistency condition is
exactly the sign condition at the stabilizer. Its
permutation factors are the blocks of sizes $l_i$ and
$r_i$ on the respective colors, with $k$ added to
the appropriate list as one more block. B2 applies
separately to these lists. In particular every subset
of $j$ entries on either color has sum bounded by the
first $j$ parts of $\lambda$ or $\mu$. Conversely
any such splitting giving the two column lists exactly,
in any order, succeeds. This also computes the test
on a nonsplit $D_m$ restriction.

In type $B,C$ first take $k=0$. The maximum decreasing
ordinary list is $\alpha=\lambda+\mu$ componentwise.
The summed bounds of B2 give this upper bound on every
initial sum and the column lists attain it. Fix the first
$i-1$ ordinary sizes to be $\alpha_1,\ldots,\alpha_{i-1}$.
Their sums force both colors to saturate their bounds
separately at every prefix. The largest possible last
signed size $k$ is now precisely $\mu_i$: apply the
second-color bound to these $i-1$ blocks and the signed
one. It is attained by extracting the part $\mu_i$ as
the signed block, leaving $\lambda_i$ as one ordinary
size and the subsequent $\alpha_j$ intact. Recover
$\lambda_i=\alpha_i-\mu_i$. This works for zeros,
singletons and one empty partition.

## B5. Unordered colors and the two split types

For $D_m$ first use only ordinary blocks. For each of
the two choices of chain of B4 record the greatest
decreasing successful list. If one collection were
empty, count its maximum as smaller than all lists.
For distinct partitions both maxima equal
$\alpha=\lambda+\mu$ because the entire restriction
is simple and exchanged chains act by conjugate
matrices in the signed group. When the partitions
coincide, the test for $\alpha=2\lambda$ on the
whole restriction has multiplicity one. All prefixes
force both colors separately and the stabilizer
calculation of B4 has just one orbit of colorings
with one-dimensional sign space by B2. Exactly one
constituent passes, and on the exchanged chain the
other passes. No larger list can occur on either
by the partial-sum bounds. Thus unequal maxima
detect the split case, the larger divided by two
recovers $\lambda$, and its chain identifies the
constituent.

Suppose the two maxima agree. As in B4, after fixing
the ordinary prefix through $i-1$ at $\alpha$ the
largest possible $D_k$ size is
$M_i=\max(\lambda_i,\mu_i)$. The upper bound applies
to either choice of the common color and either
extraction is attained. Let $s$ be the first index
where $2M_s>\alpha_s$, which exists because the
partitions are different. The earlier entries are
equal, and name the colors so $\lambda_s=M_s$.
Keep the ordinary prefix through $s-1$ and the
signed size $k=\lambda_s$ fixed. The signed block
is forced into the first color by the strict
inequality. Among the remaining ordinary sizes the
largest decreasing list is
$$
         \lambda_{s+1}+\mu_s,\quad
         \lambda_{s+2}+\mu_{s+1},\quad \ldots .
$$
Indeed to bound the first $j$ entries of this tail,
use the bound on $s+j$ first-color blocks including
the signed one and on $s-1+j$ second-color blocks,
subtracting the already saturated entries. The
displayed list attains all bounds by the two column
lists. With zero padding, $\mu_s=\alpha_s-\lambda_s$
is known. The displayed entries recover successively
$\lambda_{s+1},\mu_{s+1},\ldots$ by subtraction using
$\alpha$. This determines the unordered pair even
if the first mismatch is in the last row.

B1–B5 prove separation by $\tau$ for all ordinary
irreducibles of any product of the classical factors,
without a specialness assumption.
