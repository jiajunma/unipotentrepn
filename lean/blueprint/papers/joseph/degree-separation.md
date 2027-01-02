# The degree bound on the supported simple types

[Counting v4, Proposition 3.22(a)](https://github.com/jiajunma/unipotentrepn/issues/721) ·
[The first simple column](first-column.md) ·
[The degree separation task](https://github.com/jiajunma/unipotentrepn/issues/884)

## B10. Support detected by one operator

Let $G$ be a group, let $I$ be a complex subspace of its group
algebra and let $U$ be a simple complex representation. We say
that $I$ acts nontrivially on $U$ if some $a\in I$ has $U(a)\ne0$.
This test only uses the action of the specified subspace.

Suppose $I$ acts nontrivially on $U$. Choose $a$ as above and $x$
with $U(a)x\ne0$. Every nonzero intertwiner $T:U\to P$ is injective
since its kernel is invariant. Hence
$$
                   P(a)Tx=T(U(a)x)\ne0.
$$
If $I$ annihilates $P$ this excludes all nonzero intertwiners, so
the dimension of their space vanishes.

Suppose instead that $S$ is simple and there are intertwiners
$i:S\to P$ and $q:P\to S$ such that for every $a\in I$ there is
a linear endomorphism $B_a$ of $S$ with $P(a)=iB_aq$. The preceding
inequality gives $qTx\ne0$, since $iB_a$ carries zero to zero.
Thus $qT:U\to S$ is nonzero. Its kernel is zero and its image is
all of $S$ by simplicity. It is an isomorphism. In particular, if
$U$ is not isomorphic to $S$, the dimension of intertwiners from
$U$ into $P$ vanishes. No assumption on the dimension of $P$ was
used in either conclusion.

## B11. Apply this to the actual principal span

Keep the notation and Verma comparison hypotheses of B6–B9.
Let $d$ be the order of $u$ and $I$ the image under the Verma
coordinate map of its principal basal span. Assume the order at
each label of its double cell is at least $d$, and the order at
each strictly reached label is strictly greater than $d$.
For $e<d$ every generator indexed by the cell acts as zero in
degree $e$ by the coefficient vanishing theorem. The entire span
of these generators therefore belongs to the kernel of the
degree $e$ action. So does the image of the strict space by
strict vanishing applied in degree $e$. Their sum equals $I$ by
B6, proving vanishing for all of $I$. This remains valid for
an empty strict part.

At degree $d$ suppose the rank and two line comparisons of B9
hold and the integral subgroup is the whole Weyl group. The
actual coefficient $c_u$ belongs to $I$ by the cell summand of
B6. Its restriction to the column $S$ is nonzero since it
reaches the nonzero generator from the normalized vector of B8.
Thus $I$ acts nontrivially on this simple representation, whose
first degree is $d$ with multiplicity one.

Let $U$ be any other simple type on which $I$ acts nontrivially.
The preceding lower vanishing excludes occurrence below $d$ by
B10. At $d$ use the inclusion and projection from the actual
block theorem. Equality of the image with the set of all $iBq$
supplies exactly the required factorization for each $a\in I$.
The second part of B10 excludes occurrence at $d$ too. Consequently
any degree where such a type occurs is strictly greater than $d$.
For $d=0$ only the factorization argument is needed.

Passage from the right constituents to their supported duals and
equality of their first degrees under duality are separate.
So are order growth, the geometric rank and line identities,
the proper integral subgroup and specialness.

[The dual of a right constituent](right-dual.md) is supported when the constituent embeds in the actual span.
