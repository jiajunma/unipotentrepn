# The matching modules and the type A packets

[Counting v4, §§2.4–2.5 and 7](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=49) · [C04](../../../../papers/BMSZ_JEMS_correction.tex#L285) · [#764](https://github.com/jiajunma/unipotentrepn/issues/764) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765) · [#766](https://github.com/jiajunma/unipotentrepn/issues/766) · [#771](https://github.com/jiajunma/unipotentrepn/issues/771)

All packets below consist of simple admissible finitely generated
pairs with their full compact action. The prescribed character on
a covering kernel is retained. Denote a dual row partition by
$\alpha$ and its transpose by $\beta$. Thus the columns of the
shape to be painted have lengths $\alpha_i$. Write $2\gamma$
for **two copies of each row**. Use the actual coset $\Lambda$
and the two residue factors of [T2](blocks.md).

## A1. The wall label

Within one nonempty residue factor the coordinates at the
neutral point are the union of the strings $\rho_{\alpha_i}$.
The multiplicities of their distinct levels are, up to order,
the column lengths $\alpha'_j$. Indeed a length $h$ string
has exactly the levels with $2|x|\le h-1$ of its parity.
Ordering levels as $0,1,-1,2,-2,\ldots$ for odd rows and
$1/2,-1/2,3/2,-3/2,\ldots$ for even rows puts each string on
an initial segment of length $h$. The wall subgroup permutes
the equal levels. This proves the stabilizer assertion of
(7.7) using the two factors separately.

For a symmetric group let $S^\mu$ be the representation of
[B2](../joseph/signatures.md). Its first degree is
$u(\mu)=\sum_j\binom{\mu'_j}2$ by F2. The sign test for
blocks of lengths $\mu'_j$ succeeds once there. By
[Y3](../joseph/maximal.md#y3-truncation-at-the-parabolic-degree)
its generic order is at least this sum and at most the
first degree. This proves equality for **every** $\mu$.
In the sign test for blocks of lengths $\alpha'_j$ a
successful $\mu$ must have $\mu'$ dominating $\alpha'$
by B2. Strict dominance makes the sum of binomials strictly
larger. In fact for decreasing padded lists $a,b$ of the
same total, the difference of twice the sums equals
$\sum_j D_j(a_j+b_j-a_{j+1}-b_{j+1})$, where $D_j$ is
the cumulative difference. With $D_j\ge0$, equality
forces $D_j=0$ at each drop of $a+b$. Between these
endpoints both lists are constant, so $D$ is linear and
zero there too. Thus $J$ retains only $S^\alpha$, once.
The least-degree $j$ gives that same type by the single
mirror line in Y3. After sign twist the answer is $S^\beta$
by B2.

This is also the ordinary Springer convention on the
transpose orbit. For a one-parity row list the integral
group is the full permutation group. The unique retained
type is the Goldie rank type of the greatest ideal by
C-3.33. By C-3.26 its Springer orbit is the dense orbit
of that ideal, which has diagram $\beta$ by
[P10](../parabolic/ideals.md#p10-the-linear-transpose-and-products).
For an arbitrary list the two separate calculations give
(7.7), since induction in the product is the tensor
product, sign is the product sign and the minimum order
requires equality in each factor. The empty factor uses
the trivial group and the empty diagram. By C-6.15 and
(7.2) the packet size is the product of the two coefficients
at these transpose labels, whenever the groups (6.19)
exist.

## A2. Induction from a matching stabilizer

Let $B_t\subset\mathfrak S_{2t}$ stabilize a perfect matching
as in R2. Its trivial induction is the permutation space
on matchings. The dimension of its commuting algebra
equals the number of orbits on ordered pairs of matchings,
since a commuting matrix is constant on each orbit of
entries. Superimpose the two matchings using two colors.
Every component is an alternating cycle of length $2a$,
including a doubled edge with $a=1$. The half-lengths
partition $t$. Conversely each such partition gives a pair
by drawing the cycles, and any two with these half-lengths
are related by matching starting points and edge colors
cycle by cycle. The dimension is therefore the number of
partitions of $t$.

For every shape $\mu$ of size $2t$ with even row lengths,
map its row permutation module to this space by sending
a tabloid to the sum of matchings internal to each row.
This commutes with relabeling. Fix a filling and alternate
its tabloid under the column permutations. Its image has
positive coefficient on the matching that pairs adjacent
columns $1,2$ then $3,4$ and so on in each row. Indeed the
two columns of a pair have identical height and their
permutations must be identical for each matched pair of
letters still to be in the same row. Conversely these
conditions suffice and the two signs always multiply
to one. In particular the identity contributes. By B2
the only simple in the row space supporting this column
sign is $S^\mu$, once. Thus all the asserted types occur.

Dividing the row lengths by two puts these types in
bijection with the partitions of $t$. By semisimplicity
the commuting dimension is the sum of squares of the
multiplicities, so these are all the types and each
occurs once. This is (7.14). The sign of $\mathfrak S_{2t}$
restricts to $\epsilon$, since swapping pairs is even.
Twisting the result gives precisely the shapes with all
column lengths even, each once, by B2. This is (7.10).
At $t=0$ the calculation uses one empty matching.

## A3. The two linear multiplicities

For the real group insert A2 into (29), inducing in stages.
By the [strip rule](../sommers/degrees.md) the two trivial
factors add successive horizontal strips $c,d$ to a shape
of even column lengths. Each permitted step contributes
once. Reading the three diagrams as prefix sets of
$\bullet,c,d$ gives exactly C-2.11 on the transpose shape.
Conversely the prefix diagrams give the two steps with
sizes the numbers of $c,d$ and initial size twice $t$.
There is no interchange of the two trivial factors in
the index set. For the quaternionic group R2 has just
the initial term, giving one all-dot painting if the
columns are all even and none otherwise.

For clarity the real count on the entire transpose is
$$
                         \prod_{h>0}(m_h+1),                     \tag{32}
$$
where $m_h$ is the multiplicity of the dual row $h$.
On erasing the letter $d$, the remaining height of a
column of height $h$ is $h$ or $h-1$, with its largest
even prefix dotted and the possible last box $c$.
The erased positions must form a suffix among equal
heights. Conversely these choices give weakly decreasing
remaining heights, even across successive different
heights. Taking their largest even prefixes preserves
that order. This proves the full inverse and (32).
A run of one height belongs to just one residue.
Thus (32) is the product of the two block counts.
The same factorization holds for the all-even test.
C-6.15 and A1 prove C-7.4 including the equality with
the representation count on the actual coset.

## A4. Unitary obstructions and signature count

In the unitary cases a nonempty packet first requires
$n_b$ even and $p,q\ge n_b/2$ by T3. Indeed all bad
coordinates must occur in hyperbolic pairs, each costing
one of each sign. This argument also works when no bad
factor group can be defined. For a determinant cover
in odd ambient dimension the good rows are even and the
bad total odd, so the packet is empty. If the first
tests pass, put $p_g=p-n_b/2,\ q_g=q-n_b/2$. The
bad term of R3 and (7.14) have a nonzero coefficient
exactly when $\alpha_b'$ has even rows. This says
$\alpha_b=2\gamma$, since the multiplicity of length
$h$ is the difference of consecutive column heights.
The coefficient is then one. This proves C-7.6.

For the good term of R3 use (7.14) and two successive
vertical strips $s,r$ by the strip rule. The starting
shape has even rows, dotted. The next letters give
exactly the two one-per-row additions of C-2.13.
The inverse reads the three prefixes and their sizes.
There are $2t$ dots and the two sizes obey $t+s=q_g$
and $t+r=p_g$. Thus the term counts exactly the paintings
of signature $(p_g,q_g)$. A1 proves the first equality
of (7.11) and the formula of C-2.15, since
$|\gamma|=n_b/2$. If $\alpha_b=2\gamma$ but the
signature range fails, there is no painting satisfying
the shifted signature, agreeing with the initial test.
The parity of the residual rank is the original parity
and the residual ordinary or genuine convention is the
same by T2. Therefore the good coefficient equals the
entire good packet size, proving (7.15) also when that
size is zero. At residual rank zero the empty painting
has signature $(0,0)$ and the prescribed central part
on the covering group of zero rank has dimension one.

## A5. Comparison with real nilpotent orbits

Represent the imaginary dual of the unitary Lie algebra
by self-adjoint operators $T$ for its nondegenerate
Hermitian form $H$ via $X\mapsto\operatorname{tr}(TX)$.
The trace is imaginary on skew-adjoint $X$. It is a
perfect pairing since multiplying by $i$ interchanges
the two real forms and the complex trace pairing is
nondegenerate. This convention fixes the choice of real
orbit for the count. The determinant cover acts via the
same group on the dual. Nilpotence and the complex
Jordan diagram are unchanged by this identification.

For each length $l$ the quotient
$$
 \ker T^l/(\ker T^{l-1}+T\ker T^{l+1})
$$
carries the form $H(x,T^{l-1}y)$. It is Hermitian and
nondegenerate. Indeed the radical test is
$T^{l-1}x\in(\ker T^l)^\perp=\operatorname{im}T^l$,
equivalent to the displayed denominator after lifting
a preimage and using $T^l x=0$. The quotient dimension
counts the length $l$ strings by the Jordan basis.
For the longest strings lift a diagonal basis with entries
$\pm1$ for this form. On the lifts and their iterates the
Gram matrix is block anti-triangular with this invertible
antidiagonal. If $D$ is that antidiagonal and $F$ the
current Gram matrix on the generators against their
$k$-th iterates, replace the generator matrix $V$ by
$V+T^{l-1-k}V(-D^{-1}F/2)$ for $k=l-2,\ldots,0$.
Here $H$ is linear in the second variable. The two
cross terms sum to $-F$ since $F$ is Hermitian. The
quadratic term and all changes at higher powers vanish.
Thus the chains split with just the signed antidiagonal
pairings. Continue on their orthogonal complement, which
is $T$-stable by self-adjointness. Shorter primitive
spaces are unaffected by removing the longer chains.
This proves existence and uniqueness up to the full
isometry group for every list of signs on the rows of
$\beta$, unordered among equal lengths. Conversely
these antidiagonal matrices construct every such orbit.
An even row contributes equal inertia indices. An odd
row gives one extra index of the sign of its middle entry.

For the same shape an odd row in C-2.13 must have just
one final letter $s$ or $r$, and an even row has only
dots or ends with $sr$. Use the positive sign for $r$
in the odd case and for the all-dot row in the even
case. In an equal-length run the $s$ endings precede
the $r$ endings and the all-dot rows precede the $sr$
endings, by the prefix tests. Across a strict drop
these tests are automatic. Indeed at a drop from even
$h$ the next dot prefix has length at most $h-2$,
and at a drop from odd $h$ at most $h-1$. In both
cases the next prefix through $s$ has length at most
$h-1$. This verifies the inverse construction. Inertia
is (2.5) and the zero diagram gives just the zero
orbit. For a good parameter P10 identifies the shape
with the actual dual orbit. This proves the second
equality in (7.11). Identifying which orbit occurs in
the distributional wavefront set requires a further
argument beyond this equality of cardinalities.
