# Mixed unitary packets and Remark 7.8

[Counting v4, pp. 51–52](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=52) · [The good orbit](unitary.md) · [The induced character](induction.md) · [The induction map](../counting/unitary.md#h8-the-normalized-unitary-map) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765) · [#767](https://github.com/jiajunma/unipotentrepn/issues/767)

We compute the real distributional wavefront sets of all
members in (7.16). The classification in H8 already follows
on pairs from the algebraic cycle and the count. Here we
use it to identify which actual representations are tested.

## R1. A single real unitary flag

Use a totally isotropic plane of dimension $r>0$ over
$\mathbb C$ and take zero on its linear Levi. Let
$a_i$ be the decreasing rows of the residual nilpotent
shape, padded with zeros. In the real self-adjoint
coordinates of F1 the full induced list is
$$
                 d_i=a_i+2\,\mathbf 1_{i\le r}.               \tag{R1}
$$
Keep exactly the signed points whose first $r$ rows,
shortened by two and with empty rows removed, give
the prescribed residual point with unchanged primitive
signs. Each such point has one flag.

To prove the assertion, let $R$ have rows $d_i$ and
any compatible primitive signs. The span $E$ of the
last vectors of the first $r$ chains is totally isotropic,
since each has length at least two in the antidiagonal
model of A5. It is intrinsic, since
$d_r\ge d_{r+1}+2$ and
$$
              E=\ker R\cap\operatorname{im} R^{d_r-2}.
$$
Here for $d_r=2$ use the whole kernel. The self-adjoint
operator kills $E$ and maps $V$ to $E^\perp$. The
operator on $E^\perp/E$ shortens the indicated chains
at both ends, preserving their primitive signs since
the new antidiagonal is the same. Conversely every
residual signed point occurs. Arrange each tie, lengthen
the prescribed rows by two and give either sign to a
new row. The signature increases by $(r,r)$ and the
construction yields the required flag. The full
unitary group carries that plane to the standard one
by dual frames as in E3, and the induced action on
the quotient uses its full isometry group. These
conditions are precisely membership in the slice,
since killing the plane forces the opposite diagonal
entry to vanish and the other off-diagonal entries
are in the radical. Multiplication by $i$ to pass
between skew and self-adjoint coordinates makes no
change in the subspaces or power ranks.

The complex orbit dimensions differ by $2b$ for
$b$ the real radical dimension. Indeed the columns of
the large shape add two columns of height $r$ to
the old multiset. The centralizer dimension computed
in F3 therefore increases by $2r^2$, the dimension
of the real linear Levi $\mathrm{GL}_r(\mathbb C)$.
Subtract from the ambient dimension change and use
the opposite-radical decomposition. Thus the constructed
points are top by M3. There can be no other top shape
by M2. Here the complexified ambient and Levi matrix
groups are connected, and every real residual point
has the given complex orbit.

For uniqueness take any qualifying flag $E'$ and put
$j=d_r-2$. Its induced quotient operator has rank of
the $j$-th power exactly $2r$ less than that of $R^j$,
by (R1), also for $j=0$. Restricting the domain to
$(E')^\perp$ loses at most $r$ in rank and passing
to the quotient loses at most $r$. Equality forces
$E'\subset R^j((E')^\perp)$. Since $E'\subset\ker R$
it equals the intrinsic $E$ above. This recovers
the residual sign test for every flag and proves
that its multiplicity in (M2) is one.

## R2. The whole real list for a packet member

Under (2.6) and (2.7) let $b_j$ be the rows of
$\check{\mathcal O}'_b$ and set $f_i=\#\{j:b_j\ge i\}$.
Let $a_i$ be the rows of the good transpose, with
the primitive signs of its member in F3. Pad with
zeros and stop when both lists vanish. Put
$$
                  d_i=a_i+2 f_i.                               \tag{R2}
$$
For the member in (7.16) the actual real leading
cycle consists of all primitive signed diagrams of
shape $(d_i)$ whose signs on positive $a_i$, read
at the lengths $a_i$, give that residual diagram.
Ignore signs on zero $a_i$ in this test. Each
qualifying diagram occurs with coefficient one.

In fact the trivial scalar flag of H7 realizes the
complex linear input, and normalized induction in
stages gives the single refined real flag with linear
sizes $b_j$ and good residual representation. The
Levi phase on the cover is
$z=z_0\prod_j\det h_j/|\det h_j|$ by H8, including a
covered residual group of size zero. Thus the flags
are unchanged and each actual linear action is the
trivial scalar in these coordinates. The prescribed
compact-finite pair is precisely the one in (7.16)
by N2. For its character use positive compact induction,
which has that same pair and is unitary. F4 therefore
permits this model on the full group. The joint input
cycle is the residual one of F3 with zero linear
entries by the product trace, since the scalar
actions are trivial.

A flag in the refined fibre is a succession of first
planes followed by flags in the corresponding
perpendicular quotients. If the whole point is top,
each residual point is top for the remaining flag.
Indeed the dimension bound of M2 at one step is
the residual orbit dimension plus twice that step's
radical dimension. The radical dimensions add under
refinement by grouping the strict blocks into the
outer radical and the radical in the Levi. A strict
inequality at any stage would therefore give strict
inequality at the top. Conversely top at every
stage gives equality and hence a top point. Apply R1
from inside out for existence and from outside in for
uniqueness. One adds two to the first $b_j$ rows
at each step, obtaining (R2). Within a tie of $d_i$
both $a_i$ and $f_i$ are constant by weak decrease,
so reading back is unambiguous. The unique real flags
give the claimed coefficients by (M2).

For the wavefront set, H8 gives the annihilator upper
bound at the invariant half-neutral parameter of the
full list. By P8 the set is the union of the closures
of precisely these real orbits. Distinct residual
members therefore give distinct sets. In fact their
lists of maximal orbits are disjoint by the recovery
above and (7.12). If a linear size list is empty use
the identity flag. When (2.6) or (2.7) fails the packet
is empty by the count and no lifts are asserted.

## R3. When more than one orbit occurs

Let $m_{a,f}$ count the indices with $(a_i,f_i)=(a,f)$
in the finite list. For each $a>0$ let $p_a$ be
the number of positive primitive signs at that length
in the good input. The number of distinct maximal
real orbits of the output is
$$
 \prod_{f>0}(m_{0,f}+1)
 \prod_{a>0}
   [x^{p_a}]\prod_{f\ge0}(1+x+\cdots+x^{m_{a,f}}),             \tag{R3}
$$
with absent factors one and each coefficient extraction
taken separately. Indeed R2 groups rows of the output
by exactly these pairs. At $a>0$ we distribute the
given positive count among the tie blocks. At $a=0$
all choices of positive count work. The additions
are balanced pairs of boxes in the signature, so there
is no further restriction. R2 proves that this list
is exhaustive.

Consequently a single orbit occurs exactly when no
new row is introduced and for each nonconstant split
of a tie at $a>0$ all its input signs agree. For
the latter condition, if there are two nonempty
blocks and both signs occur, some positive entry and
negative entry lie in different blocks. Exchanging
them changes the list of counts. If there is only
one block or only one sign the counts are forced.
Distinct maximal orbits have different closures by L1.
In particular for a pure bad pair of dual rows
$(r,r)$ in signature $(r,r)$ the residual group
has size zero. Take $r$ odd in the linear sector or
positive even in the covered sector, so that this is
a paired bad diagram. The unique member has $r+1$
maximal real orbits of shape $(2^r)$ by (R3).
This proves the possibility asserted in Remark 7.8
on both sectors.
