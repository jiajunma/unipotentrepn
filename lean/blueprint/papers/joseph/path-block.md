# The first block on the whole representation

[Counting v4, Proposition 3.22, (3.19)](https://github.com/jiajunma/unipotentrepn/issues/880) ·
[One column](rank-column.md) · [Paths](column-paths.md) ·
[The supported comparison](incomplete-rows.md)

## B1. Right translates separate the column

Let $P$ be a finite-dimensional complex representation on $V$ of
a finite group $H$. Use the same letter for the action of its
complex group algebra $A$, with $[h]$ the element supported at $h$
with coefficient one. Assume $P(c)x=\ell(x)v$ for all $x$, where
$v$ and $\ell$ are nonzero. Set $U=Av$ inside $V$ and write $S$
for the restriction to $U$. The [rank-one calculation](rank-column.md)
shows $S$ is simple, occurs once and $\ell$ is nonzero on $U$.
In particular it applies also when $\ell(v)=0$.

Every nonzero $z\in U$ generates $U$ by simplicity. Choose $u\in U$
with $\ell(u)=1$. Since $u$ is a finite linear combination of the
$P(h)z$, at least one $\ell(P(h)z)$ is nonzero. The corresponding
$P(c[h])z$ is a nonzero multiple of $v$. Restricting this equality
to $U$ proves that the endomorphisms $S(c[h])$ have zero common
kernel. The use of all right translates avoids any requirement
that $S(c)$ be idempotent.

## B2. A lift in every two-sided span

Let $B$ be any endomorphism of $U$. For the map taking $z$ to
$(S(c[h])z)_{h\in H}$ the kernel is zero by B1. Thus $B$ factors
through this map, by extending linearly from its image to the finite
product. The coordinate maps give endomorphisms $A_h$ with
$B=\sum_h A_h S(c[h])$. Use the existing matrix lift $M_S$ with
the inverse convention for the action of a group element in its
coefficient. By the kernel expression and the right multiplication
identity for this lift,
$$
              M_S(B)=\sum_{h\in H} M_S(A_h)\, (c[h]).
$$
For a complex subspace $I$ of $A$ containing $c$ and closed under
left and right multiplication by $A$, each $c[h]$ belongs to $I$.
Multiplication on the left and addition give $M_S(B)\in I$.

Let $i:U\to V$ be the inclusion. It is equivariant and injective.
By Maschke choose an equivariant $q:V\to U$ with $qi=1$. The
inclusion is nonzero since it contains $v$ in its image. Use
the dimension-one conclusion of the rank calculation in
`matrix_lift_multiplicity_one`. The lift on this single copy then
satisfies
$$
                       P(M_S(B))=i B q .
$$
This proves the lower inclusion on the full space $V$ even if
$P$ has other simple constituents.

## B3. The upper inclusion and the kernel

Take a family $c_j$ with nonzero rank-one formulas on $V$, and a
base label $j_0$ with $c=c_{j_0}$. Let every label be reachable from
$j_0$ along a relation preserving the row line or the column line
at every step. Reachability includes the length-zero path. Assume
$$
              I=\operatorname{span}\{c_j\}+K
$$
is closed on both sides as in B2, with $K$ a subspace acting by zero.
Repeated labels are allowed, and $K$ may be zero. Every column
generates the same space $U$ by [path constancy](column-paths.md).
Thus each $P(c_j)$ takes values in $U$, and so does the action of
every linear combination and every element of $I$. Also $c\in I$
by its own label.

For $a\in I$ and $x\in V$ we now have $P(a)x=iqP(a)x=iS(a)qx$.
The first equality uses that $iq$ fixes $U$. The second uses
equivariance, extended by linearity to $A$. Therefore
$$
 \{P(a):a\in I\}=\{iBq:B\in\operatorname{End}_{\mathbf C}(U)\}.
$$
The reverse inclusion is B2. Further, $P(a)=0$ implies $S(a)=0$
by restriction, and the displayed factorization proves the converse
on $I$. This identifies the kernel there. The argument does not
require $K$ to exhaust that kernel.

To apply the result to the signed basal basis one still needs the
first-degree rank identities, the order and line comparisons on the
actual arrows and vanishing of the strict part. The first simple
type must still be identified with the special one and the remaining
bimodule constituents must be determined.

[The two actual basal spans](basal-split.md) split the principal space and identify the available left and right actions.
