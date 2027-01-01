# Matrix coefficients of powers of the peak

[Positive frequency bound](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The trace](trace-peak.md) ·
[Finite cover](concentrated-power.md)

We use ordinary finite matrices to construct the data in F2.
Let $K$ be a topological group. A unitary matrix action on a
finite index set $I$ has $T(1)=1$, $T(gh)=T(g)T(h)$,
$T(g^{-1})=T(g)^*$ and continuous entries. The last two algebraic
laws and the first imply both unitary identities, by taking $h=g^{-1}$
or replacing $g$ by $g^{-1}$. A coefficient on this group has the form
$$
       f(k)=\sum_{i\in I}a_i\sum_{j\in I} T(k)_{ij}v_j.
$$
The row $a$ is a complex linear functional. No conjugation of its
input is intended. Equivalently, this is $a(T(k)v)$ in coordinates.
The size, action, row and vector are all part of the existence claim.

## Direct sums and products

The constant $z$ is a coefficient on a singleton with the identity
action, row $z$ and column $1$. Scaling a coefficient scales its row.
A matrix entry is obtained by taking the two coordinate selectors.
To add two coefficients, index the new matrix by the disjoint union
and take the block diagonal action. The unit, product and adjoint
are computed separately on the two diagonal blocks, with zero off the
diagonal. Each entry is an old entry or the constant zero. Use the
disjoint union of the two rows and of the two columns. Split first
the inner sums and then the outer sum according to the two sides.
The mixed terms vanish, giving the sum of the two coefficients.
Induction on a finite set with the zero coefficient for the empty
sum now proves closure under all finite sums.

For the product use the Kronecker matrix $T(k)\otimes R(k)$.
Its entries are continuous products. The product law is the
Kronecker product multiplication rule, the identity is the product
of the two identity matrices and the adjoint is the product of the
adjoints. Take row $(a_i b_j)$ and column $(v_i w_j)$. For fixed
$(i,j)$ the inner sum factors as
$$
 \sum_{s,t}T(k)_{is}R(k)_{jt}v_s w_t
 =\left(\sum_s T(k)_{is}v_s\right)
  \left(\sum_t R(k)_{jt}w_t\right).
$$
Expand the right side by distributivity and commute scalar factors.
Multiplying by the new row and summing over $(i,j)$ yields the
product by the same argument. This proof includes empty index sets.
Iterating with constant $1$ at exponent zero proves closure under
every natural power.

## The conjugate and the real trace

Entrywise conjugation preserves the three action laws, since it
preserves one, sums and products and commutes with adjoint. It also
preserves continuity. Conjugating the row and vector as well gives
the complex conjugate value by distributing conjugation over both
sums. For the normalization needed here, use the scalar identity
$$
 \left(\tfrac12+\frac{\operatorname{Re}z}{2n}\right)_{\mathbb C}
 =\tfrac12+\left((2n)^{-1}\tfrac12\right)(z+\bar z).
$$
Indeed, embedding the real expression into the complex numbers gives
$1/2+(2n)^{-1}(\operatorname{Re}z)_{\mathbb C}$. The sum $z+\bar z$
equals the embedding of the real product $2\operatorname{Re}z$.
Distribute the embedding over this product and cancel the extra two
against the half. This also holds at $n=0$ with the totalized inverse,
though the peak application uses $n>0$.

For a complex linear isometric action $D$ with a finite nonempty
orthonormal basis $(e_i)$ and continuous orbit maps, take its matrix
in that basis. Composition gives the product law, and unitarity gives
the adjoint identity by multiplication by the inverse. The entry
$\langle e_i,D(k)e_j\rangle$ varies continuously by the orbit
hypothesis. Summing diagonal entries gives the trace $z(k)$. Take
the direct sum with the conjugate representation, giving the coefficient
$z(k)+\overline{z(k)}$. Scale its row by $(2n)^{-1}/2$ and add the
constant $1/2$. The [trace formula](trace-peak.md) and the identity
above identify this with the complex lift of $b(k)$ for $n$ the size
of the basis. Tensor powers give the coefficient for $b(k)^m$. Evaluate it at
$k^{-1}$ and use $b(k^{-1})=b(k)$. We obtain a single action,
row and column, independent of $k$ and of the later vector to be
approximated. This proves the algebraic coefficient identity in F2.
Using this action to construct the simultaneous projected
intertwiners and proving the derivative bounds are further steps.

For the [weighted projection test](height-change.md), right invariance suffices even when the height exceeds one on the subgroup.
