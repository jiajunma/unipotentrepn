# Diagonal extraction and unique factorization in matrix space

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Real upper equations](matrix-radical.md) · [Grades](three-grades.md)

## Upper support and real structures

Use a finite index set and a function $l$ with integral values in
$[-1,1]$. Use $C$ and $s$ from the upper equations, real linear,
preserving all grades, fixing the identity, with $C$ multiplicative
and $s$ reversing products. Write $E_j p$ for $p$ with all entries
off the grade $j$ set to zero. It is real linear, has image in
$G_j$, and fixes $G_j$. Put $D=E_0$. It kills grades one and two
because no entry has two different grades. Also $D(1)=1$ since a
diagonal entry has grade zero.

Consider **all** matrices $p$ with
$$
 p_{ik}=0\quad(l_i<l_k),\qquad C(p)=p,\qquad s(p)p=1.        \tag{J127}
$$
These are the upper equations for the isometry group in the chosen
frame. In the flag application $W$ is the level one space and
$W^\perp$ the sum of the two highest levels. Stability of these two
subspaces means exactly upper support, by reading the columns. An
isometry preserving $W$ preserves $W^\perp$ by the form identity and
invertibility on the finite-dimensional space $W$. The comparison
between the given group and this adapted frame is still required.

Upper support alone is equivalent to
$$
                   p=d+(x+h),\qquad d\in G_0,\ x\in G_1,\
                      h\in G_2.                              \tag{J128}
$$
Indeed take the three grade readings, since each difference is an
integer from $-2$ to $2$ and the negative entries vanish. Conversely
all three summands vanish in negative degree. In any such expression
$D(p)=d$. Applying $C$ to the expression and using the same reading
gives $C(d)=d$ for (J127).

## Extracting the isometry

Write $q=s(d)$. Expand $s(p)p$ in (J128). The product of the two
strict parts is $s(x)x$ by the
[truncation lemma](../../../CombUnipotent/LeviExtension/InducedGradeTruncate.lean).
Thus the result is
$$
      qd+(qx+s(x)d)+(qh+s(h)d+s(x)x).                         \tag{J129}
$$
The three terms have grades zero, one and two respectively by
additivity of grades under multiplication. Reading grade zero of
the isometry equation gives $qd=1$. Hence $dq=1$ for square matrices
over the complex numbers. In particular $d$ is itself a real
diagonal isometry, with no nonempty level required.

Now put $y=qp$. Then $dy=p$ and
$y=1+(qx+qh)$ has the prescribed strict grades. From
$dC(y)=C(dy)=dy$, multiplication by $q$ gives $C(y)=y$.
Likewise $1=s(dy)dy=s(y)(qd)y=s(y)y$. Thus $y$ satisfies the full
upper equations with unit diagonal.

## Existence and uniqueness

The [real radical chart](matrix-radical.md) gives real skew $a$ of
grade one and $u$ of grade two with
$$
              p=d\,n(a,u),\qquad
              n(a,u)=1+(a+u+\tfrac12 a^2).                   \tag{J130}
$$
Conversely take any real diagonal isometry $d$ and any such pair
$(a,u)$. The upper equations hold for $n(a,u)$, so $d\,n(a,u)$
satisfies reality and the isometry equation, by the product laws.
Its decomposition is $d+(da+d(u+a^2/2))$, hence it has upper support
and diagonal reading $d$. For each factorization of this kind the
diagonal is therefore forced. Multiplication by $s(d)$ recovers the
radical factor. Its two coordinates are unique by
[chart injectivity](../../../CombUnipotent/LeviExtension/InducedGradeInject.lean).
The skew part of $s(d)p$ reads their sum, so the preceding
linear grade readings also separate the two coordinates.

This is the matrix factorization before imposing further determinant
or component restrictions and before lifting along a cover. In
particular the result does not identify a Haar normalization on the
whole parabolic or compute the associated cycle of induction.

[Lifting the radical law](radical-power.md) constructs the continuous lift by taking powers of local choices.
