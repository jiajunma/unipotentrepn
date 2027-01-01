# The unique regular cell of a right type

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[L9](lines.md#l9-the-first-matrix-block-on-a-double-cell) ·
[Right characters](cell-quotient.md) ·
[Regular support](https://github.com/jiajunma/unipotentrepn/issues/862)

Let $W$ be a finite group. Use any basis $d=(d_i)_{i\in W}$
of the space of complex functions on $W$. The product action is
$R(p,q)u(x)=u(p^{-1}xq)$. Let $X$ be a finite-dimensional complex
representation of $W$ with character $\chi$. All sums below are
finite. Define
$$
P u=\sum_{g\in W}\chi(g^{-1})R(1,g)u,\qquad
a_i=(P d_i)_i,
$$
where the subscript denotes the coordinate in $d$. We use this
unnormalized sum throughout.

## Generation by a nonzero image

Changing $g$ to $x^{-1}t$ gives
$$
 Pu(x)=\sum_t\chi(t^{-1}x)u(t)=\sum_t\chi(xt^{-1})u(t).
$$
The second equality follows by cyclic invariance of trace. In
particular $Pu$ is a sum of the right translates $R(1,t^{-1})\chi$
with coefficients $u(t)$.

Assume from now on that $X$ is irreducible. For every $x,a$ we have
$$
\chi(x)Pu(a)=\chi(1)\operatorname{mean}_s Pu(sxs^{-1}a).
$$
Indeed, in the second formula for $Pu(a)$ multiply the term for
$t$ by $\chi(x)$. The [Schur average](../../../CombUnipotent/JInduction/Central.lean)
at $x,at^{-1}$ replaces the two character factors by
$\chi(1)\operatorname{mean}_s\chi(sxs^{-1}at^{-1})$.
Move the factor $u(t)$ inside the mean and interchange the finite
sum with the mean. This gives exactly the right hand side.

If a product-invariant subspace $U$ contains $Pu\ne0$, choose
$a$ with $Pu(a)\ne0$. The functions $x\mapsto Pu(sxs^{-1}a)$
are $R(s^{-1},s^{-1}a)Pu$ and lie in $U$. Taking their mean,
multiplying by $\chi(1)$ and dividing by $Pu(a)$ gives
$\chi\in U$. The right translate formula puts $Pv$ in $U$
for every $v$.

For the principal span generated at $i$ use the basis vectors whose
indices are reached from $i$ by the full product. It contains $d_i$
by reflexivity, and the edge definition makes it product-invariant.
If $a_i\ne0$, then $Pd_i\ne0$ and it belongs to this span. Therefore
$Pd_j$ belongs to the same span for every $j$. If $a_j\ne0$ the
coordinate criterion for a basal span forces a path from $i$ to $j$.
Interchanging $i$ and $j$ gives a path back. By the mixed-path
lemma all indices of nonzero diagonal coefficient belong to one
double cell.

## The total and the contribution of a cell

The trace of $R(1,g)$ in the coordinate basis is the number of
fixed points of the permutation $x\mapsto xg$. Each diagonal entry
is one when $xg=x$ and zero otherwise. This is $|W|$ for $g=1$
and zero for all other elements. Compute the same trace in $d$ and
interchange the finite sums to obtain
$$
  \sum_i a_i=\sum_g\chi(g^{-1})\operatorname{tr} R(1,g)
            =|W|\chi(1).
$$
Both factors on the right are nonzero, since $W$ contains the identity
and an irreducible complex module is nonzero. In particular some
$a_i$ is nonzero.

Let $D(o)$ be the double cell through $o$ and $V_o$ its product
component restricted to the right. Write $m_o$ for
$\dim\operatorname{Hom}_W(X,V_o)$. The [right trace formula](cell-quotient.md)
and the [averaging formula](../../../CombUnipotent/Specht/CoindCosets.lean)
give, as complex numbers,
$$
 m_o=|W|^{-1}\sum_{j\in W}
        \begin{cases} a_j& j\in D(o),\\0&j\notin D(o).\end{cases}
$$
Indeed the right diagonal at $j$ on the quotient is the original
diagonal there for $j\in D(o)$ and zero outside. Multiply by
$\chi(g^{-1})$ and sum over $g$ before summing over $j$.

Fix $i$ with $a_i\ne0$. If $o\in D(i)$, then $D(o)=D(i)$,
which contains every index contributing to the total trace. Thus
$m_o=\chi(1)=\dim X$. If $o\notin D(i)$, then $D(o)$ contains
no contributing index, since two intersecting double cells agree.
Here $m_o=0$. Injectivity of the natural number cast gives both
assertions as dimension equalities. Consequently the nonempty set
of indices on which $X$ occurs is exactly $D(i)$, uniquely as a set
even when different vertices name the same cell. This includes the
one-element group.

This proves the right support assertion in the regular model.
The identification of the first-degree type, specialness and the
ambient bimodule comparison are additional steps of C-3.22.
