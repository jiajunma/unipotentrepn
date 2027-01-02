# The three vector spaces in the frequency test

[The estimate S1–S8](one-frequency.md) ·
[The scalar words and the real orbit P4a–P5](projection.md) ·
[The positive completion I5](polar.md) ·
[#809](https://github.com/jiajunma/unipotentrepn/issues/809)

Fix the positive simple pair of I5 with the invariant infinitesimal
character in [I23](theorem21-input.md), and the resulting action $U$
on $\mathcal H$. Fix one nonzero orthogonal compact isotypic
projection $e$ and the exponent $a$ of [L8](compact-sum.md).
The proof below also works for any fixed $a\ge0$. Use the given
submultiplicative height and write $p$ for the weighted projection
norm of [F5](fixed-operator.md). Let $V$ be the smooth vectors with
the **inherited norm**. At dimension zero (P) with zero derivative
already gives the estimate. Work in positive Lie dimension.

## I30. One sequence in two scalar structures

Use [F5–6](fixed-operator.md) and P2a on $V$. In its bad alternative
take $h_i,C_i,w_i$ of (P). For the real inner product on $V$ take
the real part of the Hilbert product. This preserves the norm.
In [the sequence lemma](../../../CombUnipotent/Unitary/UFIndexSequence.lean)
take the finite list with one distinguished index for $A$ and
one further index per real Lie basis element for $B_j$ of S4.
Act on this **real** space also when $B_j$ contains multiplication
by $\mathrm i$. The operators are complex linear and symmetric
on $V$ by S3–4, hence real linear and symmetric for this product.
Take $b_i=C_i p$, restricted to $V$. Finiteness gives one bound
on all operator norms, one bound on their action on $b_i$ and
one constant $C$ for the errors $C h_i$ in the commutators.
Use a tail where $h_i$ lies in the chart. If necessary, use
zero operators before that tail since the operator hypotheses
only apply from a fixed index onward. The witnesses have real
expectation at least $3/4$ for $A$ there. Thus [S2 and the
increasing choice](frequency-sequence.md) give a single strictly
increasing $i(n)$ and a joint sequence for the **whole** list.

Use $u_n=A v_n/\|A v_n\|$ of S5 at $h=h_{i(n)}$. Drop an initial
segment once for all so that $\|A v_n\|\ge1/2$. Relabel
$h_{i(n)},C_{i(n)}$ by $h_n,C_n$. This gives smooth unit vectors,
$C_n p(u_n)\to0$, (S9) and (S5) on this same sequence. For (S5)
divide the bound for $A v_n$ by at least $1/2$. For (S9) use
the eigenvalue $\alpha\ge3/4$ **before** normalization for
$\xi_j=\beta_j/\alpha$. Passing to complex $V$ leaves every
norm error unchanged. No completeness or closed extension of
any derived operator has been used.

## I31. The coefficients of the matrix trace equations

Take the positive matrix frame on the real Lie algebra of the
given group. Write $Y_j$ for the chosen real basis. Use
$B(X,Y)=\operatorname{Re}\operatorname{tr}(XY)$ and its **dual**
basis $B_i$ in the same real matrix space, so
$B(B_i,Y_j)=\delta_{ij}$. This basis exists by P4a, including
on the matrix image of a covered group. In particular
$A_\xi=\sum_i \xi_i B_i$. Unless the basis is self-dual, using
$Y_i$ in this sum would change the equation. We use no
nondegeneracy of the complex trace on a complexification
of the defining representation.

In [the trace implication](../../../CombUnipotent/Unitary/UFTraceThrough.lean)
use complex $V$, $D(n,j)=dU(Y_j)$, the unscaled operators on
this common domain. The derivative of a smooth orbit is a
smooth vector by differentiating $U(g\exp tY_j)v$ in $t$,
and skew symmetry follows by differentiating the invariant
inner product. These verifications also apply at every shorter
word in [the expectation lemma](frequency-words.md).
I30 gives all bounds for words of length less than the size $N$
of the defining complex matrix. The required scalar equation
at degree $1\le r\le N$ on $u_n$ is exactly the equation for
$$
 z_r=\sum_{i_1,\ldots,i_r}
 \operatorname{tr}(B_{i_1}\cdots B_{i_r})\,
 \frac1{r!}\sum_{\sigma\in S_r}
       Y_{i_{\sigma(1)}}\cdots Y_{i_{\sigma(r)}} .
$$
Indeed expansion in commuting variables gives
$\operatorname{tr}((\sum_i x_i B_i)^r)$. Symmetrization is
equivariant since conjugation acts on every single factor.
Its value is invariant under the full adjoint group by the
invariant trace identification. Averaging over **labelled**
positions as in [the trace calculation](frequency-traces.md)
retains all terms when indices coincide. P4a gives one scalar
on the pair and on every smooth vector, independently of $n$.
In particular no correction by lower degree central words
is needed to use this exact tuple formula. We obtain
$\operatorname{tr}(A_\xi^r)=0$ through $N$ by S6.

## I32. A single element of the original group

For [the exclusion implication](../../../CombUnipotent/Unitary/UFConjugateExclude.lean)
use the **complete** space $\mathcal H$. Retain $u_n$ under
inclusion, take $P=e$ and put
$$
 \operatorname{Ad}(g^{-1})Y_j=\sum_i b(g,j,i)Y_i,\qquad
 y(n,g,j)=h_n\,dU(Y_j)U(g)u_n .
$$
The norm $p$ on $V$ was the restriction of this very Hilbert
test. Only the displayed values of the derivatives are required
in $\mathcal H$. Smoothness is preserved by translation. Moving
$g$ to the left of $\exp(tY_j)$ gives
$y(n,g,j)=U(g)\sum_i b(g,j,i)y(n,1,i)$, and I30 gives the
error at $1$. When $\|y(n,g,j)\|\le r$ for all $j$, (P) on
$U(g)u_n$ gives $1\le C_n p(U(g)u_n)+r$. Thus the
[translated lower bound](frequency-conjugates.md) holds for
every fixed $g$ and this same list $\xi$.

By I31 and P5 the real adjoint orbit of $A_\xi$ has zero in
its closure. To apply that minimum argument in these frames,
the adjoint of a real Lie matrix is again in the algebra
by the compact Cartan involution. The direction
$[A,A^\dagger]$ at the minimizing matrix therefore has its
real exponential in the specified group, using its lifted
one-parameter subgroup in either cover. Now the finite
intersection of $|B(X,Y_j)|<1/2$ is open and contains zero.
Choose **one** $g$ with $\operatorname{Ad}(g)A_\xi$ in it.
Invariance gives, for all $j$,
$$
 \left|\sum_i b(g,j,i)\xi_i\right|
     =|B(\operatorname{Ad}(g)A_\xi,Y_j)|<1/2 .
$$
This is the required shrinking conjugation. It contradicts
the lower bound. This last argument does not identify a
complex orbit with a real one or assume a uniform height
over the group. It excludes the second alternative of P2a
on the smooth space and hence proves (UF3) there.

For a [native cover](frequency-contraction.md) in the
domain of the two contraction lemmas, take the very
same real basis $a=(Y_j)$ and any complex basis of the
defining space. The matrices of the trace-dual axes are
the $B_i$ of I31 in that basis. Apply
[frequency_contract_words](../../../CombUnipotent/Unitary/UFContractWords.lean)
on complex $V$ with its inherited norm. Its scalar premise
uses unscaled words, and its shorter-word bounds use
$h_nD(n,j)$. I30–31 give both and the common frequency.
Its conclusion is exactly the finite trace hypothesis in
[frequency_contract_exclude](../../../CombUnipotent/Unitary/UFContractExclude.lean).
Use the latter on $\mathcal H$, taking the translated
derivative values displayed above. The compact projection
is contractive, the height is at least one and
submultiplicative, and $C_n$ and the exponent are
nonnegative. Restriction of the norm to $V$ preserves the
smallness and unit-vector assertions under inclusion.
The inverse adjoint in the transport premise is exactly
the coefficient $b(g,j,i)$ here. Thus the two statements
compose without extending the unbounded operators to
$\mathcal H$. For the general matrix calculation the
preceding real minimum argument still applies directly.
