# From the two differentiated averages to the polynomial estimate

[Projection estimate #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Left and right derivatives S3–4](one-frequency.md) ·
[Compact paths](frequency-compact-path.md)

## S4a. Do not differentiate an error

Use the inherited norm on the invariant complex domain $W$. At one
scale put $A=T_*$ and $B_j=T_j$. Assume $\|T_i x\|\le M\|x\|$ for
all these operators, with $M\ge0$. Denote the scaled derivative by
$L_j$. Only complex linearity on $W$ is required of $L_j$.
Suppose $r\ge0$ and we have
$$
 \begin{aligned}
 \|L_j A x-\mathrm i B_jx\|&\le r\|x\|,\\
 \|A L_j x-\mathrm i B_jx\|&\le r\|x\|,\\
 \|L_j B_k x-Q_{jk}(x)\|&\le r\|x\|.
 \end{aligned}
$$
Here $Q_{jk}=Q_{kj}$ pointwise. In S4 the common expression is
$-\mathrm i A_h(\partial_j\partial_k\kappa)$ by equality of mixed
partials. In this implication $Q_{jk}$ is just the given expression.
It need not be estimated or linear.

More generally let $T$ have the same norm bound and suppose
$\|L_j Tx-Q(x)\|\le r\|x\|$. Then
$$
 \|\mathrm i B_j T x-A Q(x)\|\le (2Mr)\|x\|.
$$
Insert $A L_j Tx$. The first difference has norm at most $r\|Tx\|$
by the second assumption with input $Tx$ and symmetry of the distance.
Use $r\ge0$ to bound this by $rM\|x\|$. The second difference is
$A(L_jTx-Q(x))$, whose norm is at most $Mr\|x\|$ by the bound on $A$
and $M\ge0$. Add by the triangle inequality. All compositions here
are on the stated domain.

Take $T=A$ and $Q(x)=\mathrm i B_jx$. Commuting the scalar through
$A$ and using $\|\mathrm i y\|=\|y\|$ gives the bound $2Mr\|x\|$
for $[B_j,A]x$. Take $T=B_k$ and $Q=Q_{jk}$. Exchange $j,k$ and
use pointwise symmetry. The two estimates have exactly the same
comparison vector $A Q_{jk}(x)$. Subtract via that vector and remove
the common scalar $\mathrm i$. This gives $4Mr\|x\|$ for $[B_j,B_k]x$.
Since $Mr\|x\|\ge0$, the bound $4Mr\|x\|$ covers the first case,
its reverse by norm symmetry, and the identically zero commutator
$[A,A]$. These are all pairs of indices. This includes the empty
direction set, $r=0$, $M=0$ and the zero vector.

## S4b. Positive first expectation and one common tail

Let $x$ be a unit vector with $\|A x-x\|\le1/4$. The absolute value
of the real part of $\langle A x-x,x\rangle$ is at most the complex
norm, hence at most $1/4$ by Cauchy–Schwarz. Subtract the inner
product of $x$ with itself, whose real part is one. Thus the real
expectation of $A$ at $x$ is at least $3/4$.

At every dyadic index $n\ge N$, take $L_j=2^{-n}D_j$. Suppose the
three error estimates above hold with the same nonnegative $r_n$
tending to zero. Use the same uniform $M$, and assume the quarter
bound at every unit vector with $2^{-n}\|(D_i x)_i\|\le2$. Then
$\delta_n=4Mr_n$ tends to zero, and S4a gives the commutator estimate
with this sequence on the original tail. The preceding argument gives
the required positive expectation with $c=3/4$. The first derivative
estimate is unchanged.

Keep the action, nonzero projection, height, compact multiplicities,
small paths, domain, transport, skew symmetry, scalar identities,
operator symmetry, compact test and shorter word bounds of S8d.
Its polynomial estimate follows by substitution on the same tail.
This proves the implication from the two differentiated averages
and the mixed formula. It still requires their realization on the
domain and the quarter bound, and does not establish the integrated
positivity needed for the final application.

[The Bochner formulas](frequency-integrals.md) give the norm, compact test and quarter estimates under the indicated mass, support and path hypotheses.
