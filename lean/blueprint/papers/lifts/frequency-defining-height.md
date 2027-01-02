# The projection estimate with the defining height

[Projection estimate #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Heights F7 and F8](common-observation.md#f7-transport-of-the-test-under-two-heights) ·
[Bochner estimates](frequency-integrals.md)

## S4e. Normalize on the compact image and transfer the estimate back

Keep the unitary action $U$ on $V$, the isometric embedding
$J:W\to V$ of the common domain, the contraction $P$ and the
nonnegative exponent $\alpha$. Let $i:K\to G$ be the given compact
homomorphism. Write $C_0=i(K)$, allowing a kernel and all components.
Assume $H\ge1$ is symmetric under inversion, submultiplicative and
satisfies $H(gi(k))=H(g)$. The last equality holds for each
element of $C_0$ by taking its preimage. Put $b=H(1)$.
Let $H_0$ be one on $C_0$ and $H$ elsewhere.

F7 gives $H_0\ge1$, submultiplicativity and $H_0\le H\le bH_0$.
In particular a bound $H(q_n(t,1))^\alpha\le C$ on the support
of each test gives the same bound with $H_0$ by monotonicity.
Also $H_0(i(k))=1$. Apply S4d with the same action, projection,
domains, paths, test functions, derivative identities and dyadic tail.
This is legitimate even if $H_0$ is discontinuous. The height
at a fixed group element in the Bochner argument is a constant.
All integrability conditions there concern the original integrands.

Suppose the result for $H_0$ has constant $A>0$ and exponent $B$.
For every $R\ge1$ and $x$ with derivative norm at most $R\|x\|$,
apply F7 to $Jx$ with the norm equality $\|Jx\|=\|x\|$ to obtain
$$
 \|x\|\le A R^B p_{H_0}(Jx)
       \le (A b^\alpha) R^B p_H(Jx).
$$
The new constant is positive since $b\ge1$. The radius, the
exponent and the range of vectors are unchanged. This includes
$x=0$ and $\alpha=0$. Only the comparison argument uses $b$.

## S4f. A single compact set of endpoints

Let $M:G\to\operatorname{Mat}_n(\mathbf C)$ be a continuous matrix
homomorphism with $M(i(k))M(i(k))^*=1$ for all $k\in K$. Take
$$
 H(g)=1+\|M(g)\|_{\mathrm{HS}}^2+\|M(g^{-1})\|_{\mathrm{HS}}^2 .
$$
F8 gives the height hypotheses of S4e and $b=1+2n$. The original
height is continuous by continuity of the matrix map and inversion.
Assume that, for all indices and all scales in the specified tail,
every endpoint $q_n(t,1)$ with nonzero coefficient lies in the same
compact subset $D$ of $G$. The function $H^\alpha$ is continuous
because $H$ is strictly positive. Its image of $D$ is compact,
hence bounded above. Take any upper bound and increase it to at
least zero. This procedure works also for an empty compact set.
The resulting $C$ applies to every point needed by S4e, and no
assumption is made on endpoints with coefficient zero. The polynomial
estimate follows with the original defining height.

The zero dimensional frame has $b=1$ and is covered by the same proof.
The matrix homomorphism does not have to detect the kernel of a cover.
The compact action and the full group action in the test, however, are
the specified ones. The construction of the operators and their common
domain, the differential and scalar identities, the support and path
hypotheses, nonzero projection and integrated positivity remain inputs.
