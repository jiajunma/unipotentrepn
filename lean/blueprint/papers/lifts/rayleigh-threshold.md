# Choosing the next real approximate eigenvalue

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[One symmetric perturbation](rayleigh-step.md) ·
[The exceptional sequence](common-column-image.md)

## S1c. The optimal eventual upper bound

Work in the same real inner product space, with an old error
condition $R(i,v,\delta)$ for $i\in\mathbf N$, $v\in V$ and
a positive real tolerance $\delta$. Assume that increasing the
tolerance preserves the condition. Say it is attainable if for
every $m$ and $\delta>0$ there exist $i\ge m$ and a unit $v$
satisfying $R(i,v,\delta)$. In the finite list application $R$
bounds the seminorm and all old residual norms by $\delta$.

Let $T_i$ be real linear maps with $\|T_i x\|\le M\|x\|$ for
$i\ge N$, where $M\ge0$. Write $q(i,v)=(T_i v,v)$. Consider
the set $B$ of real numbers $b$ such that for **some** $m$ and
$\delta>0$ we have
$$
       i\ge m,\quad \|v\|=1,\quad R(i,v,\delta)
                       \quad\Longrightarrow\quad q(i,v)\le b .
$$
It contains $M$ by Cauchy–Schwarz, using $m=N$ and $\delta=1$.
Every $b\in B$ is at least $-M$, by attainability at the maximum
of $N$ and its witnessing index with its witnessing tolerance.
Thus $\beta=\inf B$ is finite.

For any $\varepsilon>0$ take $b\in B$ below $\beta+\varepsilon$.
Its witnesses give an eventual bound by $\beta+\varepsilon$ at
a fixed positive tolerance. Conversely, for every starting index
and every positive tolerance we can find an admissible pair with
$q(i,v)>\beta-\varepsilon$. Otherwise $\beta-\varepsilon$ itself
would belong to $B$, contradicting the lower bound property of
the infimum. In particular, if at every starting index and
positive tolerance there are admissible pairs with $q(i,v)\ge c$,
then each $b\in B$ is at least $c$ and hence $\beta\ge c$.
This is the positivity input for the first selection.

## S1d. Extension at arbitrary accuracy

Take $D_i=T_i-\beta I$ and suppose $T_i$ is symmetric for $i\ge N$.
Choose $t>0$ with $t(M+|\beta|)\le1/2$. Centering preserves symmetry
and gives the indicated bound on $D_i$. Suppose the old errors have
the following stability under the normalized step
$z_i(v)=(v+tD_i v)/\|v+tD_i v\|$. For each $\delta>0$ there are
$m'$ and $\tau>0$ such that on units for $i\ge m'$,
$R(i,v,\tau)$ implies $R(i,z_i(v),\delta)$. This hypothesis concerns
only the old errors. For the concrete list it must follow from the
seminorm and commutator estimates of S1b. It gives no estimate on
$\|D_i v\|$.

Fix any starting index $k$ and desired error $\eta>0$. Set
$\varepsilon=t\eta^2/4$. Choose $m,\delta$ for the upper estimate
from S1c and $m',\tau$ for the preceding stability at $\delta$.
Apply the lower selection of S1c with starting index
$\max(k,N,m,m')$ and tolerance $\min(\tau,\eta)$. On its unit
vector $v$ the old errors satisfy the target condition and
$q(i,v)>\beta-\varepsilon$. The normalized step $z_i(v)$ is a
unit by the operator bound. Stability gives its old errors at
tolerance $\delta$, hence $q(i,z_i(v))\le\beta+\varepsilon$.

Subtract $\beta$ from the two unit expectations. The
[finite comparison](rayleigh-step.md) gives
$$
              t\|D_i v\|^2\le4\varepsilon=t\eta^2.
$$
Since $t$ and $\eta$ are positive, $\|T_i v-\beta v\|\le\eta$.
Thus the extended list is attainable with the same original
vectors selected for the lower estimate. The proof uses no
maximizer, no completeness and no compactness of the unit sphere.

This supplies one extension given stability. Stability for the
actual finite family, iteration, the chart identities and the trace
argument are further requirements for excluding the exceptional
sequence in the polynomial estimate.

[Finite simultaneous selection](joint-selection.md) proves stability and preserves a lower bound through all the insertions.
