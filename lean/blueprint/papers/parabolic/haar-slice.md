# Closed slices and the compact Haar identity

[JAMS 9.5](https://doi.org/10.1090/jams/1082) ·
[The chosen factors](full-factors.md) ·
[The Jacobian argument](slice-change.md) ·
[Induction](https://github.com/jiajunma/unipotentrepn/issues/689)

Use a second-countable locally compact Hausdorff group $G$, closed
parabolic $Q$, compact subgroup $K$ and the flag data
[$p,\delta$](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaFlag.lean).
In particular, $p(x)=p(y)$ exactly when $xy^{-1}\in Q$, $p|_K$ is
onto and $\delta(qx)=\delta(q)\delta(x)$ with $\delta|_K=1$.
The flag space is Hausdorff. Use Borel measures throughout.
Let $S\subset Q$ meet each coset $s(Q\cap K)$ in $Q$ once,
be closed in $G$, and be stable under conjugation by $Q\cap K$.
These are algebraic and topological hypotheses on the chosen model.

## Selecting continuous factors

Factoring first in $QK$ and then in $S(Q\cap K)$ gives
$x=q(x)c(x)$ with $q(x)\in S$, $c(x)\in K$.
If $ak=bl$ with $a,b\in S$, $k,l\in K$, then $a^{-1}b=kl^{-1}$
lies in $K$, hence $a=b$ and $k=l$. In particular
$$
 c(x)=k \quad\Longleftrightarrow\quad xk^{-1}\in S.
$$
The forward implication follows by cancelling $k$. For the converse,
compare the given factorization with $(xk^{-1})k$.
Thus the graph of $c$ is the inverse image of $S$ by the continuous
map $(x,k)\mapsto xk^{-1}$. It is closed. Since $K$ is compact, the
projection of a closed set in $G\times K$ to $G$ is closed. Intersect
the graph with $G\times F$ for closed $F\subset K$ to deduce continuity
of $c$. The map $x\mapsto x c(x)^{-1}$ is continuous into $G$ with
values in $Q$, hence continuous into $Q$. It equals $q$ after the
subgroup inclusion. In particular $T_g(k)=c(kg)$ is continuous and
Borel measurable for each $g$.

## The compact part of the fibre

Take the actual subgroup $H=\{k\in K:k\in Q\}$ of $K$. The flag
criterion expresses $Q$ as the inverse image of the closed singleton
$\{p(1)\}$. Its inverse image $H$ in $K$ is compact. The subgroup
inclusion $j:H\to K$ is continuous, hence measurable. Its range
consists precisely of those $k$ with ambient value in $Q$.
Take Haar measure on $H$ normalized on the positive compact set
$H$ itself. Its total mass is one by the normalization identity
and it is left invariant. This also works for the trivial fibre.
The fibre integral therefore requires no chosen parametrization or
additional measure on the intersection.

## Normalized induction

Let $dQ$ be left invariant and let $dG$ and $dK$ be left and right
invariant, with the local finiteness, positivity and countability
assumptions of the
[flag change of variables](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaChange.lean).
Assume the parabolic modulus identity
$\int_Q f(yq)\,dQ(y)=\delta(q)\int_Q f(y)\,dQ(y)$ for all nonnegative
measurable functions. The flag theorem then produces the orbit model.
Here second countability passes from $G$ to $K$ with its subspace
topology. Thus the Borel sigma algebra of $K\times K$ is the product
of the two Borel sigma algebras and continuity of multiplication gives
joint measurability. Inversion is measurable by continuity. This is
where we use second countability in applying the prescribed change of
variables. Compactness by itself does not give this inference.
Apply the chosen-slice theorem with the subgroup inclusion and the
probability just constructed. Equivariance and bijectivity use the
conjugation stability and uniqueness of the representatives, with no
connectedness assumption. For all $g$ and continuous real $f$ we have
$$
 \int_K \delta(q(kg))f(c(kg))\,dK(k)=\int_K f(k)\,dK(k).
$$
These are the required fields of the normalized decomposition with
the continuous factors just selected. Each $T_g$ is even a
homeomorphism, by compactness and the Hausdorff property. We claim
no formula for its inverse. The concrete groups still require their
flag, modulus and slice hypotheses. Differentiation on the actual
compact-finite pair and the associated-cycle assertion are further
steps.
