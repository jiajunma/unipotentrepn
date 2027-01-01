# Simultaneous estimates for the compact approximation

[Weighted test](compact-test.md) ·
[Fixed image](fixed-image.md) ·
[Uniformity at a given radius](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Finite types](../../../CombUnipotent/Analysis/ThetaCompactTypes.lean)

Let $V$ be a real normed space. For a continuous subadditive function
$q$ homogeneous for nonnegative real scalars, a vector $u$ and real
constants $C,E$, put
$$
 D(q,u,C,E)=\{(d,z)\in\mathbb R\times V:
                 q(z-du)\le d C+E\}.
$$
The set is closed by continuity of subtraction, the scalar action
and $q$. It is convex. For two pairs and coefficients $a,b\ge0$ of
sum one, the new residual is the combination of the two residuals.
Subadditivity and homogeneity bound its value by the combination of
the two upper bounds. Their constant terms add to $(a+b)E=E$,
and the other terms add to the new first coordinate times $C$.
Thus containment of a set in $D$ implies containment of its closed
convex hull, by minimality first of the convex hull and then of
closure.

Fix a vector $w$, vectors $x_k$ and weights $t_k\ge0$. Assume
$\|x_k\|\le\|w\|$ and $p(x_k)\le p(w)$ for a function $p$ with
the three properties of $q$. Suppose
$$
 (c,cy)\in\overline{\operatorname{conv}_{\mathbb R}
              \{(t_k,t_k x_k):k\in K\}},\qquad c>0 .
$$
Use the **same pair** in both coordinates. Applying the containment
with $u=0$, $C=p(w)$ and $E=0$ bounds $c p(y)$ by $c p(w)$,
including zero weights. Cancel $c$. The same argument for the norm
gives $\|y\|\le\|w\|$.

Take $O\subseteq K$ such that $\|x_k-w\|\le\|w\|/4$ for $k\in O$.
Assume $t_k\le\varepsilon$ off $O$ and $0\le8\varepsilon\le c$.
The residual $t_k x_k-t_k w$ has norm $t_k\|x_k-w\|$. On $O$ it is
at most $t_k\|w\|/4$. Elsewhere the triangle inequality gives the
bound $2\varepsilon\|w\|$. Both are at most the sum of the two
bounds, since all factors are nonnegative. Apply the containment
with $q$ the norm, $u=w$, $C=\|w\|/4$ and $E=2\varepsilon\|w\|$.
It gives
$$
 c\|y-w\|\le c\|w\|/4+2\varepsilon\|w\|
           \le c\|w\|/2 .
$$
Cancel $c$, without dividing by the norm of $w$. This proves the
estimate also at zero, for the empty complement and for isolated
identity elements.

In the complex Hilbert space application take a fixed compact
representation $T$ on a finite-dimensional complex space $D$ and
an action $r$ with the project's finite types property. Suppose
$c B w=A_w v$ for a fixed $v\in D$, where each $A_w:D\to V$ is a
complex linear intertwiner. Finite types applied to $T$ gives one
finite-dimensional complex subspace containing every $A_w v$.
It contains $Bw$ by multiplication by $c^{-1}$. Restricting
scalars gives a finite-dimensional real subspace, since $\mathbb C$
is finite-dimensional over $\mathbb R$. This argument supplies one
common space for all $w$, even if the intertwiners depend on $w$.

At a fixed radius use $w=jz$, $y=Bz$ and $x_k=U(k)jz$ on the cone
$L(z)\le R\|z\|$. The simultaneous convex hull hypothesis, norm
and test bounds on the orbit, and small translations on $O$ now
yield the two inequalities of the [fixed-image criterion](fixed-image.md)
by the isometry of $j$. The construction of the simultaneous
pair, the weights with the required concentration and the small
translation neighbourhood remain separate inputs here.

The [minimum in the orbit hull](orbit-minimum.md) gives the joint
approximation under linear evaluation. A [finite cover](concentrated-power.md)
gives the mass and tail bounds for high powers of a strict peak.
