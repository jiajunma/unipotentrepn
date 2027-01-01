# Moving the test without normalizing the original height

[Positive frequency task](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The weighted test](../../../CombUnipotent/Unitary/UFTestModel.lean) ·
[The finite image criterion](../../../CombUnipotent/Unitary/UFMeanFinite.lean)

Let $G$ act by complex linear isometries $U(g)$ on a Hilbert space
$V$, let $P$ be a complex linear contraction on $V$, let $H:G\to[1,\infty)$
and fix $a\ge0$. Write
$$
 t_H(v,g)=H(g)^{-a}\|PU(g)v\|,\qquad
 p_H(v)=\sup_{g\in G}t_H(v,g).
$$
All terms lie in $[0,\|v\|]$. The supremum therefore exists as a
finite real number and every term is bounded by it.

## Right invariance on the specified compact group

For a homomorphism $i:K\to G$ assume $H(gi(k))=H(g)$ for every
$g,k$. Then $t_H(U(i(k))v,g)=t_H(v,gi(k))$ by the action law.
Taking suprema bounds the left test by $p_H(v)$. For the reverse
inequality use the same argument at $k^{-1}$ and the vector
$U(i(k))v$. This proves $p_H(U(i(k))v)=p_H(v)$, regardless of
the value of $H(1)$. The argument applies unchanged to every component
of $K$ and to a noninjective homomorphism.

In the simultaneous mean criterion keep the given compact action
$r(k)=U(i(k))$, its finite types, the finite-dimensional test action
$\tau$ on $Z$ and $v_0\in Z$. Take the real isometry $j:W\to V$,
the cone $L(z)\le R\|z\|$, the maps $B:W\to V$, the weights $t\ge0$,
the mass $c>0$ and the set $O\subset K$ with off-set bound
$t(k)\le e$ for $k\notin O$, $0\le8e\le c$. Assume the simultaneous
mean condition for the orbit $U(i(k))j(z)$ on the cone, displacement
at most $\|j(z)\|/4$ on $O$, and for every $z$ an intertwiner $A_z$
with $A_z v_0=c B(z)$. The weighted test is continuous, subadditive
and homogeneous for nonnegative reals by the existing test lemmas.
The orbit has norm $\|j(z)\|$ and the same test value as $j(z)$ by
the equality just proved. Replacing $U(i(k))$ by $r(k)$ in the
intertwining equation now supplies the last hypothesis of the finite
image criterion. Its conclusion gives the compact approximation at
radius $R$. This uses only right invariance of the chosen height.

## An auxiliary height for translation estimates

Suppose now $C\le G$ and $H$ is symmetric under inversion,
submultiplicative and invariant under right multiplication by $C$.
It is also invariant on the left, by applying inversion, right
invariance with $k^{-1}$, then inversion again. Put $b=H(1)$ and
define $H_C$ to equal one on $C$ and $H$ elsewhere. The value of
$H$ on $C$ is $b$ by right invariance at the identity. We have
$1\le H_C\le H\le b H_C$, since $b\ge1$. Inversion preserves
membership in $C$, so $H_C$ is symmetric. If $xy\in C$ its new
height is one, bounded by the product of the new heights. Otherwise
$x,y$ cannot both lie in $C$. If one does, remove it by the
corresponding invariance. If neither does, use submultiplicativity
of $H$. Thus $H_C$ is submultiplicative. No continuity assertion for
$H_C$ on the subgroup is required.

For $g\notin C$ the two weights agree and $1\le b^a$. For $g\in C$
the new weight is one, the old weight is $b^{-a}\le1$, and
$b^a b^{-a}=1$ since $b>0$. Multiply by the nonnegative norm and
take suprema. This gives
$$
          p_H(v)\le p_{H_C}(v)\le b^a p_H(v).
$$
In particular a bound $\|v\|\le A R^N p_{H_C}(v)$ with $A,R\ge0$
implies $\|v\|\le (A b^a)R^N p_H(v)$ with the same exponent.
The inequalities include $a=0$, $v=0$ and the trivial subgroup.
The initial radius estimate, the simultaneous approximants and the
particular unitary action remain inputs to the application.

For the [defining height of (UF1)](matrix-height.md), compact invariance on the full group follows from unitarity in the specified matrix coordinates.
