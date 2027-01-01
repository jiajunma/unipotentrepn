# A finite cover controls the mass of the projection

[Weighted projection estimate](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Projection in the orbit hull](orbit-minimum.md) ·
[Simultaneous estimates](simultaneous.md)

Let $K$ be compact and $b:K\to[0,1]$ continuous, with $b(1)=1$
and $b(k)<1$ whenever $k\ne1$. Take an open neighbourhood $O$
of one. The compact complement has a maximum of $b$ if nonempty.
It is strictly below one since the identity is absent. In the empty
case take zero. Thus some $0\le a<1$ bounds $b$ off $O$. Choose
$a<r<1$. The open sets where $b(h^{-1}k)>r$, indexed by $h\in K$,
cover $K$ by taking $h=k$. Take a finite subcover with index set $D$.
Its cardinal $N$ is positive because it covers one. As $0\le a/r<1$,
the powers of this ratio tend to zero. For some integer $m>0$ we have
$8N(a/r)^m\le1$, equivalently $8N a^m\le r^m$.

For each $k$ at least one summand in
$\sum_{h\in D}b(h^{-1}k)^m$ is at least $r^m$. All summands are
nonnegative, so the same lower bound holds for their sum. Let
$x_k$ be vectors of a real normed space and $F_h$ continuous real
linear functionals with $F_h(x_k)=b(h^{-1}k)^m$ for $h\in D$.
For a point $z$ in the closed real convex hull of the $x_k$, suppose
$F_h(z)=c$ for all $h\in D$. The finite sum of the functionals is
continuous linear. Its superlevel set at $r^m$ is closed and convex.
It contains all $x_k$, so it contains $z$. Consequently $r^m\le Nc$
and $8a^m\le c$. Since $r>0$ and $N>0$, we also have $c>0$.
The sublevel set at one of any one $F_h$ contains the same closed
convex hull because $0\le b\le1$. Thus $c\le1$. Off $O$ the weights
$b(k)^m$ are at most $a^m$. These are the exact concentration and
positivity conditions in the simultaneous estimate, including the
case $a=0$ and the one-element compact group.

For the projection in F1 the vectors are translates of one functional,
the observations are evaluations at the finitely many translated
test vectors, and their values on the fixed projection agree. The
finite-dimensional realization of the coefficient, the peak function
from a faithful compact representation, and the choice of $O$ giving
the required translation bound must still be supplied.

A [faithful finite-dimensional action](trace-peak.md) gives a strict peak by the normalized real trace.
