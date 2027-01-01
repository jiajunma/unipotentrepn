# A simultaneous convex approximation to the fixed projection

[JAMS, unitarity](https://doi.org/10.1090/jams/1082) ·
[Projection estimate](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The scalar and vector bounds](simultaneous.md)

This proves the Hilbert space step in F1. Let $K$ be a group acting
by real linear isometries $U(k)$ on a real Hilbert space $V$. There
is no continuity requirement on the group variable. Let $E$ be the
space of fixed vectors. It is the intersection of the kernels of
$U(k)-1$ and is closed since each equation $U(k)w=w$ is closed.
In particular $E$ is complete and has an orthogonal projection $P$.
For a complex unitary representation one may take the underlying
real Hilbert space. The fixed set is the same and imaginary
multiples of fixed vectors are fixed, so real orthogonality to that
set implies complex orthogonality.

Fix $x$ and put $C=\overline{\operatorname{conv}_{\mathbb R}
\{U(k)x:k\in K\}}$. The identity puts $x$ in $C$, which is closed,
complete and convex. Each $U(g)$ carries the orbit into itself by
left multiplication. Linearity preserves convex combinations and
continuity carries the closure into the closure. Thus $U(g)C\subset C$.

The Hilbert projection theorem for nonempty complete convex subsets
gives a point $v\in C$ minimizing distance to zero. Its variational
inequality is
$$
   \langle -v,w-v\rangle\le0\qquad(w\in C).
$$
Indeed one can differentiate the squared distance along the segment
towards $w$ at zero from the right. Conversely the inequality makes
the squared distance to every such $w$ at least $\|v\|^2$, by
expansion. For two minimizers $v,w$, add their inequalities against
each other. The left sides sum to $\|v-w\|^2$, hence $v=w$.
For every $g$, $U(g)v$ belongs to $C$ and has the same norm, so
uniqueness gives $U(g)v=v$. This proves $v\in E$.

For fixed $z\in E$ the functional $y\mapsto\langle y,z\rangle$
takes the same value on every $U(k)x$, since $U(k)$ preserves the
inner product and fixes $z$. The level set of that value is convex
and closed by linearity and continuity. Therefore it contains $C$.
In particular $\langle x-v,z\rangle=0$ for all $z\in E$, which
characterizes $v=P x$. We have proved that $P x\in C$, including
the cases $x=0$ and $E=0$.

If $L:V\to W$ is continuous real linear, it takes $P x$ into the
closed convex hull of the images $L(U(k)x)$ by the same image and
closure argument. In particular a single $L$ with values in a product
preserves the common convex weights. The realization of the paired
operator space, its evaluation map, the concentration estimate and
the choice of the finite type in F1–F4 are separate applications.
