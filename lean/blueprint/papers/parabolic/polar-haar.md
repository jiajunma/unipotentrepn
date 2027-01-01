# Right Haar invariance from the polar factor

[Construction and unitarity, A-9.5](../routes/A-9.md) ·
[Actual induction #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Compact fibre calculation](haar-slice.md)

We need the modular character on the ambient group and the Levi
factor separately from the parabolic modulus. Suppose $B$ is a
locally compact topological group with its Borel structure and
a left Haar measure $\mu$. Let $K$ be a compact subgroup and
$\theta$ a continuous group automorphism with continuous inverse.
Assume each $b\in B$ can be written $s k$ with $k\in K$ and
$\theta(s)=s^{-1}$. There is no uniqueness condition.

Let $d$ be the positive modular character associated with pushing
left Haar measure forward by right multiplication. The
[compact character theorem](../../../CombUnipotent/Analysis/NativeGram.lean)
gives $d(k)=1$ for $k\in K$. In detail, the continuous real
character attains its positive maximum on $K$. Multiplying a
maximizer by $k$ bounds $d(k)$ by one. Applying this to $k^{-1}$
gives equality. This result needs no Iwasawa coordinates.

The [automorphism formula](../../../CombUnipotent/Analysis/SphericalRootsOppositeModular.lean)
gives $d(\theta b)=d(b)$, since pushing Haar measure along
$\theta$ only rescales it, and conjugating right translation by
$\theta$ replaces $b$ by $\theta b$. For an inverted factor it
follows that $d(s^{-1})=d(s)$. Multiplicativity now gives
$d(s)^2=d(s^{-1}s)=1$. Nonnegativity forces $d(s)=1$. The same
calculation works with a compact factor on either side. In particular
$d(b)=1$ on the whole group.

For a second countable group, uniqueness of Haar measure identifies
the pushforward of $\mu$ by $x\mapsto xb$ with $d(b)\mu$.
The preceding calculation therefore gives right invariance, and
the inversion theorem for a two-sided Haar measure gives invariance
under inversion. These equalities hold for arbitrary normalization,
including on a compact or trivial group. On a product group or
a covering group one must supply the polar factorization for the
group on which the Haar measure is being used.

In the matrix application the involution sends a matrix to the
inverse of its conjugate transpose. A self-adjoint factor is
therefore inverted. The actual factors must still lie in the
specified group. This calculation supplies no modular character
for a nontrivial unipotent radical acting with a Levi, and proves
no associated-cycle formula.

Here is the group membership calculation used for the projected
matrices. For an injective homomorphism $R$ into square matrices
suppose $R(\theta b)R(b)^*=1$ for all $b$. On a self-adjoint
factor $s$ this gives $R(\theta(s)s)=R(1)$, so injectivity implies
$\theta(s)s=1$ and hence $\theta(s)=s^{-1}$. If $R$ has kernel,
the same calculation places $\theta(s)s$ in the kernel.
Whenever that kernel is contained in a compact subgroup, its modular
character is one by the compact character theorem. Multiplicativity
and invariance under $\theta$ give $d(s)^2=1$ again. This treats a
compact covering kernel without replacing the ambient action by
an action of the quotient.

For the radical and the assembled measure see [the triangular translation step](triangular-haar.md), including the direction of the real determinant.
