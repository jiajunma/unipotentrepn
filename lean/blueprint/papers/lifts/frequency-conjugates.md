# The same real covector after every conjugation

[The normalized witnesses](frequency-sequence.md) ·
[The weighted translation estimate](../../../CombUnipotent/Unitary/UFTestTranslate.lean) ·
[The projection bound](https://github.com/jiajunma/unipotentrepn/issues/809)

Let $U$ be the specified unitary action on the complex Hilbert space
$V$, $P$ its contractive compact projection, and let $p$ be the weighted
test norm with a submultiplicative height $H\ge1$ and exponent $a\ge0$.
Let $u_n$ be unit vectors and $C_n\ge0$ with $C_np(u_n)\to0$.
Fix a finite set of directions. Write $y(n,g,j)$ for the scaled
derivative in direction $j$ on $U(g)u_n$. Only these values are needed.
Use the following three inputs of S5 and S7.

* The estimate (S8) on each translate implies
  $1\le C_np(U(g)u_n)+r$ for every nonnegative upper bound $r$
  for the norms of the scaled derivatives. Indeed translation preserves
  the unit norm, and the nonnegative scale times the largest derivative
  norm is the largest scaled norm. The bound can be zero for an empty
  family.
* At the identity we have (S9) in each of the given directions,
  $y(n,1,i)-\mathrm i\xi_i u_n\to0$ for a fixed real $\xi$.
* If $b(g,j,i)$ are the coordinates of
  $\operatorname{Ad}(g^{-1})Y_j$, differentiation of the group
  relation at zero and linearity in the direction give
  $y(n,g,j)=U(g)\sum_i b(g,j,i)y(n,1,i)$.

## The norm limit

Fix $g$ and $j$, and set $\eta=\sum_i b(g,j,i)\xi_i$. Subtract
$\mathrm i\eta u_n$ from the inner sum in the last input. Distribute
through the finite sum, use commutativity of the complex scalar
coefficients and combine the two terms at each index. The result is
$\sum_i b(g,j,i)(y(n,1,i)-\mathrm i\xi_i u_n)$. Each summand tends
to zero by scalar continuity. The finite sum therefore tends to zero.
The absolute difference between the norm of the original inner sum
and $|\eta|$ is at most the norm of this error by the reverse triangle
inequality and $\|u_n\|=1$. Since $U(g)$ is an isometry, this proves
$\|y(n,g,j)\|\to|\eta|$.

## The finite maximum

At fixed $g$, the translation inequality bounds $C_np(U(g)u_n)$ from
above by $H(g)^a C_np(u_n)$, which tends to zero. Use this larger
quantity in the upper bound test. If every $|\eta|$ were less than
one, the sum of the larger quantity and each norm would eventually
be strictly less than one. There are finitely many indices, so take
one $n$ satisfying all these inequalities and also the strict bound
on the larger quantity alone. For a nonempty family use the largest
of the norms as $r$. For an empty family take $r=0$. In either case
the upper bound test is contradicted.

Consequently for every $g$ some coordinate of this very same covector
has absolute value at least one. In particular a supplied conjugation
for which all coordinates have absolute value less than one half
excludes these inputs. No uniform height bound in $g$ is required.
The production of the vectors, the conjugation relation on their
domain, (S8), and the existence of the shrinking conjugation from the
actual trace identities remain separate applications.

[The real contraction on the cover](frequency-contraction.md) supplies one shrinking element from the trace vanishings.
