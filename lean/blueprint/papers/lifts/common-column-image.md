# A common finite image for the fixed-radius bound

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Column mass](column-mass.md) ·
[Compact types](../../../CombUnipotent/Analysis/ThetaCompactTypes.lean) ·
[The weighted test](../../../CombUnipotent/Unitary/UFTestModel.lean)

## A fixed matrix space for all inputs

Keep the compact group $K$ and a unitary action $U$ on a complex
Hilbert space $V$. Denote its underlying action on vectors by
$r:K\to\operatorname{End}_{\mathbf C}(V)$. Assume the project's
finite compact type condition on this action. It assigns to each
finite-dimensional complex action $\tau$ a finite-dimensional
subspace containing all values of all intertwiners from $\tau$ to
$r$. In the application this condition must be verified for the
actual full compact group. It cannot be inferred merely from a
finite orbit span for each vector in a family.

Take the finite unitary matrix action $T$ on $\mathbf C^I$ from the
inverse coefficient construction. Use $\tau(k)v=T(k)v$ and let
$x=(x_i)$ be a vector column in the associated Hilbert sum. Define
$$
                 B_x(v)=\sum_{i\in I}v_i x_i .
$$
This is complex linear in $v$. Distribute the coefficients for sums,
use scalar associativity for products and move a common scalar outside
the finite sum. When $x$ is fixed by the vector column action the
fixed-column formula gives, for every $k$ and every $v$,
$$
                    B_x(\tau(k)v)=r(k)B_x(v).
$$
Here the formula must hold with $x$ kept fixed while $v$ varies.
Consequently the finite type condition on this single $\tau$ supplies
one finite-dimensional complex subspace $E$ containing $B_x(v)$
for every fixed $x$ and every $v$. This includes the empty matrix
index set and the zero output space.

For the real trace peak $b$ choose a power $m>0$ by the finite
cover for the prescribed open identity neighborhood $O$. Its inverse
coefficient supplies $T$, the input row and the evaluation vector
$v$. Apply the normalized column projection with its fixed witnesses
before passing to individual orbit spans. For each $w$ a fixed column
$x_w$ satisfies $B_{x_w}(v)=Nw$, hence $Nw\in E$ with $E$ independent
of $w$. The mass $c$ is positive, the pair $(c,cNw)$ is a simultaneous
mean and the same power and neighborhood work for all $w$. Thus
$$
  \|Nw-w\|\le\tfrac12\|w\|\quad
  \text{if }\ \|U(k)w-w\|\le\tfrac14\|w\|\quad(k\in O).
$$
The mean also gives $p(Nw)\le p(w)$ for any continuous subadditive
test homogeneous for nonnegative real scalars with $p(U(k)w)\le p(w)$.
These conclusions are simultaneous for this one operator.

## The specified observation at one radius

Let $i:K\to G$ be the given compact homomorphism. Use the actual
unitary action of $G$ restricted along $i$ in the preceding argument.
Take the continuous complex linear contraction $P$, a real height
$H\ge1$ invariant by right multiplication by $i(K)$, and $a\ge0$.
The observation is
$$
             p(v)=\sup_{g\in G}\|P U(g)v\| H(g)^{-a}.
$$
The contraction and the height bound give the existing continuity
and triangle estimates. Here $V$ is complete. Apply
[complex homogeneity](../../../CombUnipotent/Unitary/UFTestScalar.lean)
at the complex image of a real scalar $b$ with $b\ge0$. Its complex
norm is $b$ and the two scalar multiplications agree. This proves
the required homogeneity even for $b=0$. To see the scalar identity
directly, each weighted term is multiplied by $b$ since both maps
are complex linear. A nonnegative scalar commutes with the supremum,
with zero giving zero on both sides. The boundedness is supplied
by the contraction and the height bound.
Right multiplication by $i(k)$ permutes the indexing set and
leaves the height fixed, giving $p(U(i(k))v)=p(v)$. This uses no
normalization of $H$ on the compact subgroup.

Let $j:W\to V$ be the isometric real inclusion of the domain of
the derivative test $L$. For each $R\ge1$ suppose there is an open
identity neighborhood $O_R$ on which
$$
  \|U(i(k))j(w)-j(w)\|\le\|w\|/4
  \quad\text{for all }w\text{ with }L(w)\le R\|w\| .
$$
Apply the preceding argument to $O_R$. Restriction of scalars makes
$E$ finite dimensional over the reals since $\mathbf C$ is finite
dimensional over $\mathbf R$. Use $w\mapsto N(jw)$ and this real
subspace in [compactApproxAt](../../../CombUnipotent/Unitary/UFFixedModel.lean).
The inclusion preserves the norm, giving the asserted half bound
on the whole cone. The test contracts there as well.

If $P$ is nonzero and the given action is irreducible on closed
invariant complex subspaces then the observation is separating.
The translated common kernel is closed and invariant and cannot be
the whole space. On the unit sphere of the finite image the
observation has positive minimum when the image is nonzero. The
half bound and the triangle inequality give
$\|w\|\le 2\|N(jw)\|$. Combining with that minimum and contraction
gives the desired bound at $R$. A zero image forces every vector
of the cone to vanish. This is precisely the existing
[fixed-radius lemma](../../../CombUnipotent/Unitary/UFAppliedRadius.lean).

The full compact model, finite types, height, nonzero observation,
local displacement estimate and the preceding unitary construction
in [#808](https://github.com/jiajunma/unipotentrepn/issues/808) remain
hypotheses at their respective uses. Dependence of the constant on
$R$ remains arbitrary here. The polynomial bound needs the dyadic
and frequency steps.

## Consequence for the dyadic alternative

Assume additionally that $L$ is nonnegative and positively homogeneous.
The neighborhood statement above gives the approximation hypothesis
of [the dyadic alternative](../../../CombUnipotent/Unitary/UFAppliedAlternative.lean)
for each real $R\ge1$. All its other inputs are exactly the height,
contraction, nonzero, irreducibility, inclusion and homogeneity
hypotheses retained above. Apply the alternative with this family.
It gives either the polynomial test or the least dyadic exponents
and unit vectors of the exceptional sequence, including the
all-vector inequality at those exponents. This step does not exclude
the second case.

[The finite Rayleigh comparison](rayleigh-step.md) controls one perturbation toward selecting a frequency on the exceptional branch.
