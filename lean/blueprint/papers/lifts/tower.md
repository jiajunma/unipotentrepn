# The recursive lift on the original pairs

[Construction, (3.16), (4.22), 5.1 and 10.9](https://doi.org/10.1090/jams/1082) ·
[Corrections](../../../../papers/BMSZ_JAMS_correction.tex) ·
[Finite tests](painted.md) · [#316](https://github.com/jiajunma/unipotentrepn/issues/316) ·
[#695](https://github.com/jiajunma/unipotentrepn/issues/695) · [#696](https://github.com/jiajunma/unipotentrepn/issues/696)

## R1. The three objects and their twists

Use the spaces and covers of Table 2.1. In the following recursion
$X$ is an admissible, finitely generated pair with its full compact
action. On an actual given smooth space $Y$ write $Y_K$ for its
compact-finite vectors. Use the oscillator with the polarization,
differential and vacuum of V3–V4. For each label use the two
characters $\alpha,\beta$ from (3.16), respectively before and
after the lift. In $C,M$ take $\alpha=\det^\delta$ for the
first selection bit. In $B,D$ take $\beta=\det_-^\epsilon$ from
the first columns. All unspecified characters are trivial. These
are actual unitary characters. A compact-block determinant
extends uniquely through the component group since the polar
deformation to the maximal compact identifies components and
the special orthogonal group of each definite block is connected
by plane rotations. The zero block has determinant one. This
also explains why neither character acts by a differential.

Use the lines of M5 on the empty lists. At each positive
step with smaller label denoted by a prime, form
$$
 \begin{aligned}
 X&=\beta\otimes A(\alpha\otimes X'),\\
 Y&=\beta\otimes S(\alpha\otimes Y'),\\
 Z&=\beta\otimes I(\alpha\otimes Z'),\\
 P&=\beta\otimes\vartheta(\alpha\otimes P').
 \end{aligned}
$$
Here $A$ takes the polynomial pair quotient, $S$ the quotient
of the completed projective tensor by closed group differences,
and $I$ the left radical quotient of the invariant integral.
For $I$ use the conjugate pairing from the preceding positive
form, starting with the norm of the seed. Keep the two actions
in each pairing, twisting the second by the inverse character.
The initial $P$ is the geometric class of the seed line.
Thus $Y$ is exactly the given construction (3.16) and $P$
is (4.22) by the corrected descent and the common oscillator.
A sign twist preserves each filtered subspace, keeps its
infinitesimal action and tensors the symbol and all fibre
layers by that sign. This checks the twist in the equivariant
cycle group directly. In the coefficient bound of (6.5) it
only contributes a factor of modulus one. Positivity and
simplicity also persist, by invariance of the form and by
tensoring back with the inverse.

## R2. The simultaneous inequalities

Let $x$ be the first positive dual row and use $N,n$ for
the two successive dimensions. At two or more rows let $y$
be the second row and $t$ the dimension after both deletions.
Write $\lambda_s=1,-1,-1$ for $B,C,C^*$ respectively and
zero elsewhere. With dual row sum $R$ the three dimensions
are
$$
 N=R+\lambda_s,\quad n=R-x+\lambda_{s'},\quad
 t=R-x-y+\lambda_s .
$$
By induction use the exponent $\mu=t-\nu'$ on the source.
This includes two rows with the last deletion landing at a
seed. Write $\nu'=n-e_{s'}$. The offsets $e_{s'}$ on
$B,D,C,M,C^*,D^*$ are $2,2,0,0,1,3$. Thus
$$
 D=\mu+N-\nu'= x-y+2(\lambda_s-\lambda_{s'}+e_{s'})
            =x-y+\delta_{\rm est}
$$
where $\delta_{\rm est}$ equals $2$ in ordinary type and $4$
in the starred types. In particular $L(D)=0$ including at
a tie. For one row the source is an actual finite group of
dimension zero or an orthogonal line, possibly with the two
metaplectic sheets. Every coefficient order holds. Choose
$\mu$ so $D\ge\delta_{\rm est}$. No second deletion is used.

For completeness here are the remaining two numerical tests
on these very same data. The last column uses
$\nu'^+=\nu'+1$ on sources $B,C^*,D^*$ and $\nu'$ otherwise.

| Target | Source | $N-n$ | $\kappa$ | $N-\nu'^+$ |
|---|---|---:|---:|---:|
| $B$ | $M$ | $x+1$ | $x$ | $x+1$ |
| $D$ | $C$ | $x+1$ | $x$ | $x+1$ |
| $C$ | $D$ | $x-1$ | $x$ | $x+1$ |
| $M$ | $B$ | $x-1$ | $x$ | $x$ |
| $C^*$ | $D^*$ | $x-1$ | $x-1$ | $x+1$ |
| $D^*$ | $C^*$ | $x+1$ | $x+1$ | $x+1$ |

Indeed $\kappa$ is $N-n-1$ in the two orthogonal rows,
$N-n+1$ in the two ordinary symplectic rows and $N-n$
in the starred rows, extended by the same expressions at
small sizes. Therefore $\mu+\kappa+1=D$ except for $C^*$
where it equals $D-2$. Both are strictly positive. This
gives the 10.2 order and the corrected 6.12 estimate,
whose new exponent is $n-\nu$. Also $N\ge\nu'^+$ and
$\mu+N-\nu'^+\ge D-1>0$, exactly the two hypotheses of
6.15. At size below two one uses the small-size part of
10.2. Only the actual first integral in this recursion
is being tested for overconvergence. The comparison with
the doubled induction inside 10.2 uses its own margins.

## R3. One induction with occurrence before simplicity

Induct on the number of positive rows. The seed in $B$
is trivial at $(1,0)$ and determinant at $(0,1)$ before
the final bit, the seed in $M$ is the genuine character of
the two-element kernel and in empty $D,D^*$ it is the
trivial line. The Lie algebras are zero. The one-stage
filtration gives the prescribed line at the origin, the
form is positive and every order holds. The formal
successor of empty $D,D^*$ does not introduce a new lift.

At a nonempty step assume the preceding $X'$ is simple
and identified with $Y'_{K'}$ and $Z'_{K'}$, the given
smooth actions being isomorphic by the quotient projection.
Assume the preceding pairing has the asserted estimate
and is the pairing with its conjugate from a continuous
positive invariant form. Carry the smaller orbit bound,
central character and cycle as induction conclusions.
By R1 these all apply with the input twist. The comparison
of $Y'$ and $Z'$ lifts to the completed tensors by applying
the isomorphism and its inverse on one factor. It respects
the relations for the full quotient. Thus all three
comparisons below start with exactly this common source.

By 10.10 the prescribed pair of BV orbits is a good
descent with the appointed smaller orbit. R2 permits
corrected 6.12, so $Z$ exists with paired smooth quotient
of order $n-\nu$. In particular this is the order needed
at the next step. Because the incoming pair is conjugate,
interchanging the two arguments in its Hermitian integral
conjugates the value on pure tensors and hence everywhere
by continuity. Its two radicals are conjugate, as are
their quotient topologies. By 6.15 and R2 this form gives
a continuous positive definite invariant form on the very
left quotient. Equivalently, on the completed tensor
nonnegativity implies by the two-vector quadratic inequality
that the null vectors are exactly the radical. The form
here agrees with the new paired estimate. This step by
itself allows a zero quotient.

Apply 10.2 to this same twisted source and then apply the
output twist. All three objects are bounded by the required
orbit and
$$
 \operatorname{AC}_{\mathcal O}X=
 \operatorname{AC}_{\mathcal O}Y_K=
 \operatorname{AC}_{\mathcal O}Z_K=P
$$
in the full group of stabilizer classes. The geometric
input is exactly the induction class by R1. By 4.10 the
right side contains a line, so $Z_K$ is nonzero. The map
from the polynomial model to the integral quotient is
onto on compact-finite vectors by V6. Untwisting the
target gives the required occurrence for this particular
source in the algebraic lift. This supplies the
nonvanishing needed in the Howe argument.

The source remains simple. The invariant form on the
nonzero quotient is positive on its pair, so the unique
simple head theorem for the polynomial oscillator gives
simplicity of $Z_K$, also after the output twist. By O6
the full polynomial lift already has the prescribed
invariant half-neutral scalar action, and that action
passes to the two quotients. In particular it holds on
the sources of both projections. K5 now identifies
$X\to Y_K\to Z_K$ by their equal top ranks. It also
gives the topological isomorphism $Y\to Z$ on the actual
quotients, via the common representatives just described.
Thus the growth bound and the positive pairing on $Z$
are transported by an equivariant homeomorphism to $Y$.
This supplies all the hypotheses at the next deletion
and proves the induction, including the target $[1]$
in $C,C^*$ and the genuine target with a line source.

## R4. From the pair to the specified group and ideal

A closed invariant subspace of $Y$ has dense compact-finite
part by V1. That part is stable under the Lie algebra since
derivatives of its vectors stay in the closed subspace, and
the compact span of the derivatives lies in the image of the
finite adjoint tensor with the original compact span.
Simplicity on $Y_K$ gives zero or all by density. For the
unitary action complete $Y_K$ in the form from R3.
Compact approximation and continuity of the form give the
same completion as for $Y$. Group operators act isometrically
there, with inverses from the inverse group elements. Strong
continuity on a dense subspace implies it everywhere by the
isometry bound. Compact projections on the completion have
the original ranges since their images on the dense space
are finite dimensional. Thus this is exactly the given pair
on compact-finite vectors, with its derivatives (the original
smooth orbit maps compose with the continuous inclusion).
The same projection test on a closed invariant subspace of
the completion proves irreducibility. This argument retains
every component of the full real group. A central element
of the metaplectic kernel acts by its required scalar on
the seed or target oscillator and therefore on the quotient
and the completion.

Finally apply 10.8 to $X$ with its full orbit bound, the
scalar of O6 and the just proved simplicity. It gives the
greatest proper invariant ideal over that character as
annihilator in the good range. These are exactly the
character and ideal in (2.2) for the dual partition,
including both orthogonal components. At a seed this is
the zero ideal in the scalar enveloping algebra. A word
annihilating the pair acts by zero on the original smooth
quotient by continuity of differentiation and V1. Thus
the resulting pair belongs to the prescribed packet and
has the asserted unitary realization. R1 applies also
to a final allowed determinant bit and gives the corresponding
twist of the full cycle.
