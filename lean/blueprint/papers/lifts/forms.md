# Compact types and the prescribed positive form

[JAMS (2.2) and 6.15](https://doi.org/10.1090/jams/1082) ·
[unitary integration](../../src/chapters/written_hilbert.tex) ·
[one compact test](../../src/chapters/written_givenform.tex) ·
[#76](https://github.com/jiajunma/unipotentrepn/issues/76) ·
[#810](https://github.com/jiajunma/unipotentrepn/issues/810)

## F1. Selecting a quotient in (2.2)

Use the given smooth Fréchet representation $F$ of moderate growth
in one of the ten matrix rows, irreducible, with finite length on
the compact-finite space, the specified ideal and the given sector.
Use the full compact preimage, including the lifts at size zero.
The compact space here means the algebraic sum $M$ of all the
finite-dimensional compact submodules. It is dense by V1.
The derivatives in [V2](../ac/passage.md) preserve it, since the
compact span of a derivative lies in the image of the old compact
span tensored with the adjoint representation. Compact and Lie
stability for the operators in the length hypothesis therefore
give precisely the submodules of this pair. In matrix coordinates
the real velocities span the complexification by splitting at the
real structure, and testing the derivative in a cover uses the
identity lift. The prescribed Lie action agrees on these letters
by the given orbit derivative, then on all words. A change of
adapted basis conjugates those matrices and the form relations,
so gives inverse enveloping algebra maps. In particular the ideal
annihilation test uses the original operators.

Take a simple pair quotient of $M$ by the ascending chain condition.
The annihilation and sheet conditions pass to this quotient.
Each compact multiplicity is finite already on $M$. For the six
isometry groups use [W1](quotients.md). For the other four use the
same argument with characteristic coefficients on the matrix
algebra of [A1](../ac/linear.md) and finite nilpotent orbit lists
of A2. The full invariant coefficients are central after
symmetrization and the countable-dimensional argument applies
unchanged. Compact projection is exact, so the quotient is
admissible as well. Any nonzero compact span generates it.

The word $Z$ in (UF2) for the real trace acts by a scalar.
Its symbol is the inverse trace tensor and the word is
symmetrized and invariant under the full group by invariance
of the trace. The packet ideal contains the differences of all
such invariant central words from their specified scalars.
This remains true with only the square of the Pfaffian fixed.
The same argument applies to the trace powers needed in (UF7).
In the applications below on an arbitrary simple pair, scalar
action also follows from the countable-dimensional argument.

## F2. From one isotype to an arbitrary dual seminorm

The [weighted compact test](compact-test.md) gives the norm and its
translation estimates before (UF3) on the given irreducible unitary
space. For the derivative estimate (UF3) use
[I147–148 and I153](one-coordinate.md) on each summand.
This verifies the scalar equations by a dense orbit
without assuming a packet for the output.

This is a use of (UF3) for a prescribed pairing. Let $F,F'$
be the two given smooth spaces of moderate growth and finite
length on compact types, paired continuously, invariantly and
nondegenerately by a bilinear form $B$. Suppose $F$ has a
continuous invariant positive definite Hermitian form linear
in its first variable. Write $\mathcal H$ for its unitary
completion. Compact projections show that the finite compact
spaces of $F$ and $\mathcal H$ agree, by density and finite
multiplicity. On dual compact types $B$ is a perfect pairing.
Indeed one may project either variable to isolate the conjugate
type without changing the pairing against a fixed type. Hence on
the finite vectors there is a conjugate-linear bijection $J$
characterized by
$$
                   B(x,Jw)=(x,w)_{\mathcal H},\qquad x\in F.
$$
The formula holds for all $x$ by density. Only this map on finite
vectors will be used. We show that for every continuous seminorm
$q$ on $F'$ there are $C,b$ with
$$
        q(Jw)\le C d_E^b(\dim E)^2\|w\|
                   \quad(w\in e_E\mathcal H),
        \qquad d_E=(1-\textstyle\sum K_j^2)|_E .
        \tag{F2}
$$

By (UH1)–(UH4) the completion is a finite orthogonal sum of
irreducible unitary representations, with dense simple pairs.
Choose one nonzero compact isotype inside each summand and
let $V$ be their finite orthogonal sum. By (UF1) on $F'$ there
are an exponent $a\ge0$ and $C_0$ such that
$$
       q(e_{\bar E}\pi'(g)Jv)
           \le C_0(\dim E)^2 H(g)^a\|v\|\qquad(v\in V).
$$
Indeed insert the compact character integral and bound the
seminorm of each translate by (UF1) with $kg$ in place of
$g$, then use equivalence of norms on the fixed finite space.
These projected vectors are exactly $J e_E U(g)v$ by the
pairing, where $U$ acts on the completion. This does not
require $U(g)v$ to be compact finite.

Let $w\in e_E\mathcal H$ be unit. Its component in some
summand has norm at least the reciprocal square root of
the number of summands. On this component the first-derivative
bound from the identity preceding (UF8) is
$C_1\sqrt{d_E}$ times its norm. Apply (UF3) for that summand,
the chosen compact test and exponent $a$, taking uniform
constants over the finite list. By unitarity and symmetry of
$H$ we obtain
$$
 \sup_{g,\ v\in V,\ \|v\|\le1}
       H(g)^{-a}|(w,e_E U(g)v)|\ge C_2 d_E^{-b}.
$$
If the space is zero there is nothing to prove. The closed
convex hull of the vectors $H(g)^{-a}e_E U(g)v$ in this
supremum contains the ball of radius $C_2 d_E^{-b}$.
Indeed the set is circular and the real directional support
functions satisfy exactly these inequalities. A nearest point
of the closed convex hull to any excluded point would give a
strict separating direction by taking their difference.
The upper seminorm bound passes to that convex hull in the
finite-dimensional space. Rescale the ball to prove (F2).

## F3. The two radicals on the same completion

On finite sums of compact types, (F2) and compact orthogonality
give
$$
  q(Jw)\le C'\|D_K^m w\|,\qquad D_K=1-\textstyle\sum K_j^2
$$
for a sufficiently large integer $m$. Indeed
$\|e_E w\|\le d_E^{-m}\|D_K^m w\|$ and
$\sum_{d_E\le T}(\dim E)^2$ has polynomial growth by the grid
argument following (UF8). The right hand side is continuous in
the given topology. Let $\mathcal B$ be the continuous bilinear
integral pairing of the completed tensors of $F,F'$ with the two
Schwartz spaces, the oscillator pairing being the Hilbert pairing
written bilinearly with the conjugate space. On finite sums of
tensors with compact-finite first factors substitute $J$ and
Schwartz conjugation in its second argument. The result extends
to a continuous sesquilinear form on the entire left completed
tensor. To check this, dominate $\mathcal B$ by a product of
projective seminorms and use the bound above for the second
source seminorm in every finite decomposition. Equivalently,
for that seminorm complete $F'$ modulo its null space and
extend the bounded substitution into that completion first.
Tensoring this map with conjugation is bounded for the indicated
projective seminorms. This last argument also avoids any
assumption on the subspace topology of a tensor product.
The finite tensors are dense by V1 and the definition of the
completion.

Suppose the integral on these finite tensors is nonnegative
on the diagonal. Polarization and continuity give a positive
semidefinite Hermitian form. Its left radical agrees with the
original one. For the forward inclusion test against the dense
set of right tensors obtained by the substitution, using that
$J$ hits every finite compact type including multiplicities.
For the reverse inclusion evaluate on the same set and use
continuity on the left tensor. Nonnegative diagonal zero is
equivalent to membership in this radical by the two-vector
quadratic inequality. The form is target invariant by the
unitary oscillator action, which commutes with the source,
first on those tensors and then by continuity. It gives a
continuous positive definite invariant form on the actual
left quotient, since the product of the two quotient maps
is open. This argument uses only the chosen pairing and
seminorms. In particular it makes no choice of another
realization for the right-hand representation.
