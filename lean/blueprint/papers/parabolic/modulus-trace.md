# The trace from the real adjoint matrix

[JAMS Proposition 9.5](https://doi.org/10.1090/jams/1082) ·
[Half-modulus term](half-modulus.md) ·
[Normalized sections](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Jacobi at the identity](../../../CombUnipotent/Analysis/CompactVacuumJacobi.lean)

Let $M(t)$ be a curve of real matrices on a finite index set $I$,
with $M(0)=1$. Suppose each entry has derivative $A_{ij}$ at zero.
For the application the entries are coordinates of the adjoint
action on the real nilradical in a fixed basis, along the chosen
parabolic curve. Require the modulus along this curve to equal
$|\det M(t)|$ on a punctured neighbourhood of zero.

Embed the entries into the complex numbers. This preserves the
identity, the determinant by the ring homomorphism law for the
Leibniz formula, and the trace by additivity. Each embedded entry
has the embedded derivative by real linearity and continuity of
the inclusion. Apply the already proved Jacobi formula at the
identity for a matrix of complex-valued functions of a real variable.
In that proof the identity permutation gives the sum of diagonal
derivatives. Every other permutation moves at least two indices,
so each summand with one differentiated entry has a zero undifferentiated
factor. The argument also works on the empty index set, with
determinant one and trace zero.

Thus the embedded real determinant has derivative
$\operatorname{tr}A$ and in particular is continuous at zero.
Taking real parts shows that the real determinant tends to one.
It is strictly positive near zero, so the absolute value agrees
there with the determinant. In the punctured derivative limit for
the embedded determinant the base value is one. The real inverse
parameter acting on a complex difference is the complex action of
the inverse embedded parameter. Hence this is the quotient defining
the section derivative, and eventual equality replaces the determinant
by the embedded modulus with the same limit.

The [half-modulus calculation](half-modulus.md) now adds
$(\operatorname{tr}A)/2$ times the base vector to the unnormalized
Levi derivative. In the factored evaluation formula this term has
a plus sign. If the unnormalized curve itself is a scalar twist
$b(t)$ of a coefficient curve with derivative $w$, and $b$ has
base value one and derivative $\gamma$, the scalar product rule
adds $\gamma$ times the base vector to $w$. The resulting correction
is the sum of that twist and the half trace.

The identification of the actual group and pair, the adjoint matrix
entries and their derivatives, the local splitting and the required
continuity and orbit limits are inputs to the comparison.

The [compact factor](full-factors.md) is bijective on the full group
under the slice hypotheses. The [fibre integral](fibre-averaging.md)
transfers the change of measure from one lift to another.

The [real entries of the adjoint curve](adjoint-entries.md) express the derivative by the commutator and extract the half trace from the original tangent.
