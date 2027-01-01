# Real entries of the adjoint curve and its trace

[Actual induction #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The determinant calculation](modulus-trace.md) ·
[Factored derivative](../../../CombUnipotent/LeviExtension/InducedTraceFormula.lean)

For the positive real inner product on complex square matrices use
$(N,X)_+=\operatorname{Re}\operatorname{tr}(N^*X)$.
Let $(N_i)_{i\in I}$ be a finite family orthonormal for this real
pairing. The application takes a real orthonormal basis of the
nilpotent Lie algebra. The matrix size and the basis size may be zero.

## Derivative in each real coordinate

For two curves $F(t),G(t)$ with entry derivatives $U,V$ at zero,
the derivative of each entry of the product is the corresponding
entry of $U G(0)+F(0)V$. Indeed the $(i,j)$ entry is a finite sum
over $k$ of the products $F_{ik}(t)G_{kj}(t)$. Apply the scalar
product rule with real parameter and sum the derivatives. This
includes a constant factor, whose derivative is zero.

Take $F(0)=G(0)=1$ and $V=-U$. For the actual adjoint action $F$
is the projected parabolic factor and $G$ is the projected inverse.
If these factors are inverses, the second expansion also follows
by differentiating their product when both derivatives exist.
For any fixed $N$, the derivative of $F(t)NG(t)$ is $UN-NU$.
Multiplication by $N_i^*$ on the left, summation on the diagonal
and taking the real part commute with differentiation by the product
rule with a constant, the finite sum rule and real linearity of
the continuous real-part map. Thus
$$
 M_{ij}(t)=(N_i,F(t)N_jG(t))_+,\qquad
 M(0)=1,\qquad M'_{ij}(0)=A_{ij}=(N_i,UN_j-N_jU)_+.
$$
The initial value is exactly orthonormality. No factor from a
complex dimension occurs in this real matrix.

## Extracting the trace from the original tangent

Set $D_N=\sum_i(N_iN_i^*-N_i^*N_i)$. Both products in each summand
are Hermitian. Taking the diagonal of $A$ and cycling the trace gives
$$
 \operatorname{tr}(A)
 =\sum_i\operatorname{Re}\operatorname{tr}
       (U(N_iN_i^*-N_i^*N_i))
 =\operatorname{Re}\operatorname{tr}(UD_N).
$$
For a skew-Hermitian $X$ and Hermitian $D$, the conjugate of
$\operatorname{tr}(XD)$ is $\operatorname{tr}(D(-X))$.
Cyclicity makes this the negative of the original trace. The
real part is therefore zero. Taking $X=B-U$, for a tangent $B$
whose compact component is skew-Hermitian, proves
$\operatorname{tr}(A)=\operatorname{Re}\operatorname{tr}(BD_N)$.

## The induction formula

Suppose the actual parabolic modulus along the factor is
$|\det M(t)|$ on a punctured neighbourhood of zero.
For a basis of the real nilpotent space this is the determinant
definition once the projected adjoint action preserves that space.
The [section trace derivative](../../../CombUnipotent/LeviExtension/InducedTraceMod.lean)
now gives the derivative of the multiplier. Substitution into
the factored derivative gives the positive scalar contribution
$\tfrac12\operatorname{Re}\operatorname{tr}(BD_N)$ times the
original value. The compact tangent and inducing action terms
remain unchanged. Empty sums have value zero, and the empty
determinant is one.

The application still needs the actual projected factors and
their derivatives, the nilpotent basis and determinant comparison,
the compact and inducing derivatives and the continuity required
by the factored derivative. This calculation alone proves no
associated-cycle identity.

The [actual inverse curve](inverse-jet.md) has the required derivative from the forward derivative alone.
