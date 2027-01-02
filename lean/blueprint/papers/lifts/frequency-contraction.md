# A shrinking conjugation for the same frequency

[The projection bound](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The trace equations](frequency-traces.md) ·
[The conjugation test](frequency-conjugates.md) ·
[Contraction on the cover](../../../CombUnipotent/Howe/TraceCoadjoint.lean)

## Identifying the matrix

Use a classical group $S$ with the native matrix model and the
surjective cover projection $\pi:S.G\to S.H$. Let $a_i$ be a real
basis of its real Lie space and $e$ any complex basis of its defining
space $S.V$. Take the dual axes $Z_i$ for the real trace pairing
with the signature of $S$. Write $B_i$ for the matrix of the complex
endomorphism underlying $Z_i$ in $e$. For a real frequency $\xi$
the element raised by this trace pairing has underlying operator
$\sum_i\xi_i Z_i$, by
[the dual coordinate formula](../../../CombUnipotent/Howe/TraceSymbol.lean).
The matrix map is complex linear, so its matrix is
$M=\sum_i \xi_i B_i$. The matrix map preserves products and the
identity, hence sends the $r$th power to $M^r$, also for $r=0$.
Taking trace gives the same value in the defining space and in the
matrix model. The number of basis vectors is $\dim_{\mathbb C}S.V$.

## From finite traces to one group element

Assume the traces of these positive powers vanish through that
dimension. For each such $r$ the symbol in the
[ordered convention](../../../CombUnipotent/Howe/TraceSymbol.lean)
with scalar one is $1^r$ times the operator trace just computed.
These are the common zero equations, so the raised operator is
nilpotent. This uses the
[trace criterion](../../../CombUnipotent/Howe/TraceNilpotent.lean)
also in dimension zero.

Apply the real orbit contraction theorem in the stated matrix
model to these same symbols, with scalar one and tolerance $1/2$.
The theorem uses surjectivity of the cover and gives an element
$g\in S.G$ whose coaction on $\xi$ has norm less than $1/2$. Put
$$
       b(g,j,i)=a^i\bigl(\operatorname{Ad}(\pi(g)^{-1})a_j\bigr).
$$
In the coordinate formula for the coaction, coordinate $j$ is
$\sum_i \xi_i b(g,j,i)$, equal to $\sum_i b(g,j,i)\xi_i$ by real
commutativity. Its absolute value is bounded by the norm of the
tuple. Thus one element satisfies all the strict inequalities at
once. When the index set is empty this last assertion is vacuous.
The element need only project to a contracting element. There is
no choice of a global section or assumption about the kernel
acting trivially in the unitary action.

## Contradiction with the translated estimate

Keep the specified unitary action of $S.G$ and the weighted test,
unit vectors, transport and upper bound of the conjugation test.
Use the displayed $b$ in transport. For the trace identities take
the same $\xi$, the matrices $B_i$ above, and the hypotheses on
the scaled word operators, including skew symmetry, the residual
limit, shorter word bounds and the symmetrized scalar identities
through the matrix size. The trace calculation supplies the
required finite list of zero traces. The resulting $g$ contradicts
the lower bound for some coordinate at this very $g$. Equivalently
one may start with the finite trace equations and use the
conjugation test directly.

This rules out simultaneous witnesses under the stated inputs.
It does not construct the word operators or the sequence, prove
the translated estimate, or supply nonvanishing of a compact
projection. The integration and positivity needed in the
application to the pair remain separate.

[The common invariant domain](frequency-domain.md) gives a sufficient set of hypotheses for both the trace and transport tests.
