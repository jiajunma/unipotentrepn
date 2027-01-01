# Hilbert columns for the simultaneous projection

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The scalar and vector evaluations](coefficient-action.md) ·
[The matrix test](matrix-test.md)

Let $K$ act unitarily on a complex Hilbert space $V$ by $U$. Take the
finite matrix action $T$ used for the compact power test. In particular
$T(1)=1$, $T(gh)=T(g)T(h)$ and $T(g^{-1})=T(g)^*$. Use the Hilbert
direct sum $H=\bigoplus_{i\in I} V$, with no restriction on the finite
index set $I$. Its inner product is the sum of the coordinate inner
products, conjugate-linear in the first variable. This is the space of
columns of an operator from $\mathbf C^I$ to $V$.

## Mixing the columns

For a scalar matrix $M$ put $(Q_M x)_i=\sum_j M_{ji}x_j$.
The sum respects addition and scalar multiplication of $x$ by
distributivity and commutativity of complex scalars. The identity
matrix contributes only $x_i$ in component $i$. Matrix multiplication
gives
$$
 (Q_{MN}x)_i=\sum_{j,k} M_{jk}N_{ki}x_j
            =\sum_k N_{ki}(Q_M x)_k.
$$
Thus $Q_{MN}=Q_N Q_M$. A complex linear isometry of $V$ applied to
every component commutes with $Q_M$, by linearity on each summand.

If $MM^*=1$, then $\sum_i\overline{M_{ji}}M_{li}=\delta_{lj}$,
by evaluation of the $(l,j)$ entry. Expand
$$
 \sum_i \langle (Q_M x)_i,(Q_M y)_i\rangle
   = \sum_{j,l}\left(\sum_i\overline{M_{ji}}M_{li}\right)
                       \langle x_j,y_l\rangle.
$$
First expand both inner sums. Conjugate the first scalar only.
Commute the outer sum past each of the other two finite sums and
factor out the inner product, which is independent of $i$. The
diagonal coefficient identity leaves $\sum_j\langle x_j,y_j\rangle$.
Hence this operation preserves inner products and norms.

## Conjugation on the actual Hilbert sum

Set $(R(k)x)_i=U(k)(Q_{T(k^{-1})}x)_i$. The two factors are linear.
For $M=T(k^{-1})$ we have $M^*=T(k)$, so $MM^*=1$. Thus $R(k)$
preserves the inner product, and the norm follows by taking the
square root of the real part on the diagonal. It preserves one.
To check multiplication, use $(gh)^{-1}=h^{-1}g^{-1}$, the reversed
composition rule for $Q$ and its commutation with the component
action of $U(h)$. This gives $R(gh)=R(g)R(h)$, so $R(k^{-1})$ is
the inverse. The maps therefore form a homomorphism into the
linear isometry equivalences of $H$.

Finally put $E_v(x)=\sum_i v_i x_i$. Expanding and exchanging the
two finite sums gives $E_v(Q_M x)=E_{Mv}(x)$ by the definition of
matrix multiplication on the scalar column. Thus
$E_v(R(k)x)=U(k) E_{T(k^{-1})v}(x)$, exactly the operator action.
For $x_i=a_i w$ this evaluation becomes
$\left(\sum_i a_i v_i\right)w$ before translation. These identities
are valid also for the empty tuple, when every sum is zero.
They supply the Hilbert space model for the fixed projection.
The simultaneous convex approximation of the two components, the
positive normalization and application to the prescribed unitary
action and nonzero projection are still separate steps.

The [diagonal projection argument](simultaneous-projection.md) supplies common convex coefficients after a pair of continuous evaluations.
