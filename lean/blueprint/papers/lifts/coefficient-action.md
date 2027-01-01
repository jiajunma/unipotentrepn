# Finite column actions and the simultaneous test

[Unitarity #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Simultaneous approximation](simultaneous.md) · [Matrix test](matrix-test.md)

The finite continuous unitary matrix witness for the power test must
act on the same column in the scalar and vector approximations. We give
the algebraic construction, including the order of inversion and the
hypothesis about the image of the fixed operator. We keep every element
of the compact group, including components and the covering kernel.

## C1. From matrices to an action on a finite coordinate space

Let $K$ be a group with a topology and $I$ a finite set. Take a family
$T(k)$ of complex square matrices on $I$ with $T(1)=1$,
$T(gh)=T(g)T(h)$, $T(k^{-1})=T(k)^*$ and continuous entries. On
$Z=\mathbf C^I$ put $C(k)x=T(k)x$. Matrix multiplication by the identity
is identity on each column, and associativity of matrix multiplication
with a column gives $C(gh)=C(g)C(h)$. These two identities package the
maps as a homomorphism $\tau$ into the endomorphism monoid. The formula
identifies $\tau(k)$ on every vector and retains the original $T$ and
its hypotheses. It also works for $I=\varnothing$.

For a row $a$ let $\ell=\sum_i a_i\,\mathrm{pr}_i$. Evaluating the
finite sum gives $\ell(x)=\sum_i a_i x_i$ and consequently
$\ell(C(k)v)=\sum_i a_i\sum_j T(k)_{ij}v_j$. This is the bilinear
test in the matrix witness, with no conjugation of $a$. Hence if the
matrix test at $k^{-1}$ equals a scalar $f(k)$ then
$\ell(\tau(k^{-1})v)=f(k)$ for every $k$. Apply the inverse power
test to the given unitary action $D$ with continuous basis orbits on
a nonempty finite orthonormal basis. For every natural exponent $m$,
including zero, this supplies one finite $I,T,\tau,a,v$ for which
$f(k)$ is the complex image of $b(k)^m$, where $b$ is the real
peak of F2. Neither faithfulness nor a neighbourhood assumption is
needed for this identity. They enter the later concentration estimate.

## C2. Fixed maps

Let $Z$ and $V$ be complex modules carrying endomorphism actions
$\tau,r$ of the group $K$. Define the translate of $A:Z\to V$ by
$C_k A=r(k)A\tau(k^{-1})$. Evaluation gives the displayed composite.
It preserves addition and complex scaling of $A$ by linearity of
$r(k)$. The identity acts trivially since both actions preserve one.
For a product, use $(gh)^{-1}=h^{-1}g^{-1}$ and the product laws for
both actions. Evaluating at $u$ gives
$r(g)r(h)A(\tau(h^{-1})\tau(g^{-1})u)$, equal to $C_g(C_h A)(u)$.

If $C_k A=A$ for every $k$, evaluate this equality at $\tau(k)u$.
The two middle actions cancel because $\tau$ takes $k^{-1}k$ to
the identity. This gives $A(\tau(k)u)=r(k)A(u)$. Conversely apply
that relation at $k^{-1}$, then cancel $r(k)r(k^{-1})$. Thus the
fixed maps are precisely the intertwiners. Both cancellations use
products in the endomorphism monoid, so neither needs an inverse
operation on that monoid.

## C3. One functional and one vector test

For any linear functional $\ell$ put $A_w(u)=\ell(u)w$. Evaluation
shows $A_{w+w'}=A_w+A_{w'}$ by distributivity and
$A_{c w}=cA_w$ by commutation of the two complex scalars. For every
$v$, the translate evaluates as
$C_k A_w(v)=\ell(\tau(k^{-1})v)\,r(k)w$ by linearity. For the
trivial scalar action the translate of $\ell$ at $v$ is exactly
$\ell(\tau(k^{-1})v)$. If this is the image of a real $t(k)$, the
vector value is also $t(k)\,r(k)w$ using the real scalar action on the
complex Hilbert space. Thus the two evaluations hold simultaneously
for every $k,w$ with the same $\tau,\ell,v$. Substitution of C1
gives the two translates for the same power of the peak.

Finally, suppose a map $\Pi$ on the space of linear maps takes its
values in the fixed subspace. For a family $w(z)$ and a real $c>0$,
set $B(z)=c^{-1}\Pi(A_{w(z)})(v)$. Take $A=\Pi(A_{w(z)})$. By C2
this $A$ intertwines, and $cB(z)=A(v)$ by cancellation of the
nonzero real scalar. This is the fixed-image hypothesis of the
finite-type criterion. The construction of the Hilbert projection,
simultaneous convex approximation, strict positivity of its scalar,
finite multiplicities, the prescribed unitary action and the nonzero
projection in (UF3) still require their own arguments.

The [unitary column representation](column-isometry.md) puts the operator translate on a finite Hilbert sum, with the same evaluation on the scalar column.
