# Detecting a column on homogeneous polynomial functions

[Counting (3.17)–(3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Operator comparison #875](https://github.com/jiajunma/unipotentrepn/issues/875) ·
[The supported restriction](supported-quotient.md) ·
[The homogeneous model](../../../CombUnipotent/Annihilator/Powers.lean)

## The actual power vectors

Let $E$ be a complex vector space. Use the project's space
$V_d=\operatorname{Powers.space}(\top,d)$ in the space of functions
$E\to\mathbf C$, and write $b_\nu$ for the function $x\mapsto\nu(x)^d$
as an element of $V_d$. For an endomorphism $A$ of $V_d$ set
$$
               \Phi_d(A)(\nu,x)=(A b_\nu)(x).              \tag{N14}
$$
This evaluation is linear in $A$. If every value vanishes, then
$A b_\nu=0$ by equality of functions. These vectors span $V_d$.
Indeed the image of their span under the inclusion in the ambient
function space is the span of all pure powers, by the formula for the
image of a span. This is $V_d$ by its definition, so injectivity of
the inclusion gives the claim in the subtype. Hence $A=0$.
Applying the argument to a difference shows that (N14) is injective.
This uses neither an inner product nor a choice of polynomial basis.

For $q:V_d\to U$ with section $f$ and an injection $i:Z\to V_d$,
the map
$$
      T\longmapsto\Phi_d(iTq)
$$
is injective. Equality first gives equality of the endomorphisms
$iTq$. Evaluate at $f(u)$, use $qf=1$ and cancel $i$ at every $u$.
It follows that if an action factors as $iTq$ then the resulting
function vanishes exactly when $T=0$. This compares the kernel
on the quotient with that of its restriction, independently of
whether the strict space exhausts the kernel.

For a finite-dimensional $U$ the existing tensor equivalence identifies
$Z\otimes U^*$ with $\operatorname{Hom}(U,Z)$. Composing it with this
evaluation gives an injection with image exactly the functions
$\Phi_d(iTq)$. The simple tensor $z\otimes\ell$ gives
$\ell(qb_\nu)i(z)(x)$ by evaluation. The proof only uses the linear
part of this equivalence. Equivariance of an identification with the
actual cell quotient requires the right and left actions at that
application.

At $d=0$ powers are the constant one including at zero, and the same
span argument applies. If $E=0$ and $d>0$ then all powers vanish and
$V_d=0$, so its endomorphism space is zero. The proof permits an empty
row family in the supported restriction, when reconstruction forces the
target of $q$ to vanish. See the [Verma comparison](verma-action.md)
for the concrete operator of the coherent family.

## Passing the image through the quotient

Let $D:X\to\operatorname{Hom}(U,Z)$ have a right inverse on a quotient
$X$ of the supported space. Set $\Psi(x)=\Phi_d(iD(x)q)$. Injectivity
above gives $\Psi(x)=\Psi(y)$ exactly for $D(x)=D(y)$. The image of
$\Psi$ equals the image of the tensor map. For the forward inclusion
take the inverse image of $D(x)$ under the tensor equivalence. For
the reverse inclusion lift the operator attached to a tensor using
the section of $D$. In particular the vanishing space of $\Psi$ is
exactly $\ker D$. Here $D$ can be the descended operator of (N13).
No conclusion about injectivity on the full quotient follows without
proving that the residual kernel vanishes.
