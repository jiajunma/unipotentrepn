# The maximal quotient at a good diagram

[Center calculation](../ac/oscillator.md) · [Filtered comparison](../ac/strictness.md) · [SR1–SR5](../ac/single-reduction.md) · [Half-neutral estimate](trace.md) · [#324](https://github.com/jiajunma/unipotentrepn/issues/324) · [#327](https://github.com/jiajunma/unipotentrepn/issues/327) · [#534](https://github.com/jiajunma/unipotentrepn/issues/534)

## GQ1. A finite moment calculation

On one real polynomial variable define $L(x^{2h})=(2h-1)!!$
and $L(x^{2h+1})=0$, with $L(1)=1$. Work with its products
on finitely many coordinates. We need only two facts about
this functional, including strict positivity for a polynomial
which is nonnegative everywhere and positive at a prescribed
point.

First $L(\exp(tx))=\exp(t^2/2)$ as formal series. Hence for
any list of complex linear forms $\ell_i$ in the coordinates,
the moment of $\prod_i\ell_i$ is the sum over pairings of
the products of $L(\ell_i\ell_j)$, zero for odd length.
Take the square-free coefficient of $\prod t_i$ in the
exponential of $\tfrac12\sum_{ij}t_it_j L(\ell_i\ell_j)$.
Each pairing occurs once by cancellation of the permutations
of pairs and their orders. This coefficient calculation can
be truncated at the number of forms.

For the second fact, the inner product $L(fg)$ is positive
definite on the real polynomials of degree at most $d$.
The coefficients $H_i(x)$ of $t^i/i!$ in
$\exp(tx-t^2/2)$ are monic of degree $i$, and multiplying
two such series and applying $L$ gives $\exp(st)$.
Thus their squared norms are $i!$ and different ones are
orthogonal. Fix $a\in\mathbf R$. By the finite basis and
Cauchy–Schwarz, $|f(a)|^2\le C L(f^2)$ for some $C>0$
on this space. Choose $0<\epsilon<1/C$. Then
$L'=L-\epsilon\,\operatorname{ev}_a$ remains positive
definite there. Define a self-adjoint matrix $A$ by
$$
             \langle Af,g\rangle'=L'(xfg).
$$
This uses one extra moment, defined by the same functional.
For $\deg f<d$ it satisfies $Af=xf$. Consequently
$A^j1=x^j$ for $0\le j\le d$ and
$L'(x^j)=\langle A^j1,1\rangle'$ through degree $2d$ by
splitting $j$ into two exponents at most $d$. A real
self-adjoint matrix has an orthonormal eigenbasis. Indeed
a root of its characteristic polynomial is real by the
adjoint identity on an eigenvector. Take a nonzero real
part or imaginary part and continue on the perpendicular
complement. The squares of the components of $1$ give
nonnegative weights on the eigenvalues. Adding back
$\epsilon\,\operatorname{ev}_a$ represents $L$ through
degree $2d$ by a finite sum of nonnegative evaluations
including positive mass at $a$. Take products for several
coordinates with $2d$ large enough for every degree. This
proves strict positivity at any specified point of positivity.
It holds also for a complex polynomial taking nonnegative
real values, by applying the formula to real and imaginary
parts.

## GQ2. Full tensor invariants

Take the full orthogonal or symplectic group of $V$ in unitary
coordinates, with the compatible antiunitary $J$ of square
$1$ or $-1$. For the orthogonal case take a matrix $T$ of
independent real coordinate variables. For the symplectic
case take a matrix in paired bases of blocks
$$
              \begin{pmatrix}a&b\\-\bar b&\bar a\end{pmatrix}
$$
with separate real coordinate variables for the real and
imaginary parts of each $a,b$. At real values $T$ commutes
with $J$. Write $T=UP$ with $P$ the positive semidefinite
square root of $T^\dagger T$. This root commutes with $J$
by the real polynomial on its finite spectrum. The isometry
$Pv\mapsto Tv$ commutes with $J$ and extends to a unitary
commuting with $J$ by matching real or quaternionic bases
on the complements. Thus $U$ lies in the compact form.

If $v\in V^{\otimes m}$ is fixed by that compact form, then
$$
 \langle v,T^{\otimes m}v\rangle
       =\langle v,P^{\otimes m}v\rangle\ge0 .
$$
For $v\ne0$ there is strict positivity at $T=1$. By GQ1
the matrix $L(T^{\otimes m})$ is injective on the invariant
subspace. On the other hand its range lies in the span of
the pair tensors. With real entries the covariance without
conjugation is
$L(T_{ij}T_{kl})=\delta_{ik}\delta_{jl}$. In paired
coordinates write $J_0$ for the block diagonal matrix with
block $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
Then this covariance is $2(J_0)_{ik}(J_0)_{jl}$. Indeed
only a variable and its conjugate within one block pair
nontrivially, giving $2$ for $a,\bar a$ and $-2$ for
$b,-\bar b$. Every term of GQ1 thus separates into a
product of pair tensors on the output indices and a scalar
depending on the input indices. Each output tensor is
invariant under the full complex group, as it is a product
of inverse forms up to scalars. Comparing dimensions now
shows that the compact and complex fixed spaces are both
this span. The empty tensor gives the unit. For $V=0$
all positive powers vanish.

For the polynomial algebra on $\operatorname{Hom}(W,V)$
take symmetric tensors by averaging permutations. Contraction
of two $V$ indices gives a matrix entry of the pullback
form on $W$, equivalently an entry of $x=f^*f$ when a
nondegenerate form identifies $W$ and its dual. Hence these
entries generate the invariant algebra in degree two,
and every odd invariant is zero. This proof includes
orthogonal reflections. It uses only moments of polynomials
on finite-dimensional vector spaces.

## GQ3. The two moment normalizations

For an alternating space $E$ take generators satisfying
$[u,v]=\omega(u,v)$ and dual vectors
$\omega(e^j,e_k)=\delta^j_k$. Write
$Q(S)=\tfrac12\sum_j(Se_j)e^j$ for an infinitesimal
symplectic map $S$. Its commutator with $w$ is $Sw$.
The two terms before dividing by two are
$\sum_j\omega(e^j,w)Se_j$ and
$\sum_j\omega(Se_j,w)e^j$, each $Sw$. The tensor
$\sum e_j\otimes e^j$ is invariant since it represents
the identity via the form. Applying the commutator as a
derivation therefore gives $[Q(S),Q(T)]=Q([S,T])$.
The same tensor gives equivariance under all isometries.

Use $E=\operatorname{Hom}(W,V)$ with opposite form types
and $\omega(f,b)=\operatorname{tr}(f^* b)$. The two actions
are $f\mapsto-fA$ and $f\mapsto D f$. They commute.
The symbol evaluation $u\mapsto\omega(u,f)$ gives
$\operatorname{tr}(A f^* f)/2$ and
$-\operatorname{tr}(D f f^*)/2$ since the two Lie
matrices are skew. This convention works in both directions.
To exchange the two spaces use $f\mapsto f^*$ and multiply
by a scalar with the required square to preserve the
alternating form. Indeed $(f^*)^*=-f$, cycling the trace
and interchanging the two entries of $\omega$ restores
the original pairing. The map intertwines the two group
actions with the factors exchanged. Rescaling a commutator
convention rescales the quadratic coefficient by the
inverse scalar. Hence O2–O5 give the same central identity
on both ordered Hom spaces.

## GQ4. Nonzero and exact at the top

For a nonempty good dual list use the deletion in M4,
with dimensions $N,n$ and ranks $r_j,r'_j$. Write
$W,V$ for its two opposite form spaces. At a closed point
of the smaller bound require $ff^*/2$ to lie in this bound.
Then $x=f^*f/2$ has ranks at most $r_j$ by J1. More
explicitly, its $(j+1)$-st power factors through the
$j$-th power of $ff^*/2$. For the missing first rank use
$\operatorname{rank}f\le n=r_1$ if $d=0$. If $d=1$,
$2\operatorname{rank}f-N\le\operatorname{rank}(ff^*)\le r_2$
and $N+r_2=2r_1$. These same inequalities at a target top
give $\operatorname{rank} f=r_1$, so
$\ker f=\ker x$ and the image is nondegenerate.
The operator $ff^*/2$ on that image is induced by $x$ on
the quotient by the kernel, and it is zero on the complement.
Thus all smaller ranks are exact there. For any given top
$x$ put on $W/\ker x$ the form $B_W(u,2xv)$, well defined,
nondegenerate and of the opposite symmetry. An isometric
embedding into $V$ exists by the dimension and parity
conditions, using a symmetric line for the possible excess.
Composition with the quotient gives the required $f$.

Take the smaller stable maximal quotient $B'$ and assume
its PBW variety is the smaller prescribed full closure.
Use the algebra and left ideal SR1, with the source action
$j(Y)=\mu'(Y)\otimes1+1\otimes Y$ and degrees one in Weyl
letters and two in PBW letters. Thus its symbol equations
are $z-ff^*/2$. At any joint point over a target top the
derivative of $ff^*/2$ is onto by K1. SR2 and [I176](../ac/coordinate-derivations.md)
give local exactness of the first symbol relations
directly over the smaller symbol ring, even if that
ring has nilpotents. K3 only
localizes the **commutative** module of symbols. This
proves that the unit survives in the actual left quotient.
Taking full invariants, GQ2 gives precisely the generators
used in SR3. In particular every filtered element of degree
at most $2j+1$ is in the image of PBW order at most $j$.
O3–O5 and the rightmost-letter computation in SR4 show
that this nonzero quotient has the required invariant
central character. Hence its kernel is contained in the
stable greatest ideal by E1. The resulting strict surjections
and the pointwise inclusion above give the upper bound
in SR4. The dimension estimate E3 supplies equality.

For the strengthened local conclusion assume also the smaller
PBW equations are reduced at every smaller top. Localize
over the nonzero product of the power-rank minors of a
specified outside top. At every point there the smaller
matrix lies on the open orbit by the first paragraph.
[I175](../ac/coordinate-derivations.md) gives local
generators of that orbit ideal with independent differentials.
They remain independent after substituting $ff^*/2$ by
K1. Thus I174 and I177 give reducedness on this principal
open by testing the local rings at all closed points. Every equation of the outside reduced
closure therefore dies after this localization in the
joint algebra. Its image dies in the invariant subalgebra
and in the two symbol quotients as in SR5. The reverse
inclusion follows from the already proved equality of
varieties. This proves the local equality of ideals.

Induct on the length of the list with **both** claims and
with all complex types at once. The empty admissible list
has zero Lie algebra, including the orthogonal line, and
the scalar quotient has the full reduced point as PBW
scheme. Each nonempty step above invokes only the claims
for its shorter valid list. Empty Hom spaces, zero-rank
operators and empty systems of equations cause no separate
nonvanishing assumption. This proves the stable ideal
formula at all good parameters, before any real occurrence
or positivity assertion.
