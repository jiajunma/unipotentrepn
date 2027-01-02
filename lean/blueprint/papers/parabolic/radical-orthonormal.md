# Choosing the radical frame in the defining matrices

[JAMS Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The frame determinant](radical-frame-determinant.md) ·
[Adjoint entries](adjoint-entries.md)

## J102. An orthonormal basis from the two grades

Let $\kappa$ be the finite index set of the defining complex matrices.
Keep all scalar spaces below real unless specified. Let $X,Z$ be real
subspaces supported in degrees one and two of the given level function
$l$. We first show that the map $E(x,z)=x+z$ into the matrices is
injective. Suppose $x+z=x'+z'$. At an entry $(i,j)$ of degree one,
the degree two terms both vanish, so the corresponding entries of $x$
and $x'$ agree. At every other entry both degree one terms vanish.
Thus $x=x'$, and cancellation gives $z=z'$. The argument allows
either or both grades to be zero.

Map a matrix $A$ to the complex tuple $F(A)_{ij}=A_{ji}$ with its
Euclidean norm and real inner product. This map is real linear
entrywise and is injective by evaluation at $(j,i)$. In particular
$L=F E$ is injective. For any matrices $A,B$ the scalar real inner
product of two complex numbers $a,b$ is $\operatorname{Re}(\bar a b)$.
Sum it over the product of the two index sets. Taking the real part
commutes with these finite sums, so
$$
 \langle F(A),F(B)\rangle_{\mathbb R}
 =\operatorname{Re}\sum_i\sum_j\overline{A_{ji}}B_{ji}
 =\operatorname{Re}\operatorname{tr}(A^*B).
$$
The transposed indexing matches the order of the sums in the trace.

For any injective real linear map $L$ into a finite dimensional real
inner product space, let $d$ be the dimension of its range and let
$(o_i)_{i\in\mathrm{Fin}(d)}$ be an orthonormal basis of the range.
The map from the domain to the range is a linear equivalence by
injectivity. Take the inverse images $b_i$ of these basis vectors.
They form a basis and their images have inner products $\delta_{ij}$
in the original ambient space, since the inner product on the range
is its restriction. For the map above set $N_i=E(b_i)$. The trace
identity gives $\operatorname{Re}\operatorname{tr}(N_i^*N_j)=\delta_{ij}$.
If the range is zero, $\mathrm{Fin}(0)$ is empty and this argument
uses the empty basis.

## A simultaneous choice for the modulus and the derivative

Under the product, covering, continuity, Haar and grading assumptions
of J101, the defining equivalences for the two subspaces give the
two support conditions of J102 by taking their first conjuncts.
Choose $d,b,N$ once as above. Apply J101 to this same $b,N$ and its
orthonormality. It gives a decomposition with the absolute real
adjoint determinant for every parabolic element. Its derivative
formula then holds for every pair of actions, section and factored
jet satisfying the hypotheses there. The same basis works for all
of them. In dimension zero the determinant is one and the trace
correction from the empty frame is zero. This choice removes the
basis hypothesis. Realization of the factorization, section jets,
and the associated cycle comparison still require separate arguments.

[The two forward derivatives](radical-forward.md) give the inverse and skew terms. [The compact orbit](radical-conjugate.md) expresses the trace using the original ambient derivative.
