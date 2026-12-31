# The derived torsion functors on actual pair modules

[Proof map](README.md) · [Counting v4, pp. 33–34](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=33) · [C-4.11](https://github.com/jiajunma/unipotentrepn/issues/740)

## T1. A bounded cochain model

Fix one Borel over a $\theta$-stable real Cartan, with $\mathfrak n$,
$H=T\times\exp\mathfrak a_0$ and $N=\exp\mathfrak n$ as in
[F2–F4](flags.md). The group $N$ is in the adjoint group, with
polynomial exponential and logarithm. Write $R=\mathbf C[N]$.
For **any** left $U(\mathfrak g)$-module $X$ use
$$
     C^q(X)=\operatorname{Hom}_{\mathbf C}
          (\bigwedge^q\mathfrak n,R\otimes X),\qquad
     D_Y f(n)=Y f(n)-\mathcal R_Y f(n),\quad
     \mathcal R_Y f(n)=\left.\frac d{dt}\right|_0 f(\exp(tY)n).
     \tag{T1}
$$
Use the Lie cochain differential for $D$, namely the alternating sum of
the actions on values and the bracket terms with the bracket inserted
first (sign $(-1)^{i+j}$ for positions $i<j$). The right-invariant
fields have the opposite bracket, so $D$ is a representation. The
representation identity and Jacobi give $d^2=0$. A second action is
$$
                        (L_u f)(n)=(\operatorname{Ad}(n)u) f(n),
                          \qquad u\in U(\mathfrak g).         \tag{T2}
$$
It commutes with the differential, since
$\mathcal R_Y(\operatorname{Ad}(n)u)=[Y,\operatorname{Ad}(n)u]$.
Both formulas preserve polynomials. Denote the cohomologies by $D^qX$.

Evaluation at one identifies $D^0 X$ with the vectors killed by all
products from $\mathfrak n$ of some one length. Indeed $D_Y f=0$
gives the polynomial ordinary differential equation along each left
multiplication. A solution is determined by $f(1)$ by solving the
Taylor recursion along $\exp(tY)$ for every $Y$. For such an
invariant function the span of its values is finite dimensional and
stable under $\mathfrak n$ by differentiation. Each $Y$ acts
nilpotently there because the solutions along its lines are
polynomial, so all sufficiently long words vanish by simultaneous
strict triangularization. Conversely a vector killed by those words
generates a finite span with nilpotent action. The finite exponential
on that span gives $f(n)=n f(1)$. The product rule for these
exponentials follows by the terminating nilpotent bracket expansion,
or by differentiating the product as in the local coordinates of
[PG1](../../src/chapters/written_polar.tex). This gives an invariant
polynomial and evaluation intertwines (T2).

We check the higher terms really derive this left exact functor
in the category of all Lie modules. To exhibit enough injectives,
map $X$ injectively into $\operatorname{Hom}_{\mathbf C}(U,X)$
by $x\mapsto (u\mapsto ux)$ with the action by right multiplication
on the argument. Maps to the latter module are exactly linear maps
to the vector space $X$ by evaluation at one. Thus extension follows
by extending a vector-space basis. An injective restricts to an
injective over $U(\mathfrak n)$ by exactness of induction, using PBW
with the $\mathfrak n$ letters last. Tensoring an injective with a
finite $\mathfrak n$-module preserves injectivity by adjunction with
tensor by its dual.

For the $-\mathcal R$ action $R$ is a union of finite stable subspaces,
by expanding the polynomial of multiplication in the first argument.
Thus the cohomology in positive degrees of (T1) on an injective
vanishes. Indeed Lie cohomology with injective coefficients vanishes
by applying Hom to the free exterior resolution of the trivial module
([B2](borels.md)), and cochains here commute with the directed union
since the exterior powers are finite. The functors of cochains are
exact in $X$. Apply them to an injective resolution and compute in the
two orders. The complex has only $\dim\mathfrak n+1$ columns and
each total degree has finite width, so the filtration calculation
of [P4](points.md) identifies $D^q$ with the required right derived
functors, compatibly with (T2). In particular they vanish for
$q>\dim\mathfrak n$.

## T2. The Cartan and the ideal on every term

For a pair $X$ let $T$ act on $f$ by $t f(t^{-1}nt)$ and on arguments
of a cochain by the inverse adjoint action. This commutes with $d$,
is locally finite, and gives covariance for (T2). We verify which
differential acts, since $X$ need not have a locally finite action of
the split part of $H$.

For a polynomial map $b:N\to\mathfrak n$ insert $b(n)$ as the
first argument of cochains. In $d\iota_b+\iota_b d$ the term on
the values is pointwise multiplication by $b$ on $X$ minus
$\mathcal R_b$, with the coefficients outside the derivatives.
The term in an argument $Y$ is minus replacement of $Y$ by
$[b,Y]+\mathcal R_Y b$. This follows by expanding in a constant
basis and differentiating the scalar coefficients of the insertion.
For $b(n)=\operatorname{Ad}(n)Z$, $Z\in\mathfrak n$, the argument
terms cancel. It follows that $L_Z$ acts on cohomology by the
derivative of $f(n\exp(tZ))$. These right translations are polynomial
and have finite-dimensional translate spans, so their derivatives are
locally nilpotent together. For $A\in\mathfrak h$ use
$b(n)=A-\operatorname{Ad}(n)A$. It lies in $\mathfrak n$ and now
$[b,Y]+\mathcal R_Y b=[A,Y]$. The anticommutator is the difference
between the usual action of $A$ (on $X$, by inverse conjugation
on $N$ and on the arguments) and $L_A$. Thus the differential on
$T$ is exactly (T2) on cohomology. We will use the usual Cartan
action to read the weights.

If a two-sided ideal $I\subset U(\mathfrak g)$ kills $X$, it kills
the cochains under (T2). Indeed each $\operatorname{Ad}(n)$ is a
product of exponentials of nilpotent derivations preserving $I$
on finite PBW levels. Hence **every** $D^qX$ is killed by the same
$I$. No passage to a radical, product of different primitive ideals
or infinitesimal-character bound occurs here.

## T3. Finiteness and the Euler numerator

Let $X$ be an admissible finitely generated pair. The groups
$H^q(\mathfrak n,X)$ for the ordinary action on $X$ are finite.
In dimension $d=\dim\mathfrak n$ the exterior pairing gives
$$
      H^q(\mathfrak n,X)\simeq
          H_{d-q}(\mathfrak n,X)\otimes\det\mathfrak n^* .
          \tag{T3}
$$
For example contract a top covector with the complementary chain,
keeping its $X$ coefficient. Wedge by a dual basis vector becomes
deletion of that basis vector with the exterior sign. The bracket
terms on complementary indices become the chain brackets, with
the terms on the top covector equal to the trace of the adjoint
action on $\mathfrak n$, which is zero by strict triangularity.
An overall sign in each degree is removed by changing the signs
of the consecutive identifications. This proves the comparison
with the diagonal Cartan and $T$ actions. Finiteness follows from
[P5](points.md).

Filter $R$ by polynomial monomials in logarithm coordinates of
total root height at most $m$, starting at zero. A coordinate
on the line of the positive root $\beta$ has character $-\beta$
for inverse conjugation, meaning the inverse of the actual root
character of $H$. Every height level is finite. The operator
$-\mathcal R_Y$ for a positive root vector lowers height by the
height of its root, by the root weights of the bracket expansion
for multiplication. Thus each graded cochain complex for the
usual Cartan action is the ordinary cochain complex of $X$ tensored
with that finite homogeneous polynomial space, with no action of
$\mathfrak n$ on the latter. Denote the height truncation of (T1)
by $C_{\le m}$. The usual $\mathfrak h$ action preserves it, even
though (T2) need not preserve it.

By the long exact sequences, the cohomologies of $C_{\le m}$ are
finite-dimensional. Their Cartan spectra lie in the finite ordinary
cohomology spectra minus sums of positive roots of total height
at most $m$. Every fixed weight stabilizes in the following strong
sense. Above a fixed height, the graded piece has no cohomology at
that weight in any degree, by evaluating on the element with all
simple roots one. The maps on generalized weight spaces of the
truncation cohomologies are then isomorphisms by the long exact
sequence. These statements apply with the full $T$ action, which
commutes with $\mathfrak h$. Passing to the union gives a locally
finite Cartan action with finite generalized weight spaces. With
T2 it integrates to $H$ via F4.

We now have the finite-length and finite-generation assertions
needed in the target category. In any nonzero subquotient of
$D^qX$ a maximal weight exists by the finite list of upper bounds
and discreteness in the root cone (one can start at any weight
and move upwards). Its weight space is killed by $\mathfrak n$.
Only finitely many highest weights can occur. The central coordinates
and the derived quadratic Casimir satisfy fixed monic polynomials
on $X$ by the finite compact generating space argument of P2, and
hence on $D^q X$ by T2. On a highest eigenvector of weight $\mu$
the latter scalar is
$\langle\mu+\rho,\mu+\rho\rangle-\langle\rho,\rho\rangle$
on the derived part, by ordering the paired root terms of the
inverse Killing tensor and commuting the positive letters to the
right. Its real part tends to positive infinity on an unbounded
sequence within any of the finite translates of the negative root
cone of lattice points, since the root span has positive definite
real form and the imaginary part of the weight is fixed there.
Together with the central coordinates this leaves finitely many
weights. Generalized eigenspaces are exact on locally finite
modules by lifting in finite spans. Strict inclusions are therefore
detected by the sum of these finitely many finite weight dimensions.
Thus length is finite. Each vector has a finite Borel span by the
upper weight bound and finite weight dimensions. A finite-length
module for the pair is finitely generated over $U(\mathfrak g)$
by taking finite $H$-spans of generators for its simple factors
and lifting through the filtration. This proves
$D^q X\in\operatorname{Rep}(\mathfrak g,H,\mathfrak b)$.

Write $\operatorname{ch}_H$ for the list of generalized weights
with full compact type classes. In the space of formal sums bounded
above by finitely many translates as above, the preceding truncation
and stabilization argument gives
$$
 \operatorname{ch}_H\left(\sum_q(-1)^q[D^qX]\right)
  = \prod_{\beta>0}(1-a_\beta^{-1})^{-1}
                     \sum_q(-1)^q[H^q(\mathfrak n,X)] .        \tag{T4}
$$
Here $a_\beta$ is the character on the root line, including its
component values. Each coefficient is computed by a finite number
of terms. Indeed the inverse factors count the monomials of $R$
in logarithm coordinates, and the Euler sum is additive over each
finite truncation. Multiplying by the finite product of the
denominators is valid in this space. This argument handles singular
weights and generalized central characters without a regular
translation.


## T4. The finite tensor identity

Take an allowed finite-dimensional representation $F$ pulled back
as in Counting §4 through the given map $\iota$. On $\mathfrak n$
its exponential is polynomial by the finite weight decomposition
on the semisimple part. Write $F_N(n)$ for this action integrated on
the unipotent group (the exponential of the logarithm). The chain map
$$
 C^\bullet(X\otimes F)\longrightarrow C^\bullet(X)\otimes F,
       \qquad f(n)\longmapsto
            (1\otimes F_N(n)^{-1}) f(n)                       \tag{T5}
$$
has the polynomial inverse using $F_N(n)$. Differentiating the
inverse matrix in $\exp(tY)n$ gives $-F_N(n)^{-1}dF(Y)$, exactly
removing the extra term in (T1). Conjugation by this inverse sends
$dF(\operatorname{Ad}(n)Z)$ to $dF(Z)$ for every Lie letter $Z$.
Thus the action (T2) becomes the diagonal tensor action. For each
$t\in T$, the identity
$F_N(tnt^{-1})=F(t)F_N(n)F(t)^{-1}$ follows by conjugating the
differential and exponentiating. This proves equivariance on every
compact component. The split action follows on cohomology from T2
and exponentiation. Hence (T5) induces $D^q(X\otimes F)\simeq
D^qX\otimes F$ as required, including central characters and every
allowed covering action.
