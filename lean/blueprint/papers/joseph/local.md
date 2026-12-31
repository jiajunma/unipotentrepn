# A local pairing on the identity graph

[Graded summands and signs](lefschetz.md) · [#721](https://github.com/jiajunma/unipotentrepn/issues/721) · [Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23)

We use the induction of
[Williamson, Local Hodge theory of Soergel bimodules](https://arxiv.org/abs/1410.2028).
We give the argument on finite flags of real vector spaces at
a fixed point of the open chamber. It suffices to compare two
neighbouring graph coordinates and the signs of their successive
orthogonal complements. In particular no assertion about
special representations is used.

## J1. Projection and support at one graph

Use the **left** forms of H4 and the modules of H9. Fix
$p$ strictly inside the positive chamber of the space on
which $R$ consists of polynomial functions. For $B$ a
word or a summand write $\Gamma_x B$ for the module
supported only at graph $x$, and $P_x B$ for the image
of $B$ under projection to $x$ in the generic splitting.
These are different lattices in the same generic space.

The single-graph inclusion splits as a map of graded left
modules. Indeed by H3 applied on the reversed side, the
source is free and injects on reduction. Lift a homogeneous
basis of its reduction to the source and complete its image
to a basis of the reduced target. Homogeneous lifts give
a basis upstairs, since boundedness below gives generation
and the ranks, or the graded dimensions, give independence.
By perfection of the whole form, restriction identifies
$P_x B$ with the left dual of $\Gamma_x B$. Every linear
functional extends by the splitting, and after generic
extension only its $x$ coordinate pairs with this graph.
For $B_y$, a generator of the costalk $\Gamma_x B_y$
has degree $\ell(x)+i$ with multiplicity $[v^i]h_{x,y}$
by (F) for $\Delta_x$. Left and right generator degrees
on a single graph agree since the actions differ by $x$.
Consequently the projection $P_x B_y$ is free with
generator degrees $-\ell(x)-i$. It is zero unless
$x\le y$, and for $y\ne1$ all its generators have strictly
negative degree. All degrees have the parity of $\ell(y)$
as for the original word.

In the local ring at $p$ choose a linear form $f$ for
which $(xf)(p)$ are distinct for the different $x$.
This avoids a finite union of proper hyperplanes since
the open chamber point has trivial stabilizer. Lagrange
interpolation in right multiplication by $f$, with left
coefficients and unit denominators $xf-yf$, projects
onto each graph there. Thus the two lattices agree
locally and the orthogonal splitting can be evaluated
at $p$.
Let $V_x$ be the resulting graph space with real
nondegenerate form $q_x$ and let $V_x^k$ be its increasing
filtration spanned by values of homogeneous sections of
$P_x B$ of degrees $\le k$. In a homogeneous basis it is
exactly the span of basis values up to $k$. Set $V_x^k=0$
below the first degree. We will prove for $B_y$ that
$q_x$ on every $V_x^k$ is nondegenerate and that the
new orthogonal part for $k\equiv n=\ell(y)\bmod 2$
has definite sign
$$
                         (-1)^{\ell(x)+(n+k)/2}.               \tag{S}
$$
For a polarized sum of index $n$ this follows from the
individual assertions by the sign factors in H6. Empty
spaces always satisfy the prescribed sign. Orthogonal
summands with their induced forms inherit nondegeneracy
and the sign on the new piece, since all the projections
and filtrations split.

## J2. Filtration on two graphs

Fix $x<u=xs$ and write $\beta=x\alpha_s$, a positive
linear form. For an object $B$ as in J1 let $W^k$
be the image in $V_x\oplus V_u$ using the **same**
sections of $B$ of degree $\le k$ at both positions.
Then
$$
       V_x^{k-2}\oplus V_u^{k-2}
                  \subset W^k\subset V_x^k\oplus V_u^k .
$$
The projections to each factor are onto its indicated
filtered space. The first inclusion follows by acting
on a section by a right linear form minus the left linear
form agreeing with it on the unwanted graph. On the
other graph the resulting scalar is nonzero at $p$
for a suitable choice, for instance the simple equation.
In the quotient by the left side, $W^k$ is the graph
of a surjection from the new part at $x$ onto the new
part at $u$.

Here is the last, directional assertion. A section
projecting to zero on $x$ has projection at $u$ divisible
by $\beta$ **in** $P_u B$. It suffices to check this
at the prime of $\beta$ by freeness. Over this local
ring $D$ a word decomposes as a sum of single graphs
$D_a$ and pairs of graphs $a,t_\beta a$ with coordinates
congruent modulo $\beta$. Single graphs occur only for
$a^{-1}\beta>0$. To prove this start at the unit and
append a simple letter $r$. For a single graph the two
possible coordinates split when $a\alpha_r$ is a unit,
by the two evaluations of H2. The sign condition then
persists because $r$ reverses only its own positive
root. When $a\alpha_r$ defines this mirror we get the
congruent pair. For a pair where $a\alpha_r$ defines the
mirror, restricting to $R^r$ gives two copies of the
same action on a free module, so extension gives two
pairs. In the remaining case the two values of the
last root on the pair form a unit in the congruent
pair ring. The extension adjoining the last coordinate
splits there into two copies by evaluation at that unit
and its negative. Their right actions give the original
pair and the pair translated by $r$. This proves the
decomposition. Since $u^{-1}\beta<0$ there is no
unpaired $u$, proving divisibility for words. It passes
to a summand by applying its projector, which acts on
each projected lattice separately.

If the $x$ value of a section of degree at most $k$
lies in $V_x^{k-2}$, write its projection in the
homogeneous free basis. The coefficients of generators
of degree $k$ are constants and vanish, working in the
indicated parity. Lift all the remaining generators by
homogeneous sections of degrees $\le k-2$ and subtract
the same polynomial combination. Such subtraction
changes the $u$ value only in $V_u^{k-2}$. The remaining
projection at $x$ is identically zero, so divisibility
shows the $u$ value lies in $V_u^{k-2}$ too. This
proves the graph assertion.

The graph $x$ of $BB_s$ at $p$ is the above direct
sum, with filtration at degree $d$ equal to $W^{d+1}$
and form
$$
                          (q_x\oplus q_u)/\beta(p).             \tag{P}
$$
Indeed write $BB_s=B\otimes_{R^s}R(1)$ and evaluate
the last variable at the $x$ graph. The only input
graphs are $x,u$, and every last polynomial contributes
the common left scalar $xf$. This gives the filtration
by absorbing that polynomial on the left, including
the degree shift. The two coefficients in the last
letter of the left form are $1/(x\alpha_s)$ and
$-1/(u\alpha_s)$ by H4, which agree. At the output
$u$ one gets the identical filtered space with negative
form. All these formulas are natural for bimodule
maps on $B$.

## J3. A weighted two-space test

For a pair as in J2 put $F^d=W^{d+1}$. Use
$q=(q_x\oplus q_u)/\beta(p)$ and let $\gamma$ multiply
the two spaces by $a,b$ with $a>b>0$. Then
$\gamma F^{d-2}\subset F^d$ by J2. Our two-space
assertion is that for $d\le0$ of parity $n+1$, where
$B$ has index $n$, the form
$$
                        q(v,\gamma^{-d}w)                      \tag{T}
$$
on $F^d$ is nondegenerate, with new part orthogonal
to $\gamma F^{d-2}$ of sign
$(-1)^{\ell(x)+(n+1+d)/2}$. The restriction on the
old part is exactly the previous test by self-adjointness.
Again polarized sums preserve the rule. A single space
with no second coordinate and its own filtration has
the same tests with positive scalar $\gamma$, so the
single-space rule is the corresponding statement without
the shift of index and filtration.

Suppose the two individual rules (S) hold. To establish
(T) for all $a>b>0$ it suffices to show **nondegeneracy**
of these tests. We prove this sign criterion in detail.
At each $k$ of the parity of $n$, identify the new
quotients with the orthogonal new parts $A_k,B_k$ for
$V_x,V_u$. Their signs are opposite. By J2
$$
 W^k=(V_x^{k-2}\oplus V_u^{k-2})\ \perp\
                           \operatorname{graph}(T_k:A_k\twoheadrightarrow B_k).
$$
This is orthogonal also for all positive diagonal weights.
For $k=d+1$ and $d<0$, when $a/b$ is large the graph
has the sign of $A_k$, since its projection there is
injective and the weight ratio in (T) tends to infinity.
At $d=0$ both new spaces at $k=1$ are zero by J1,
including the unit by parity. Thus at large ratio the
orthogonal complement of $\gamma F^{d-2}$ in $F^d$
has the prescribed sign. Indeed besides the current
graph it consists of the complement of the weighted
previous graph in $A_{k-2}\oplus B_{k-2}$. That graph
is definite of the previous first sign and has dimension
$\dim A_{k-2}$, so its complement is definite of the
opposite sign, the current first sign. There is no
contribution at earlier levels. There are only finitely
many nontrivial tests. Constancy of signatures proves
the criterion on the entire ratio interval and also
at ratio one whenever nondegeneracy is known there.
It proves the rule directly if the two spaces are
identified in every degree with opposite forms and
$T_k$ is this isometric identification up to the minus
sign: the graph test is a positive factor $a^{-d}-b^{-d}$
times the first form for every $d<0$.

We give the linear algebra used for nondegeneracy.
For a filtered space with nondegenerate full form and
weights $\gamma$ as above assume the filtration reaches
the whole space by degree zero (in odd parity by $-1$).
Suppose $D$ and its adjoint carry each filtration step
into the one with index raised by one on the other
space. Suppose both intertwine the respective weights,
$D^*D=\gamma$ on the source, and the target has the
sign rule for (T). The target may be a sum with a single
space, with the same primitive signs. For $d=-i<0$,
if $v\in F^{-i}$ is in the radical of (T), then $Dv$
is orthogonal in the test of degree $-i+1$ to
$\gamma F_{\rm target}^{-i-1}$. Indeed pairing against
$\gamma w$ gives $q(v,\gamma^i D^* w)=0$.
Its own test is $q(v,\gamma^i v)=0$. Definiteness on
the new part gives $Dv=0$, hence $v=0$ by invertibility
of $\gamma$. Degree zero is automatic on the whole
space. The proof works unchanged for one graph with
positive scalar in place of the weight pair.

## J4. Simultaneous induction on length

First prove nondegeneracy of all single-space tests
for $B_y$ assuming the single-space signs below $y$.
The top graph $y$ has dimension one by H8 and (P)
is not needed there. On any graph $x<y$ use (A')
of H9 with strictly dominant $\lambda$. At $p$ the
adjoint square is the positive number
$(x\lambda-y\lambda)(p)$, since each edge in H1
subtracts a positive multiple of a positive root
from the moving weight. A map and its adjoint
preserve each graph and take the value filtration
into the filtration one step higher by homogeneity.
The shorter targets have the sign rule by induction
and the polarization. The single version of the
last argument of J3 proves the assertion.

Next suppose (S) holds for $B_y$, $n=\ell(y)$.
Prove (T) for it, assuming the two-space assertions
for all shorter modules. The spaces $F^d$ are full
by degree zero. In even $n>0$ this holds at $d=-1$
because the projection generators have degrees
at most $-2$ by J1, and J2 applies at
$k=0$. At $n=0$ only the identity graph occurs.
For odd $n$ use $k=1$ and the bound $-1$ of J1.

If $ys<y$, first take $B_{ys}B_s$. It is an
orthogonal sum with index $n$ by H8, with (S) on
all the summands known. At $x,u$ its individual
spaces and flags identify with opposite forms by
(P). In the new quotients of each degree $k$ the
two values of a common section agree under this
identification. In fact on $b'\otimes f$ they use
the same two input projections times $xf$ or $uf$.
Only a constant last factor can contribute to a
new quotient, since a positive degree factor means
the values already occur at least two degrees
earlier. Thus J3 gives (T) for the product, and
restriction to the orthogonal summand gives it
for $B_y$.

Suppose $ys>y$ and $x<u=xs$. A nonzero pair
requires $x\le y$ by J1. For $x=y$ only the first
coordinate is present, so (S) suffices with the
shift of J2. For $x<y$ use any strictly dominant
$\lambda$. Then $s\lambda$ is positive on
$I_{y^{-1}}$, since the only positive direction
reversed by $s$ is absent by $ys>y$. Apply (A')
to $B_y$ with $s\lambda$, obtaining a map $D'$
to a polarized sum $B'$ of shorter modules of
index $n-1$. Define a map from the pair for
$B_y$ into the single graph $x$ for $B_y$ plus
the pair for $B'$ by
$$
              (v,w)\longmapsto
            \big(c v,\,(D'_x v,D'_u w)\big),\qquad c>0.
$$
On the single summand use $q_x$ and the original
filtration $V_x^k$, on the pairs use J3 including
division by $\beta(p)$. The adjoint of the first
component is $v\mapsto(c\beta(p)v,0)$. Both this
map and the projection times $c$ raise the allowed
filtration bound by one by J2. The other components
and their adjoints do so by homogeneity on common
sections. The adjoint square on the source is
diagonal with entries
$$
       a=c^2\beta(p)+(xs\lambda-ys\lambda)(p),\qquad
       b=(x\lambda-ys\lambda)(p).
$$
Here $b>0$ and $(xs\lambda-ys\lambda)(p)<b$ because
$x<xs$. Thus **every** ratio $a/b>1$ is obtained
by choosing $c$, with no movement of $p$. Put the
weight $a$ on the single target and the same pair
of weights on the other target. The map and its
adjoint intertwine these weights. At degree $d+1$
the target primitive signs agree since the pair
has index $(n-1)+1=n$ after the shift. Nondegeneracy
follows by J3, and its sign criterion proves (T).

Finally to give (S) at the next length, take an
ascent $ys>y$ and the product $B_y B_s$. Single-space
nondegeneracy at that length is already established
by the first step, hence also holds on the product
by its orthogonal decomposition in H8. By (P) this
gives exactly the missing nondegeneracy in (T) for
$B_y$ at equal weights. J3 supplies the sign there.
At the second endpoint the form changes sign and
the length parity changes, as required. Thus the
product has (S) with index $n+1$ and its top summand
$B_{ys}$ inherits (S). Starting at the unit with
the positive multiplication form, these steps prove
the two assertions for every length. The argument
uses only positive real scalars together with the
two finite filtrations at $p$.

## J5. The composition through a first generator

Let $B_y$ have a nonzero identity-graph projection.
Take a nonzero homogeneous bimodule map $g:R\to B_y$
of the **smallest** possible degree $a$. Its value
at one belongs to $\Gamma_1 B_y$. This is a free
module with smallest generator degree $a$ by J1.
In homogeneous bases the value is a nonzero constant
combination of precisely those generators, so it is
still nonzero at $p$. Under the perfect duality with
$P_1 B_y$ it vanishes on every generator of degree
less than $-a$ because the polynomial degree of
that pairing would be negative. All projection
generators have degree at most $-a$. Thus at $p$
the vector lies in the last new orthogonal part
of the projection flag, using nondegeneracy at
each step. By (S) it has nonzero square. At the
identity graph the right and left pairings agree
by (R) of H4. Consequently the polynomial
$$
                            g^*g\in R_a^{\rm pol}
$$
is nonzero, where the subscript counts ordinary
polynomial degree and hence twice that number
in the grading of H2. In particular if the minimal
Hom space in that degree is a line, composition of
any nonzero maps in the two minimal directions
through $B_y$ is nonzero. This is the case needed
for the degree comparison.
