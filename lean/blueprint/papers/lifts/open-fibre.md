# An open-orbit test for the positive columns

[A-2.1](../THEOREM21.md) · [OF1–4](../ac/half-trace.md) · [RT1–4](../ac/open-parameters.md) · [OR1–4](../ac/rigidity.md) · [#445](https://github.com/jiajunma/unipotentrepn/issues/445) · [#446](https://github.com/jiajunma/unipotentrepn/issues/446) · [#551](https://github.com/jiajunma/unipotentrepn/issues/551)

We need an upper bound on the number of simple pairs.
The half-trace computation has two parts. Scalar action
already suffices for the quaternionic linear group.
The value of that scalar matters for the determinant
exponents in other rows. The lifting argument below
keeps the compact group and the grading, and needs a
boundary estimate on just the orbit being used.

## I42. A scalar stabilizer action without a trace evaluation

Use a matrix pair with a trace form, complex compact
group $K$ with Lie algebra $\mathfrak k$, noncompact
space $\mathfrak p$ and an invariant ideal $I\subset U$.
Allow a central cover which acts through the matrices
on the Lie algebra. On a top orbit $\mathcal O$ assume
the local ring of $\operatorname{gr}(U/I)$ is that of
the smooth orbit **as a quotient of the ambient ring**.
Take a $K$-orbit $F$ open in
$\mathcal O\cap\mathfrak p$ and a point $e\in F$.
Use the orbit charts of [B3](../ac/cycles.md) or
[A2](../ac/linear.md) for equivariant bundles.
Let $P$ be the symbol for any good compact filtration
of a pair killed by $I$. We prove that $P$ is reduced
along $F$ in the sense that its action factors through
the reduced coordinate ring locally, and that
$\mathfrak k_e$ acts by scalars on the **entire** fibre.

Choose $Y_1,\ldots,Y_m$ representing a basis modulo
$\mathfrak k_e$ in $\mathfrak k$ and use the trace
pairing also to view them as linear functions. On
$T_e\mathcal O$ their differentials are independent.
Indeed $dY([X,e])=\operatorname{tr}([e,Y]X)$.
The two blocks of $\operatorname{ad}e$ are negative
transposes, so $\dim\mathcal O=2m$ and
$T_eF=[\mathfrak k,e]$ has dimension $m$.
In the completed smooth orbit ring take the $Y_i$ as
the first half of a coordinate system, completing by
coordinates inducing parameters on $F$. This works
by the linear term inverse in [G5](../ac/eigenflags.md).
After setting the $Y_i$ to zero the map to the completed
ring of $F$ is an isomorphism by the same test.
Thus the $Y_i$ generate the ideal of $F$ locally by
faithful completion. This also proves that the
intersection is reduced there. The compact letters
kill $P$ as degree-one operators, proving the first
assertion. Equivariance gives a vector bundle, including
the possible zero bundle, by constant rank on the orbit.

For any $Y\in\mathfrak k_e$ clear the denominators in
the local expression in these generators. In the graded
quotient ring one has
$$
                  hY=\sum_i a_iY_i,\qquad h(e)\ne0.
$$
Choose one homogeneous piece with $h(e)\ne0$, so all
coefficients have the same degree $l$. Differentiation
on the ambient orbit at $e$ gives $a_i(e)=0$, since
$dY$ vanishes there. Lift the coefficients in word
degree at most $l$. Then
$$
       W=\widehat hY-\sum_i\widehat a_iY_i
           \quad\text{has order at most }l\text{ in }U/I .
$$
It acts in symbol degree $l$ by multiplication by a
function. On the other hand each compact letter on the
right acts in degree zero on the filtration. On taking
the fibre, only the first coefficient survives. Since
$Y$ stabilizes $e$, the degree-zero action of $Y$
descends to the fibre, giving
$$
           h(e)\,d_{P(e)}(Y)=\sigma_l(W)(e)\,1 .
$$
This proves scalar action without a choice of splitting
of the fibre. It applies again to every good filtration
of the same pair. No claim about a line follows from
this calculation alone.

## I43. The value when a reversing operation is available

Retain I42. In the rows needing the value assume that
word reversal with $X\mapsto-\theta X$ preserves $I$,
where $\theta$ is the Cartan involution. The symbol
operation fixes $\mathfrak p$ pointwise and negates
compact letters. Average the coefficients of the
relation in I42 with their transforms. Since the
linear functions in that relation are all odd, the
relation persists and the coefficient values at $e$
are unchanged. Take invariant lifts by the same
averaging. Replace $W$ by the expression using the
mean of the two orders in each product. Its order
is still at most $l$. Now $W$ is odd, so its order-$l$
symbol vanishes at $e$. Moving each compact letter to
the right introduces half its commutator. Write $D_Z$
for the infinitesimal action on functions in the symbol
ring, with tangent vector $-[Z,x]$ at $x$. We obtain
$$
  2h(e)d_{P(e)}(Y)=
   \left(\sum_i (D_{Y_i}a_i)(e)-(D_Yh)(e)\right)1 .
$$
The last derivative is zero. Differentiate the symbol
relation at each $x\in F$ in directions $[X,x]$ of
$\mathcal O$. Since the linear functions vanish on $F$,
trace nondegeneracy gives the equality of vector fields
$hD_Y=\sum_i a_i D_{Y_i}$ there. At $e$ the first
vector field vanishes. Its derivative on $T_e F$ is
$-h(e)\operatorname{ad}Y$. The derivative on the right
is the sum of maps $u\mapsto da_i(u)D_{Y_i}(e)$.
Taking traces and using
$T_eF\simeq\mathfrak k/\mathfrak k_e$ gives
$$
     2d_{P(e)}(Y)=\operatorname{tr}
                   (\operatorname{ad}Y\mid\mathfrak k_e)\,1 .
$$
Indeed the trace on $\mathfrak k$ is zero by the invariant
nondegenerate pairing there. This calculation explains
the sign in [OF3](../ac/half-trace.md). It is needed only
when the value is used.

## I44. The quaternionic fibre

For $\mathrm{GL}_d(\mathbf H)$ take the complex size $n=2d$
and columns $c_j$ equal to the rows of the dual diagram.
[P10](../parabolic/ideals.md) gives the transpose closure
for the greatest ideal and the ambient reduced ideal on
its top. The compact complexification is the symplectic
group, with noncompact space the self-adjoint matrices
for its alternating form. By [A2](../ac/linear.md) the
intersection with the top is empty unless all $c_j$
are even. Otherwise it is one orbit $F$. Indeed the
primitive forms on length-$j$ generators have dimension
$c_j-c_{j+1}$ and are alternating. Even differences are
equivalent to even columns since the last entry is
followed by zero. Each chain basis has pairings
$$
 (T^i u,T^k v)=[i+k=j-1]\,\beta_j(u,v)
$$
inside that length and zero between different lengths.
Here $T=e$ advances one step. The orbit charts are
smooth. For the ambient orbit one can use the section
by chains on constant-rank minors, then factor the
conjugator near the identity into one plus a direction
complementary to the centralizer followed by one plus
a commuting direction. The derivative of this product
is the direct-sum isomorphism. Equivalently solve the
factorization degree by degree in the maximal ideal.
For $F$ the self-adjoint chain frames of A2 give the
same construction in the symplectic group, using the
Cayley chart on its skew-adjoint algebra. To see that
the parameter counts give the completed orbit rings,
normalize the sections to be identity at $e$. They
give the inverse parameters after projecting out the
commuting factor. Two conjugators giving the same
matrix differ on the right by a centralizer element,
so the parameters are inverse in both orders. This
checks the local hypothesis of I42.

The stabilizer on primitive spaces has quotient
$\prod_j\mathrm{Sp}(M_j,\beta_j)$, where $M_j$ denotes
the generators of length $j$. Use the intrinsic bottom
quotients
$(\ker T\cap T^{j-1}V)/(\ker T\cap T^jV)$ for the action.
Their primitive pairing is recovered by lifting the
first entry through $T^{j-1}$ and pairing with the second.
Changing a lift adds a vector perpendicular to
$\operatorname{im}T^{j-1}$. Higher bottom lengths pair
to zero by the chain formula. Applying the same isometry
all along each chain splits the projection.

Give $T^iM_j$ weight $2i-j+1$. A commuting map into
a chain of length $k$ sends a generator into the sum of
$T^l M_k$ for $l\ge\max(k-j,0)$. The weight change
$2l+j-k$ is positive except at $j=k,l=0$.
Thus every kernel element is the identity plus a
strictly weight-increasing operator. Its logarithm is
a finite polynomial and its exponential with arbitrary
scalar argument remains in the kernel. The required
identities are polynomial and hold for every nonnegative
integer power. The primitive factors are generated by
symplectic transvections $x\mapsto x+a(x,v)v$.
Indeed a transvection in the direction of the difference
moves any nonzero vector to another with nonzero mutual
pairing. Use an intermediate vector avoiding the two
annihilator hyperplanes otherwise. After fixing the
first basis vector, do the same in the affine hyperplane
of possible partners, with difference directions
perpendicular to the first vector. The two forbidden
pairings are still avoidable, by shifting along the
first vector. Induct on the common perpendicular of
the resulting pair.

All these additive one-parameter groups act polynomially
on the algebraic fibre. By I42 the derivative at zero
is scalar. The group law gives $A'(t)=A(t)A'(0)$, so
polynomial degree forces that scalar to vanish. Hence
the entire stabilizer acts trivially. This argument
needs no evaluation of the half-trace.

Let grading scalars $s$ act on degree $j$ by $s^j$,
so on points by $s^{-1}$. The weights above give
$b(t)\in K$ with $b(t)e b(t)^{-1}=t^2 e$. The extended
stabilizer at $e$ is generated by $K_e$ and $(b(t),t^2)$.
Its representation splits into integer torus weights
by Laurent coefficients. Since $(-1)^2=1$ and $K_e$
acts trivially, all weights are even. Each extended
line therefore has the character $s^r$ for some integer
$r$. By transport along the orbit the bundle splits
into homogeneous equivariant lines, every homogeneous
inclusion splits, and any two lines agree up to an
integral shift of grading. At $e=0$ the same proof
uses the grading action alone.

## I45. One line and the successive filtrations

We give the argument of [OR1](../ac/rigidity.md) with
its hypotheses on the actual filtrations. Let $M$ be a
finitely generated pair killed by $I$. Assume on a
specified top orbit $F$ that every good filtration of
such a pair has reduced symbol action there, with
homogeneous equivariant line splittings on its fibre,
including a retraction of every homogeneous line
inclusion. Assume the top orbits are disjoint and
open in the allowed symbol support space, finite in
number, and stable under scalar dilation. Use the
grading action of I44. Suppose the symbol $P_0$ for
one filtration has a homogeneous equivariant quotient
$q_0:P_0|_F\to T$ onto a line bundle.

Let $L_0=\bigoplus_j t^j F_jM$ inside $M[t,t^{-1}]$
and $U_t=\bigoplus_{j\ge0}t^j B^j$ with $B=\mathbf C1+
\mathfrak g$. Thus $P_0=L_0/tL_0$. Every homogeneous
$K$-stable submodule $L$ between $t^iL_0$ and $L_0$
is again the module of a good filtration on $M$.
Nesting, finite steps, a lower bound and exhaustivity
are immediate from $t$ and the inclusions. Finiteness
over $U_t$ follows by filtering the latter by the
number of Lie letters among $t,tX$. Commuting two
$tX$ letters gives $t(t[X,Y])$, with one fewer Lie
letter. The graded ring is a quotient of a polynomial
ring on finitely many variables. Lifting generators of
graded submodules and reducing this order proves the
ascending chain condition. The good recurrence now
follows in degrees above all homogeneous generators.

Inductively take $L_{i+1}$ to be the kernel of
$$
 L_i\longrightarrow P_i=L_i/tL_i
     \longrightarrow\Gamma(F,T[i])
$$
using restriction and a homogeneous line quotient
$q_i$ on $F$. The shift $[i]$ increases degrees by
$i$. The second map is a symbol module map. Thus
$tL_i\subset L_{i+1}\subset L_i$, and $D_i=L_i/L_{i+1}$
is a finite graded module over the reduced affine
coordinate ring of $\overline F$, embedded in sections.
Its restriction is exactly $T[i]$. On any principal
open in $\overline F$ inside $F$, generators span the
line by the fibre surjections. Any global section in
the image vanishing on this open becomes zero on
multiplying by its defining function, since this gives
a section zero at every point of $F$. This verifies
injectivity after localization as well. The module is
zero at the other top orbits.

There is an exact sequence
$$
  0\longrightarrow D_i[1]\xrightarrow{t}P_{i+1}
       \longrightarrow P_i\longrightarrow D_i
       \longrightarrow0 .
$$
Indeed $t$ is regular and the middle kernel is
$tL_i/tL_{i+1}$. Restrict at $F$ by localization.
The modules already factor through the reduced ring
there and the vector bundle maps have constant rank.
Choose $q_{i+1}$ as a homogeneous equivariant retraction
of the first map there. Hence $t$ induces an injection
$D_i[1]\to D_{i+1}$ which, on sections with shifts
removed, is the identity. Moreover $\ker q_{i+1}$
maps isomorphically onto $\ker q_i$ on $F$, since the
first arrow splits and the next map has image this
kernel. On every other top orbit $P_{i+1}\to P_i$ is
an isomorphism. Therefore for every $i\ge1$ the image
of $P_i$ in $P_0$ on the top is exactly $\ker q_0$
at $F$ and the entire symbol at the other orbits.

## I46. Stabilizing the images in the section space

Continue I45. Suppose $\overline F\setminus F$ is empty
or has codimension at least two in the orbit closure
**in the compact slice**. Regard $D_i$ as increasing
submodules of $\Gamma(F,T)$, ignoring shifts. Each
$D_i/D_0$ vanishes on $F$, so a power of the boundary
ideal $J$ in $R=\mathbf C[\overline F]$ kills this
finite module by the radical test. With empty boundary
all $D_i=D_0$. Otherwise set $d=\dim F$. Every component
of the cone has dimension $d$ by transitivity on its
dense open orbit.

Here are details of the [two coordinates](../ac/annihilator.md)
used for a nonempty boundary. Choose $d$ homogeneous
elements of positive degree in $R$, the first two in
$J$, cutting successively to dimension at most
$d-1,d-2,\ldots,0$. For either of the first two steps
the components that still need a dimension drop cannot
be contained in the boundary. On each take one homogeneous
element of $J$ nonzero there and raise these elements to
a common degree. A linear combination avoids vanishing
identically on any of the finitely many components, by
avoidance of a finite union of proper subspaces. For
later steps use the ambient coordinates in the same way.
A proper closed subset of an irreducible component loses
dimension. If a target dimension already holds one can
choose any homogeneous element of the required ideal at
that step. The final zero locus of this positive-degree
list is just the vertex. The quotient is finite-dimensional
since powers of the coordinates belong to the generated
ideal. Homogeneous lifts of a basis generate $R$ over the
subalgebra $A$ of our list by induction on degree. On each
component the fraction field is therefore algebraic over
the field generated by the list. Its transcendence degree
$d$ forces all $d$ elements to be independent on **each**
component. Thus $A$ is polynomial and its nonzero elements
act injectively on sections, by vanishing on a dense open
in each component and reducedness.

Write $p,q$ for the first two variables of $A$. Embed
$D_0$ in a finite free $A^m$ by a fraction-field basis
and clearing denominators of finitely many generators.
For $v\in D_i$ find $b$ with $p^bv,q^bv\in D_0$. Divide
their respective coordinate lists by $p^b,q^b$ in the
fraction field. Cross multiplication gives equality.
Indeed if $q^b a=p^b c$ in the polynomial ring, expand in
the independent variables $p,q$ over the remaining variables.
Every term on the right has $p$-exponent at least $b$.
Multiplication by $q^b$ preserves each $p$-exponent and
is injective on its coefficient ring, so $p^b$ divides
$a$. This puts every entry in $A$, including when $b=0$.
Here $d\ge2$ for nonempty boundary of the stated codimension.
Common powers
give independence of $b$, additivity and $A$-linearity.
Injectivity follows by cancellation of $p^b$. Thus
$\bigcup_i D_i$ embeds in this same $A^m$, and Noetherianity
forces stabilization. This is exactly the domain of
[extend_value and unique_value](../../../CombUnipotent/AC/CoordinateExtension.lean)
and [injective_extension](../../../CombUnipotent/AC/CoordinateInjective.lean).
In particular no normality of $\overline F$ is assumed.
Restoring shifts, for some $r\ge0$ one has
$$
                    L_{i+1}=tL_i+L_{i+2}\quad(i\ge r).
$$

## I47. The induced filtration and diagonal comparison

Let $L_\infty=\bigcap_i L_i$. For $v\in L_0$ with
$tv\in L_\infty$, use the injections $D_i[1]\to D_{i+1}$
of I45 successively. If $v\in L_i$ its class maps to
zero, so $v\in L_{i+1}$. This proves cancellation in
$L_0$ relative to $L_\infty$. I46 gives
$L_{r+1}=tL_r+L_j$ for every $j\ge r+2$ by substitution.
In each fixed degree the decreasing spaces of $L_j$
stabilize inside the finite-dimensional step of $L_0$,
so $L_{r+1}=tL_r+L_\infty$. Thus $L_\infty$ and $L_{r+1}$
have the same image in $P_0$.

Form the subpair $N$ of vectors $v\in M$ with $t^av$
in $L_\infty$ for some integer $a$. Nesting shows this
is a vector space, and $K$ and all $tX$ act on the
intersection. For $v\in N\cap F_j M$ some nonnegative
power of $t$ puts $t^jv$ in the intersection. Cancellation
gives $t^jv\in L_\infty$. Hence it is exactly the Rees
module of the **induced** filtration of $N$, with image
in $P_0$ as calculated in I45.

For a simple with nonzero fibre, a quotient onto a
homogeneous line makes $N$ proper, so $N=0$. The symbol
is exactly that line at $F$ and zero at every other top.
If two simples share an equivariant line, suppose their
homogeneous versions agree up to a grading shift. Shift
one filtration and apply the argument on the direct sum
to the difference map onto the common line. The resulting
subpair has induced symbol equal to the diagonal on $F$.
Each projection is nonzero there, hence nonzero on the
pair and surjective by simplicity. A kernel would be
a nonzero subpair of the opposite summand, thus that
whole summand, which together with surjectivity would
make the subpair the whole direct sum. This contradicts
the proper induced symbol. Both projections are therefore
isomorphisms. No passage from a generic map of symbols
to an unproved filtered intertwiner is needed.

## I48. At most one quaternionic competitor

Let a nonzero simple pair for $\mathrm{GL}_d(\mathbf H)$
be killed by the specified greatest ideal. By P10 and
[I40](packet-growth.md) its symbol meets the top. I44
excludes any odd column, and otherwise gives the unique
orbit $F$ with trivial stabilizer action on the fibre.

Every boundary orbit has a different column list $c'$
and dimension strictly smaller. Indeed the general
linear orbit of columns $c$ has dimension $n^2-\sum c_j^2$,
by summing the dimensions $\min(k,l)$ of maps between
Jordan chains. Its intersection with the slice has half
that dimension by trace transposition. In the allowed
shape there is just one slice orbit, so a point of the
boundary lies in a strictly smaller ambient orbit. Both
lists have even entries. On dividing both by two the
difference of their sums of squares is a positive even
integer because the ordinary sums agree. Thus the loss
is at least eight on the ambient side and at least four
in the slice. There are finitely many orbits, so this
bounds the whole boundary, including the possibility
that it is empty.

Consequently I45–47 apply to every filtration of the
given simple and to direct sums of two such simples.
I44 gives homogeneous splittings and shift agreement on
every new fibre. The simple has exactly one line, and
all simples have that same ungraded line. The diagonal
comparison shows that the packet has at most one member.
For zero dimension the compact group is trivial and
the only simple is the line.
