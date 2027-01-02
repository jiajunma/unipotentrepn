# Unitary pairs from rectangles and parabolic induction

[Counting v4, C-2.16 and C-7.7](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=52) · [A08](../../../../papers/BMSZ_correction.tex#L83) · [Hom calculation](../ac/hom.md) · [Reduction](../ac/unitary-reduction.md) · [#407](https://github.com/jiajunma/unipotentrepn/issues/407) · [#767](https://github.com/jiajunma/unipotentrepn/issues/767) · [#772](https://github.com/jiajunma/unipotentrepn/issues/772)

We use a rectangular Weyl algebra as an algebraic construction
of the good **pair modules**. The calculation proves its own
nonvanishing and identification of the signed associated
cycles. It applies before a comparison with an integral or a
distributional character.

## H1. The two operators and their compact actions

Let $V,W$ have signatures $(p,q),(r,t)$ and dimensions
$N,n$, with $k=N-n\ge0$. Use the complexified compact
groups $K_V,K_W$, retaining the determinant covers when
$n,N$ respectively are odd. The underlying graded spaces
have positive and negative summands. Put
$$
 X=\{(A:W\to V,\ B:V\to W): A\text{ reverses grades},
                                  \ B\text{ preserves grades}\}.
$$
On points the action is $(gAh^{-1},hBg^{-1})$.
On polynomials in these entries put Weyl pairs $z_{ia},d_{ia}$
indexed by the two bases. For equal signs use multiplication
by $B_{ai}$ and its derivative. For unequal signs use
minus the derivative in $A_{ia}$ and multiplication by
$A_{ia}$, respectively. The only nonzero basic brackets,
up to order, are $[d_{ia},z_{jb}]=\delta_{ij}\delta_{ab}$.
Represent the two matrix Lie algebras by
$$
 L_{ij}=\sum_a z_{ia}d_{ja}+\tfrac n2\delta_{ij},\qquad
 R_{ab}=-\sum_i z_{ib}d_{ia}-\tfrac N2\delta_{ab}.
$$
For verification, the bracket of $z_u d_v,z_w d_x$
is $\delta_{vw}z_u d_x-\delta_{xu}z_w d_v$.
In the two separate brackets this gives the matrix-unit
relations (negative transposes on the right), with scalar
corrections canceling. In the mixed bracket the two terms
are opposite copies of $z_{ib}d_{ja}$.

Tensor the polynomial action on functions with the line
$\chi=\chi_V\chi_W$, where
$$
 \chi_V=(\det g_+/\det g_-)^{(r-t)/2},\qquad
 \chi_W=(\det h_-/\det h_+)^{(p-q)/2}.
$$
The unit half powers when needed are the determinant root
divided by $\det g_-$ and by $\det h_+$ respectively.
For the compact directions the displayed Lie operators
give the differentiated action. Indeed at an unequal
site $zd=-A\partial_A-1$. On the vacuum a row of sign
plus thus has weight $n/2-t=(r-t)/2$, a row of sign
minus the opposite, and analogously a positive column
has weight $q-N/2=-(p-q)/2$. Off-diagonal compact
letters kill the vacuum and the commutators with the variables give the
indicated substitutions. More explicitly the $z$ letters
transform as $V\otimes W^*$ and the $d$ letters dually,
so contraction gives covariance on every matrix unit.
This includes the kernel and zero-dimensional cases.
For off-diagonal grade-changing matrix units the
degree-raising terms are multiplication by the trace
coordinates of
$$
                         x=AB,\qquad -y=-BA ,
$$
respectively, since the only two-creation terms pair
an equal-sign $z$ with an unequal-sign $d$. All remaining
terms increase polynomial degree by at most zero.

## H2. Central transfer

For a central element on $V$ with shifted polynomial $f$,
let the smaller central element have shifted polynomial
$u\mapsto f(-u,\rho_k)$. It exists uniquely by Z4c.
Their operators under $L,R$ coincide. To see this, work
first with every $z$ a variable and every $d$ its derivative.
This realization is faithful. Commuting with the variables
as many times as the largest derivative order and applying
to one recovers each top derivative coefficient times
the corresponding nonzero factorial. Induct downward
in the normal ordering.

On each finite homogeneous space omit the diagonal
constants for a moment and use ordinary row and column
operations, the latter given by the negative transposes
of the right operators without constants. These integrate
to the two general linear actions on the variables,
so complete reducibility follows by averaging over
unitary matrices and differentiating. In every simple
summand take a simultaneous diagonal weight vector
killed by all upper raising operators of both actions.
It exists by maximizing the sum of row and column
weights against strictly decreasing diagonals. Choose
a monomial in it with maximal total number of diagonal
letters. This monomial is diagonal. Otherwise a letter
$z_{ia}$ with $i>a$ could be replaced by $z_{aa}$ by
the row raising operator $E_{a i}$, or one with $i<a$
by $z_{ii}$ by the column raising operator $E_{i a}$.
Any contribution to that new monomial must increase the
diagonal count and hence make exactly the same substitution
from the very same monomial. Its coefficient cannot cancel.
Thus the two weights before the constants are $(v,0),v$
for the same list of length $n$.

Use the upper positive system on the left and the lower
one for $R$. Putting back the constants, the shifted
weights are
$$
 ((v,0)+\tfrac n2\mathbf1+\rho_N)
     =(v+\tfrac N2\mathbf1+\rho_n,\ \rho_k),
 \qquad -v-\tfrac N2\mathbf1-\rho_n .
$$
The evaluations therefore coincide. Both operators commute
with the two actions, so equality on the highest vectors
gives equality everywhere, and faithfulness gives the
Weyl algebra identity also in H1.

For an input pair $M$ take the tensor of H1 with $M$
modulo the joint small group differences and diagonal
small Lie images. Denote this quotient by $\mathcal A(M)$.
Moving a word of $R$ to the input introduces the antipode,
since one letter moves with a minus and successive
moves reverse the order. On a central polynomial the
antipode acts by negating the shifted variables. Indeed
conjugate the reversed and negated ordered words by
the permutation reversing all coordinates. The groups
of negative, diagonal and positive letters return
to their original order. On diagonal letters this
is negative reversal, which fixes $\rho$. Central
evaluation by I38 gives the assertion at every
parameter, since permutations fix the evaluation.
Thus at input parameter
$\mu$ the exact output parameter is $(\mu,\rho_k)$.
This calculation also holds if the quotient is zero.

## H3. Finiteness and the orbit bound

Use a good filtration on $M$, with symbol $P$, and
add the level $\lfloor l/2\rfloor$ for polynomial
degree $l$ in the rectangle, keeping the two parities
separate. H1 gives a quotient
$$
 \left(\chi\otimes\mathbf C[X]
           \otimes_{\mathbf C[\mathfrak p_W]}P\right)^{K_W}
                   \twoheadrightarrow\operatorname{gr}\mathcal A(M).
                                                               \tag{33}
$$
Here $\mathfrak p$ is the grade-reversing endomorphism
space, paired by trace, and the maps use $y$ and $x$.
Compact differences give the averaging quotient on each
finite span and the compact Lie images vanish there.
Leading diagonal relations for the remaining letters are
the symbols on $P$ minus the entries of $BA$, giving
the balancing. Exactness of averaging commutes with passage
to the graded pieces. The required kernel character cancels
the small vacuum sign. A wrong kernel character would already
make this quotient zero.

The invariant calculation AH2i shows that (33) is finite
over the entries of $x$. Indeed take a finite compact
generating span of $P$ and use exactness on the resulting
polynomial presentation. Thus the filtration is good,
by lifting homogeneous generators and induction on the
level. Suppose the input bound has decreasing column
lengths $c'$ with $k\ge c'_1$, where the first height
of the empty list is zero. The identity
$$
                      x^{j+1}=A y^j B,\quad j\ge0
$$
bounds the rank of the first power by $n$ and of the
next powers by the corresponding ranks on the smaller
space. These bounds are exactly those for columns
$(k,c')$. Powers of the required upper minors kill
the pullback by the radical test and hence kill the
invariant space. This bounds the symbol by the claimed
orbit closure by the linear rank criterion.

For completeness, a finite equivariant module supported
on finitely many compact-complex orbits has finite
multiplicity on every compact test. Filter by powers
of the reduced support ideal. For a reduced layer choose
an open orbit on which the coherent module is locally
free, by translating a free open. Evaluation of maps from
a fixed test at one point there has finite-dimensional
image. Maps in the kernel vanish on the whole orbit by
equivariance and take values in the submodule of sections
vanishing on it. This submodule is finite by Noetherianity
and supported on fewer orbits since the layer is locally
free there. Induction gives the bound. Our support has
this finiteness by the graded Jordan classification.
Compact splitting on every finite step bounds multiplicities
in the original module by those in the whole symbol.
A3 of the linear companion now gives finite length.

## H4. The actual orbit line

Apply [AH3](../ac/hom.md#ah3-the-two-local-computations-on-symbols)
to (33). For clarity, at $x$ of rank $n$ every pair over
it has $A$ injective and $B$ surjective. On the minor
where $B_0$ is invertible use $A_0=B_0^{-1}(y-B_1 A_1)$.
With independent small symbols $u$ the entries of $u-y$
are then free difference variables before localization.
Their Koszul complex is exact in positive degrees even
on an arbitrary input layer. For strictness only degrees
$2,1,0$ with the diagonal Lie action are used. Their
graded differentials are the two Koszul arrows just
described. The bracket error in their composite is a
compact image. K3 and exact averaging give equality
in (33) on this open, including any lower-order relations.

The graded quotient $V/\ker x$ with its induced operator
is the small space, via $B$. Thus the signed diagram
there is obtained by dropping the kernel end of each
row and retaining the initial sign of each nonempty
shortened row. Denote it by $F^{-}$ for the large
diagram $F$. On these graded frames evaluation gives
the small fibre at $y$ twisted by $\chi$, with descent
through the small deck kernel. In particular the rank
on $F$ is precisely the rank on $F^{-}$, or zero for
a mismatch of signatures. This uses the layer and
minor argument of AH3, so holds also when the small
symbol is thickened. For a small admissible line use
[AH4](../ac/hom.md#ah4-the-stabilizer-and-admissibility)
with differential one half the adjoint trace on the
stabilizer. It gives the required admissible line on
$F$, unique in that sector. H1 gives its kernel action
also when a compact factor has rank zero.

## H5. All good unitary pairs

Use generator signs on the graded chains. For a row
of odd length put $r$ at the end for plus and $s$ for
minus, otherwise dots. For an even length use a terminal
$sr$ for plus and just dots for minus. These are the only
choices by the prefix, repetition and even-dot tests.
Among equal rows minus precedes plus. Across distinct
lengths the same prefix inequalities as in
[A5](type-a.md#a5-comparison-with-real-nilpotent-orbits)
apply. The even sign here records a **graded generator**.
The labels for Hermitian primitive forms used just to
count real orbits in A5 need not be used as graded
generators. Both counts use (2.5), since odd rows
contribute one extra index and even rows are balanced.
We have obtained a bijection with the possible signed
top orbits in the graded slice of the transpose diagram.

Let the dual rows $c_1,\ldots,c_l$ all have good parity.
For a prescribed signed top remove its kernel ends and
repeat, discarding empty rows. The first removal leaves
columns $c_2,\ldots,c_l$ and dimension $n=N-c_1$.
The large group is covered just when $n$ is odd.
The smaller group's bit for this same parity of columns
is $n+c_1=N\bmod 2$, as required in H1. At zero choose
the one-dimensional trivial or genuine representation
in the indicated sector. This gives the seed also when
the last nonempty column has odd size.

Now build up in reverse by H1–H4. Inductively the small
symbol has just the one admissible line over its prescribed
top and the small character is the union of the remaining
strings. The large bound follows by H3 and its character
by H2. By H4 any contributing top must have the prescribed
shortening. All rows of length at least two and their
generator signs are therefore fixed by the small diagram.
The remaining positive and negative indices of the given
signature force exactly the numbers of the two kinds of
length-one rows. Such a diagram exists by construction.
Hence there is only that top and its coefficient is a
line. P10 gives the required ideal bound. The argument
of [J2](linear.md#j2-a-rank-one-packet-test) applies to
this finite-length pair, since it used only the central
character and the symbol. Thus the constructed pair is
nonzero, simple and in the prescribed packet. An impossible
shortening would give zero by that same test. Distinct
histories have distinct final orbits and hence distinct
pairs by B6. By (7.11) the number constructed is the
entire good packet size. This proves the signed-cycle
bijection without any assertion about real wavefront
sets.

## H6. The second action and duality

On $W$ let $\sigma(h,z)=(\bar h,\bar z)$ in signature
coordinates, omitting the root on the ordinary group.
The ordinary tensor action with this substitution on
the second group is the Hom action by the form identifying
$\overline W$ with $W^*$. On compact matrices the root
and vacuum character transform by the same substitution
in H1. On Lie matrices the substitution is
$Y\mapsto-S_W Y^t S_W$ with $S_W$ the signature matrix,
by differentiating the isometry equation. Reindexing the
small relations accordingly shows that ordinary tensor
coinvariants with input $M$ give the Hom construction
on $M^\sigma$. This involution preserves the trace
pairing and gives transpose on the grade-changing space.
On chains transpose reverses their order and hence
reverses precisely the even generator signs. Thus the
unmodified ordinary tensor test is at the sign reversal
of $F^{-}$ on all even lengths. It can lose the required
orbit. The full obstruction holds already on the family
of single rows of odd length at least three. Their
shortening is an even row with prescribed sign, and the
only odd output row at that signature has the original
generator sign. Starting with the small module for the
prescribed shortening, H4 excludes that only output.
Its character is unchanged by negation of the strings,
so H3 and J2 force zero.

We record the comparison of twists needed for the
alternate correction by restricted duality. The compact
finite dual of an admissible pair means the direct sum
of the duals of its compact isotypic spaces with the
antipode action. Each Lie letter preserves this sum
by tensor adjunction. This dual is exact, separates
points and has double dual the original by finite
multiplicities. A simple has simple dual by annihilators
on the compact isotypic spaces, hence a finitely
generated dual. We compare the conjugate and the twist first.
The last comparison to the restricted dual uses the
positive form only when it has been constructed.

For the rectangle define a conjugate-linear map by
conjugating all coefficients in the creation monomial
basis, with the compact line generator fixed. It
intertwines the simultaneous twists by $\sigma$.
Indeed on compact substitutions and both roots this is
entrywise conjugation. On Lie letters it is conjugation
with respect to the **real matrix entries** in the
complexified Lie algebra, since the Weyl formulas have
real coefficients. On the real unitary Lie algebras
this is exactly the above involution. Tensor with the
corresponding conjugation on the seed and repeat.
Each time the real Lie relations and compact differences
are permuted, giving $M^\sigma\simeq\overline M$ on
these histories. In particular on obtaining an invariant
positive form on a history, the map
$\bar v\mapsto(w\mapsto (w,v))$, with the form linear
in the first argument, identifies this twist with the
restricted dual, one compact type at a time.
For the induction and counting below we use the Hom
action throughout.

## H7. The complex linear input

For $\mathrm{GL}_m(\mathbf C)$ as a real group use
the two Lie factors and the integral permutation lattice
in both. In the application all dual rows have one parity,
so the integral group and the coset group are both
$\mathfrak S_m\times\mathfrak S_m$. There is one real
Cartan up to conjugacy. Indeed a real Cartan in this
complex group is complex, since its complex scalar
multiples centralize it and the full Cartan algebra is
its own centralizer. Simultaneous diagonalization gives
the coordinate torus. Its real structure exchanges the
two Lie factors, so no root is imaginary and the real
normalizer permutes corresponding axes simultaneously.
Use matrix and conjugate matrix as the two coordinates.
If inverse transpose is used on the second instead,
change the ordering and negate the weights there, which
preserves the string multiset.

For each marking the character on $(\mathbf C^\times)^m$
exists and is unique. On each circle the differential
uses the difference of two coordinates with the same
residue, hence is integral, and the torus is connected.
The real Weyl group is the diagonal permutation group
up to conjugation from the marking. Thus C-4.5 gives
the induction of its trivial character. By the same
reasoning as A1 the support at the two equal strings
is the single pair $S^\beta\boxtimes S^\beta$, where
$\beta$ is the transpose of the dual linear list. Its
multiplicity is one by reciprocity and self-duality
of the Specht representation. The classical specialized
count of C-5.4 and F5 applies to this linear group with
the indicated two permutation factors, and gives a
singleton packet. J3 constructs that member by the
trivial scalar flag. This also covers $m=0$.

## H8. The normalized unitary map

Assume (2.6) and (2.7), write $b_i$ for the rows of
$\gamma=\check{\mathcal O}'_b$, and $m=\sum_i b_i$.
They have one parity, so H7 applies. Each good residual
pair is one of H5 at signature $(p-m,q-m)$ with the
prescribed ordinary or genuine convention. The real
parabolic is the stabilizer of a complex isotropic
$m$-plane, unique up to conjugation by extending dual
frames. Its Levi has action $h,g_0,(h^*)^{-1}$ on
the three blocks. On the determinant cover take
$$
                 z=z_0\,\det(h)/|\det(h)|,\qquad z_0^2=\det g_0.
$$
Squaring gives exactly the determinant of the three
blocks. This is a homomorphism and dividing by the
same phase gives its inverse. In particular the deck
sign is on the residual factor even if that factor
has rank zero. On compact blocks the phase is $\det h$.
There is no added linear character on the input in
these coordinates.

By N2 refine the plane by the scalar flag of H7.
J1 gives precisely the good strings and the two copies
of the bad linear strings, hence the required character.
Let $a_i$ denote the good transpose rows and
$f_i=\#\{j:b_j\ge i\}$. By AI2–AI5 and L4 the normalized
pair has finite length, is bounded by the closure with
rows $d_i=a_i+2f_i$ and has coefficient one exactly
on the signed tops whose generators after shortening
to $a_i$ give its input diagram. Ties in $d_i$ force
ties in both lists by weak decrease, so the shortening
is well defined. It removes balanced signs. Any input
diagram occurs by ordering its ties, extending each
row and choosing either generator on new even rows.
Thus the top support is nonempty, and distinct input
diagrams have disjoint top support. The bound is the
actual greatest-ideal bound by P10 since the columns
are precisely the dual rows. J2 puts all simple factors
in the required packet with nonempty top support.

By disjointness two different inputs cannot share a
simple factor. The nonempty sets of factors are indexed
by as many inputs as the total number of simple classes
in the target packet by (7.15). They are therefore
singletons exhausting it. Each multiplicity is one
because a repeated factor would contribute at least
two on one top by B6. This proves simplicity and the
bijections (7.16) and (2.8), also when both packets
are empty or the linear factor has rank zero. A single
output induction can have several distinct top orbits.
