# Transporting left-cell edges through a parabolic subgroup

[Counting v4, pp. 35–36](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=35) · [#743](https://github.com/jiajunma/unipotentrepn/issues/743) · [Hecke conventions](lefschetz.md#h11-the-sign-and-the-order) · [Leading algebra](leading.md) · [Branching test](branching.md)

We give a proof of C-4.18 by restricting **one ordinary
special representation**. Only its projections on parabolic
subquotients will have to commute with certain actions.
A projection on a set of left cells need not commute with
the group. The distinction matters in the last two letters
of a branching path.

## E1. Bases, labels and the local operations

Write $H=W(\Lambda)$. Use the integral index set of L9.
Passing to the ambient left translates changes neither
the left and double cell labels nor the right action in
each translate. On the group algebra of $H$ use $c_w$,
the simple basis of H10 dual to $C_w(1)$, with $C$ as
in H1. Right multiplication gives the action on the
family argument. One may take the inverse for an ordinary
left action. The simple letters are unchanged. By Y4
$$
        \tau(w)=\{s:ws>w\},\qquad
        \ker(1+s)=\langle c_w:s\in\tau(w)\rangle .             \tag{40}
$$
The matrix of $1+s$ is nonnegative on both sides by
(H), (M) and transposition. For a different output to
occur on the right one must gain $s$ in (40). Indeed
if the input lacks $s$, its own coefficient in $1+s$
is two by (H), and applying $1+s$ a second time
multiplies the result by two. Equivalently read the
transpose of the two cases of (H). Left actions preserve
each right negative space. This gives the common
$\tau$ on a left cell.

For adjacent letters $s,t$ use the off-diagonal transitions
of $s$ from $t$ alone to $s$ alone in this pair of
coordinates. These are the maps in C-4.18. A transition
exchanging two commuting coordinates is impossible,
since right $s$ would preserve the negative space for
$t$. Thus every simple transition between incomparable
sets uses one of these maps.

Here are the additional four-node conventions of
[Garfinkle–Vogan, §§2.8–2.15, Figs. 1–2](https://www.math.utah.edu/~ptrapa/math-library/vogan/garfinkle-vogan-D4-operators.pdf).
Restrict the marks to a fork with center $a$ and
tips $i,j,k$. Use the type-eight positions below,
with comparisons referring to the adjacent maps just
specified, exchanging the center and a tip.

| Position | Marked coordinates | Adjacent images |
|---|---|---|
| $D$ | $a$ | all three equal |
| $C$ | $i,j,k$ | all three equal |
| $A_i$ | $a,i$ | the two images using $j,k$ differ |
| $B_i$ | $j,k$ | the two images using $j,k$ differ |

Use the incidence between $D$ and $A_i$, and between
$B_i$ and $C$. In the direction gaining $i$ take the
nonzero coefficient of $s_i$ between these positions.
In the reverse direction take the reverse incidence.
These are the extra edges in the type-eight graphs,
with the central pair and the outer hexagon already
joined internally by the adjacent maps. In applying
this description one tests **both** endpoint types.
Keeping all coefficients that merely increase a set
of marks would give a different problem. We verify
the types and incidences needed here below. No
connectivity result on tableaux is used.

## E2. Parabolic coordinate filtrations

Let $J$ be a subset of the simple letters and write
$H_J$ for its parabolic. In a right coset write
$w=du$ with $d$ shortest and $u\in H_J$ as in Y1.
For a lower set of left labels on the $C$ basis of
$H_J$, i.e. closed under left arrows there, take the
span $L$ of its basis vectors. Then
$$
      \mathcal H L=\langle C_{du}:C_u\in L\rangle ,            \tag{41}
$$
where $\mathcal H$ is the ambient Hecke algebra.
This includes lower sets of double cells. To prove
(41) use $H_d C_u$ as a free basis of the extended
space by length addition. The bar of such an element
is itself plus terms of shorter representative length,
since every lower term in the bar of $H_d$ has
strictly smaller length and the remaining factor
in the parabolic multiplies $C_u$ on the left.
The coefficients there are integral Laurent polynomials.
For clarity, the lower left spans over that ring
are ideals by (H), and the arrows agree with those
at one by U2.

Correct $H_d C_u$ to a bar-invariant element by
successive shorter lengths. At the current highest
error in bar minus identity, the coefficients are
anti-invariant under $v\leftrightarrow v^{-1}$ since
bar squares to one and is triangular. Add the positive
powers of those coefficients on the corresponding
$H_e C_t$. Their bar minus themselves cancels the
error there. All additions have coefficients in
$v\mathbf Z[v]$. Thus the result in the ordinary
Hecke basis agrees with $H_{du}$ modulo that ideal
in polynomial coefficients. It is $C_{du}$ by the
uniqueness argument in H1. In fact for a difference
the coefficients at maximal length would be both
bar-invariant and strictly positive in power.
The triangular change proves (41).

At one, take annihilators for the dot product in H10.
The complementary sets are exactly lower sets for
the $c$ arrows, by transposition. Thus (41) holds
also with $c$ on both sides for any such lower set.
In particular every full left cell projects to **one**
parabolic left label, the label of $u$ in $H_J$.
Indeed lower sets separate distinct labels and a
coordinate lower span cannot split a full left cell.
A full double quotient has a filtration by these
parabolic double labels. Intersect the induced
coordinate ideals with its principal span and pass
to the quotient. These operations simply select
indices. For a fixed parabolic double label $F$,
the summands on the individual parabolic left
labels are preserved by the full left action on
this layer. To see this, take the principal span
for each parabolic left label in (41). Every other
left label reached by it belongs to a lower double
cell by U3 and H11, hence vanishes here.

## E3. No mixing on a single parabolic layer

On the $F$ layer of the whole algebra the action on
the right by $H_J$ is **exactly** the sum of the local
actions, one per $d$, in the indicated bases. We give
the argument because leading-coset agreement alone
would not control all the edges.

First work with $C(1)$. The preceding triangular
basis gives the local right matrices on the diagonal
blocks for representative length. In the $H_d C_u$
basis the action is local even before passing to
these blocks. In the corrected basis it is triangular
with no mixing between distinct representatives
of the same length. On the local $F$ quotient put
$$
                      B=1+\sum_{s\in J}(1+s)
$$
acting on the right. The nonnegative matrix is a
direct sum over right cells by U3. On each summand
its arrows connect all indices in both directions
of reachability. It is positive definite self-adjoint
for some inner product by finite group averaging.
Its largest eigenvalue has a strictly positive
eigenvector, also on the transpose. Indeed the
powers divided by the corresponding powers of that
eigenvalue converge to a nonzero nonnegative projector
by diagonalization. Apply it to the vector of ones.
Zeros in the resulting eigenvector would propagate
backwards to every index by the eigenvector equation.
Pairing with the transpose eigenvector shows that
any nonzero nonnegative eigenvector has that same
eigenvalue.

The largest eigenvalue is common to the right cells
of $F$. Along any left arrow the corresponding block
of left $1+s$ is a nonzero nonnegative intertwiner
of these two right matrices, by commutation on the
double quotient. It sends a strictly positive vector
to a nonzero nonnegative one. Right arrows stay within
one right cell, so two-sided reachability proves the
claim. Denote the common eigenvalue by $b$.
On the full parabolic layer $B$ is still diagonalizable
by averaging, with the same largest eigenvalue by
triangularity. If an off-diagonal block $U$ between
two individual right cells were nonzero, the corresponding
block of $B^m$ would dominate
$$
          \sum_{j=0}^{m-1}B_2^{\,m-1-j}U B_1^j .
$$
Between the two strictly positive eigenvectors the
latter has size a positive constant times $m b^{m-1}$.
This contradicts boundedness of $b^{-m}B^m$.
Hence every such block vanishes. Each individual
$1+s$ is nonnegative, so the same holds for it.
Transposing the calculation on the dual layer proves
the assertion for $c$. This proof works for a one-point
cell and for $J$ empty.

## E4. Descent of incidences to global labels

For the two-letter case write $m$ for the order of
$st$. In the dihedral group the empty and full words
give the two singleton cells. The elements of lengths
$1,\ldots,m-1$ are the alternating words with either
first letter. For a fixed first letter the adjacent
moves form the path of these lengths in both directions.
Here is a verification of the coefficient rule.
Before the longest word, $C_w$ has coefficient
$v^{\ell(w)-\ell(z)}$ at each shorter $z$, and the
same formula holds at the longest word. In fact for
an alternating extension of length $l$ to $l+1$,
apply (H). For $l\ge2$ the only subtraction is the
prefix of length $l-1$, since it is the unique word
of that length ending in the appended letter.
At length $h<l-1$ the coefficient before subtraction
comes from the word with the last simple toggled
and the multiple of the unchanged word. These give
$v^{l+1-h}+v^{l-1-h}$ in either ascent case.
At length $l-1$ the same expression holds for the
prefix. For the other word of length $l-1$ the
toggled word of length $l$ is absent, leaving $v^2$.
At length $l$ the two coefficients are $v$, and
the extended word has coefficient one. For $l=1$
multiply the two simple expressions directly.
This proves the induction, including both expressions
for the longest word. Now (H) gives the asserted paths
after transposition, with the singleton endpoints
excluded by the two tests. Reversing words gives
the left paths. Thus the middle is one double cell.

In the full group the two endpoints of an adjacent
move must lie in this middle layer. E3 proves that
the moves occur within a single coset with exactly
the local incidences. In particular for $m=3$ there
is just one image, and for $m=4,6$ the adjacent
incidence is read in both directions. For the fork
use the local verification in E6 below. Its type-eight
endpoints also lie in one parabolic layer. In either
case all the indicated endpoints are in the same
local right cell, by U3. Paths within that right
cell lift in the coset by E3, so the two endpoints
are in the same full right cell as well.

We explain precisely why this gives operations on
**left labels**. In the layer for the indicated
parabolic double cell project onto the local source
and target left labels on the two sides of right
$1+s$. Such a matrix commutes with the full left
action by E2. All its entries are nonnegative.
If a full left label reaches a second one by this
matrix from one representative, it does so from
every representative of that label. Indeed take
an arbitrary representative and transport it to
the first by a product of left $1+t$ with positive
coefficient there. The path remains on the layer,
by E2. Apply the matrix and commute that product
back. Positivity gives an output from the arbitrary
representative from which the second label is reached
on the left. Both outputs are in the same full double
cell as the source by the right-cell assertion.
Thus they are in the same left cell by U3 and
duality. The transpose argument, commuting with
the transposed left arrows, proves the assertion for
reverse incidence too.

In particular for any larger standard parabolic
one can lift each step on its left labels starting
at a prescribed representative in a right coset.
Take the local output representative given by the
previous paragraph and prefix the shortest coset
representative. Shortest decompositions nest by
length addition, so the rank-two or fork test on
these two indices is unchanged. Conversely the label
of each output is within the original full double
cell. These assertions apply to the operations of
the paper, not to arbitrary one-way arrows.

## E5. Ordinary and signed labels

For a permutation group every ordinary simple $S^R$
is special. To see the generic order directly, let
$d=|R|$ and use the Hecke convention H1. Use (2)
of [F2](classical.md#f2-the-first-symmetric-degree-in-classical-type)
in its permutation version, so $b_R=u(R)$.
Alternatively to a formula for the generic degree,
use the sign test for columns $R'$ in B2. Its
parabolic sign degree is $\sum\binom{R'_j}{2}=u(R)$.
Y3 gives $a_{\rm L}(S^R)\ge u(R)$ and X3 gives the
reverse bound. Thus each family has just one type.
A sign on a two-letter interval is the negative
eigenvalue of its transposition. The one-box rule
of [A1](../sommers/degrees.md) gives multiplicity-free
restriction by deleting any removable box.

In signed type write $R,S$ for the rows of the two
ordinary shapes in B3. In type D order the pair
with $|R|\ge |S|$. Put $\delta=1$ for B and C
and zero for D. Pad with zeros and form
$$
       x_i=R_i+m+\delta-i,\qquad y_i=S_i+m-i,\qquad
       1\le i\le m+\delta,\quad 1\le i\le m
$$
respectively. A type is special exactly when
$$
                  x_1\ge y_1\ge x_2\ge y_2\ge\cdots .        \tag{42}
$$
Indeed place entries in this alternating order and
sum each times its zero-based position. Subtract
the same sum on the empty lists. The result is
$2u(R)+2u(S)+|S|=b$ by F2, for either half of an
equal D pair. Sorting in decreasing order minimizes
the weighted sum, strictly improving it at any
inversion, and the minimum after subtraction is
(9) of [A4](../sommers/degrees.md#a4-the-order-as-a-sum-of-minima).
This proves (42) by X3. In D with equal sizes, (42)
requires equality of the shapes regardless of the
ordering. In particular the inequalities are
$R_i+\delta\ge S_i\ge R_{i+1}+\delta-1$.
For even sign changes we use this calculation also
at ranks two and three via the even subalgebra in A2.
All statements about the corresponding Weyl groups
then agree with their product or permutation models
by the Coxeter presentations.

For later use, restriction of a full signed type to
one fewer coordinate deletes one box in either color.
Indeed partition the diagonal weights of B3 by the
color at the last coordinate and use ordinary one-box
restriction in its stabilizer. This proves the branching
rule on the actual subspaces. On even sign changes
restrict the result by B3. At a split parent $R=S$,
the two ordered deletions at a given corner become
one copy in **each** half. The odd change on the
first coordinate exchanges the halves and preserves
the unordered isomorphism class of the child with
unequal colors. There are two copies before splitting,
hence one per half. Deletions at different corners
give different unordered pairs. These proofs require
a nonempty smaller signed group when using that odd
change, as will be the case in the D induction.

## E6. The fork in the definition

We verify the local fork test on the entire four-node
subsystem. Order its two colors as in E5. For total
size four the smaller size is $0,1$ or $2$. In the
first case (42) forces all but the first row to be
at most one, giving the four hooks. For size one the
larger shape has size three and all three partitions
are allowed. For size two only equal pairs occur,
both shapes of size two and both choices of half.
This exhausts the special labels, hence **all** double
cells by X3. Their dimensions by B2–B3 and one-box
branching are the two characters of degree one,
three of degree three and their sign mates, the
reflection representation of degree four and its
sign mate, and a single type of degree eight with
colors $(21,1)$. For the identification, deleting
the diagonal signs gives the permutation quotient
on four letters, containing the two degree-one
types and the two three-dimensional hooks. The
signed coordinate representation has one negative
coordinate per weight and trivial stabilizer type,
hence label $(3,1)$, and F2 gives its sign mate.
The three quotients identifying two of the tips
are obtained by the diagram permutations. Their
three-dimensional reflection types and their sign
mates are distinct. In the reflection action of
the resulting three-node chain the simple matrices
are distinct and no two are negatives, and the
trace distinguishes the sign twist. Diagram
permutations preserve specialness by preserving
both the Hecke rules and the reflection space.
This accounts for all six degree-three types.

In using these representations to read marks, take
the right multiplicity space of the special type
for the left action on the double quotient. By
Y4 it is one line per left label and by X3 and
self-duality it is the ordinary special representation.
All coordinate negative spaces in (40) descend
to these lines. Thus intersections, sums and
restriction of the marks can be read in that
ordinary module. The line counts with any exact
set of marks follow by inclusion and exclusion
from intersections of the negative spaces.

In the one-dimensional cases there are no adjacent
moves. In the four-dimensional cases the marks are
singletons or their complements. For the reflection
representation this follows from independence of
the simple roots, and for its sign mate from the
independent dual hyperplanes. The adjacent moves
exchange the two singletons, or their complements,
by E4. In particular the three central moves are
distinct. For the three-dimensional types the
singleton calculation on the short chain repeats
the coordinate of the two identified tips. From
the central singleton the two repeated-tip moves
have the same target label and the remaining one
is different. The same applies to complements.
At the repeated pair the two images agree even on
elements. Both moves must change **both** repeated
tips, hence are multiplication by the center letter:
multiplying by one tip would leave the other mark
unchanged. Here E4 says each move multiplies by
one of its two letters on the right. This rules
out all type-eight positions in these families.

In degree eight the restriction to a three-node
chain deleting one tip has the three permutation
types $(31),(22),(211)$, each once. For deletion
of the standard last coordinate this follows from
E5 since the dimensions are $3,2,3$ and the types
are distinct. All three deletions agree by diagram
symmetry of the unique special type of dimension
eight. On the chain the two three-dimensional types
give singletons and their complements. The type
$(22)$ gives the central singleton and the pair of
ends. Indeed the action of the permutations on the
three pairings of four letters gives the two-dimensional
simple after removing constants, with the two ends
identified. Thus neither an empty nor a full
three-node restriction is possible. This rules out
a single marked tip and its complement as well as
the two constant patterns. The remaining possibilities
are the eight sets in E1. On the chain containing
tips $i,j$, the pair $a,i$ occurs once, necessarily
from $A_i$'s set. The one marked tip $j$ on that
chain occurs once, necessarily from $B_i$'s set.
This leaves one line each for the two central
patterns, by the same chain counts.

The move from $D$ using tip $i$ must end at $C$.
It is fixed on labels by exchange of the other
two tips and has $i$ but not $a$ marked. The two
other possible targets are interchanged. The
equality of the three images holds on elements
because only multiplication by $a$ can change all
three tips. The inverse assertion holds at $C$.
The move from $A_i$ using $j$ goes to $B_k$:
the target has $j$ and retains $i$ by the restriction
to the chain with $i,j$, where a pair containing
the center belongs to the sign-twisted reflection
type, all of whose patterns have size two.
Here transitions in the local chain stay in one
chain double cell by E3–E4. The target cannot be
$C$ since the move to it already has inverse to
$D$. Thus the $A,B$ positions form a connected
hexagon, and the two images at each are different
even as labels. This proves all the type tests.

There must be simple arrows in both directions
between the hexagon and the central pair. Otherwise
one part would give a nonzero proper right invariant
subspace in the special multiplicity space, since
the right action comes from the simple arrows.
Every incomparable arrow is already one of the
adjacent moves. Among the comparable sets the only
possibilities for crossing are $D\to A_i$ and
$B_i\to C$, since an arrow must gain a mark.
Both therefore occur, and for every $i$ by diagram
symmetry. These are exactly the two additional
incidences of E1 and their reverses. This proves
connectivity for the eight labels. The other
families were already connected along the indicated
chain or fork. As every type-eight position belongs
to this one local double cell, E3–E4 now prove all
the lift and well-definedness assertions for the
four-node operations too.

## E7. Two consequences for a projection

Fix a double cell with ordinary special type $E$.
Let $P$ be the coordinate projection onto a union
of connected components of the specified left-label
moves, acting on the right multiplicity space
of E6. We also write $P$ for this projection on
the full double quotient. The left action preserves
each left label, so restriction to the multiplicity
space is legitimate. It preserves every sum of
label spaces, hence every negative space of (40).

For $J$ as above let $F$ be a local double label.
Its layer on the multiplicity space is precisely
the $F$ part of $\operatorname{Res}_{H_J} E$
up to the filtration identification. Indeed in the
regular algebra the lower two-sided spans for $c$
are sums of entire matrix ideals. The extended
spans are therefore given by right multiplication
by the sums of the corresponding central idempotents.
Passing through the double quotient and taking
left multiplicities gives these same images.
It follows also that in the ordinary decomposition
of the restriction $P$ is triangular towards
strictly lower local cells, with no cross terms
between distinct incomparable cells. The latter
assertion follows by preserving **each** principal
lower span, not just one total ordering. The
direction of a strict term is towards **larger**
$a_{\rm L}$ by (D) of X3, U3 and H11.

Suppose C-4.18 has been proved on $J$. If a component
meets this layer it meets every local left label
of $F$ by E4. Distinct local labels give distinct
full labels by E2. Thus the component uses at least
$\dim E_F$ coordinates here, where $E_F$ is the
local special type. In particular if
$$
         0<\dim(\operatorname{Res}_{H_J}E)_F<2\dim E_F,        \tag{43}
$$
then $P$ acts on this layer as a single zero or
identity, with no choice of a partial summand.

A second consequence concerns any ordinary permutation
chain $I$ on which the assertion holds. On its local
layers the induced $P$ commutes with the chain
group, **even at multiplicities greater than one**.
There is just one ordinary type $U$ per local double
cell by E5. Its local left-label projections on
that layer are the right matrix idempotents onto
one line each in $U$. Indeed this holds in the
local regular double quotient by Y4 and (40),
using the direct sum of the left ideals for the
labels, and then on each coset by E3. Each adjacent
move between two such lines is a nonzero elementary
matrix up to a scalar: project right $1+s$ between
the corresponding idempotents. On the local double
quotient the matrix algebra acts faithfully and
the transition is nonzero by E4. These projections
and arrows pass to the filtered full quotient by
their coordinate descriptions and by E3. They
commute with $P$ there, since the projections are
diagonal and every indicated transition stays in
one selected or one omitted component. Connectedness
and the reverse arrows generate all the matrix
units by multiplication. This proves commutation
on the layer and on its left multiplicity space.

Consequently for **any** operator $A$ commuting with
the chain on $E$,
$$
        w\longmapsto\operatorname{Tr}_E(P A w)
                      \quad(w\in H_I)                         \tag{44}
$$
is a class function. In fact $A$ preserves all
the chain isotypic summands. Take the trace on
the successive layers and use commutation there.
Moreover only types present on the image of $A$
can contribute when $A$ is an equivariant projection.
If the image is just copies of one type, (44) is
a scalar times that character, by the matrix units
or Schur's lemma on each summand. No commutation
of $P$ and $A$ is assumed.
