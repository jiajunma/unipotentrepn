# Connectivity by the last three letters

[Counting v4, C-4.18](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=36) · [Local operations E1–E7](edges.md) · [Trace weights A1–A4](../sommers/degrees.md) · [#743](https://github.com/jiajunma/unipotentrepn/issues/743)

Use the elementary matrix trace (44) on a permutation
chain and the dimension test (43) on a maximal parabolic.
For signed permutations one extra fact is needed when
two boxes of different colors have the same shifted
content. We prove that fact using the leading matrix
of the Hecke action, with reduction at two only to
compare **families**. All the representations used for
the trace comparison are ordinary complex ones.

## E8. Coupling two terminal letters

Let $L$ be an ordinary irreducible of a permutation
group, restricted down the chain fixing successive
last coordinates. The space over a prescribed earlier
shape is the direct sum over box paths to that shape,
by E5. Each copy at this stage has the dimension of
the earlier irreducible. Use invariant orthogonal
decompositions. In a path the sum $J_i$ of the
transpositions joining $i$ to earlier letters acts
by the content (column minus row) of box $i$, by
subtracting the two central transposition sums of
F2. For $s=(i,i+1)$ one has
$$
                  sJ_{i+1}=J_i s+1 .
$$
This follows by conjugating every summand except
$s$. Hence for the last two letters the diagonal
coefficient of their interchange on a path is
$1/(c_{i+1}-c_i)$ for the two contents. If there
is only one order, those two boxes are adjacent
in one row or one column and the coefficient is
respectively $+1$ or $-1$. Indeed a two-box
difference of partitions can impose an order
only in a common row or column. For two distinct
removable corners, the higher one has content
greater by at least two. The two diagonal entries
are opposite and strictly between $-1$ and $1$.
Since $s$ is a self-adjoint involution commuting
with the earlier letters, this multiplicity matrix
has nonzero off-diagonal entries and its negative
line has both coordinates nonzero.

Here is the corresponding calculation in signed
letters. Use the full signed model of B3, with the
two ordered colors. For a terminal pair of one color
the same ordinary result applies on its two-box
space, by fixing the diagonal weights and the shape
in the other color. For opposite colors, the two
paths are exchanged by $s$, since the two different
weights at the last coordinates are exchanged and
the earlier module is the same. Again the opposite
eigenlines have both coordinates nonzero.

We will compress an operator $P$ to one of these
two-copy spaces, over a fixed earlier irreducible.
Suppose $P$ preserves the negative space of $s$,
is triangular there with scalar diagonal $p_x,p_y$
and possible off-diagonal only **towards** the
copy with last letter $x$. This applies to a compression
by the earlier isotypic projector since it commutes
with $s$. On the negative graph the induced operator
has trace $p_y$ times the earlier dimension, by
using the second coordinate, an isomorphism there.
The whole compressed operator has trace $(p_x+p_y)$
times that dimension. Consequently the trace after
multiplication by $s$, divided by the earlier
dimension, is
$$
                             p_x-p_y.                         \tag{45}
$$
Indeed take the diagonal blocks in the two
eigenspaces. This argument needs no scalar
hypothesis on the off-diagonal block. In particular
two equal diagonal values give zero.

## E9. Permutation chains

We prove the assertion for permutation groups
by induction. Groups of at most two letters have
only singleton families of labels. For three letters
use E4. For $n\ge4$ use a projection $P$ from E7
on the special type $S^R$. By the induction
hypothesis and (43) for the first $n-1$ letters,
each deletion is selected in its entirety or
omitted. These local families are distinct by
E5. For a pair of corners $x$ above $y$ the only
possible triangular term is towards $x$ because
deletion at row $i$ decreases $u(R)$ by $i-1$.
The compression of E8 therefore applies.

If the choices differ, take consecutive removable
corners with different choices in order of their
rows. Replace $P$ by $1-P$ if needed, so $x$ is
selected and $y$ omitted. After deleting both,
remove a third box $e$ as follows. Use the left
neighbor of $x$ if the two row lengths differ by
at least two or if the two rows are adjacent.
Otherwise take the upper neighbor of $y$. The
row containing $x$ is the last of its length,
and all intervening rows have the length of
the row containing $y$. Thus in the first case
the left neighbor is exposed after the two
deletions, and in the second the upper neighbor
is exposed by deleting $y$. The box $e$ has
content strictly between the two original
contents and was not originally removable.

In (44) use the last three letters and the
isotypic projector for the first $n-3$ at this
smaller shape. Divide traces by its irreducible
dimension. Among the paths ending at $x$, in
**deletion order** there is $x,y,e$ and possibly
$x,e,y$. The trace for interchange of the final
two letters is one on the two paths interchanging
$x,y$ by (45), and one more if $x,e,y$ occurs
since $x,e$ must then be horizontal. The remaining
paths ending at $y$ have no other contribution:
a last pair involving $y,e$ has only one order
if present, since $e$ was not removable.
For interchange of the preceding two letters
one can first take the diagonal blocks at $n-1$.
If both orders after $x$ occur, the trace there
is zero. If only $x,y,e$ occurs, $e$ is directly
above $y$ **after** deleting $x$, so the trace
is $-1$. In the adjacent case with one unit
of length difference the left neighbor of $x$
is also directly above $y$. Thus the two traces
are different. This contradicts (44). All choices
agree, proving connectivity and hence also (44)
for every permutation chain.

## E10. The two deletions of one signed value

Use E5 with $n$ coordinates. For a box in row $i$,
column $j$, call
$$
        j-i+\delta\quad\text{in }R,\qquad j-i\quad\text{in }S
$$
its shifted content. For a removable box this is
the entry of (42) minus $m$. Deletion decreases
that entry by one. The decrease of $a_{\rm L}$
is exactly the number of **other** entries at
least as large as its old value, by (9).
Children from distinct values therefore have
strictly different orders, larger order for the
larger value. They have different families by X3.

Start with a special parent. If the value occurs
once, any allowed deletion preserves the weak
decrease in (42). If it occurs twice, the two
positions are consecutive and have opposite
colors. If just one deletion is possible, it
is the later position. Indeed a blocking next
value one smaller must occur first in the color
of the earlier position. If both deletions are
possible, no entry is one smaller. Deleting the
later one gives a special child $U$. The earlier
deletion gives the arrangement $V$ with just
those two new singleton values exchanged.
Use sufficiently many padded zeros to include
all the blocking tests.

In type D, if an unequal parent had a child with
the opposite ordering of the two sizes, it would
have lost more than one box from the larger
shape. At equality, specialness with equal sizes
requires the same shapes. In the two-deletion
case neither child has equal shapes since
the value still occurs once. A reversal of
the two colors that made $V$ alternating would
have to preserve all other singleton positions,
which is impossible unless there were no other
singletons. That would mean an equal parent.
For an equal parent use the two ordered deletions
as one unordered child as in E5. Thus the case
still to be treated has distinct $U,V$, no split
child and at least one other singleton. The last
condition in B follows already from the odd
number of entries.

We prove that $U,V$ are in **one** parabolic
family. Write $q=v^{-2}$, using the unnormalized
tower of A2–A3. In the equal-parameter Hecke algebra
of the smaller group the central projector to any
one family is defined over
$$
                         \mathbf Z[v,v^{-1}]_{(2)}.           \tag{46}
$$
Indeed take the inverse under (J) of U4 of the
sum of distinguished idempotents of that cell.
The matrix of (J) is integral Laurent. Multiply
its row $z$ by $v^{-A(z)}$. The constant matrix
at $v^{-1}=0$ is the identity: the leading
product with the sum of distinguished terms
is multiplication by the unit of U3, and every
possible leading term with a distinguished input
is included in (J). Thus the determinant is a
unit in (46), by its leading coefficient.
This proves the assertion by the adjugate. The
ordinary labels agree by specialization at one
as in U4–U5, with the same index sets on $c$ and
$C$ by H11. The replacement of a normalized
generator by the unnormalized one uses only
a Laurent monomial. For D use the even subalgebra
of the full signed tower with $Q=1$ as in A2.
Its normalized generators are the ordinary swaps
and the conjugate swap at the fork, with the
same equal-parameter rules. Thus (46) still
holds in the containing tower.

If the children were separated, take the central
projector $p$ of the smaller family of $U$. It
selects exactly that child on the ordered parent
module of the generic tower, by the preceding
strict-order test. In the D case no other ordered
deletion gives that same unordered child: equality
after exchanging colors for the two different
deletions would force the original colors equal.
Work in the splitting field of A2. Choose a path
ending in the two tied boxes with the prescribed
final deletion. The swap $T_{n-1}$ commutes with
the earlier tower. On the two-path space over the
prefix the projection retains just one path.
Thus $pT_{n-1}p$ has eigenvalue
$$
                       (q-1)\frac{u}{u-w}=\frac{q-1}{2},
$$
by A3, since the two path eigenvalues $u,w$
are opposite monomials of the same exponent.
That is impossible. Left multiplication by this
algebra element has a matrix over (46), so its
monic characteristic polynomial annihilates the
element by applying the matrix equation to the
unit. The displayed scalar cannot satisfy a monic
equation over (46): multiply one of degree $d$
by $2^d$ and reduce modulo two. Only $(q-1)^d$
survives and is nonzero in $\mathbf F_2(v)$.
This proves the family assertion without any
block classification in characteristic two.

## E11. The dimension of the companion child

We give the strict dimension comparison required
by (43). For a partition $\lambda$ of size $b$
with padded entries $z_i=\lambda_i+l-i$, the
ordinary dimension is
$$
            b!\,\frac{\prod_{i<j}(z_i-z_j)}{\prod_i z_i!}.
$$
This follows by one-box restriction. For the empty
partition the value is one by multiplying consecutive
differences. The ratios of proposed child dimensions
to the parent sum to one because
$$
             \sum_i z_i\prod_{j\ne i}
                      \frac{z_i-1-z_j}{z_i-z_j}=b .
$$
Terms for impossible decrements are zero. To
verify the identity, put $f(t)=\prod(t-z_i)$.
The residues of $t f(t-1)/f(t)$ at $z_i$ are
the negatives of the summands. The coefficient
of $1/t$ at infinity is $\binom l2-\sum z_i=-b$
by expanding the factors. Partial fractions give
the equality, proving the induction.

The dimension in B3 therefore has the factorial
of the total size, the two Vandermonde products
within colors and the factorial denominators over
all positions. At the two children in E10 only
the Vandermonde products can differ. In decreasing
order the two neighboring singleton entries have
values $h,h-1$. In $U$ the colors alternate.
A double entry elsewhere contributes equally to
the ratio. To the left, the nearest other singleton
has the opposite color to $h$ and so gives a
factor $(z-h+1)/(z-h)>1$ to $\dim U/\dim V$.
Moving left, the factors alternate with reciprocals
of that expression, since intervening doubles
do not change the alternation. The ratios greater
than one decrease strictly with distance. Pair
successive factors starting with the nearest.
Each pair has product greater than one and any
unpaired factor is also greater than one.
To the right the nearest singleton has the color
of $h$ and contributes $(h-z)/(h-1-z)>1$,
with the identical pairing proof. At least one
side has a singleton. Neither child is split,
so $\dim V<\dim U$ also in D.

Apply (43) at rank $n-1$ assuming connectivity
there. Every untied child of E10 is special. At
a split child both halves are special and lie in
distinct families by X3. Each half of an equal
parent has the single-copy branching of E5.
The remaining layer has just $U,V$ and dimension
less than $2\dim U$. Thus in every case each
family on restriction to the signed prefix
is selected or omitted in its entirety.

## E12. A single choice per color

Proceed by induction in signed rank. In B and C
use the singleton and dihedral cases as bases.
For D use the permutation and product identifications
through rank three and E6 at rank four. We are now
in rank $n\ge3$ for the full signed group or
$n\ge5$ for the even one. Fix a component and take
its projection $P$ on the special multiplicity
space of E7. We use an ordered full signed module
$L(R,S)$ to compute traces. In B and C put $Q=P$.

In D with unequal colors extend the action to
$L(R,S)$ by B3. For equal colors view the chosen
half as a summand of $L(R,R)$ and extend $P$ by
zero on the other half. In both cases let $d$
be change of sign on the first coordinate and put
$$
                           Q=(P+dPd)/2 .                      \tag{47}
$$
It preserves the negative space for every ordinary
simple swap, since $d$ permutes the fork letters.
For every ordinary suffix chain including the whole
permutation chain, (44) holds with $Q$ on the full
module. Indeed apply E7 and E9 to the chain and
its conjugate by $d$, both standard parabolics.
For the zero extension take the diagonal block of
the commuting operator on the chosen half. This
block still commutes with the chain. Equivalently
on each chain layer of the extended module both
terms of (47) commute with the chain. In particular
the assertion applies even to an operator on the
first few signed coordinates lying outside the
even group.

In the ordinary decomposition on the signed prefix
of length $n-1$, $Q$ is triangular by increasing
$a_{\rm L}$ and scalar on each ordered child on
the diagonal. For a nonsplit unequal parent this
follows from E7 and E11: a split child has two
ordinary halves in different local families of
the same order, so no off-diagonal between them.
Averaging interchanges the halves, giving the
mean of their two choices. For an equal parent
$P$ selects the child in one half or omits it,
with value zero in the other. On that isotypic
block the two half subspaces are exchanged by $d$.
Thus the average there is half the choice times
the identity on the entire block, giving that
same value on both ordered deletions. Terms between
different orders remain triangular, since the
orders are preserved by $d$. This proves the claim
with diagonal entries $p_x$ in $\{0,1/2,1\}$
on the paths ending at box $x$. In the full
signed case the entries are zero or one. Two
removable boxes with equal shifted content have
equal entries by E10–E11 and the half calculation.

Put $a=|R|,\ b=|S|$. When $a>0$, project on the
first $b$ coordinates to the full signed type
with colors $(\varnothing,S)$, calling this
operator $A$. Use just identity for $b=0$.
Its image consists exactly of the diagonal
weight having all those first $b$ coordinates
in the second color. Indeed diagonal weights
have exactly $b$ letters of that color, and on
this one weight the two permutation factors are
the two prescribed ordinary types. It follows
that the image on the final $a$ ordinary letters
is $\dim S^S$ copies of $S^R$. By (44) the trace
of $Q A w$ there is a scalar multiple of the
character of $S^R$. This also follows by taking
the trace on the chain layers, since the image
of $A$ there has exactly these same types.

Now let $w$ permute just the first $a-1$ of these
final letters. Take the trace in the signed prefix
decomposition instead. Only children deleting a
first-color box $x$ can contribute, since the
first $b$ positions already have their second
color prescribed. The result is
$$
                 (\dim S^S)\sum_{x\in R}
                           p_x\,\chi^{R-x}(w)                 \tag{48}
$$
where the sum is over removable corners. Indeed
$A,w$ preserve all the prefix blocks so that the
strict triangular part of $Q$ gives zero trace.
By one-box restriction and character independence,
(48) forces **all** these $p_x$ equal, say to $u$.
Using the type $(R,\varnothing)$ on the first
$a$ letters gives one value $v$ for the corners
of $S$ whenever $b>0$. This includes a one-box
color, with restriction to zero letters. Notice
that we did not need any assertion that a restriction
to an arbitrary signed subgroup was multiplicity-free.

## E13. Mixing the two choices

Suppose both colors are present and $u\ne v$.
No removable boxes in opposite colors have equal
shifted content by E12. Use $c(x)$ for this
content. Fix a two-box difference $R/R_0$ and
a removable $y$ of $S$. In (44) take the last
three letters, and take $A$ to project to
$(R_0,S-y)$ on the signed prefix of length
$n-3$. Use the **full** signed prefix as allowed
in E12. Divide traces by the dimension of that
prefix type. Denote by $\sigma$ the value $1,-1,0$
according as the two first-color boxes are
horizontal, vertical or in distinct rows and
columns. The last three boxes over this prefix
are exactly these two boxes and $y$, in all
orders compatible with their shapes.

For interchange of positions $n-2,n-1$ the
trace is $v\sigma$. Indeed it is in the prefix
of length $n-1$. If the last color is the second,
E8 gives $\sigma$ with coefficient $v$. Otherwise
the interchanged colors differ and the interchange
has zero trace.

For interchange of $n-1,n$ group by the ordered
prefix shape through $n-2$. These projections
commute with the interchange, and the earlier
projection to the specified shape through $n-3$
commutes with them and with that interchange.
On the two-copy spaces one may therefore compress
as in E8. With $y$ in position $n-2$ one gets
$u\sigma$, including zero by (45) in the two-order
case. Otherwise one first-color box $x$ is in
the last pair and must have been removable in
$R$. Conversely each removable box of $R$
in this difference gives one such pair of
orders. The two diagonal weights are $u,v$
with a possible off-diagonal only towards
the box of higher shifted content by E10
and E12. Its contribution by (45) is
$(u-v)\operatorname{sgn}(c(x)-c(y))$.
There is no missing path factor here. The shape
after the first of the three additions fixes
that addition, and on the last two positions
one gets either one path or the indicated two.
Equality of the two transposition traces gives
$$
            \sum_{\substack{x\in R/R_0\\x\ {\rm removable\ in}\ R}}
                   \operatorname{sgn}(c(x)-c(y))=-\sigma .    \tag{49}
$$
The same assertion holds after interchanging
the colors, with the original shifts attached
to their respective colors.

In particular the contents of **any two**
removable boxes in one color strictly straddle
every removable content of the other. A horizontal
terminal deletion of two boxes requires its
removable corner to be below every opposite
content in numerical value. A vertical one
requires it to be above every opposite content.
These assertions use all three cases of (49).
Thus there are at most two corners per color.
Indeed three different numbers cannot straddle
one fixed number in every pair. If one color has
two corners the other has just one by the mutual
straddling requirement. That other shape must be
one box. A one-corner diagram is a rectangle,
and any horizontal or vertical terminal pair
there would contradict straddling by the first
shape.

If both colors have one corner, a rectangle
admitting both directions of deletion is
impossible. The color with higher content has
to be a column, the lower one a row. For sizes
$l,h$ respectively the inequality becomes
$$
         1-l+\delta_{\rm high}>h-1+\delta_{\rm low},
$$
where the two shifts are $\delta,0$ in the
corresponding order. This is possible only
for two singletons with the higher shift one,
already a dihedral case.

It remains to have two corners in one shape
and a single box in the other. The top corner
cannot allow horizontal deletion and the lower
one cannot allow vertical deletion by (49).
Consequently the shape is $(m^h,m-1)$ with
$m\ge2,h\ge1$: the length difference must
be one, and only one row can have the smaller
length. Its two removable contents are two
apart, so the opposite singleton content must
be exactly between them. Thus
$$
            h=m+\delta_{\rm shape}-\delta_{\rm other}-1 .
$$
For B and C a two-corner $R$ would give $h=m$,
hence $R_2=m>S_1=1$. A two-corner $S$ would
give $h=m-2\ge1$, hence $S_1=m>R_1+1$.
Both contradict (42). For D it must be $R$
by sizes. Here $h=m-1$ so $m\ge3$ contradicts
$S_1\ge R_2-1$, leaving only $(21,1)$ in rank
four. That case is exactly the fork of E6.
This exhausts the alternatives and proves
$u=v$ whenever both are defined.

## E14. Returning to the specified edge class

All ordered deletions have the same value by
E12–E13, also when only one color is present.
For an equal D parent the common half-value
is half the actual common choice on the selected
parent. For an unequal D parent at least one
choice is unsplit. Indeed if a split child
occurs, the two sizes differ by one and the
larger shape lost a box to give the smaller.
The smaller size is positive in the ranks now
under consideration, and deleting from it gives
an unsplit child. Thus the common value is zero
or one. If a split pair of choices has this
mean, both choices equal it. This proves the
same all-or-none assertion as in B and C.
Every coordinate occurs in one prefix layer.
Taking $P$ for any nonempty component proves
that it is the entire left-label set of the
double cell. This closes the induction without
assuming the signed cell or tableau classification.

For an arbitrary product the simple generators,
lengths and Hecke multiplication separate over
the factors. The $C$ basis tensors by bar
triangularity, hence so does $c$ by duality.
Arrows, left cells and double cells consequently
give the individual moves and product classes.
Each allowed subdiagram is connected and acts
inside one factor. Use E4 for the dihedral factors
including $G_2$, E9 for the permutation factors,
and the induction above for all signed types.
The even group at two coordinates is the product
of the two orthogonal reflection lines and at
three has the three-node chain, by its simple
roots. The empty product has a single label.
These cases cover exactly the root systems in
C-4.18 by the finite diagram classification.

All operations used are available in both
directions as incidences by E4 and E6.
Thus reachability agrees with the iterated
unions starting with the singleton, including
isolated labels. E1 returns this equality to
the ambient left cells on $\Lambda$, which
proves C-4.18.
