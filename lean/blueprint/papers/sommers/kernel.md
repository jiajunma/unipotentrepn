# The canonical kernel in the three good-parity series

[Sommers, §5, Theorem 6](https://arxiv.org/pdf/math/0104162) · [#843](https://github.com/jiajunma/unipotentrepn/issues/843) · [#842](https://github.com/jiajunma/unipotentrepn/issues/842) · [A1–A4](degrees.md) · [G1–G5](restriction.md) · [P1–P6](split.md)

We start with the definition by Springer representations. The
quotient of $A_x$ is by the intersection of the kernels of the
characters $\chi$ such that
$$
           E_{x,\chi}\ne0,\qquad
              a_{\rm L}(E_{x,\chi})=a_{\rm L}(E_{x,1}).       \tag{13}
$$
Here $E_{x,\chi}$ is the space of G1. The test is equality of
orders of generic degrees. It is important to compute the order
also on the nontrivial characters. We use a padded version of
the symbols of [Shoji, §§3.3–3.8](https://arxiv.org/abs/math/0611415)
and prove the ordinary correspondence used here by restriction.

## K1. Encoding a partition and a full character

Continue with arbitrary admissible partitions as in G2–G5,
using the full stabilizer character $\xi$. Set $e=0$ in C
and $e=1$ in orthogonal type. Set $\theta=1$ in B,C and
$\theta=0$ in D. List all lengths in **increasing** order,
with initial zeros so there are $M=2m+\theta$ entries.
Use at least one initial zero in C. In orthogonal type
the number of added zeros is even since the number of
odd parts has the parity of the dimension and even lengths
occur in pairs. Take enough padding to keep $M$ fixed
in restriction. Number positions $i$ from zero.

* Each good length $2c+e$ at $i$ gives the single entry
  $\nu_i=c+i$. Start in color $A$ for even $i$ and $B$
  for odd $i$. Swap the color at all occurrences of this
  length when its character bit is one. In C the zeros
  have fixed bit zero.
* A bad length $2c-1+e$ occurs an even number of times.
  Pair consecutive copies starting with the first.
  A pair at $i,i+1$ gives two entries $c+i$, one of
  each color. This includes the added orthogonal zeros.

The list of values is weakly increasing. Equalities
occur just within the double entries. The successive
single entries of one length are consecutive integers,
with alternating colors. Between different lengths the
gap is at least two. Indeed for a single followed by a
double the new $c$ is at least the old one plus one,
and for a double followed by a single the starting
position advances by two and $c$ cannot decrease.
The other cases follow with the same bounds. Therefore
each color has gaps at least two. In C the first
$B$-entry is at least one because the first position
is a fixed zero of color $A$.

Call the lists balanced if they have $m+\theta$ entries
of color $A$ and $m$ of color $B$. When balanced, put
$$
 R_j=\nu^A_j-2j,\qquad S_j=\nu^B_j-2j-(1-e),                 \tag{14}
$$
where the superscript lists only that color, in ascending
order, with $j$ starting at zero **within** the color.
These are nonnegative, weakly increasing lists. They
are the row lengths of a bipartition of $n$. Indeed
$$
     \sum_i\nu_i=(\dim V-eM)/2+M(M-1)/2
$$
by adding the contributions, grouping each bad pair.
Subtracting $(m+\theta)(m+\theta-1)+m(m-1)+(1-e)m$
gives $n$ in the three cases
$(e,\theta,\dim V)=(0,1,2n),(1,1,2n+1),(1,0,2n)$.
Adding two initial zeros places one new entry first
in each color and increases the old values by two.
Thus the balance condition is unchanged and (14)
just adds zero rows. The encoding of balanced data
is injective. At a common padding recover the two
lists by adding back the offsets. Sort their union,
read off doubles and singles and recover $c$ by
the starting position of each. On every positive
good length the color determines the original bit.

## K2. Matching all one-box steps

The restriction choices in G3–G5 preserve both
color counts. More precisely each one decreases
one entry of one color by one, preserving all
gap and lower bounds. Conversely every such legal
decrease is obtained once. In the balanced case
these are exactly corner removals in (14), since
a decrease must respect nonnegativity and weak
increase. We verify the statement before any
assumption of balance.

For a positive good length $d=2c+e$ first consider
its initial entry $a=c+i$. If $d-1$ is present,
the final double of that length has value $a-2$
in both colors. Neither color could be lowered
at $a$. If $d=1$ in orthogonal type, the same
obstruction comes from padded zeros, or the entry
is zero at the beginning. Otherwise, in the
absence of $d-1$, the only possible obstruction
from earlier values is a final $d-2$ single at
$a-2$ in the same color. This is precisely the
condition that the two bits differ, since the
positions are consecutive. For $d=2$ in C the
earlier zero is present with fixed bit, giving
the required zero-bit condition. When there is
neither adjacent length the earlier gap is at
least three by K1. The new value satisfies the
first-entry bound, since in C a positive length
starts after the fixed zero, and in orthogonal
type $d\ge3$ in this case. Thus a legal decrease
performs exactly I of G3, merging into the
$d-2$ run when present and keeping the bit.

The second copy of a good length gives $a+1$
in the opposite color. Its decrease to $a$
makes a double at $i,i+1$, exactly II of G3.
The previous value of that color before the
run is at most $a-2$. The decrease respects
the initial bound and works also when the
orthogonal pair of ones becomes a pair of zeros.
The remaining $d$ entries keep their values and
colors, since the two new entries still occupy
two positions. No later single in the run can
decrease because two positions earlier there
is a value smaller by two in the same color.
The pinned C zeros cannot decrease, by their
lower bounds and spacing.

For a bad length $d=2c-1+e>0$, the first double
$a,a$ at $i,i+1$ can become $a-1,a$ by decreasing
one of the colors. These are exactly the single
values for two copies of $d-1$. If that good
length already occurs, its last value is $a-2$,
so the lower of the new entries must have the
opposite color. This forces exactly the old bit,
including the pinned C zero when $d=1$. If the
good length is absent the previous gap is at
least three, and either choice works. Here $c\ge1$
and in C the positive double starts after at least
one zero, so the lower bounds hold. This gives
precisely the two possible new bits of G5 in the
free case. All later doubles of the length have
a preceding double at gap two, so cannot decrease.
Padded orthogonal zero pairs are blocked either
at zero or by that same gap. Bad pairs added to
a run in the preceding paragraph are appended
after an even number of copies, so no other
pairing is changed.

These cases exhaust single and double entries,
include all the agreement conditions of G5 and
distinguish a choice of the lowered color when
two are possible. They prove the assertion.

## K3. Identification of the ordinary Springer types

We prove by induction that $U_{x,\xi}$ of G2 is
nonzero exactly for balanced data, and then its
ordered row partitions are exactly (14). In rank
zero the empty flag gives the unit. In odd
orthogonal dimension one the group of the one
line acts trivially, and only the trivial bit
at length one gives balance. In the zero spaces
there are no bits. These agree with K1.

At positive rank restriction to the previous signed
group detects nonzero representations, since it
keeps the vector space. G3–G5 and K2 send unbalanced
data only to unbalanced data. Thus that space is zero
by induction. For balanced data the proposed size
$n$ pair has a corner. The same calculation and
A1 show the restriction is nonzero and has exactly
the list of immediate predecessors of that pair,
each once. By G1–G2 the full representation is
simple.

We detail when the predecessors determine the
pair. With at least two different predecessors,
their componentwise union recovers the pair, since
no box is lost in both distinct removals. With
a single predecessor there is a rectangle in one
color only. If both sides exceed one, deleting
its last corner leaves both original width and
height and a nonrectangular shape, so determines
it. A row or column leaves a row or column, and
these are distinct if at least two boxes remain.
The only ambiguities are therefore the two colors
at size one and row versus column in a fixed color
at size two.

To settle all of them use the following identifications
at the two extremal orbits. In B,C the regular partition
is the single full row. In D of positive rank take
$(2n-1,1)$. These are regular by (11), which gives
flag dimension zero and hence dense orbit by O2–O4.
With trivial character (14) gives the row of size $n$
in $A$ in B,C and in $B$ in D. Indeed in B the last
entry increases by $n$ from its padded base value.
In C use two initial zeros before the full row.
In D the two entries for the displayed lengths
are $0,n$. At the zero orbit (14) gives a column of
size $n$ in $B$ in all three series. In orthogonal
type the unshifted values are the successive indices,
so the $A$ rows have length zero and the $B$ rows
length one. In C the first zero is followed by
doubles $2,2,4,4,\ldots,2n,2n$ giving the same result.

On the ordinary Borel variety these are exactly
the trivial and sign actions by S11. For the signed
group, the trivial type is a row in the first
color and determinant is a column in the second
color by B2–B3. For D, on the trivial full character
the extra generator $-\iota$ acts by $-1$ at
both orbits, since the sum of all top components
spans the invariant line. Thus the row and column
are in the second color as computed. The other
extension by determinant gives the opposite color
by G2, also obtained by flipping every single
entry in (14). This works even when the two
orbits coincide in dimension two.

In B,C these computations fix the two types
at size one. At size two they fix one member
of each ambiguous pair of shapes, and the
other cannot be assigned that type by G1.
Indeed in B the character on the full group
is uniquely determined by its restriction and
triviality on the scalar $-1$. In D they fix
both colors of all the ambiguous shapes. The
injectivity of K1 ensures that each prescribed
extremal shape refers to its actual input. This
settles the classification of the ambiguities and
proves the induction for all $n$. Passing to
the original special orthogonal action uses
G2, and the weights of both possible halves
agree by A2.

## K4. Equality of orders on a good partition

Now return to good parity. In orthogonal type use
the actual positive lengths without initial zeros.
In C retain the initial zeros in K1. Thus all
entries are singles. In particular $\nu_i$ increases
by at least one at each step, independently of the
chosen character. The trivial character is balanced.
For a balanced input the entries of (9) in the
original order are
$$
       z_i=\nu_i-j_i-(1-e)\mathbf1_{\{B\}}(i)
$$
where $j_i$ counts earlier positions of the same
color. For any prefix of length $l$ with $a$ entries
of color $A$ and $b$ of color $B$ this gives
$$
         \sum_{i<l} z_i=\sum_{i<l}\nu_i-
                   \binom a2-\binom b2-(1-e)b .              \tag{15}
$$
For fixed $l=a+b$ the expression subtracted is
minimal at the following differences $a-b$.
In orthogonal type they are zero for even $l$
and $\pm1$ for odd $l$. In C they are one for
odd $l$ and zero or two for even $l$. Indeed,
up to an additive constant, four times the
subtracted expression is $(a-b-(1-e))^2$.
These bounds are attained simultaneously by
the original alternating colors.

On those original colors $z$ is weakly increasing.
In orthogonal type the subtractions from $\nu$
are $0,0,1,1,2,2,\ldots$, truncated at $M$.
In C they are $0,1,1,2,2,3,3,\ldots$.
For any other balanced choice, sorting $z$ into
increasing order can only decrease each prefix
sum. For a sorted list the sum of all proper
nonempty prefixes equals the sum of pairwise
minima, since entry $i$ is used once for each
later entry. Comparing (15) with the original
colors therefore gives
$$
                a_{\rm L}(E_{x,\chi})\le a_{\rm L}(E_{x,1})
$$
for the nonzero types, using K3 and A4 and
the common empty term. For D the order is
unchanged on switching the two colors. Equality
requires optimality in (15) for every prefix,
since every loss is nonnegative. At the full
prefix this is automatic by balance.

In orthogonal type optimality forces one of each
color on every pair of positions
$(0,1),(2,3),\ldots$, by subtracting the consecutive
even-prefix counts. Any last unpaired position must be
$A$ by balance in B. In C optimality forces the
first entry to be $A$ and one of each color on
$(1,2),(3,4),\ldots$ by the odd-prefix counts.
Conversely these conditions give the required
counts and exactly the same subtractions from $\nu$
at every position as in the original colors. Indeed
the two entries of each indicated pair receive the
same subtraction in either order. Hence there is
no sorting loss and equality holds. This proves
(13) exactly, including nonoccurrence via balance.

## K5. The intersection of the actual kernels

For a positive length $d$ write $h_d$ for the number
of lengths at least $d$, with multiplicities. On the
component group in P2 define the prefix characters
$$
               p_d(X)=(-1)^{\#\{l\in X:l\ge d\}} .
$$
Call $d$ selected when $h_d$ is odd in B or even
in C,D. We claim that the characters in (13) are
exactly the span, under multiplication, of the
$p_d$ for selected $d$.

On the full group the character bits are constant
on each run of equal lengths. By K4 they must also
agree across the two positions in each indicated
pair, since the original colors there are opposite.
A change at the beginning of a run of length value
$d$ occurs after $M-h_d$ positions. In orthogonal
type the change is therefore permitted only at
an even cut, precisely the selected heights since
$M$ has the dimension parity. In C the cut must
be odd, again precisely the selected heights since
$M$ is odd. In C the preceding zero block has bit
zero. In D start with implicit bit zero before
the first position. The initial cut in D is even.
In B the first cut is also even, and the very
last unpaired position has to have bit zero.
These are all the constraints, by the converse
of K4. A change at such a cut multiplies the
character by $p_d$, since it affects exactly
the subsequent positive lengths. This proves
one inclusion, including a possible change on
the first positive row.

For the reverse inclusion take any product of
these prefixes. In C and D the resulting bits
give the required pairs directly, with the
pinned zero in C. In B, if the last bit is one,
add the determinant bit at every positive length.
This preserves all the pair conditions and makes
the last bit zero. The determinant character
restricts trivially on the even subsets of P2.
Thus the same character of the actual group
has a balanced representative passing K4, and
by G2–K3 it occurs. This handles the fact that
individual sign changes in orthogonal type need
not belong to the special orthogonal group.
The trivial component group and the empty
list are included. On the scalar $-1$ in C,D
the selected exponents are $h_d\bmod 2=0$ by
P2. In B this scalar is outside the special
orthogonal group. In the torus case every
scalar in the center acts trivially on flags.
In particular the construction requires no
passage to adjoint components.

Finally the intersection of the kernels of this
span consists exactly of subsets $X$ for which
every selected prefix is even. The column proof
[SommersPrefixDefect](../../../../sheaf/dag/nodes/SommersPrefixDefect.json)
uses P6 and gives
$$
  2(\widetilde b_X-\widetilde b_\varnothing)=
  \#\{j:\text{height of column }j\text{ has the tested
       parity and }\#\{l\in X:l\ge j\}\text{ is odd}\}.
$$
For each distinct positive length $d$ the columns
strictly after the next smaller length, or zero if
absent, through $d$ form a nonempty interval of
height $h_d$. The marked count on this interval
is precisely the exponent of $p_d$. The displayed
integer vanishes exactly on the computed intersection.
By the definition (13) this proves the kernel
criterion for the actual groups. The same argument
shows the value is constant on every coset of the
kernel, since each selected prefix is constant
there.
