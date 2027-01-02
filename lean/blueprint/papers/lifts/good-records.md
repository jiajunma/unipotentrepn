# Good records for a single group in Table 2.1

[A-2.1](../THEOREM21.md) · [The two cuts](../../src/chapters/written_tailtests.tex) · [The painted step](doubled-pairs.md) · [#368](https://github.com/jiajunma/unipotentrepn/issues/368) · [#447](https://github.com/jiajunma/unipotentrepn/issues/447) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I88. Data for the recursion

Use positive dual rows in decreasing order, with zero
padding only for tests. In $B,M$ the good rows are even.
In $C,D,C^*,D^*$ they are odd. Use the prescribed
total and sector. In ordinary type a record retains
the sequence of smaller signatures and bits in
(PT1)–(PT2). Here is the full convention.

* Empty $M,D$ have their unique lines, genuine for $M$.
  On empty $D$ both tests $t_+,t_-$ are zero. Empty $B$
  has the two ordered signatures with the lines of I87
  before a final twist. Regard $\epsilon=1$ there.
  With one positive row of $B$, start at empty $M$,
  use $\epsilon=1$ and also allow $\epsilon=0$ if
  $P,Q>0$. In both of these $B$ rules put $t_+=[P>0]$
  and $t_-=[\epsilon=0]$.
* A nonempty $C,M$ record takes an inner orthogonal
  record for its tail. For first two rows $x>y$ the
  input determinant bit $\delta$ is free except over
  empty $D$, where it is zero. At $x=y>0$ require
  $t_+=1$ and put $\delta=0$.
* In $B,D$ with at least two rows take a symplectic
  or metaplectic record for the tail of size $2m$
  with inner orthogonal precursor $\rho$ at $(u,v)$.
  For rows $x,y,z$ use
  $a=P-2m+v,\ b=Q-2m+u$ and
  $\beta=[y=z>0\text{ and }t_-(\rho)=0]$.
  Require $a\ge0,b\ge\beta$. Allow $\epsilon=1$
  throughout this region, and $\epsilon=0$ if
  $a>0,b>\beta$. Put $t_+=[a>0]$, $t_-=[\epsilon=0]$.
* The bit $\epsilon$ is the post-twist by the negative
  block determinant to that power. A complete ordinary
  orthogonal record has an extra total determinant bit
  $e$, free except at empty $D$, where it is zero.
  An inner record has $e=0$. Unspecified twists are trivial.

In starred type use a signed top diagram at the given
signature, with the bottom sign convention of [D1](../ac/signed.md).
Shorten every chain by one until reaching the seed.
Use no determinant bits. All these sets are finite
since a positive list shortens, every signature is
size bounded and each step has finitely many bits.

## I89. Descent and the actual twists for a record

Every deletion in I88 has the sizes and the good
moment descent needed in I87. To see this, let $x,y$
be the first two rows of the current list, $p,q$
the first two columns of its half-neutral orbit
and $d=n-N+p$. Use [H2](../ac/histories.md) with
the listed size shifts. For an orthogonal target
$p=x+1$, $d=0$ and $q\le y$ if $y>0$, with $q=0$
if $y=0$. Indeed the next two rows are kept when
equal and otherwise the greater is reduced by one.
Thus $p>q$. For an alternating target with $x>y$
the first column is $x-1$, $d=0$, and the next
column is $y+1$ when $y>0$. For $y=0$ it is one
in $M$ and absent in $C,C^*$, allowing $p=0$ at
$x=1$. For $x=y>0$ the two columns are $x,x$
with $d=1$. In all cases deleting $p$ and adding
$d$ to the next column recovers the smaller shape.
A tie of such a designated pair in starred type
is excluded already by D1, since the two
unchanged odd columns would contradict even
multiplicities. The designated pairs remain
the same after removing a leading orthogonal
row. Removing a leading alternating row leaves
its partner unpaired at the start. For $B,D$ at depth at least
two the sizes also give $2m-u-v=y-1$ and
$a+b=x-y+2$. These identities include a zero
middle size.

On a full real orthogonal group extend each compact
block determinant by the corresponding component
character. This is multiplicative since the compact
inclusion induces an isomorphism on components by
polar contraction. The identity groups of the
definite special orthogonal blocks are connected
by plane rotations, also with the trivial convention
in dimension at most one. Thus these characters
have zero differential. In the conjugate pairing
use the inverse character. The estimates, invariant
positive form and simplicity are preserved. Keeping
the same filtration tensors the symbol and every
layer by the compact character. In particular no
infinitesimal character or covering action is changed. Use the actual
vacuum and the genuine normalization **before**
reading the signs by [M3–4](../ac/marks.md).

## I90. The starred construction without a count

For $C^*,D^*$ each length multiplicity of a signed
diagram is even by D1, so every column is even.
Pair the dual rows from the start for $C^*$ and
after the first for $D^*$. Any positive equal
pair produces two odd columns by H2. There is
then no signed point on the top. Otherwise all
columns are even. Indeed the initial orthogonal
column is $x+1$, a strict pair gives $x-1,y+1$
and a remaining singleton gives $x-1$. The same
test holds on each successive list since the
starting position for the pairs alternates.

Take any signed top point. Retain the bottom signs
and reduce every positive chain length by one,
discarding the one-chains. In $C^*$ the even-count
condition on each sign at odd lengths becomes
the even-count condition at even lengths in $D^*$.
The equal-count condition also changes to the
required opposite parity. The reverse change
works for a step starting at $D^*$. Thus the tail
is an actual smaller signed diagram and has the
required size by H2. In the other direction use
this smaller point and the indicated target
signature. The complementary dimension is zero
by H2. No chain is cut. M3 determines the new
one-chains by subtracting the enlarged tail
signature from the prescribed signature. This
restores exactly the original two counts. The
kernel test for a zero complement in M4 keeps
the input line, and there is no orthogonal
primitive factor carrying a sign. This gives
one predicted orbit with coefficient one at
that signature for this input. At the empty
space use its scalar line, including the finite
projection for $C^*$ with list $[1]$. This proves
the survival required in I87 at every starred
record. Different records have different top
orbits at the fixed signature.

## I91. Boundary of a starred signed top

Let $F$ be any signed top in I90 for the given
list. Every orbit in $\overline F\setminus F$
has codimension at least three in $\overline F$.
In particular the [two denominators](open-fibre.md)
can be used at this orbit.

Write $c_i$ for the columns on $F$, $c'_i$ on the
boundary, with trailing zeros. Put $\varepsilon=1$
in orthogonal type and $-1$ in alternating type and
$$
 a_i=c_i-c_{i+1},\qquad b_i=-\varepsilon(-1)^{i+1},
 \qquad w_i=\sum_{j\le i}(c'_j-c_j),\qquad w_0=0 .
$$
Here $w_i$ is the rank loss of the $i$th power.
It is nonnegative by the minors, even by D1 and
zero if $c_{i+1}=0$. At least one loss is positive.
Indeed at fixed shape the ranks of each power on
the two grades can only drop and their sum is fixed.
Their differences at successive powers determine
the graded chain counts of D1. A specialization
of unchanged shape would be in $F$.

Whenever $w_i>0$ we have $a_i+b_i\ge1$. For
$b_i=1$ this follows from the order of the columns.
For $b_i=-1$ the gap in question follows the first
orthogonal column or the end of a designated pair
in I90. The left column is a dual entry increased
by one. Its positive successor is the next entry
decreased by one, so the gap is at least two.

For clarity, the commuting endomorphisms have
dimension $\sum c_i^2$ by summing $\min(d,d')$
on pairs of chain lengths. The adjoint exchanges
unequal lengths. On a fixed length $d$, on the
power $j=0,\ldots,d-1$ of the chain operator it
is $(-1)^j$ times the primitive adjoint. This
last adjoint has trace $\varepsilon(-1)^{d-1}a_d$,
by exchanging the two tensor factors via the
primitive form. Taking the negative eigenspace
gives the isometry centralizer dimension
$(\sum c_i^2-\varepsilon\sum_{i\ {\rm odd}}a_i)/2$.
Subtracting the two ambient orbit dimensions and
using $c'_i-c_i=w_i-w_{i-1}$ gives the loss
$$
   \sum_i w_i(a_i+b_i)
       +\frac12\sum_i(w_i-w_{i-1})^2\ \ge\ 2+4 .
$$
Indeed a positive even loss contributes at least
two to the first sum, and the sequence must rise
from and return to zero. Compact-complex orbit
dimensions are half the ambient dimensions by
the trace transpose argument in I42. Finiteness
in D1 now proves the assertion for the boundary.

## I92. Every starred competitor has the constructed line

Fix a starred group with its ordered signature and
good list. Take any nonzero simple pair $X$ in the
specified packet. By [the stable PBW computation](../ac/single-reduction.md)
and [I40](packet-growth.md) its symbol meets a
signed top $F$. Thus if there is none the packet is
empty. For this $F$, I90 and [I87](doubled-pairs.md)
supply a positive simple pair $Y$ in the same
packet with nonzero coefficient on $F$. Both are
killed by the same stable ideal. We prove $X\simeq Y$
on the given full compact group.

The stable PBW computation gives the reduced
ambient equations locally at every top point.
Thus [I42](open-fibre.md) applies for **every**
good filtration, also on a direct sum. Its formula
for a compact stabilizer letter $A$ depends only
on the ideal and the point. In particular the
scalar differential on two nonzero fibres agrees
by applying the formula to their direct sum.

The compact-complex stabilizer $K_e$ of $e\in F$
is connected. In the chain basis of D1 grade the
$j$th position from the generator of a length $d$
chain by $2j-d+1$, $0\le j<d$. Commuting maps
from length $d$ to $d'$ send the generator to
positions $k\ge\max(0,d'-d)$, of weight difference
$2k+d-d'\ge |d-d'|$. The part of weight zero is
exactly the primitive action and has a section
acting on every position. By D1 its factors are
general linear on a pair of dual sign spaces and
symplectic on each independently paired sign space.
These are connected by elementary elimination and
the transvections of [M1](../ac/marks.md).
In the kernel the difference from the identity
strictly increases weights. The finite polynomial
$\exp(t\log g)$ for a kernel element $g$ satisfies
the stabilizer and kernel equations at all
nonnegative integers, hence everywhere. It joins
$g$ to the identity. Thus the action on the whole
fibre is scalar with the same character on $X,Y$.
Indeed the common differential kills the action
on the space of maps between any two such fibres,
including the endomorphisms. Translation gives
zero derivative throughout a connected group.

Let $b(t)$ act by $t^{2j-d+1}$ on the chain
positions. The weights on paired positions add
to zero and the grading is preserved, so this
lies in the compact-complex group and sends $e$
to $t^2e$ by conjugation. With $s^i$ on symbol
degree $i$ and $s^{-1}$ on points, the extended
stabilizer is generated by $K_e$ and $(b(t),t^2)$
since complex squares are surjective. Split into
weights of this torus by taking Laurent coefficients.
As $K_e$ acts by scalars every homogeneous line
inclusion splits, and so does each line quotient.
Two extended lines have ratio $t^l$ here, trivial
at $t=-1$ because the second coordinate is then
one. Thus $l$ is even and their ratio is the
integer shift $s^{l/2}$. The same argument uses
$b=1$ when $e=0$. The transporter rule of
[B3](../ac/cycles.md) gives these splittings and
shift identifications on the orbit.

The signed tops are finite, disjoint and open in
the allowed bound by D1, stable under dilation by
$b(t)$. Apply I91 and [I45–47](open-fibre.md)
first to each simple and then to their direct sum
after adjusting one grading. The line quotient
forces each fibre to be a line, with no other top.
Lifting the diagonal gives the claimed isomorphism.
In particular every member has a positive form
and different signed tops give different pairs.
This includes the zero orbit and uses no total
packet count or choice of a half-trace square root.
