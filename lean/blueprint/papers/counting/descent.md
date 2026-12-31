# Undoing the first two painted steps

[Counting v4, §10](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=64) · [Construction, §§3 and 11](https://doi.org/10.1090/jams/1082) · [Counting corrections](../../../../papers/BMSZ_JEMS_correction.tex#L485) · [A01](../../../../papers/BMSZ_JAMS_correction.tex#L67) · [#784](https://github.com/jiajunma/unipotentrepn/issues/784) · [#695](https://github.com/jiajunma/unipotentrepn/issues/695)

We use the order $\bullet<s<r<c<d$, the good alphabets of (2.17)
and the heights of [I3](labels.md). Rows and columns start at one.
A low letter means a dot or $s$. Throughout, $x,y,z$ are the first
three dual rows, padded by zero. After deleting a dual row turn a
surviving selected position $(i,i+1)$ into $(i-1,i)$ and discard a
position starting at one. This is a bijection of the remaining
designated positions, preserving the two entries and their difference.
An empty $D,D^*$ has formal successor $[1]$ and no selection.
In Construction every painting is on the **unselected** shapes.
Its separate selection is transported by this same index shift.

## G1. Naive deletion and the two changes

In each of the six alphabets exactly one side allows $s$. Delete its
first column. The other side stays in place. For the higher letters $r,c,d$ copy the entries without
changing them. If the old row had $m$ dots per side and $n$ letters
$s$, the low lengths on the shortened and stationary sides now are
$(m+n-1)_+$ and $m$, with $n=0,1$. The former side now forbids
$s$, so these lengths force precisely $(m+n-1)_+$ common dots and
$m-(m+n-1)_+\in\{0,1\}$ copies of $s$ on the latter. Each low
length decreases weakly down the rows, as do the lengths through
any higher letter. Thus all prefix sets are Young diagrams. The
retained letters satisfy the individual strip tests by deletion.
This proves existence and uniqueness on arbitrary allowable shapes.
On deleting the left column of $M$, use label $B^-$ exactly when
it contained $c$. Both $B$ labels have successor $M$.

For the special shapes substitute the ordered half-rows of I3.
The deleted first column is the slot of the deleted dual row,
with the offset one on left odd slots unchanged. The other slots
become exactly those for the next type, also when the last row of
length one contributes no box. This remains true with later choices
retained, as long as a chosen first pair in $C,M$ is undone before
deletion.

In $B^+$ let $h=y/2>0$ and suppose the first right letter in row
$h$ is $r$ or $d$. The first left letter there is $c$ by dot matching.
The rest of that left row contains only $c$ and every row above in
that first column is dotted. After naive deletion its bottom $c$
can therefore become $s$. There is no competing $s$, the row stays
ordered and every entry above in the new column is at most $s$.
In $D$ at $y=z>0$ put $h=(y+1)/2$. Suppose the two first left entries
at row $h$ are $r,c$. The $c$ becomes the new bottom of column one.
No $r$ remains in its row, and all entries above it in the column
are at most $r$ since $c$ cannot repeat. Changing that cell to $r$
therefore works even for the hypotheses of Lemma 3.12 alone.
Both recolorings are unique because every other cell is prescribed.
For the **choice** to make the $D$ change require every entry of the
first left column from row $h$ down to be $r$ or $d$. The first must
then be $r$ by comparison with its right neighbor. This is the
interval rule of A01. It will permit adding one $c$ to the tail.

## G2. The first exchange

At a selected first pair undo the map $T$ of 10.3, before reading
any label. In $M$ the low dot heights coincide and the two first
columns are exchanged by renaming $s,r$ and $c,d$ in their
respective alphabets. This is precisely [U7](paintings.md).

For $C$ the two heights before selection are $Y+1,X$, with $X>Y$.
Use [U8](paintings.md) with $a$ the dot count and $b,c$ the heights
through $r,c$ in the first left column. When $a\le Y$ the column
ends in a non-dot. Its terminal string of complex letters is empty,
$c$, $d$ or $cd$. Adding $X-Y$ to $b,c$ inserts that many $r$'s
immediately before this string, exactly case (a) of the forward
rule, including when the last old letter was $r$. The right first
column is truncated to $Y$. If $a=Y+1$, the test $d=Y+1$ in U8
for the second left height through $r$ says that the cell in that
row exists and is $r$, since its dot height is at most $Y$.
The two exceptional outputs have respectively a last $d$ with
this neighbor changed to $c$, or a terminal $cd$ with the
neighbor unchanged. Both have $Y$ dots. These are exactly case
(b). In the inverse, a penultimate $c$ and no $r$ at row $Y$
(including $Y=0$) detect the latter exceptional image. In the
remaining case with penultimate $r$, a final $d$ and neighbor
$c$ at row $Y+1$ detect the former. These are the two failures
of ordinary subtraction in U8. Thus U8 proves bijectivity of
the specified map in both directions with all later choices
unchanged. For $M$ an empty smaller column is allowed. For $C$
the right height after selection can be zero.

## G3. Restoring a symplectic first row

First assume a nonempty input, after undoing any first exchange.
For $C$ the successor is $D$. In a successor row write $m$ for
the common dot count and $n$ for the number of $s$ on the left.
Restore the left low letters as dots. Prepend a right column of
height $w=(x-1)/2$ and fill the right side with $m+n$ dots and
then $[i\le w]-n$ letters $s$ in row $i$. This is forced by
G1. The right shape is a partition and the new dot partition is the
old left low partition. The only possible failure is $n=1$ below
row $w$. The first left height is $(y+1)/2$ for $y>0$ and zero
otherwise. Thus failure occurs just at $x=y>0$ with bottom first
left letter $s$ in the successor. The new right side has no other
letters. All higher tests on the left are unchanged.

For $M$ the successor is $B^\pm$. Let $m,n$ count dots and right
$s$ in a successor row. Restore the right low letters as dots and
prepend a left column of height $w=x/2$ with a $c$ at row $w$
precisely for $B^-$. Denote that single exception by $\eta_i=1$
and put $\eta_i=0$ elsewhere. The left low length is now
$m+[i\le w]-\eta_i$. Fill it with $m+n$ dots and the remaining
zero or one $s$. The old $c$'s stay in their shifted columns.
At row $w$ with $\eta_w=1$ the entire row must be $c$, so the
test there is $m+n=0$. Conversely this suffices. The low lengths
form a partition since the last row has no low cells in that
exception and the other rows just add a first cell. The dot
partition is the old right low partition. All remaining tests
are preserved. The successor right height is $y/2\le w$.
Thus the only obstruction is $x=y>0$ with label $B^-$ and
a bottom right dot or $s$. At empty $M$ the unique painting
has successor the empty $B^+$, by the deleted-column test.
In each case apply $T$ of G2 to the unique restoration if
the first pair was selected.

The excluded condition in either positive tie says exactly that
the successor tail ends in $s$. Indeed for a nonempty $D$ the
last first-column letter is $s$ precisely when all excess letters
are $s$, and a replacement of $r$ by $c$ never changes that
test. In $B$ the tail rule in G5 adds $s$ for the negative label
at a low boundary, $c$ for the positive one. Consequently a tail
entirely of $s$ is equivalent to a negative label and a low
bottom right letter, with a virtual dot on the empty input.
These tests use the unselected cut heights even on selected
shapes. They also follow directly from the tail definitions
in G4 and G5 since entries below each cut contain no dots.

## G4. Two deletions in D

Assume $y>0$, put $J=(y-1)/2$ and $L=(x+1)/2$ and first suppose
$(2,3)$ unselected. Leave all later choices in place. In the first
left column take the excess below $J$ dots. In the exceptional
case of G1 replace its first $r$ by $c$, then sort. Write $t$ for
this column. It has $k=L-J$ letters, no dots and at most one each
of $c,d$, the former by the interval test. Let $\rho$ be the
double descent. Its right diagram is the old dotted one shifted
one column. In the left diagram, every higher letter of the shifted
columns is retained except the possible change from $c$ to $r$.
This follows from G1 at each deletion. The right lengths fix all
dots and hence every remaining $s$. Thus the old shifted painting
returns exactly, up to that change. The first $J$ paired dots give
$(2J,2J)$ and the two opposite changes have weights $(1,-1)$ and
$(-1,1)$. Hence
$$
 \operatorname{Sign}(\tau)=(y-1,y-1)+
            \operatorname{Sign}(\rho)+\operatorname{Sign}(t).
 \tag{G4}
$$

In the strict case $y>z$ the first left height in $\rho$ is at
most $J$. Prepend $J$ dots and then $t$ on the left and $J$
dots on the right. Every overlapping row has a dot as its new
first cell. This is a valid inverse for every pair, including
an empty $\rho$.

At $y=z>0$ there is one more overlapping row, $J+1$ on the left,
outside the right diagram. Let $\alpha$ be its first letter in
$\rho$. It is one of $s,r,c,d$. Its last-tail class is $s$ if
$\alpha=s$, $d$ if $\alpha=d$, and $\{r,c\}$ otherwise. Indeed
$\alpha$ ends the excess and the sole possible replacement
exchanges one $r$ for a $c$ without a second $c$. The following
cases give precisely the inverse.

* At $\alpha=s$ no preceding letter is possible in that row.
* At $\alpha=d$ all remaining letters there are $d$, so prepend
  the unchanged excess for every $t$.
* At $\alpha=c$ a first $s$ or $c$ in the raw excess works.
  More generally whenever $t$ contains $s$ or $c$, prepend it
  unchanged. Its least letter is allowed and the correction
  cannot fire. Without either, a least $d$ violates order and
  a least $r$ forces the correction, so cannot give $\alpha=c$.
* At $\alpha=r$ a direct preimage must have a preceding $s$,
  and this works whenever $t$ contains $s$. Otherwise a change
  is necessary and requires a $c$ in $t$. Change it back to $r$,
  sort, and restore the inner $r$ to $c$. The inner column ends
  there and all letters above it were at most $r$. The rest of
  this row is $c,d$ since it followed $r$. Thus the new painting
  is valid and the entire excess consists of $r,d$ with first
  letter $r$, giving exactly the required change.

All reconstructions use the same dotted prefix as in the strict
case. No second inverse occurs, since a change leaves no $s$ in
$t$ and gives $\alpha=r$. This proves the image and both inverse
identities.

## G5. Two deletions in B

First suppose $y>0$ and $(2,3)$ unselected. Put $H=y/2$, $L=x/2$.
In the first left column there are $H$ cells and only a final $c$
can be undotted. The first $H-1$ right cells are therefore dots.
Let $w$ be the right boundary letter in row $H$. Take the right
excess below $H$ together with an extra letter $e$. For low $w$
take $e=c$ or $s$ according as the original label is positive or
negative. Otherwise take $e=w$. Sorting gives a legal column $t$
of length $L-H+1$, since only the extra letter can be $c$, and
any extra $d$ precludes another $d$.

The double descent $\rho$ retains the shifted two diagrams with
their paints. Indeed the higher letters except in the deleted
columns are unchanged, left $c$'s determine the dots and every
remaining right low cell is forced. The label of $\rho$ is positive
at $w=\bullet$, negative at $w=s$ and the original label at
$w=r,d$, exactly by the change in G1. Each left first-column
cell has weight $(1,1)$. With $v(+)=(1,0), v(-)=(0,1)$ and
$\omega$ the letter weight, the cases give
$$
 \omega(w)+v(\tau)=\omega(e)+v(\rho).
$$
Hence (G4) holds with $y-1=2H-1$.

To invert, take $e=c$ if present and otherwise the least letter
of $t$. For $e=c,s$ take the original label positive, negative
respectively, and use $w=\bullet,s$ for the positive, negative
label of $\rho$. At $e=r,d$ take $w=e$ and the original label
of $\rho$. In both cases the remaining sorted column is exactly
the right excess and is weakly above $w$ in layer order. Take a
left boundary dot exactly for $w=\bullet$ and $c$ otherwise.
All rows above use a paired dot. These choices are forced, since
an extra $s,r,d$ is a least letter and the right alphabet excludes
$c$.

For $y>z$ both diagrams of $\rho$ end above row $H$, so the
inverse always works. At $y=z>0$ write $\alpha$ for the first
right letter of $\rho$ in row $H$. It is the bottom of that
first column. At $\alpha=\bullet,s$ the new right neighbor to
its left must be a dot, by order and row uniqueness. This
requires the positive label of $\rho$ and an $s$ or $c$ in $t$.
At $\alpha=r$ the allowed preceding letters are precisely
$\bullet,s$, requiring $s$ or $c$ in $t$ for either label.
At $\alpha=d$ every $t$ works. These tests suffice also for
the left row. A dot on the right of $\rho$ requires a dot on
its left, already handled. In all other cases the old left row
has at most $c$'s. No other row overlaps the excess. By the
extra-letter definition the last-tail class of $\rho$ is $d$
at $\alpha=d$, $s$ exactly for a negative label with low $\alpha$,
and $\{r,c\}$ otherwise. This proves the same image condition
as G4.

When $y=0$ take a virtual boundary dot. Then the first column
on the right has length $x/2$, has no dots and is the entire
painting apart from the label. Add $c$ or $s$ for the label.
This gives precisely the columns containing $s$ or $c$ and
$$
 \operatorname{Sign}(t)=(P,Q+1),\qquad
 (P,Q)=\operatorname{Sign}(\tau).
$$
Indeed remove $c$ when present, otherwise one $s$, and restore
the corresponding label. The virtual second successor is the
empty $B^+$ for either label. This includes $x=0$.

## G6. Transporting the selected orthogonal step

Assume $(2,3)$ selected. Thus $y>z$ and the step after the
orthogonal step has selected first pair. Write $U$ for undoing
the orthogonal choice, $V$ for undoing that next choice by G2,
and $N_1,N_2$ for the two descents when these choices are
absent. The precise assertions to prove on the selected shapes are
$$
 D_1=V^{-1}N_1U,\qquad D_2=N_2V,\qquad
 D_2D_1=N_2N_1U.
$$
The second is the definition. We verify the first and that $U$
preserves both signature and the complete corrected tail. This
also proves existence of each selected preimage.

In $B$ use U7 at the first index. Its exchange fixes the right
heights through $s$, including in the first column, and fixes
the first right heights through $r,d$. From row $H=y/2$ down,
entries are therefore unchanged except possibly dot versus
$s$ at $H$. A dot there is impossible below $H$ since both
first left heights are at most $H$. Thus the whole tail, read
at $H$, is unchanged. The label is fixed. On naive deletion
the first common dot height becomes the old second right
height through $s$. The first left low height becomes the old
first dot height and the first right height through $r$ becomes
the old second right one. The exchange interchanges these
last two heights and the corresponding full heights, exactly
the first $M$ exchange. Other columns are unchanged. If the
boundary is high and the label positive, the unselected left
bottom $c$ changes to $s$ and this becomes precisely the
selected right bottom change $d$ to $r$ in §10.4(b).
This proves the identity also when $z=0$.

In $D$ put $X=(y-1)/2$, $Y=(z-1)/2$ so $X>Y\ge0$.
Use [U9](paintings.md) at the first index from selected to
unselected, including its correction. Denote the left heights
through $s,r,c$ in the first two columns by $(t,u,v),(a,b,e)$.
Here $t$ is a height, not the tail. The selected first right
height is $Y$ and the second left size is $X+1$. After naive
deletion the inner $C$ dot height is $a$ and the heights through
$r,c$ are $b,e$. Thus the inner variable in U9 is precisely
this painting. When $t\ge X$ the inner variable is unchanged
until applying $V$. When $t<X$, U9 forces
$t=b=X-1,e=X$. Row $X$ of the first left column is $r$ if
$u\ge X$, otherwise $c$ since $v\ge X$. Conversely a letter
$r,c$ there requires $t<X$. The correction sets $t=X$,
$u=\max(u,X)$ and replaces the inner final $cd$ by $rr,rc$
respectively. These two entries are exactly the prescribed
$r$ followed by the old letter at row $X$ in §10.4(b).
No other inner height changes before applying $V$. After the
exchange, deletion of the restored outer column yields this
inner painting acted on by $V$, proving the first identity.
All changes to the first column stop at $X$ and the tail cut
is at $X$, so the tail is identical. U7 and U9 already proved
the respective two-sided inverses and signature identities.
The two equations now imply the third, establishing G4 and
G5 also for the selected first position.

## G7. The two quaternionic columns

By U6 a selected or positively balanced designated pair rules
out paintings. For a $D^*$ first deletion all these designated
tests are retained, so in those cases the bijection is empty on
both sides. In a $C^*$ double deletion any obstruction later than
the first pair remains on both sides. At a balanced first pair
there is no tail range, corresponding to a zero polynomial below.
Use the product assertion with an actual tail of nonnegative
length in the admissible range. In particular use the empty selection in
the quaternionic product of 10.9(a), as in the reduction by 10.1.
If a selection at the first $C^*$ pair were allowed in that
product, it would disappear after double deletion. With strict
pairs throughout and only this choice made, the source would be
empty by U6 while the two factors would be nonempty by the interval
description below. Thus the reduction must precede taking the
product.

Write the paired rows of $C^*$ as $2b_i+1,2a_i-1$, indexed
from zero, where $a_i=0$ indicates a terminal missing row.
In $D^*$ first set aside the row $2m-1$. For the unselected,
unobstructed shapes,
$$
 b_i\ge a_i,\qquad a_i\ge b_{i+1}+1
   \text{ when the next pair exists},\qquad m\ge b_0+1
   \text{ when the initial row is set aside}.
$$
These follow from strictness inside each pair and weak decrease
between pairs. In $C^*$ the left column is $a_i$ dots and the
right one is $a_i$ dots, $t_i-a_i$ letters $s$ and $b_i-t_i$
letters $r$. In $D^*$ the corresponding columns have
$t_i$ dots each followed respectively by $\ell_i-t_i$ letters
$s$ and $b_i-t_i$ letters $r$, where $\ell_0=m$ and
$\ell_{i+1}=a_i$. In either case precisely
$a_i\le t_i\le b_i$ is required. In $D^*$ the lower bound
is forced because a letter through $s$ in the next left column
requires a dot to its left. In both cases the inequalities above
give the remaining strip and order conditions across columns,
so all choices in the intervals are independent.

G1 takes $D^*$ to $C^*$ with identical $t_i$, because the right
$r$ intervals never change. The same observation after deleting
the first right column of $C^*$ gives $D^*$ with the shifted list
$t_{i+1}$. It follows that double deletion in $C^*$ simply drops
$t_0$. Its inverse takes $k=b_0-a_0$ and a column
$s^{k-u}r^u$ for $0\le u\le k$, and prepends $t_0=b_0-u$.
The signature difference is
$$
 (2a_0,2a_0)+(2u,2(k-u)).
$$
Here $2a_0$ is the second BV column, with zero used at the end.
Empty $D^*$ and the formal successor $[1]$ both have one painting.
At a lone row $2b_0+1$ the second successor is this $[1]$ and
has signature zero.

## G8. Recovery and the signature polynomials

For $D$ with positive depth and for $B$ let $x_\tau$ denote the
largest letter of the corrected sorted column, using the virtual
case of G5 where necessary. This column contains a $d$ precisely
when the original first columns contain $d$. Indeed it is confined
to the excess or its boundary by monotonicity and matching. In
the selected $D$ case, $v\ge X$ in G6 ensures this directly.
The $B$ right height through $r$ is at least $H-1$ even after
an exchange. Set $\epsilon=0$ for $d$ present and $1$ otherwise.
For column signature $(a,b)$ its four counts are forced by
$$
 n_d=1-\epsilon,\qquad n_c=(a-n_d)\bmod 2,\qquad
 n_r=(a-n_d-n_c)/2,\qquad n_s=(b-n_d-n_c)/2 .
$$
The moduli for $n_c$ give 0 or 1. Conversely nonnegative counts
give a unique sorted column of the prescribed length if the
total weight is twice that length and both halves are integral.
In particular $x_\tau=s$ exactly when $a=0$ and $x_\tau=d$
exactly when $\epsilon=0$. At $b=0$ the last letter is $r$.
G4–G6 give $(a,b)$ from the outer signature and the double
descent. Thus one descent, signature and $\epsilon$ recover the
painting including the original label. At empty $D$ there is
only one input. In $C^*$ the first coordinate alone in addition
to the descent gives $u$ by G7. This proves 10.10 and, on the
special shapes with G3 and G7, Proposition 3.15.

For the polynomial versions use
$\nu_j=\sum_{i=0}^j p^{2i}q^{2(j-i)}$, zero when $j<0$,
and one monomial $p^a q^b$ per signature. Write superscripts
$d,R,s$ for last letter $d$, either $c,r$, or $s$.
For a free column of length $k>0$ the three sums in that order
are
$$
 T_k=(pq\nu_{k-1}+p^2q^2\nu_{k-2},
             (p^2+pq)\nu_{k-1},q^{2k}).
$$
For $d$ separate the absence and presence of $c$.
Without $d$ use either a required $r$ when $c$ is absent, or
one $c$, or only $s$'s. Any remaining letters are a sorted
string of $s,r$. If $s$ or $c$ must occur, the three sums are
$$
 H_k=((p^2q^2+pq^3)\nu_{k-2},
                  pq\nu_{k-1}+p^2q^2\nu_{k-2},q^{2k}).
$$
Indeed in the branches without $c$ require also an $s$ unless
all entries are already $s$. In particular empty $B$ or one
$B$ row $2j$ has the three polynomials $H_{j+1}/q$ by G5,
and empty $D$ has $(1,0,0)$ by its formal convention.

Write $f$ for the sum on double successors with the shifted
selection. For $B,D$ and $y>0$ put $k=(x-y)/2+1$.
By the proved inverse maps and (G4) the vector of the three
polynomials on the given input is
$$
 (pq)^{y-1}
 \begin{cases}
  T_k f & y>z,\\
  T_k f^d+H_k f^R & y=z.
 \end{cases}
$$
The strict case includes $D$ with $y=1,z=0$. A terminal odd
row here gives no selection but the unrestricted column, since
the empty double successor has only its formal $d$ term. Thus
the nonprimitive formula of 10.11(b) agrees in this case.
In the tied case $f^s$ has no contribution. This proves the
corrected 10.11 since the first BV column minus $2k$ is $y-1$.
For $C,M$ of positive depth G3 gives the whole successor
polynomial evaluated at $(1,1)$ when the first pair is primitive.
At a tie omit $f^s$ on the single successor. A lone odd row of
$C$ also uses this latter formula since the empty $D$ has only
the formal $d$. This is 10.12, including a lone even row of $M$.

For $C^*$ use G7. The one-row polynomial is $\nu_{b_0}$.
With two or more rows the product with the double successor
polynomial has factor $(pq)^{y+1}\nu_{(x-y)/2-1}$. At equality
this is zero as required. Later obstructions are retained by
double descent. For $D^*$ evaluate the single successor
polynomial at $(1,1)$, since the signature in $D^*$ is fixed by
size. This gives 10.13 and 10.14.

## G9. Signed rows and real quaternionic orbits

For the paired heights of G7 the $C^*$ BV columns are
$2b_0,2a_0,2b_1,2a_1,\ldots$ and in $D^*$ one prepends $2m$.
At a positive designated tie the two corresponding columns
are odd. But every typed row multiplicity is even in total,
so all column sums must be even. For a list without that
obstruction write $k_i=b_i-a_i$, $u_i=b_i-t_i$ and use zero
for a missing $b_{i+1}$. In $C^*$ the signed counts at lengths
$2i+1,2i+2$ are exactly
$$
 (2u_i,2(k_i-u_i)),\qquad (a_i-b_{i+1},a_i-b_{i+1}).
$$
Indeed the differences of the columns prescribe the totals,
and the two typing conditions impose even entries and equal
entries respectively. All possible choices are obtained just
once. In $D^*$ shift these pairs by one length, prepending
$(m-b_0,m-b_0)$. The equalities with the iterated geometric
rule follow by deleting one length. At a $D^*$ step the extra
pair is forced equal. At a $C^*$ step the intermediate
$D^*$ has both signature coordinates
$2a_0+|\operatorname{Sign}(\rho)|/2$ for double successor
$\rho$. Its head counts are obtained by subtracting the
signature of $\rho$, since all other boxes form that diagram.
Hence after adding the opposite heads the new signature
before the free pair is $\operatorname{Sign}(\rho)+(2a_0,2a_0)$.
G7 gives exactly the stated pair. This also proves preservation
of the original signature and covers $[1]$. In empty $D^*$ use
the empty signed list. A formal terminal zero has no effect.

Here is a direct comparison for Counting 10.15. Multiplication
by $i$ identifies the real nilpotents with those in
$i\mathfrak g_0$ without changing their complex Jordan type.
Use a right quaternionic space with nondegenerate Hermitian
form $B$ in $C^*$ and skew-Hermitian form in $D^*$, and a
skew-adjoint nilpotent $N$ on it. For the largest length $l$
the form $B(v,N^{l-1}w)$ has both radicals $\ker N^{l-1}$.
On lifts of a basis of the quotient it has sign
$\epsilon(-1)^{l-1}$ for $B$ of sign $\epsilon$. All the
$l$ iterates of these lifts together are independent by
applying powers starting at $N^{l-1}$. Their Gram matrix
is invertible by its opposite diagonal and the zeros beyond.
Split off the orthogonal complement, stable by skew-adjointness,
and repeat.

To verify uniqueness, write $F_j=B(v,N^j w)$ on the chosen
heads as a matrix and $F=F_{l-1}$. For $j=l-2,\ldots,0$ add
to the heads their $N^{l-1-j}$ translates with coefficient
$A=-F^{-1}F_j/2$ on the right. This leaves higher matrices
unchanged and adds
$FA+(-1)^{l-1-j}A^*F=-F_j$, by the two symmetry signs.
Thus just the opposite diagonal remains. Intrinsically for
each $l$ the primitive form on
$\ker N^l/(\ker N^{l-1}+N\ker N^{l+1})$
is that same $F$, since all longer and shorter blocks vanish
there. Consequently these forms classify the conjugacy
classes and every list gives one by taking the indicated
opposite-diagonal blocks.

For either sign split off a vector of nonzero norm repeatedly.
Such a vector exists, since if all norms were zero every
cross value $z$ would satisfy $zq+\epsilon\overline{zq}=0$
for every quaternion $q$, forcing $z=0$. Hermitian entries
normalize to $\pm1$, distinguished in number by the maximal
positive and negative dimensions by projection. Skew entries
normalize to a fixed imaginary unit by length and unit
conjugation. For two unit imaginaries $I,J$ the nonzero
$I+J$ intertwines them unless they are opposite, when a
perpendicular unit does so. Every quaternionic chain becomes
two complex chains. In $C^*$ the even-length blocks have
only paired opposite levels, each giving a hyperbolic form.
At odd length the middle level has form
$(-1)^{(l-1)/2}F$, whose two indices, doubled, give the two
signed entries. These contribute exactly the alternating box
signature since the other levels pair hyperbolically. In
$D^*$ only the even lengths have Hermitian primitive forms,
giving the two doubled indices with no signature restriction.
For skew primitive forms split the complex multiplicity equally
between signs. This identifies the real conjugacy classes
bijectively with the typed diagrams just counted at the
prescribed form. The full isometry groups are used, so the
constructed isometries lie in the acting groups.
