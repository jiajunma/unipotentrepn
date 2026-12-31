# From successive signatures to orbit data

[Construction, §§3–5, 10–11](https://doi.org/10.1090/jams/1082) · [Corrected signs and gap](../../../../papers/BMSZ_JAMS_correction.tex#L237) · [Painted inverses](../counting/descent.md) · [Two cuts](../../src/chapters/written_tailtests.tex) · [#695](https://github.com/jiajunma/unipotentrepn/issues/695) · [#700](https://github.com/jiajunma/unipotentrepn/issues/700)

## P1. Comparing the parameters

Use the **special** shapes with the separate selection and the
corrected descent G1. Attach the ordered signatures, the input
determinant in $C,M$ and the output $\det_-$ in $B,D$ of
[H1](../ac/histories.md). For the orthogonal rows also allow
a final determinant $e$ exactly on $B$ and nonempty $D$.
An inner orthogonal parameter always has $e=0$. Distinguish
the two tests $t_+,t_-$ in (PT1)–(PT3). We show that the
domain on these successive signatures and bits is precisely
the range of the paintings, with a unique reconstruction.

The empty seeds are forced, except for the two labels in
$B$ distinguished by signature. There $\epsilon=1$ gives the
required sign before $e$, trivial on the positive line and
determinant on the negative line. When $B$ has one row and
signature $(P,Q)$, use G5 with $(a,b)=(P,Q+1)$. In the
absence of $d$, G8 gives a unique column containing $s$
or $c$ since $b>0$. With $d$ one needs $a>0$ and $b>1$,
and these suffice. Indeed after setting aside $d$ the
remaining coordinates have equal parity. Use $c$ for two
odd coordinates, and for two even ones the remaining
positive second coordinate requires at least one $s$.
Thus precisely $\epsilon=1$ is allowed on either axis,
and both bits in the interior. In all these cases and
on empty $B$ put $t_+=[P>0]$, $t_-=[\epsilon=0]$.
For empty $D$ both tests are zero.

In a nonempty $C,M$ step G3 gives exactly (PT1).
At strict inequality the difference from the next row
is positive even unless it is the single odd row of
$C$. Thus the first selection supplies a free bit
except on empty $D$ precursor. This includes a lone
even $M$ row, with both $B$ labels available. At a
positive tie the first bit is zero and the inner tail
cannot end in $s$. This is exactly $t_+=1$ by the
orthogonal calculation below or the initial rule above.
All later choices have their unique shifted positions.

For $B,D$ with $x,y>0$ let $(u,v)$ be the signature
two steps down and $(m,m)$ the intermediate signature.
The dual sizes give $2m-u-v=y-1$. Hence (G4) is
equivalent to
$$
 a=P-2m+v,\qquad b=Q-2m+u,\qquad a+b=x-y+2 .
$$
Here $(a,b)$ is the corrected tail signature. The entire
intermediate selection is retained. At $y>z$ every tail
is allowed and at $y=z$ the first middle bit is forced
zero. The double successor is the descent of the middle
painting. G3 determines that middle painting uniquely
from this double successor, so the inverse of the two
deletions gives exactly the prescribed intermediate one.

Without a restriction on the tail, G8 gives one column
without $d$ for all $a,b\ge0$, and one with $d$ exactly
for $a,b>0$. At a tie an inner $s$ is excluded by G3,
an inner $d$ imposes no further restriction, and an
inner $r,c$ requires a tail containing $s$ or $c$ by
G4–G5. This means $b\ge1$ without $d$ and $b\ge2$
with $d$. Thus for
$\beta=[y=z>0\text{ and }t_-(\rho)=0]$, where $\rho$
denotes the inner double successor, the range is precisely
$$
 a\ge0,\quad b\ge\beta,\qquad
 \epsilon=1\ \text{allowed},\qquad
 \epsilon=0\ \text{allowed just if }a>0,\ b>\beta .
$$
Put $t_+=[a>0]$, $t_-=[\epsilon=0]$. These test exactly
last letter different from $s$, respectively equal to $d$.
This proves (PT2) with both implications. Induction on
the row length of the list justifies using the preceding
tests. The same proof gives the one-column $D$ case
$(x,1)$ with $a=P,b=Q$. The two quaternionic rows have
the unique signature reconstruction of G7, since the
successive signature differences recover all free $u_i$.

## P2. The two-step operation as a map on terms

Write $P_w$ for prepending a first pair $w$ and increasing
every other length by one, $T$ for the symplectic involution
of M4, $\Delta$ for total determinant and $E$ for $\det_-$.
These act on the characters of entire chains. An augmentation
with a negative count before twisting contributes zero.
For the inner orthogonal class $L$ write $L^+,L^-$ for
cutting one positive mark in the first or second coordinate
of its length-one pair, respectively. A nonpositive mark in
the tested coordinate gives zero. Keep any other coordinate
unchanged. This is the character rule of M4.

At $x,y>0$ let $a,b$ be as in P1, $j=(a-b)/2$ and
$h$ half the difference of the first two BV columns of
the intermediate orbit. If $y>z$, the class in (4.22)
before the final bit is
$$
 E^\epsilon P_{(a,b)} T^j P_{(h,h)}\Delta^\delta L .
$$
Here $\delta$ is exactly the first selection bit of the
intermediate painting, zero if that pair is not primitive.
At $y=z>0$ it is instead the sum
$$
 E^\epsilon P_{(a,b-1)} T^j P_{(0,0)} L^+
  \ +\ E^\epsilon P_{(a-1,b)} T^j P_{(0,0)} L^- .
$$
Indeed the symplectic step has excess zero in the first
case and one in the second, with a balanced augmentation
by M3. Its two possible positive cuts have no determinant
bit at a tie. For a cut $(i,l)$ the intermediate head
counts are $(m-u+i,m-v+l)$. On the next step the
opposite of each head is added. The remaining counts
are $(a-l,b-i)$. The two symplectic powers act on the
same intermediate list and add to $j$ modulo two. In
$D$ their sum minus $j$ is $u-v$, in $B$ it is $u-v+1$.
Both are even. This uses the genuine character before the
cut in the $M$ calculation. Finally a length-one row has
one box, so $E^\epsilon$ multiplies just the second mark
there by $(-1)^\epsilon$, acting at longer rows by the
full M4 formula. This gives 11.5–6 including every branch
whose augmentation vanishes. At $y=0$ in $B$ the empty
$M$ gives the single pair $(P,(-1)^\epsilon Q)$ directly.
The one-column $D$ case also gives this pair since $h=0$
and $L$ is the empty diagram.

## P3. A common term for the opposite-cut comparison

Use the two existential tests of (PT3), proved by the branch
calculation (PT4). The covering hypothesis for this comparison
is $r_1>r_3$ in the orthogonal list. We claim that whenever
$L^-\ne0$ there is a term of $L$ with **both** first marks
positive. Here $L$ is before any final determinant. By (PT3)
we have $\epsilon=0$. In the one-column case use the two
positive coordinates required by P1. In a strict middle step
of P2 every term has positive coordinates $a,b$. At a tied
middle step $x>z=y>0$, hence $a+b=x-y+2\ge4$. If $b\ge2$
the inner plus branch is available and gives $(a,b-1)$.
If $b=1$, then $a\ge3$ and $\epsilon=0$ forces $\beta=0$.
The inner minus branch is therefore available and gives
$(a-1,1)$. Both witnesses have the claimed property.

It follows that for any $j$ and any inner cycles of this
orthogonal list,
$$
 T^{j+1}P_{(0,0)}L^- = T^j P_{(0,0)}K^+
 \quad\Longrightarrow\quad L^-=0 .
$$
Otherwise cancel $T^j$. Cutting the second coordinate of the
witness leaves its first positive, so on the left there is a
term with strictly negative first mark at length two. The
right side has no such term since a surviving positive cut
leaves the first coordinate nonnegative. The coefficients
are positive and the marked basis is independent. This proves
11.9.

## P4. The corrected tail test

On the same dual list compare two $B$ or nonempty $D$ labels.
Assume either equal positive cuts and equal $\epsilon$, or
equal nonzero negative cuts. In the second case both exponents
are zero by (PT3). If the positive cuts in the first case
vanish, both first tail weights are zero by (PT3) and the
weight sums are the same, including the virtual convention.
Otherwise the common tested cut is nonzero. On its terms add
back the removed unit. This recovers the entire sublist
surviving the test, since a positive mark is restored by
addition even if the resulting smaller factor was absent.
Away from a positive middle tie the first coordinate throughout
this sublist is the first tail weight, including when $y=0$.

At $y=z>0$ write $a_i,b_i$ for the tail weights. Suppose
$a_1>a_2$. P2 forces every matched term to come from the first
minus and second plus branches, with $a_1=a_2+1$. Indeed the
possible first coordinates are $a_i,a_i-1$. The first pairs
are constant within each branch, so the whole of both these
branches survives. The common nonzero sublist thus identifies
these branches in full. Cancel their equal post-twist, delete
the common first pair and use $b_1=b_2-1$ in P2. The resulting
equality is exactly the forbidden equality of P3 with
$j=(a_2-b_2)/2$ on the double successor. Its required first
versus third row test there is $r_3>r_5$. This is precisely the
extra condition A07 at the tie. The opposite strict inequality
is excluded by exchanging the two labels. The fixed sum now
determines the entire tail signature. This proves corrected
11.10. The bit tests in 4.12–13 use (PT3) and (PT5) directly
and do not use this row hypothesis.

## P5. An inverse on every quasi-distinguished diagram

There is no positive designated tie. This property survives
deleting the first row since a designated pair in the successor
has a designated preimage. Hence all excesses are zero. We
invert (4.22) at the level of arbitrary **typed** marked
diagrams of the required shape, with no assumption that a
given mark has already been realized by an admissible line.

For $B$ and nonempty $D$ the first pair has positive total
absolute size. For its absolute counts $a_0,b_0$ the possible
signs on nonzero entries are arbitrary. Solve uniquely
$$
 (A,B)=((-1)^e a_0,(-1)^{e+\epsilon}b_0).
$$
When both are nonzero the two signs determine the two bits.
On an axis put $\epsilon=1$ by P1, and the nonzero entry
determines $e$. This is the full one-column inverse by P1–P2,
including empty $B$. Empty $D$ has only the empty diagram and
$e=0$. Otherwise undo both twists on **all** lengths, delete
the first pair and undo the common symplectic involution of
M4 before continuing on the smaller symplectic diagram. The
remaining multiplicity tests are those of the successor
since the orthogonal factors move from odd to even lengths,
and the paired counts from even to odd. The size gives the
required balanced signature. By induction recover its full
parameter. In P1 the recovered intermediate selection and
double successor are now known. Since $y>z$ the inverse permits
exactly $a=a_0,b=b_0$ with these bits. To check the signature,
the intermediate diagram comes by a strict augmentation
from the double successor. Its head counts are therefore
$(m-u,m-v)$, so adding their opposites and the first pair
gives exactly the equations for $P,Q$ of P1.

For $C,M$ the first pair is the nonnegative forced diagonal.
Delete it provisionally and read the ordered signature of
the shorter list. This determines the exponent in M4. Undo
the corresponding $T$ on the original diagram and delete the
diagonal. Typing interchanges as before. By induction the
result has a unique orthogonal parameter with its final bit.
Use this bit as $\delta$ in (PT1), available at every strict
drop except at empty $D$, whose bit was fixed zero. Restore
the unique painting by G3. Empty $M$ has only the empty
diagram and its genuine line. All deletions remove one dual
row, even for the size-zero target of $[1]$.

These operations are mutually inverse by M3–M4 and P1, with
the one-column formulas including both axes. For $C^*,D^*$
use G9. Every resulting parameter gives a single term since
there is no excess. Its geometric fibre is an actual admissible
line by M5. Conversely any admissible line has a typed mark
by M1, and this inverse constructs a parameter realizing it.
Equality of readings identifies the lines on the full
stabilizer by M1. Signatures are recovered by counting the
alternating signs along every chain, so both inverse identities
restrict to any prescribed form, including empty fibres.
This proves 4.11, 11.13–15 and the bijective part of 11.17.
