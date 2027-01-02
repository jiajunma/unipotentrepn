# Recovering a record from the reflection on a line

[JAMS Theorem 2.1](../THEOREM21.md) · [Records](good-records.md) · [Two cuts](../../src/chapters/written_tailtests.tex) · [#368](https://github.com/jiajunma/unipotentrepn/issues/368) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

The records of I88 only use excess zero and one. At fixed
signature the induction proves multiplicity one on each
occurring signed orbit. This lets us work with the actual
stabilizer action. [M1–M5](../ac/marks.md) also treat the
classification of admissible lines and arbitrary regular
excess in A-8.22–24 and A-9.4. For the shorter argument
we will read just two lengths.

## I164. From equality of classes to an actual line

Fix a symbol $P$ of a compact-finite pair at a good filtration.
Let $Z$ be a containing power-rank bound with reduced ideal $J$,
and $y$ a representative of an open signed orbit there. Suppose
the coefficient at $y$ is the class of a single line $L$ of the
full compact-complex stabilizer. Then
$$
                 P/\mathfrak m_yP\simeq L,\qquad (JP)_y=0 .
$$
Indeed by [B4](../ac/cycles.md) the dimensions at $y$ of the
layers $J^iP/J^{i+1}P$ add to one. The first fibre is exactly
$P/\mathfrak m_yP$ since $J\subset\mathfrak m_y$. If zero,
Nakayama gives $P_y=0$, a contradiction. Thus every later
fibre vanishes. Nakayama on the finite layers and the power
bound give $(JP)_y=0$. For each element of the stabilizer the
trace on a fibre class is additive by block triangularity.
On a line this is the scalar itself. Equality of the classes
therefore identifies the entire action, including the kernel.
A zero coefficient gives zero localization by the same proof.
[B6](../ac/cycles.md) makes these assertions independent of
the filtration, including after transport by a pair isomorphism.

This gives the data of [Line](../../../CombUnipotent/Analysis/IntegralMarkLine.lean)
directly on the relevant symbol. Take a nonzero vector for the
trivialization and let $\chi$ be the action scalar on the stabilizer,
extended by any value outside it. All uses of $\chi$ are at
elements stabilizing $y$. The condition imposed with the inverse
element is equivalent to that with the element itself. If the fibre
is taken on the zeroth layer, the natural map from the original
fibre is equivariant and bijective. For a formal prediction by
lines the same calculations can be made on those lines first.
The application to a preceding actual pair uses its **already
proved** coefficient equality at that shorter list.

## I165. Surviving a single deletion

Let $x=f^*f$ be the proposed target and $y=ff^*$ the source,
with $f$ in the corrected polarization and with nondegenerate
image. Keep the two covers and use the compact vacuum characters
$\zeta_t,\zeta_s$ of [V4](../ac/passage.md). For a line at $y$
with character $\chi$ use any prescribed input twist in $\chi$.
Assume the source sector matches the vacuum. In the notation of
[T1](../ac/doubling.md), the relations on the line for the
source kernel are
$$
               (\zeta_s(h)\chi(h)-1)v,\qquad h f=f .
$$
One nonzero scalar kills the whole quotient. If every scalar
is zero the original line maps isomorphically onto the quotient.
On that line the target element $k$ has action
$$
             \zeta_t(k)\zeta_s(i)\chi(i),\qquad i f=f k .
                                                               \tag{I165}
$$
Here $k$ stabilizes $x$. The map it induces on the quotient by
$\ker x$ extends by the identity on $D=(\operatorname{im} f)^\perp$,
so such an $i$ exists by the exact sequence of A-4.3. Different
choices differ by the source kernel. This proves independence,
including the two choices of sheet. These are the line quotient
and the action of [the partner](../../../CombUnipotent/Analysis/IntegralMarkOutput.lean).

Use the signed descent of [M3](../ac/marks.md). Shortening each
target chain keeps its bottom sign because the bottom vector
dies in the quotient and the next sign is reversed by $f$.
Add the signs on $D$ in source length one. Conversely such
a match gives an embedding of the quotient with its form and
hence the joint point by A-4.3. At fixed ordered signatures
the difference of the source signature and that of the shortened
target is exactly the pair of counts on $D$.

* With no complement, the source kernel is just the deck kernel.
  The matching condition gives one copy. This applies also on
  the zero space with a genuine character.
* With excess one in the records the source is ordinary orthogonal.
  There is one unused nonisotropic line of one sign in length
  one. Its reflection generates the entire kernel and the
  source vacuum is trivial. A reflection in any such line gives
  the same scalar, since the primitive orthogonal group acts
  transitively on nonisotropic lines of that sign by orthogonal
  completion. There is one copy exactly for scalar $+1$. An
  input total determinant reverses this test.

There are no other multiplicities at this step. The fixed target
recovers the shortened signed diagram and the complement counts,
and hence a unique source signed diagram. A source line and
a fixed allowed cut determine a unique output, by extending
the surviving chains and filling the length-one counts at the
required signature. If two cuts are possible they give different
counts in length two. This proves the multiplicity assertion
inductively from the one-line seeds, allowing an empty prediction.
Existence of at least one term still uses the range tests (PT3)
or the prescribed starred tail in I90.

## I166. Determinant tests on the surviving terms

At an ordinary orthogonal target, a reflection on a primitive
length-one line fixes the entire quotient by $\ker x$. In
(I165) take $i=1$. The target vacuum is trivial. Thus the
new length-one pair is unmarked before the outer characters.
A post-twist by the negative determinant reverses just the
second scalar. A final total determinant reverses both.
For a missing factor record zero, with no scalar test.
For a present factor record its multiplicity times the scalar.
This also gives the rules at a definite group. The two seed
lines of $B$ give $(1,0)$ and $(0,-1)$ before a final twist.
On empty $D$ there is no choice of determinant.

At an alternating target take a reflection acting throughout
a primitive length-two chain. Its partner acts on the
corresponding surviving length-one factor of the source.
The reflection has determinant $-1$ on the positive grading
of the target, since such a chain has exactly one positive
box. Divide the output by $\rho$, the chosen positive-grade
determinant root in $M$ and one in $C$. If $(u,v)$ is the
**original** source signature then V4 gives the value
$$
           (-1)^{(u-v+\eta)/2}\chi(i),\qquad
           \eta=0\text{ in }C,\quad \eta=1\text{ in }M.
                                                               \tag{I166}
$$
Indeed in $M$ the vacuum divided by the normalization is
$\rho^{-(u-v)-1}$. The exponent is even, so both lifts give
the same answer. In $C$ it is the integer determinant power
$-(u-v)/2$. In either case a negative exponent gives the same
parity. The partner is the identity on any unused line.
The input twist has already been included in $\chi$. Thus in
a strict step *each* present length-one reflection of the input
can be tested on the output.

For the full phase in (PT4), a reflection on an alternating
primitive factor of length $2h$ has determinant $(-1)^h$
on the positive grade. In the move to an orthogonal target
of signature $(P,Q)$ use (I165) on its partner in length
$2h+1$. Restoring the source normalization and multiplying
by its vacuum gives the power $(P-Q+\eta)/2$ on the alternating
primitive determinant with the additional factor $h$ in the
exponent, where $\eta=1$ for $B$ and zero for $D$.
The normalization and the vacuum use the same root. Thus
the two steps act on the intermediate marks by $T$ to power
$$
 \frac{u-v+\eta}{2}+\frac{P-Q+\eta}{2}
          \equiv \frac{a-b}{2}\pmod 2 ,
 \qquad a=P-2m+v,\quad b=Q-2m+u .
$$
Here $T$ reverses the marks in lengths $2\bmod 4$. The
difference is $u-v+\eta$, even also at a tie. At odd length
$2h+1$ the two orthogonal block determinants on a chain
of positive bottom sign give exponents $h+1,h$, interchanged
for negative bottom. This accounts for the further outer
twists. None of these tests requires a choice of marks on
zero factors.

## I167. The data needed before applying reverse uniqueness

Take two isomorphic ordinary constructions for the same good
list and group. Assume their first classes equal their predictions,
with (PT3) and distinct underlying terms as just proved. Their
sets of signed tops are equal, and at each such top I164 gives
equal reflection scalars. No injectivity assertion about all
marked cycle classes enters this comparison.

For $B$ or nonempty $D$ read the final determinant bit $e$
first. If some first multiplicity in length one is positive,
its scalar is $(-1)^e$ by I166. Otherwise $t_+=0$ by (PT3).
Then $t_-=0$ since the inner ranges of I88 have
$t_-\le t_+$. Every second multiplicity is positive since
$c_1>c_2$. Every second scalar before the final determinant
is negative, so its observed value is $-(-1)^e$. After undoing
this bit, some second scalar is positive exactly for
$\epsilon=0$, including the one-row and empty $B$ conventions.
Thus both outer bits are known. Empty $D$ is fixed.

For $C,M$ delete the first pair in each term and shorten the
rest. Read the ordered signatures of these lists. At excess
zero they give the preceding signature directly. At a tie
we know that $(u-1,v)$ occurs and the only other possibility
is $(u,v-1)$. Thus one plus the **minimum first coordinate**
recovers $u$, and the second coordinate at that minimum gives
$v$. The tie already fixes the input bit. At excess zero use
(I166) on length two to read the orthogonal length-one scalars
including the input determinant. No term of the shorter
prediction is lost at this step. The preceding orthogonal
test recovers $\delta$ as its total determinant bit. This
also works when the shorter prediction has no term with
positive first multiplicity. On empty $D$ use $\delta=0$.

Now both inputs have the same ordered group, outer characters
and the same kernel sector. This is precisely the comparison
needed to apply the reverse direction of (JH1) to the occurrences
from I87. It does not infer that equal geometric cycles imply
equal pairs. In the upper bound at a tie one also needs just
the length-one test. For a constructed smaller pair a nonzero
fixed vector for the unused reflection on its fibre forces the
scalar to be positive by I164, even on a different good filtration.
