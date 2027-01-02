# Two separate full-rank tests on the ordered lift

[Ordered lift](arrow-lift.md) · [Position charts](arrow-charts.md) · [UR3–6](../ac/ordered-chain.md) · [RO2–3](../ac/real-flags.md) · [#564](https://github.com/jiajunma/unipotentrepn/issues/564) · [#612](https://github.com/jiajunma/unipotentrepn/issues/612)

## I63. The cost of an unused interval

Take the equivariant simple $W$ of [I56–57](arrow-lift.md).
Work first with the positions. Its support has one
dense orbit under the full acting group by [I58 and I62](arrow-charts.md).
Write $x$ for a point there and $\eta_i=\dim F_{i-1}-\dim F_i$
for the drops of its flag. Scale a single unused interval
$[i,j]$ at all its nonzero slots by the same scalar.
This stabilizes $x$. By the deck test I60 applied with
the strong action one has
$$
       0=\sum_{a=i}^j b_a=c_i+c_{j+1}\pmod 2 .
$$
We may use either compact group because this torus
acts trivially on the outside. Thus $c_i\ge c_{j+1}$
by the within-parity order. The dimension in unused
slots at depth $k$ is exactly the number of intervals
containing $k$. Subtract consecutive used dimensions
to get
$$
 \eta-c=\sum_{[i,j]}(\mathbf e_i-\mathbf e_{j+1}),\qquad
 \sum_i\eta_i^2-\sum_i c_i^2=
          2\sum_{[i,j]}(c_i-c_{j+1})+\|\eta-c\|^2.
$$
Every copy contributes. If any interval occurs, the
first start has no cancelling end, so the difference
of the sums of squares is **strictly positive**, even
for repeated entries.

## I64. An ordinary summand in one normal layer

Let $S=(G_0\times L)x$ for the unrestricted outside
group. It remembers the unsplit flag and intervals.
By I63 the entire position support lies in $\overline S$.
Choose a simple Lie summand $M_0$ of $M$ embedded in
an ordinary simple Weyl summand $W_0$ as in I56.
Its supporting orbit for the original outside compact
action can split on passing to the identity component.
Nevertheless $W_0$ meets $S$. Indeed all ordinary
summands have supports conjugate under the original
group, and their union contains the dense orbit through
$x$. Each support therefore meets this orbit.
Take $x$ in the chosen support, changing it by a
group element if necessary. The drop and interval
lists do not change.

On a principal chart through $x$ the orbit $S$ is
closed and smooth, with local coordinates $(u,t)$
as in I61–62, vanishing equations $t=0$ and a
transporter given by regular matrices. We can shrink
at $x$ to any flag chart needed below. The localized
support lies in $S$. The ordinary simple $W_0$ injects
there by I58. Denote by $J$ the normal kernel of I59
and by $\mathcal N$ the normal bundle to $S$. The
vectors of normal order at most $m$ are those killed
by the $(m+1)$-st power of the ideal $(t)$. Every
vector has finite normal order. The filtration is
stable under $\mu(\mathfrak{gl}(V_0)\oplus\mathfrak l)$,
since the fields preserve the ideal. At the least $m$
where this filtration meets $M_0$ nontrivially, all
of $M_0$ therefore injects into the layer
$$
                        \operatorname{Sym}^m\mathcal N\otimes J .
$$
This expression over functions on the chart follows
from I59. Changing a normal frame acts on the highest
normal derivatives by its symmetric power, since
tangential derivatives and derivatives of coefficients
contribute only lower normal orders. The module $J$
may be supported on a proper subvariety. We have
used no evaluation of $M_0$ at $x$ and no action
of $G_0$ on $W_0$.

For a point-dependent linear combination of Lie
letters $A(y)$ stabilizing $y$ on this chart put all
coefficients **to the left** of the fixed $\mu$ operators.
On the layer its action is the matrix
$$
 d\operatorname{Sym}^m(A(y)|_{\mathcal N_y})
 +\left(\operatorname{tr}_{\mathcal N_y}A(y)
                   -\tfrac12\operatorname{tr}_E A(y)\right)1
$$
on the first factor tensored with identity on $J$.
Indeed on the normal kernel the tangential fields in
the combination cancel identically on the chart.
The scalar is given by I59 and the half shift. For
each normal derivative, commuting a field with it
differentiates the field coefficients with a minus
sign. The normal linearization of the pullback field
for the **fixed** letter $A(y)$ at $y$ is $-A(y)$ on
the normal space. Summing these operations over the
$m$ slots gives the displayed action. Further
commutators hitting coefficients lower normal order.
No derivatives fall on the varying coefficients
placed on the left. The calculation is an identity
of chart operators and holds with torsion in $J$.

## I65. The one-chart word bound

Keep I64. Let $P$ stabilize the flag at $x$. Lift $a\in P$
to a stabilizer $(a,\ell(a))$ of $x$ by using $a|_{F_i}$
on the used slots identified with $F_i$ and identity
on the unused intervals. On the flag chart through this
flag use an opposite unipotent matrix $g(z)$ in
$r=\sum_{i<j}\eta_i\eta_j$ free entries. The matrix and
its inverse are polynomial in $z$. On $S$ the chart
parameters $z(y)$ are regular after fixing nonzero pivots.
We can choose a transporter $H(y)$ from $x$ to $y$ with
outside component $g(z(y))$. Given any such transporter
with outside component $g'$, multiply on the right by
the lift of $(g')^{-1}g(z(y))\in P$. Trivialize the
normal symmetric power by $H(y)$.

For $A\in\operatorname{Lie}P$ apply I64 to the conjugate
by $H(y)$ of $(A,d\ell(A))$. On $M_0$ the internal
terms vanish since every fixed internal $\mu$ kills it.
The outside variable letter $\operatorname{Ad}g(z(y))A$
with coefficients on the left thus acts on $M_0$ by
$C_A\otimes 1$ for the **constant** matrix at $x$ from
I64. Conjugation by $H(y)$ transports the normal action
and preserves both traces.

Take a word $w$ of order at most $j$ in the outside
Lie algebra. Work first over a polynomial scalar ring
in an independent tuple $z$. Expand
$\operatorname{Ad}(g(z)^{-1})w$ in PBW order with the
parabolic letters first. Apply $\operatorname{Ad}g(z)$
back, reordering the final opposite letters inside
their own Lie algebra, preserved by $g(z)$. This
expresses $w$ as a sum of terms
$$
 f(z)\,(\operatorname{Ad}g(z)A_1)\cdots
      (\operatorname{Ad}g(z)A_k)\,D^\alpha ,
 \qquad |\alpha|\le j,\qquad \deg f\le Cj
$$
for fixed parabolic letters and ordered opposite
monomials. The bound uses only two fixed polynomial
changes of individual letters and constant PBW
reordering. Expand all variable letters before
substitution. The linear operation on this identity
sends a polynomial times a constant word to the word
operator followed by multiplication by the polynomial
at $z(y)$. It need not be multiplicative.

Now remove the leftmost parabolic letter using the
matrix identity above on the image of each **constant**
right subword, which lies in $M_0$. Its replacement
commutes with scalar coefficients. Repeat from the left
to obtain on $M_0$
$$
       f(z(y))\,(C_{A_1}\cdots C_{A_k}\otimes 1)
                                      \mu(D^\alpha).
$$
This does not differentiate a moving frame. All matrix
products lie in one finite-dimensional matrix space.
The polynomials have dimension at most $\binom{Cj+r}{r}$
after increasing $C$ to an integer, and the opposite
monomials number at most $\binom{j+r}{r}$. Since $M_0$
injects into the layer,
$$
            H_{\operatorname{Ann}M_0}(j)
                    =O((j+1)^{2r}),\qquad
             2r=N^2-\sum_i\eta_i^2 .
$$

## I66. Both tests, in their own polarizations

The ordinary Lie summand $M_0$ is nonzero and killed by
the prescribed greatest ideal. Thus its annihilator is
that ideal. By [P10](../parabolic/ideals.md) and
[I39](packet-growth.md) its growth degree is at least
$N^2-\sum c_i^2$ using the **sorted** transpose shape.
I65 bounds it above by $N^2-\sum\eta_i^2$. The strict
inequality of I63 is impossible. Every slot is used,
so the position support of $W$ meets the open where
all $X_i$ are injective.

Fully exchange and transpose as in I57. The resulting
module is again equivariantly simple, with the same
bits. Use the transported ordinary Lie submodule of
the transported ordinary Weyl summand. The Lie change
on the outside is negative transpose. It preserves
word spaces, so the lower bound is unchanged.
The internal annihilation needed in I64 also persists.
Applying I63–65 again now proves that the exchanged
position support meets the open where all $Y_i$ are
surjective. Empty arrows impose no conditions. These
are separate assertions about two modules related by
the generator exchange. No point simultaneously
realizing both sets of matrices has been assumed.
