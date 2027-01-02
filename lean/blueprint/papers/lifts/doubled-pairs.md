# The lower bound on the actual integral pairs

[A-2.1](../THEOREM21.md) · [Chapters 31](../../src/chapters/written_paintednorm.tex), [32](../../src/chapters/written_paintedcycle.tex), [39](../../src/chapters/written_rallisbound.tex) and [42](../../src/chapters/written_scalarimage.tex) · [#3](https://github.com/jiajunma/unipotentrepn/issues/3) · [#693](https://github.com/jiajunma/unipotentrepn/issues/693) · [#695](https://github.com/jiajunma/unipotentrepn/issues/695) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I83. The block system used in both sums

Let $s$ be the intermediate type of a good descent.
Use $A,S,U$ respectively for the source, intermediate
and doubled target groups of sizes $n,N,m$. Here
$\dim$ is complex dimension on the specified defining
spaces, also in starred type. For $N\ge2$ let $p,q$
be the first two columns of the intermediate orbit,
with zero padding, and put $d=n-(N-p)$. By the
[column calculation](../ac/doubling.md) of A-10.3,
$d=0$ except possibly at a tie $p=q$ in $C,M$,
where $d=1$ is allowed. Put
$$
 \ell=n+\kappa,\quad m=n+2\kappa,\qquad
 \ell=N-1,\ N+1,\ N
$$
in $B,D$, $C,M$, and the two starred types respectively.
Then $\kappa=p-1,p+1,p,p$ in the four rows of (DC2)
in their order. In particular $\kappa>0$, since $p>q$
in the first row and $p=1$ there would imply $N=1$.
The doubled orbit has initial columns
$(p-1,p-1,q),(p+2,p,q),(p+1,p,p),(p,p,q)$,
followed by the old columns from the third onwards.
It descends regularly to the intermediate orbit,
with excess one in the first row and zero otherwise.
The plane size is at least the second source column
and is even in starred type.

Add $\kappa$ hyperbolic planes to the given source
and use $E$ for one null half. In the block sum of
the reversed source and this doubled target the graph
of the middle plus $E$ is maximal isotropic. Indeed
the two old forms cancel and its dimension is $\ell$.
This gives the same middle form, after undoing the
reversal, as in (DC3a). The signature of the doubled
target adds $(\kappa,\kappa)$. On the first block
of the ambient cover take the **inverse** compact
root since its grading is reversed. On the diagonal
these two lifts cancel. On a real linear plane in
the metaplectic Levi use the genuine root with the
multiplication of [I28](paired-tests.md). On the
middle use the original action. The two central signs
on the kernel of this product agree, so their product
on it is trivial. In $M$ the two genuine intermediate
actions multiply to an ordinary action. For a compact
Haar measure use probability, and on a covering
kernel take total mass one. Pushing to the matrix
group then uses exactly its Haar integral. Changing
either Haar normalization multiplies the corresponding
pairing by a positive constant.

Thus the normalized inductions $Y_j$ at this middle
are exactly the following list. For $B,D$ use both
scalar lines differing by the linear determinant
sign, genuine for $B$ and ordinary for $D$. For
$C,M$ use a single trivial linear line. The two
tests are on the **lift** side, one ordinary and
one with $\det_A$ on the input and $\det_U$ on the
output since $\det_R=\det_A\det_U$ on the block
sum. For $D^*,C^*$ the single line has exponent
$-1/2,+1/2$ respectively on the positive complex
determinant. These are the restrictions of (RB3)
to $E$, by the diagonal computation of (RB6).
The $B,D,C^*$ lift sums range over all indicated
signatures, even in both indices for $C^*$. The
intermediate signature is balanced for $C,M,D^*$.
Twisting the smaller pair first by a common character
means using that same twist in the middle of every
$Y_j$. This identifies the block data independently
of nonvanishing or of an assertion about images on
completed spaces.

## I84. The two margins on the preceding positive space

Take a painted deletion, so for the removed positive
row $x$ and source type $s'$ the difference $N-n$
is $x+\lambda_s-\lambda_{s'}$ with the size shifts
of I87. In this paragraph use the concrete preceding test
space on $A$ and its conjugate. Require an admissible
finite-length compact-finite pair $X$, an invariant
positive definite continuous form and the seminorm
estimate (PI3) of order $\mu$ on that space, with
$$
 D=\mu+N-\nu'\ge\delta,\qquad
 \delta=2\text{ in ordinary type},\quad
 \delta=4\text{ in starred type}.
$$
Here $\nu'=\nu_A(n)$, $\nu=\nu_S(N)$ use (PI1),
namely the size less $2,0,1,3$ in $B,D$, $C,M$,
$C^*$, $D^*$ respectively. Include the specified
input character, which has absolute value one.
It acts trivially on the positive metric. The test
spaces are the scalar seed, or the Hausdorff quotient
by the radical at the preceding step. At a finite
seed choose the order as large as needed.

For the first integral use [I154–157](same-integral.md) with the
actual conjugate pairing. Its order on the same
radical quotient is $n-\nu$, since
$L(D)=\max(\delta-D,0)=0$. For noncompact $A$
the sizes of the summands used in the positivity
argument (PI9) are $n,n,n-2,n-1,n,n-2$ in
$B,D,C,M,D^*,C^*$ in that order. In each case this
size is at most $N$ for the painted step, has the
required real or quaternionic parity and exceeds
$\nu'$ by zero or one. This gives the strict margin in
I156 and I159. In the split plane $O(1,1)$ one may
use the interval averages following (PI9).
For a compact source use the orthogonal projection
onto its fixed vectors, including all components.
Hence the first form is positive semidefinite.
The null space is exactly its radical by the
two-vector inequality. On the completed tensor
the reversed values are complex conjugates by
inversion on pure products and continuity. Conjugation
therefore identifies the right quotient with the
conjugate of the left one. This is the same positive
pairing used at the next step, even if it vanishes.

For $N\ge2$ substitution from I83 gives
$$
 \mu+\kappa+1 =
  \begin{cases}D-2&s=C^*,\\D&\text{otherwise},\end{cases}
 \qquad
 n+m-2\nu=
  \begin{cases}6&s=D^*,\\2&\text{otherwise}.\end{cases}
$$
In particular both signs of the scalar exponent
in (RB9) leave a strict margin in (RB10).
For the second pairing I158 needs only the
ordinary convergence test $n+m-2\nu>L(D)$. This also justifies the order
of integration in (RB15) **before** either integral
is performed. In the estimate of (PI6) retain the
absolute value in the first variable. The one-sided
oscillator estimate on the last wave supplies
$-a_*mT$ in the exponent, and the second Haar
density adds at most $2a_*\nu T-2b_* I(t)$.
Together with $-a_*(n-L(D))T+b_*I(t)$ this leaves
strict exponential decay up to a polynomial.
Here $a_*,b_*$ and the radial sums are those of
(PI2). For the second quotient we only use the
pairing and its radicals. No positivity assumption
on that quotient is needed.

All these assertions use the seminorm estimates
on the given test spaces. In particular a varying
compact-finite test transported by a short noncompact
path in (RB11) need no longer be compact finite.
It and its derivative have bounded seminorms on the
path by continuity of the given actions and their
derivatives, so the same absolute bounds still apply.

## I85. A symbol upper bound for the two quotients

For a regular descent take a finite-length source
pair whose **symbol** lies in the source bound.
On the actual polynomial Gaussian module tensored
with this pair divide by diagonal compact differences
and Lie images. Write $Q$ for the resulting polynomial
quotient and $I$ for the compact-finite part of the
left radical quotient whenever the integral converges
on the given test spaces. Let $P$ denote the geometric
transfer of the source class, including the vacuum.
Both symbols are bounded by the target shape and
$$
     0\preceq\operatorname{AC}(I)
     \preceq\operatorname{AC}(Q)\preceq P .
$$
Each difference is a class of actual stabilizer
representations at every signed top.

Use [J1 and J5](../ac/regular.md) as follows.
Give a homogeneous polynomial tensor of degree $j$
and source filtration level $h$ the weight
$\lfloor j/2\rfloor+h$. The leading term of a
source oscillator letter is minus the source moment.
Balance it with the source Lie letter in the
diagonal relation. The target leading term is its
moment. This proves the surjection (W4) from the
commutative lift to the symbol of $Q$, with the
same equation in both parities. A-8.4 gives a
good filtration, finite multiplicities and finite
length of $Q$.

Filter the source symbol by powers of the ideal
of the reduced bound, terminating by finite
generation. Filter the commutative lift by images.
Each successive quotient is a quotient of the
commutative lift of the corresponding reduced
layer, since tensoring is right exact and compact
averaging is exact. Each such lift is bounded on
symbols by J1. Indeed for $x=f^*f,y=ff^*$ use
$x^{j+1}=f^*y^jf$, and for the first power use
the source dimension at zero excess or
$2\operatorname{rank}f\le N+\operatorname{rank}y$
at a tie. The equations on points give support
containment by taking radicals. On the reduced
layer J5 identifies the **class** on each target
top with its geometric transfer, using the local
ring of the joint orbit. This stronger calculation
controls length. Geometric transfer is additive
on the fibre classes since the remaining coinvariants
are for the complementary compact-complex group
and a possible finite kernel. Average over the
compact form and kernel. Summing gives $P$.
Passing to image layers and then through (W4)
subtracts effective classes by B6.

Polynomial waves and compact-finite source vectors
give dense products in the given tensor test space
by compact approximation and Gaussian density.
The projection kills the diagonal relations by
invariance and differentiation. Each target compact
projection preserves the polynomial image since
the tensors are compact finite there. Its projected
image is still dense in the corresponding type
and is finite dimensional by A-8.4, hence closed
in the Hausdorff quotient. This gives $Q\to I$
onto, also at zero, as in the integral part of V6.
Use the quotient filtration and B6 once more.

For the second use take **the first integral pair**
as input. It has finite length and the required
symbol bound by the first use. Write $P_i$ for
the first predictions in I83, $C_i$ for the first
integral classes and $L_i$ for the second geometric
transfer. On the doubled top, before an outer twist,
$$
 0\preceq\operatorname{AC}(I_i^{(2)})
 \preceq\operatorname{AC}(Q_i^{(2)})
 \preceq L_iC_i\preceq L_iP_i .
$$
Here $Q_i^{(2)}$ is the second polynomial quotient,
distinct from the scalar image $Q_i$ in (RB3).
The last inequality uses exactness on the
complementary group again. An outer determinant
twists the entire chain and preserves all ranks.

## I86. From the lower bound on the sum to the first quotient

Use I83–85 with $N\ge2$ and a matching positive
preceding space bounded by the source orbit in
the annihilator sense. Its symbol is bounded
by applying leading annihilators to a good
filtration. The [block comparison (RB4)–(RB16)](../../src/chapters/written_rallisbound.tex)
gives a pair map
$$
     \bigoplus_i I_i^{(2)} \longrightarrow \bigoplus_j Y_j
$$
whose cokernel has zero rank at every doubled top.
Use in order the scalar image, graph density, the
two onto maps and (RB12), block product, factorization
and the smaller polynomial quotient.

Two details matter. In $(\Pi_j(t)F,H)$ in (RB12)
the reciprocal $H$ is compact finite. The translate
$\Pi_j(t)F$ need not be. Represent the functional
pulled back from $H$ by a polynomial wave under
(RI3) on the finitely many compact types it sees.
The formula extends to **all** Schwartz waves by
continuity of the section map and (RI3) and density.
Apply it to the translated wave in (RB15). The
integrations are absolutely interchangeable by I84.
Integrating over $A$ first gives the first pairing
against a translated test, then integration over
$S$ gives the second pairing. Thus both radicals
map to zero under every reciprocal test. Such
tests separate by surjectivity of the reciprocal
map. This uses no noncompact translation of a
bare algebraic pair.

In $C^*$ the smaller term is covered by the quotient
by the sum of the two polynomial relation spaces.
The last moment factors through size $N-2$, so
every $(N-1)$-minor is the **zero polynomial** on
that factorization. By (W4) these minors kill the
graded quotient itself. At doubled rank $N$ one of
them is invertible, including the entry test for
$N=2$. No regularity of the smaller descent is needed.

The image of the displayed pair map is a quotient
of the left side, so its top ranks are at most
those on the left. Its ranks equal those on the
right by the cokernel calculation. Apply B6 with
the bounds of I85 and
[(DC3a)–(DC3j)](../../src/chapters/written_paintedcycle.tex).
For $b$ inducing characters counted as in I83 and
$C_0$ the source class with the common twist this gives
coordinatewise
$$
 \begin{aligned}
 \sum_i\operatorname{wk}(L_iP_i)
 &\ \ge\sum_i\operatorname{wk}\operatorname{AC}(I_i^{(2)})
   \ \ge\sum_j\operatorname{wk}\operatorname{AC}(Y_j)\\
 &=b\,\operatorname{Ind}(\operatorname{wk} C_0)
   =\sum_i\operatorname{wk}(L_iP_i).
 \end{aligned}
$$
The last equality uses the independent geometric
count T4–6. Both computations use the doubled type,
the same signature and $\kappa-(q+d)$ in the
insertion. In $B,D$ count the two inducing
characters separately. In $C,M$ use one character
but count both lift tests even if their inputs
are isomorphic. The possible two branches at an
orthogonal insertion are already included in the
induction coefficient.

Each loss in the second chain is nonnegative on
each signed orbit. Hence each has zero rank and
is zero as an effective class. In particular
$L_i(P_i-C_i)=0$. By A-10.4 this detects any
effective difference between zero and $P_i$ at
this fixed signature. Indeed above each contributing
first orbit the test of T5 reads its rank on $P_i$.
Ranks on two complementary effective summands
can only decrease, so neither decreases if the
sum is preserved. Thus $C_i=P_i$ and the first
polynomial and integral classes both equal $P_i$.

For the separate case $N\le1$ keep a good deletion
and its given source and use T7 in place of the double.
The groups in the quotient are finite. On the
oscillator line of character $\zeta$ take the
source projector averaging $\zeta(1,h)\pi(h)$.
It kills compact differences, and its difference
from the identity has image in their span. The
integral inserts this projector times positive
Haar mass. The geometric kernel at the joint
zero point is the entire source and gives the
same test, with the genuine sign retained in
type $M$.

## I87. What the prescribed positive prefix supplies

Fix a record of I88 for a good list. Take the
ordinary signatures and bits, or the starred
signed diagram at the prescribed signature.
Induct on the number of positive dual rows. At
each prefix we obtain the prescribed simple pair,
a polynomial presentation of it, its positive
test space and pairing, and its predicted class.
The proof uses no count of competitors.

Start with the scalar lines of the seed. Use the
trivial line at $(1,0)$ and the determinant at
$(0,1)$ in $B$ before the final bit, the genuine
line at the kernel in $M$, and the trivial line
at the empty $D,D^*$ spaces. There is no extra lift
at a formal empty successor. The Lie algebras
there vanish. A constant filtration gives precisely
that line at zero.

Use the prescribed pre-twist on the previous
space. For two or more rows let $x,y$ be the first
two, $R_0$ their sum with the remaining rows and
$t_0$ the size after two deletions. Set $\lambda_B=1$,
$\lambda_C=\lambda_{C^*}=-1$ and zero otherwise.
With source type $s'$ the sizes are
$$
  N=R_0+\lambda_s,\quad n=R_0-x+\lambda_{s'},
  \qquad t_0=R_0-x-y+\lambda_s .
$$
When the preceding step is a lift it gives the
incoming order $\mu=t_0-\nu'$. Thus
$D=t_0+N-2\nu'=x-y+\delta\ge\delta$
by (PI1), also at a tie. At a finite seed take
an order with this inequality directly. In
particular (PI9) has nonnegative slack $x$ for
$M$ and $x+1$ in the other rows. This verifies
the inputs to I84, so the prescribed integral
quotient carries a positive form and the next
order $n-\nu$. Up to this point zero is allowed.

The preceding pair has the required ideal and
therefore the preceding annihilator bound by
the stable PBW calculation (SR). By I89 deleting
the first row gives the good descent,
including a possible excess one. In the two
$C,M$ tests also use the input determinant twist.
The sector and absolute estimates are unchanged.
Apply I85–86 and then restore the prescribed
output twist. The first class is the geometric
one for the record. At least one term survives
at the prescribed signature by (PT3)–(PT4) in
the ordinary cases and I90 in the starred cases. This is where
nonvanishing enters.

The source is simple. By the [polynomial Howe
argument](../../src/chapters/written_polyhowe.tex)
the nonzero positive integral pair is its simple
head. Explicitly it is a quotient of the polynomial
lift by I85. Split a composition series of the
positive image by the orthogonal complements on
its finite compact isotypes. The real Lie letters
preserve these complements by skew invariance.
Two nonzero simple summands would give two
different maximal kernels of the polynomial lift,
contrary to the graph result. This invocation
requires the nonzero image just proved.

On the **entire** polynomial lift the invariant
central scalar is the larger half-neutral one
by O6a, since the preceding scalar is prescribed.
It is unchanged by the allowed determinant twists.
The polynomial symbol is bounded by I85. Apply
[I40–41](packet-growth.md) with the greatest
stable ideal and its orbit of (SR). Every nonzero
subquotient meets the top. Thus equality of first
classes in I86 kills the kernel of the polynomial
projection onto the integral pair. The simple
pair is killed by the prescribed ideal and its
annihilator has the required bound. This proves
the polynomial presentation for the next step.

Keep the actual radical quotient as the next
test space. Its form and estimates were proved
there in I84. No identification of topologies
via the polynomial presentation is used. All
allowed post-twists, including a last determinant,
preserve positivity and transport the class by
the indicated compact character. The result
constructs the positive pairs one by one. Which
pairs exhaust a fixed signature is a separate
question.

### Application to the painting labels

To apply this construction to a corrected good
painting use the signature and bit correspondence
(PT1)–(PT2) in the ordinary cases. It commutes
with passage to the smaller label including the
first selection bit in a strict alternating step.
In the starred cases use A-11.18–22. The unique
predicted signed term at the given signature has
the preceding signed term on shortening by I90.
These give the same sequence of groups. The
characters of (3.16) are precisely the pre- and
post-twists in the record, and the final bit acts
after the last post-twist. Thus each integral and
each polynomial pair is the one just constructed
at that record, with its predicted class.
