# From the two scalar maps to equality of the three cycles

[JAMS 7.11–12 and 10.2–6](https://doi.org/10.1090/jams/1082) ·
[corrected margins](../../../../papers/BMSZ_estimate_proofs.tex) ·
[#3](https://github.com/jiajunma/unipotentrepn/issues/3) ·
[#693](https://github.com/jiajunma/unipotentrepn/issues/693) ·
[the geometric sum](../ac/doubling.md) ·
[the two chains](../ac/equality.md)

## D1. The paired input and the margins

Take the block system of 7.12. In the notation of O1–O2
let $N\ge2$ be the intermediate size, $S$ an intermediate
group, $A,U$ the outer groups of sizes $n,m$, and
$l=n+\kappa$ on the split space $R$. Use any prescribed
contragredient pair $X,X'$ of the given order $\mu$.
For the ambient scalar source take its matrix quotient
when the two genuine actions in the $M$ row cancel.
Use all the compact components and the matching sector
on $A$ in 7.12. For the estimate of 7.11 alone no sector
is needed. A unitary character twist and its inverse on
the reciprocal side preserve every coefficient estimate.

With $\nu$ for $S$ and $\nu'$ for $A$ put
$D=\mu+N-\nu'$, $E=n+m-2\nu$,
$L(D)=\max(2c-D,0)$. The estimates of 6.12 give the
first integral for $D>0$, a paired quotient of order
$n-\nu-L(D)$ and consequently second margin $E-L(D)$.
This last number must be positive for the ordinary test
and strictly greater than $\nu^+-\nu$ for the stronger
test. The table gives the exact conditions supplied by
these estimates, using $n+m=2l$. Its last two columns
give strict **lower bounds** on $\mu$ for the second lift.

| $S$ | $l$ | $(\nu,\nu')$ | $D$ | $E$ | ordinary | stronger |
|---|---:|---|---|---:|---|---|
| $B$ | $N-1$ | $(N-2,n)$ | $\mu+\kappa+1$ | 2 | $-\kappa-1$ | $-\kappa$ |
| $D$ | $N-1$ | $(N-2,n)$ | $\mu+\kappa+1$ | 2 | $-\kappa-1$ | $-\kappa-1$ |
| $C,M$ | $N+1$ | $(N,n-2)$ | $\mu+\kappa+1$ | 2 | $-\kappa-1$ | $-\kappa-1$ |
| $D^*$ | $N$ | $(N-3,n-1)$ | $\mu+\kappa+1$ | 6 | $-\kappa-1$ | $-\kappa-1$ |
| $C^*$ | $N$ | $(N-1,n-3)$ | $\mu+\kappa+3$ | 2 | $-\kappa-1$ | $-\kappa$ |

Indeed $\nu^+-\nu$ is one on $B,C^*,D^*$ and zero
elsewhere. In the last row the first test only asks
$\mu>-\kappa-3$. The ordinary second test with $E=2$
asks $D>2$ there, and the stronger one asks $D>3$.
In the other starred row $E=6$ beats even $2c+1$.
For the lower $C^*$ signatures replace $D$ by $D-2$
and $E$ by $E+4=6$, without moving the outer blocks.
All the ordinary margins and $D+E>2c$ are strict under
$\mu>-\kappa-1$, also at $\kappa=0$ and at the lower
size zero. This proves 7.11 with A03–A04 and justifies
both orders in 7.4 on these systems.

## D2. The ambient sequence and its reciprocal

Use (RB3) with full smooth spaces here. Write $Q_i$ for
the upper scalar Haar quotients including the second
determinant copy in $C,M$. Write $D_j$ for the normalized
scalar series, $D=\bigoplus D_j$ in this section only.
Use $Q_-$ for the sum of the lower scalar full lifts in
$C^*$ and zero otherwise. The scalar calculation gives
$$
             0\longrightarrow Q=\bigoplus_i Q_i
             \xrightarrow{j} D\xrightarrow{t} Q_-
             \longrightarrow 0 .                             \tag{D2}
$$
In detail the first two characters in $B,D$ are
distinguished by the parity of the negative signature.
On the real linear part its connected subgroup has no
nontrivial finite-valued character. On the compact
orthogonal subgroup the two extensions are given by the
two signs, multiplied in the genuine case by the root
character. Indeed restrict first to the kernel and divide
by one such root. The quotient factors through the
ordinary group, whose connected real determinant-positive
part is connected by polar contraction. For $C,M$ use
the trivial ambient character and for $D^*,C^*$ the
powers $-1/2,1/2$ of the complex determinant respectively.
The latter characters are unique by connectedness. This
recovers the choices of (7.21). The diagonal contribution
of O2 is one. It is trivial on a symplectic group or
its diagonal lift, on a quaternionic isometry by the
positive determinant of modulus one, and on the remaining
orthogonal rows because the ambient character is trivial.
The restricted linear characters are exactly (7.12),
with the joint deck action cancelled as in O2.
The threshold (O1) is $\mu>-\kappa-1$ in all rows.

These identifications hold in every specified system.
Transport the split plane and orthonormal adapted bases
as in C1. On a covered symplectic compact use the
determinant root in that basis and on the reversed
compact use its inverse. The identifications extend over
the polar factors by the lifted paths of C8. The
intermediate action on the doubled oscillator uses
only that split space. The separate actions are the
ones in (RB13), by the direct symplectic sum and
vacuum comparison. Any change of these coordinates
is implemented on the waves, and using the reciprocal
map on the tests preserves the given pairing. Carry
Haar along or rescale by a positive constant. These
changes identify the radicals. The ambient character
$\det_R$ in the second $C,M$ term restricts to
$\det_A\det_U$ on the two blocks. This accounts for
the twist on the input of the first integral **and**
the outside twist on the final action.

The map $t$ has a continuous linear section by S6.
There is also a continuous surjection
$$
                  j':D'\longrightarrow\overline Q
$$
with a continuous linear section. Here $D'$ is the
reciprocal series sum. Use its bilinear compact pairing
with $D$ and the scalar positive pairing of $Q$ with
its conjugate. On compact types take the transpose of
$j$. The conjugate of the reciprocal compact model
identifies with the original compact model. The matrix
of the transpose in these metrics is consequently the
finite adjoint after conjugating the output. On the
matching types the singular values and their inverses
are polynomially bounded by (S6), including each twist.
Off these types take zero. Compact summation as in S6
gives both the indicated map and a continuous linear
section. The transpose identity extends by continuity
from the compact-finite vectors. It implies equivariance
under all of $R$ since the two pairings are invariant
and separate the vectors. There is no requirement that
either chosen linear section intertwine.

## D3. Taking the two radicals

For one summand of $Q$, (RB13) and the two-order
calculation of [I6](integrals.md) identify the star
product of $X$ with that summand with the actual two
integral lifts, twisted on the indicated blocks. In
particular both sides are quotients of the very same
completed tensor of $X$ and two Schwartz spaces, by
the same closed left radical. This uses D1 for absolute
integrability and the common scalar Haar choice in D2.
For the finite sum the star pairing is diagonal in the
scalar indices. Each radical can be tested separately
by setting the other reciprocal coordinates equal to
zero.

Let $Z$ denote the sum of these actual iterated quotients
with the outside twists and let $Y$ now denote the sum
of the small normalized inductions in 7.12, one per
$D_j$. Use 7.5 with the characters in D2. Write
$\mathcal B_Q,\mathcal B_D$ for the two star pairings
before dividing out their radicals. On completed tensors
we have
$$
 \mathcal B_D((1\otimes j)v,w)=
             \mathcal B_Q(v,(1\otimes j')w).                  \tag{D3}
$$
Indeed on pure tensors the integrands agree at each
first-block element by the transpose identity and
equivariance. The integrals converge by D1, D2 and
7.4–5. Extend by density and continuity. The tensor
of $j'$ is onto by its continuous section. Thus the
preimage of the left radical of $\mathcal B_D$ is
exactly the left radical of $\mathcal B_Q$. We get a
continuous injection $Z\to Y$ on the actual quotients.
It respects the entire $U$ action and therefore all
Lie directions on compact types. In $B,D,C,M,D^*$ it is
onto by (D2). In every case it is a closed embedding
by B4. Indeed $Z$ is smooth of moderate growth with
compact-finite module of finite length by applying 6.12
and V6 twice, and $Y$ is smooth of moderate growth by
O4. This uses no exactness assumption on a star functor.

On compact types this is exactly (RB14). Use a polynomial
wave and a compact-finite vector of $X$. Its image in
$Q_i$ is the polynomial scalar projection, then apply
(RI5), and on the small compact picture use the radial
cutoff formula of O6. The scalar transpose of any
finite reciprocal test is represented by a polynomial
wave under (RI3) by SQ2. Substitution into (D3) yields
(RB15), now with the actual reciprocal vector in $X'$.
In the $C,M$ determinant copy the first-block factor
is $\det_A$ in the integral, and the second-block
action is tensored with $\det_U$. The two slots must
both be retained even if there is an isomorphism of
the input pairs.

## D4. The full smaller lifts

Let $J=Y/Z$ with the quotient topology. It is zero in
the first three rows of (RB3). In the last row the open
projection
$$
          X\widehat\otimes D\longrightarrow Y
                     \longrightarrow J
$$
kills the image of $1\otimes j$ by D3. The decomposition
of (D2) as topological vector spaces by the section of
$t$ identifies its tensor with the sum of the two
completed tensors. This follows by tensoring the two
mutually inverse continuous linear decompositions.
We obtain a continuous surjection from
$X\widehat\otimes Q_-$ onto $J$. It is open since its
composite with $1\otimes t$ is open and $1\otimes t$
is a continuous surjection. It kills simultaneous $A$
differences, since the star pairing does so by Haar
translation and $t$ intertwines.

By 7.10 the individual terms of $Q_-$ are the full
smooth scalar lifts on the same $R$. Write their test
spaces as products of the two smaller oscillators by
(RB13). For each lower signature the composite from
$X$ tensored with these two Schwartz spaces kills the
closed spans of the simultaneous $A$ differences and
the simultaneous smaller group differences. The
groups commute. Dividing by the two closed spans
successively gives the quotient by the closure of
their sum. Indeed for a quotient by a closed subspace
$L$ the inverse image of the closure of the image of
$M$ is $\overline{L+M}$, by openness. The completed
tensor quotient calculation of I6 identifies the first
step, in the other order, with the tensor of the first
**full** smooth lift and the second oscillator. The
second step is the next full smooth lift. We have proved
the continuous open equivariant surjection
$$
 \bigoplus_{S_-}
       \check\Theta_{U,S_-}\bigl(\check\Theta_{S_-,A}X\bigr)
                          \longrightarrow J .
$$
The statement includes $N=2$, when the lower group has
size zero. All identifications of maps use the actions
on their given tensor representatives. Together with D3
this proves every part of 7.12. On taking compact-finite
vectors the sequence and the surjection remain exact.
Lift a vector arbitrarily and apply the sum of the
compact character projections of the finitely many
types of that vector. The projections are finite under
compact translation and commute with all the maps.

## D5. Specializing to a good descent

Now take the good descent of Definition 10.1. Write
$p,q$ for the first two columns of $\mathcal O$, with
source orbit $\mathcal O'$. Use the size shift $\kappa$
of (10.1) and assume the source is bounded by
$\mathcal O'$ with $\mu>-\kappa-1$ in the given pairing.
For $N\le1$ use the finite projector of T7. Suppose
$N\ge2$.

In case the source is metaplectic split both smooth
spaces by the two continuous idempotents of the deck
element. Different eigenspaces pair to zero by invariance.
The two restricted pairings are nondegenerate with
unchanged estimates, and the length and orbit bounds pass
to either summand. The nongenuine summand gives zero for
the algebraic and smooth quotients, since the oscillator
has the negative deck sign and every tensor is a scalar
multiple of a compact difference. Its integral pairing
is zero as well. On each geometric fibre the deck lies
in the kernel group, with the same vacuum sign, so the
prediction is zero there also. Work on the matching
part, possibly zero. This projection applies throughout
to the given right-hand tests too.

Take $U$ of source type with both signature sizes
increased by $\kappa$. By T3 the induced orbit
$\mathcal O''$ has good descent to $\mathcal O$ and
$\kappa\ge c_2(\mathcal O')$, $\kappa>0$, even in
the starred rows. Indeed in the quaternionic cases
$\kappa=N-n$ is a difference of even dimensions. The
residual split space exists by the paired frame
construction. Reversing the first form and its $L$
makes the ambient signature $(n+\kappa,n+\kappa)$,
with full even orthogonal group in the row of two odd
orthogonal blocks. Substitution gives exactly the
values of $l$ in D1. These are the prescribed blocks
and orbits. The family in 7.12 is indexed by all
intermediate signatures in $B,D,C^*$, once by the
balanced signature in $D^*$ and twice in $C,M$, the
second time using the determinant on the input and
outside on the output. The $C,M$ determinant twists
preserve orbit bounds and ranks. Indeed use the same
filtration and tensor its compact action by the
character, since the differential of this twist is zero.
There are two normalized inductions in $B,D$ and one
otherwise. Denote their number by $r$. Each actual
normalized section uses exactly the source Levi
extension in 9.5 with its chosen linear character, by
O2 and D2. All the hypotheses for 7.12 and 9.5 are
now satisfied on this fixed family.

For $C^*$ take the quotient $J$ of D4. The two successive
full smooth lifts through each smaller source are covered
on compact types by the two successive polynomial lifts.
For the first use V6. Tensor its surjection with the
second polynomial space. Taking the compact differences
and Lie images is right exact, since every representative
lifts. Apply V6 to the second projection. These applications
have finite-length inputs by W4 and V6 and need no
regularity of the lower descents. Filter the last
polynomial lift by W4. Every minor of order $N-1$ in its
last moment $f^*f$ is zero as a polynomial, since the product
factors through size $N-2$. Indeed in the expansion of
a determinant of the composition every choice of distinct
intermediate indices would require $N-1$ of them. Thus
the minors kill the upper symbol, the associated graded
of the lift and the sum followed by the image filtration
on $J$. At $N=2$ these are ordinary matrix entries.
The actual compact-finite $J$ is already bounded by
$\mathcal O''$ as a quotient of the normalized sections
by 9.5. At every signed point of that top the rank is
$m-p=N$ by T3. One of the minors is a unit locally, so
its entire graded localization is zero. Independence
of good filtration gives
$\operatorname{AC}_{\mathcal O''}J=0$ in the full
group, even if the lower lifts have several maximal
support orbits.

## D6. The same weak ranks and the full equivariant classes

Use $I_i,S_i,A_i$ for the three first cycles in the order
integral, full smooth, algebraic. Take superscript $(2)$
for a lift of the **first integral** pair before the outside
twist. Write $D_i,L_i$ for the two geometric maps and
$P_i=D_i(\operatorname{AC}_{\mathcal O'} X_i)$ with
$X_i$ the actual first input, including its prescribed
twist. W5 and V7 applied twice give
$$
 \begin{aligned}
  0&\preceq I_i\preceq S_i\preceq A_i\preceq P_i,\\
  0&\preceq I_i^{(2)}\preceq S_i^{(2)}
        \preceq A_i^{(2)}\preceq L_i I_i\preceq L_i P_i .
 \end{aligned}                                                \tag{D6}
$$
Both applications give the corresponding orbit bounds.
For the second, the first integral pair has the required
order by D1 and its actual pairing and projections by
6.12. Ordinary convergence suffices. The final inequality
uses exactness on the compact kernel group in the fibre
formula. Every difference is represented by an actual
class, with all stabilizer actions.

Let $Y_0$ be the signed induction of the original
matching source weak cycle. By 7.12 and D5, additivity
on the exact compact sequence and 9.5 give
$$
  \sum_i\operatorname{wk} I_i^{(2)}
     =\sum_{j=1}^r\operatorname{wk}
           \operatorname{AC}_{\mathcal O''}(Y_j)
     =rY_0 .
$$
Here $Y_j$ are the actual normalized inductions and the
outside determinant on one summand preserves its weak
ranks. The two linear characters in $B,D$ give identical
weak cycles by 9.5. For the precise equality on these
$Y_j$ see [(DC3a)–(DC3j)](../../src/chapters/written_paintedcycle.tex)
and the [layer comparison](../../../../sheaf/dag/nodes/DoubledRankInduction.json).
There $b=r$ counts inductions. It never multiplies the two
determinant tests for $C,M$ a second time. In the local
rank formula take a reduced source layer. In the common
lattice for the two axes take the whole source symbol.
The full fibre computation of 10.5
on the same signatures gives
$$
                    \sum_i\operatorname{wk} L_iP_i=rY_0 .
$$
Both equalities keep both $C,M$ tests, even if the source
or the chosen prediction is zero. They take place on the
same signed top orbits of the same group.

Fix any such orbit. The ranks of $L_iP_i-I_i^{(2)}$
are nonnegative integers by (D6) and their sum is zero,
so every rank is zero. This gives each test separately
and hence all of 10.6. A class represented by an actual
finite-dimensional stabilizer module of dimension zero
is zero. Thus every one of the effective successive
differences in the second chain vanishes in the full
group, without any injectivity claim for weak ranks on
virtual classes. In particular $L_i(P_i-I_i)=0$.
The class $P_i-I_i$ belongs to the interval between
zero and $P_i$. By 10.4 a nonzero class in this interval
cannot have zero second lift. Hence $I_i=P_i$ and the
same argument on the first chain gives
$$
                         I_i=S_i=A_i=P_i .
$$
Choose the requested intermediate signature and untwisted
input. This is 10.2 in the full equivariant group, with
the projection in D5 restoring arbitrary source sectors.
The argument includes zero source, absent signed orbits
and any finite multiplicities.
