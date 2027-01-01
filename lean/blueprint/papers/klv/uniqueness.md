# Recovering bar and the normalized columns

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Two block operators](matching.md) · [Integral](frames.md) · [Nonintegral](nonintegral.md)

We prove equality of the two bars in C4 without assuming
an algorithm for real group polynomials. The order used
for induction is **ambient flag orbit dimension**. We do
not identify the closure orders of the two spaces. In
particular a sum of the two factor dimensions need not
be an ambient dimension plus a fixed constant.

## U1. Columns without a complex descent

Write $\Theta_y$ for the action of $\theta$ read in
the marked Cartan. For now use one ambient flag at
a system $R$. A complex descent means a simple complex
$\alpha$ with $\Theta_y\alpha<0$. In its absence let
$J_0$ be the set of real simple roots and let $F$ be
the root subsystem they span. Then all roots of $F$
are real and all other positives are sent to positives.
Indeed $\Theta_y$ is minus the identity on the span
and sends each remaining simple root to a positive
root outside that span. Therefore the image of a
positive root outside has a strictly positive simple
coefficient outside the span and cannot be negative.
In particular $F$ is exactly the real subsystem.

The partial parabolic $P_F$ of this flag is stable under
$\theta$. Its orbit under the compact complex group is
closed in the partial flag variety. To see this apply
$\theta$ on parabolics of this type. It preserves the
type since it fixes one such parabolic and respects
conjugacy. Its fixed locus is smooth with tangent
the fixed subspace. In analytic coordinates centered
at a fixed point, average the coordinate map with
its transform by the involution on source and the
linear involution on target. The derivative remains
the identity, giving linearizing coordinates. On
$\mathfrak g/\mathfrak p$ the fixed space is the
image of $\mathfrak k$ by averaging a representative.
Thus every compact complex orbit in the fixed locus
is open there, hence also closed. These are algebraic
orbits and the conclusion holds for Zariski closure,
since an algebraic orbit is open in its Zariski closure
and dense there also in the ordinary topology by the
smooth open charts and lower dimension of the boundary.

It follows that in any boundary row of the column
of the ambient bar on $E_y$ the underlying flag can
be taken in this same parabolic. This uses M5 and
continuity of the partial projection. For such a
flag $x$,
$$
         \Theta_x=\Theta_y w,\quad w\in W_F,\qquad
   d_y-d_x=\tfrac12\big(\ell_F(w)+\operatorname{rank}(1-w)\big),
                \quad d_y=\dim J y.                              \tag{K26}
$$
For the first assertion choose stable Cartans in the
two flags and take a conjugator in $P_F$ identifying
both marked flags and Cartans. Such a conjugator exists
by the flag description of the Levi quotient and
unipotent conjugation in the Borels of F2–F3. Its
inverse times its transform under $\theta$ normalizes
the initial Cartan inside $P_F$. The Weyl part is in
$W_F$ by the parabolic root decomposition. This gives
the formula, since $\Theta_y$ commutes with $W_F$.
On the span of $F$ the new involution is $-w$, and
on its orthogonal complement it is unchanged. Thus
$w^2=1$, the split dimension drops by the indicated
rank and the number of positives sent negative drops
by the indicated length. All positives outside $F$
stay positive under both maps, since $W_F$ preserves
their set. This proves (K26) by R6.

The same conclusion holds for **every** off-leading
row of the tensor bar of C4 on this column, even
before we know whether it lies in the ambient closure.
Indeed the real systems in the factors are their
intersections with $F$. They are standard subsystems
for the restricted positives. One may take a linear
functional zero on $J_0$ and strictly positive on
the other simple roots. Its zero sets cut out exactly
these subsystems, and taking a positive expansion in
the factor simple roots shows that each is generated
by the simple zeros. Every remaining positive in that
factor is sent positive by C1. Apply the preceding
closed-orbit argument in each factor. The two Weyl
elements, transported by $z$, multiply to a $w\in W_F$
and the involution formula holds on the entire Cartan
by C1. The dimension calculation in the ambient
group uses just that formula. At least one factor
has strictly smaller dimension in an off-leading
row, so its Weyl element is nonidentity by the factor
calculation. The two elements act on independent
blocks and cannot cancel. Hence (K26) gives strict
ambient decrease for either bar in these columns.

## U2. Relations on the first possible difference

For all systems form the semilinear difference $D_R$
of ambient bar and the transported tensor bar. Suppose
it is nonzero and take the smallest ambient dimension
$d$ of a column with
$$
                         D_y=D_R E_y\ne0 .
$$
A letter such as $y$ here includes the system label
at the flag. If there is an integral complex descent,
R5 expresses $E_y$ as $U_\alpha E_l+v^{-1}E_l$
with $d_l=d-1$. If it is nonintegral, S3 gives $E_y$
as the change of the lower symbol for the adjacent
system. Both contradict minimality by C4. Therefore
U1 applies. The leading terms of the two bars cancel,
and every remaining row satisfies (K26) with $w\ne1$.
This already excludes a column with no real simple
roots.

Consider a real simple $\alpha$ in this column.
If nonintegral and paired as in S4, apply the reverse
(K22) to the endpoint on the other side. It produces
$E_y$ minus $v^{-1}$ times the endpoint on this side.
Both endpoints have dimension $d-1$, a contradiction.
In the ordinary nonintegral case the change maps
$D_y$ to the difference column of the same dimension
in the adjacent system by S3 and C4. In the integral
case R5 gives the following alternatives.

* For a nonextending open character,
  $U_\alpha D_y=0$.
* For an extending character with separate endpoints
  the equation on either lower symbol gives $D_y=0$,
  which is impossible here.
* For an extending character with exchanged endpoints
  let $y^*$ be the other extension. The equation on
  the lower symbol gives $D_{y^*}=-D_y$, and then
  (K16) gives
  $$
                    U_\alpha D_y=-(v+v^{-1})D_y .                \tag{K27}
  $$
  In this substitution the lower term is zero and
  the two upper coefficients are conjugated by bar.
  In particular it would be incorrect to impose the
  zero eigenvalue on these columns.

There is an extra restriction in the last case. For
every other **integral** real simple $\beta$,
$$
                   \langle\alpha,\beta^\vee\rangle
                                \text{ is even}.                  \tag{K28}
$$
Indeed $y^*$ tensors the character by $a_\alpha$.
At $r_\beta$ this changes (K15) by
$(-1)^{\langle\alpha,\beta^\vee\rangle}$, since its
rank-one matrix is $\beta^\vee(-1)$ and we test by
a root. For an odd integer one extension is therefore
extending for $\beta$ and the other is not. If its
endpoints are separate, the extending column is
zero. Otherwise the two columns have different
$U_\beta$ eigenvalues, zero and $-(v+v^{-1})$.
Either possibility contradicts their being nonzero
negatives of each other in a free Laurent module.

## U3. A largest row

Among all the nonzero entries of these difference
columns of dimension $d$, across all $R$, choose
a row $x$ of largest ambient dimension. For every
$\alpha\in J_0$ the row cannot be a complex ascent,
that is, complex with $\Theta_x\alpha>0$. At an
integral root the coefficient at the higher symbol
in $U_\alpha D_y$ would then be the nonzero coefficient
of this row. There is only one lower symbol matched
to that higher symbol, and the higher row has zero
coefficient by maximality. This contradicts either
eigenvalue of U2. At a nonintegral root S3 gives the
same contradiction in the next system, since in
this complex fibre it is a permutation raising that
dimension by one. The new column has dimension $d$
by U2.

On $F$ we have $w=-\Theta_x$ by (K26). Let $I$ be
the simple roots in $J_0$ imaginary at $x$. Then $w$
negates each member of $I$ and sends every other
simple root of $F$ to a positive root outside their
span. This uses exactly the absence of a complex
ascent. As in U1 the positive roots made negative
are precisely $F_I^+$. Therefore $w$ is the longest
element of $W_I$. Indeed the longest element there
has that inversion set, and the signs of all roots
determine a Weyl chamber, whose Weyl stabilizer is
trivial. In particular $I$ is nonempty. Each member
is integral since an imaginary label with a
nonintegral pairing would require S2 on that line,
which U2 excluded at the real source.

For $\alpha\in I$ compact at $x$, the scalar in R5
forces the case (K27) of U2. At a noncompact
$\alpha\in I$ the higher rows are absent. If the
endpoints are exchanged, the equation on either
higher row in (K16) forces the coefficient to be
zero. If they are separate, the sum of the two
lower coefficients must be zero by the higher row
equation. Thus the other endpoint has the opposite
nonzero coefficient and the lower equation has
eigenvalue zero. In particular at a noncompact
member the source is nonextending. These tests
hold at every largest row in this column.

## U4. The imaginary simple roots are isolated

First, a compact member $\alpha$ of $I$ can have
no neighbor in $I$. By (K28) an adjacent edge must
have Cartan entry $-2$ in this direction. The only
possibilities among the given root systems are
as follows. In type $C$ the long root is twice a
coordinate. At the real choice on a single split
axis its sign $a_\alpha$ is trivial, also in the
cover, contradicting the exchange required by
(K27). For this assertion reality of a single
coordinate root means that its axis is split and
the compact scalar is a sign, by T3. In type $B$
the neighbor $\beta$ is short. It cannot be compact
at $x$, since then (K28) in the reverse direction
would have the odd entry $-1$. If noncompact, its
two endpoints must be separate by U3. But in the
real Cartan for a short letter the two opposite
real lines admit simultaneous sign change with
all other lines fixed. This is a compact isometry
of determinant one in the full special group and
$\beta$ evaluates to $-1$ there. Thus its endpoints
are exchanged. This eliminates both possibilities.
The list follows directly from the simple coordinate
roots $e_i-e_{i+1}$ with last root $e_n$ or $2e_n$,
and the single edges in the linear and even orthogonal
cases.

If an edge remains in $I$, both members are therefore
noncompact. Order them $\alpha,\beta$ so that
$\langle\beta,\alpha^\vee\rangle$ is odd. Such a
direction exists for every edge in the list. Pass
to the other endpoint at $\alpha$ in the same column.
It still has a nonzero coefficient of the same
dimension by U3, and its involution is unchanged
since the new marking differs by $s_\alpha$ and
$\Theta_x$ fixes $\alpha$. But now $\beta$ is compact.
Indeed in this imaginary subsystem the eigenvalues
of $\theta$ on root letters multiply in each
nonzero root bracket. Along the string from
$\beta$ to $s_\alpha\beta$ they are multiplied
by the negative sign of $\alpha$ an odd number
of times, using the nonzero successive brackets
of the rank-one string. This contradicts the
preceding paragraph. Hence $F_I$ consists of
independent rank-one systems, $w=\prod_{\alpha\in I}
s_\alpha$ and
$$
                            d_y-d_x=|I|.                          \tag{K29}
$$

Next every member of $I$ is noncompact at $x$,
including an isolated one. Use a bar actually
having a nonzero coefficient here, which exists
since the difference is nonzero. For the ambient
bar use the common stable parabolic in U1. In its
Levi quotient the source Cartan has all roots
real. At the row the only imaginary roots in that
Levi are $\pm I$, because the fixed space on the
root span is exactly the span of $I$. The fixed
Cartan dimension has increased by $|I|$. For any
such Levi with $N$ positive roots the fixed Lie
algebra dimension in the notation of R6 is
$$
              (a-s)+N+c-n .
$$
The involution of the quotient is fixed. Equality
of the two dimensions therefore gives
$|I|+c-n=0$, while $c+n=|I|$. Thus $c=0$.
When the nonzero coefficient is in the tensor bar,
make this argument in the two factor Levi quotients
of U1. Every member of $I$ lies in one factor and
is simple there by C2. The factor Weyl elements in
(K26) are the products of the corresponding
reflections by independence of the blocks. Hence
the increases, imaginary lists and dimension
identities are exactly the same in each factor
with its own subset of $I$. Compactness agrees
by C1. This proves the assertion in either case.
In particular U3 now says that the source character
is nonextending at **every** member of $I$.

## U5. The last coefficient

We show that neither bar can have the coefficient in
U4. First try the ambient bar. A nonzero entry would
put the row in the closure of the column orbit. Forget
the lines in $I$ simultaneously. The fibre is a
product of $|I|$ projective lines, since the simple
rank-one groups for independent Dynkin components of
this Levi commute and the central quotients act
trivially on the lines. This follows also by the
product of the two affine charts of each rank-one
factor. At the real choices in the source the orbit
in that fibre is open of dimension $|I|$. At the
noncompact imaginary choices in the row its orbit in
the fibre is finite. In fact the rank-one projections
of the stabilizer Lie algebra are the rotation tori
of R3 and contain the independent generators of all
of them. For the noncompact imaginary lines they
are the diagonal tori fixing the points. All other
letters in the parabolic radical act trivially on
the fibre. At the open choice the connected torus
orbit is the product of the punctured lines. It is
preserved by the full partial stabilizer by uniqueness
of the open orbit.

By (K29) the two projected orbits have the same
dimension. The row projection lies in the closure
of the column projection, so they are equal. Indeed
a boundary orbit has strictly smaller dimension,
also for finitely many permuted components. Over
this common orbit the column closure is the entire
product bundle since the fibre orbit is dense.
The portion over this orbit is open in the closure.
Use local sections of the compact complex group
over the partial orbit, and local frames of the
right torus, to test the middle extension there.
In each rank-one direction the two boundary
punctures have mutually inverse nontrivial
multipliers by failure of (K15). Here scaling the
frame causes no ambiguity since the coroot is
integral. More explicitly, lift the fibre using
the product of the rank-one groups at a source
representative and hold the other lines fixed.
The meridian is the rotation circuit of R4. On
changing the other open lines these circuits are
conjugate by the commuting rotations. In a product
of punctured discs any two local frame choices
extending over the discs have ratio of zero winding
along each small meridian.

Consequently the middle extension on this portion
has zero stalks at every boundary. The complex
of a nontrivial meridian on a punctured disc is
acyclic and stays so after tensoring with the
other local factors. The local system is rank
one, so on the product its representation of the
fundamental group is the product of the individual
characters. The dual has the same vanishing, proving
the middle extension assertion by T4. It follows
that $B_y$ agrees with $E_y$ on all rows over this
partial orbit. Every other term of $B_y-E_y$ lies
over the closed boundary of its projection, which
is preserved on passing to bar by M5. Applying bar
to the equality with these remaining terms gives
zero coefficient at $x$ in $\overline{E_y}$,
a contradiction.

For the tensor bar apply exactly this projection
in each factor with nonempty subset of $I$. The
factor dimension difference is the size of that
subset by (K26), and every source test fails there
also by C3. The preceding argument forces the
corresponding factor coefficient to vanish. There
is at least one such factor. This contradiction
proves $D_R=0$ for every system.

## U6. The two normalized bases

On each copy the image under (K23) of
$B_b\otimes B_g$ is now bar fixed. In its expansion
on all the ambient symbols its leading coefficient
is one at $\Phi_z(b,g)$, and every other coefficient
belongs to $v^{-1}\mathbf Z[v^{-1}]$ by (K10) in
the two factors. By the uniqueness in M5 it is
exactly $B_{\Phi_z(b,g)}$. Thus the **whole** change
of basis on the primed symbols is block diagonal in
(K23) with the stated tensor matrices. This includes
its value at $v=1$. The argument used Laurent
identities before specializing. It did not infer a
basis statement from the abstract Weyl character.
