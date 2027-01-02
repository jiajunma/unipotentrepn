# A finite test of the positive inducing columns for Theorem 2.1

[#707](https://github.com/jiajunma/unipotentrepn/issues/707) ·
[#322](https://github.com/jiajunma/unipotentrepn/issues/322) ·
[The columns S1–3](../counting/mixed.md) ·
[The separated-axis identity (S2)–(S6)](../../src/chapters/written_separation.tex) ·
[The required positivity U1](full.md)

[I143](full-axes.md) uses just I25–26, with a fixed
choice of copies for each signed count. I27–29
give an alternative with a special orthogonal group.

We need every simple pair in the packet to occur as a
factor of a positive column. This section proves the
linear algebra implication for the split groups $B,C,M,D$
in the determinant convention of Counting. It also
supplies a test at the split maximal end in $D$, where
the version of CountingScalarAxis in the DAG requires
a positive residual dimension and so cannot be used.
The test uses distributions of **given positive pairs**
and a differential operator of fixed finite order.
It neither evaluates a singular residual trace at a point
nor requires a limit of test supports.

## I25. An exact functional on a single separated box

Let $k_1,\ldots,k_l>0$ be the fixed ordered sizes,
$m=\sum_j k_j>0$. In block $j$ put a slot at each entry
of the string
$$
       \rho(k_j)=((k_j-1)/2,(k_j-3)/2,\ldots,(1-k_j)/2).
$$
Let $a=(a_i)_{i=1}^m$ be the decreasing list of all
absolute entries, with repetitions. Here the values are
**not doubled**. Let $A$ be the set of distinct entries
of the original strings, closed under negation. Let
$\lambda=(\lambda_h)$ be the list of residual Cartan
coordinates. Assume $A\cap\{\pm\lambda_h\}=\varnothing$.
Put
$$
 P(z)=\prod_h(z^2-\lambda_h^2),\qquad
 D_a=\prod_{i=1}^m
   \left(\frac{P(\partial_i)}{P(a_i)}
      \prod_{\nu\in A,\ \nu\ne a_i}
         \frac{\partial_i-\nu}{a_i-\nu}\right).                \tag{I23}
$$
The first product retains every multiplicity among
the $\lambda_h$, including repeated zero. The second
uses a set, so ties among the slots never cause
division by zero.

Take any box with compact closure in the open region
$u_1>\cdots>u_m>0$ on which the separation from the
chosen residual test support holds. On this box
$D_a$ kills every distribution killed by $P(\partial_i)$
for **some** $i$, since all operators commute.
For $x\in A^m$ and a residual distribution $R$ independent
of $u$ it sends $e^{\langle x,u\rangle}R$ to zero unless
$x=a$, in which case it fixes that term. This follows
by substitution in each factor. No distinctness of
the $a_i$ is needed. With $P=1$ the assertion involving
an annihilated distribution concerns only zero.

For a compact smooth bump $b$ in the box with integral
one in $du$, and a residual test density $f$, the single
test on the unprocessed distribution is
$$
        D_a(-\partial)\bigl(b(u)e^{-\langle a,u\rangle}\bigr)
                           \,du\otimes f .                      \tag{I24}
$$
Here $D_a(-\partial)$ denotes the same polynomial with
each derivative negated. Distributional transposition
shows that (I24) extracts $R(f)$ exactly in the surviving
case. The operations do not enlarge support. Though
the box may depend on $\operatorname{supp}f$, the
operator and the scalar extracted do not.

## I26. The coefficient and its signs

For axis signs $s_i\in\{1,-1\}$ use the terms of (S6)
indexed by ordered subdivisions into subsets $B_j$ of
sizes $k_j$ and choices $\epsilon_i=\pm1$ of reciprocal.
Write $x_i=s_i\exp(\epsilon_i u_i)$ and fix a sign bit
$\delta_j$ on block $j$. The dependence on $\delta$
is exactly
$$
       \prod_{i\in T}s_i,\qquad
       T=\bigcup_{\delta_j=1} B_j .
$$
The slots carry the same block marks. In the following
calculation count unordered entries **inside** each
$B_j$ and keep the blocks labelled.

For a fixed assignment, order each block by decreasing
$v_i=\epsilon_i u_i$, which are pairwise distinct.
For an earlier $i$ and later $h$ in this order,
$$
   \frac{|x_i-x_h|}{|x_i x_h|^{1/2}}
       = e^{(v_i-v_h)/2}\bigl(1-s_i s_h e^{v_h-v_i}\bigr).
                                                               \tag{I25}
$$
The product has its largest exponential in the
$v$-order with coefficient one. More precisely the
Vandermonde expansion assigns a permutation of the
string to this ordered block. Swapping an inverted
pair of assigned entries strictly increases the dot
product with the ordered $v$'s. Hence only the
ordered assignment can reach the largest dot product,
and (I25) gives its coefficient. In $u$-coordinates
all these exponents have entries in $A$.

Over all assignments, the dot product with $u$ is
bounded by $\langle a,u\rangle$. Indeed each negative
coordinate can only decrease it, and an inverted pair
of unequal absolute entries strictly decreases it.
Equality forces exactly the vector $a$. The terms
at that vector are in bijection with the following
choices.

1. Bijections of the labelled slots to positions
   with matching absolute values.
2. One arbitrary reciprocal choice at each zero
   slot. At a nonzero slot take the sign of its
   string entry.

For any such bijection the positions belonging to a
block and the reciprocal signs define its assignment.
Its $v$-order has the positive slots in decreasing
order, the possible zero slot between the two
nonzero parts, and the negative slots in decreasing
signed order. This follows since $u$ decreases with
the absolute levels and each block has at most one
slot of a given signed value. Thus that bijection
does give the ordered term of this assignment.
Conversely a term at $a$ gives just these data by
reading its ordered slots. This proves the claimed
bijection and shows that **every** coefficient
there is $+1$ before multiplying by the inducing
signs. In particular no cancellation between equal
absolute values is possible.

For each absolute level $v$ write $n_v$ for its total
number of slots and $b_v$ for its number of slots in
signed blocks. Let $o$ be the number of odd sizes.
For any subset $T$ of the positions multiply the sign
readings by $\prod_{i\in T}s_i$ and average over the
$2^m$ possible $s$. A different subset cancels by
reversing one unmatched coordinate. Consequently,
after (I24) the multiplier on $R(f)$ is zero unless
$$
                    |\{i\in T:a_i=v\}|=b_v
                          \quad\text{for every }v.             \tag{I26}
$$
If (I26) holds and every assignment is allowed, it is
$$
                        2^o\prod_v b_v!(n_v-b_v)! .           \tag{I27}
$$
Indeed independently at level $v$ biject the signed
slots with the marked positions and the other slots
with the other positions. Each odd size has exactly
one zero, giving the remaining factor $2^o$. This
also shows nonvanishing with positive geometric
weights independent of $s,\delta$ in place of unit
weights. One then uses the corresponding weighted
sum over the same bijections in place of (I27).

The $b_v$ determine the number of signed copies of
each size. Descend through the distinct sizes.
After deleting contributions already recovered, a
largest size $k>1$ has two slots of level $(k-1)/2$,
and no smaller size has one of that level. Divide
the remaining count there by two and subtract the
whole multiset of absolute slots of the recovered
copies. For size one read the number of remaining
zeros. Once the same particular copies are marked within
each tie for each count, any subset meeting (I26)
for the chosen column selects just its block marks.
This applies to the suffix convention of
[J4–5](../counting/linear.md) and the prefix
convention of [I132](mixed-plane.md).
Such a subset exists by $0\le b_v\le n_v$. It does
not select the residual pair, whose distribution
remains to be tested.

## I27. The two very even orientations with no residual space

Suppose $D$ has a positive entirely bad partition.
The relevant real group in the Counting convention is
$\mathrm{SO}(m,m)$ with its full determinant-one compact
group. The dual rows are $k_1,k_1,\ldots,k_l,k_l$ with
every $k_j$ even. Fix the **one** component of maximal
isotropic planes specified by the exact parameter in
[P11–12](../parabolic/ideals.md). Use the ordered flag
in that component. The other component will receive
a separate test.

Choose real dual null bases $e_i,f_i$ with pairing
$\delta_{ih}$. Put $t_i=s_i\exp(u_i)$ with
$u_1>\cdots>u_m>0$ and use the element $g$ with
entries $t_i,t_i^{-1}$ on $e_i,f_i$. It lies in the
special group for **every** choice of the signs.
All eigenvalues are distinct, and the Lie centralizer
is the split diagonal $\mathfrak t$. Indeed an
endomorphism commuting with $g$ is diagonal and the
form condition negates the entries on opposite
positions. Each invariant subspace is a sum of
eigenlines by interpolation. Thus the invariant flags
are exactly the assignments of I26 taking the line
$e_i$ for $\epsilon_i=1$ and $f_i$ otherwise, subject
to the chosen final component. An isotropic subspace of maximal
dimension must take one line per pair.

Here and below the component means the orbit under the
whole real determinant-one group. Every isometry
stabilizing the reference maximal plane has determinant
one by the two diagonal blocks $A,A^{-\mathsf t}$.
A basis change inside that plane realizes any smaller
flag of the indicated dimensions, with inverse transpose
on the dual plane. Each interchange of $e_i,f_i$ has
determinant $-1$. Consequently the component relative
to the plane spanned by all $e_i$ is
$(-1)^{\#\{i:\epsilon_i=-1\}}$. There are exactly two
choices for the component of the reference plane,
since a single interchange realizes the other one.
Choose the bases so that the prescribed component
is at relative sign $(-1)^{m/2}$. This can be done
for either prescribed parameter. The choice fixes
the chamber used for the test. It does not change
the parabolic being induced from.

We compute the actual trace here, without using (S5)
or a formula for positive residual dimension. In
(S2) the inducing character is the smooth scalar
$\chi_\delta=\prod_j\operatorname{sgn}(\det_j)^{\delta_j}$.
For a fixed flag $y$ let $A_y$ be the differential
of the action of $g$ on the tangent to the flag
variety there, $m_y$ the diagonal in an adapted
frame and $\Delta$ the modulus of its radical.
There is no eigenvalue one on the tangent. In
the filtration of the algebra by the flag, the
diagonal $\mathfrak t$ is contained in the Levi
and all off-diagonal weights are nontrivial on $g$.
The trace is a smooth function near $g$ with value
$$
       \sum_{gy=y}
        \frac{\Delta(m_y)^{-1/2}\chi_\delta(m_y)}
                             {|\det(1-A_y)|}.                 \tag{I28}
$$

To check the coefficient, use compact probability
on the flag and the measures of (S2a). Locally at
a reference flag write the group variable as a
compact flag section times $mn$. The quotient flag
coordinate of the image of the reference flag is
the first variable, and the density at its zero
is $\Delta(m)\,dm\,dn$ times that flag density.
For a variable flag conjugate by its compact
representative. Evaluating on the incidence of
a fixed flag thus divides this group density by
the flag density of the image. Multiplying by
$\Delta(m)^{-1/2}\chi_\delta(m)$ gives (S2).
Equivalently impose the difference between image
and starting flag coordinates, measured with the
flag density at the common point. Its derivative
in the starting flag variable is $A_y-1$ and in
the group direction is onto. Changing the eliminated
variable to the starting flag now gives (I28).
The ratio is unchanged under a change of flag
coordinates. The inverse function theorem at each
solution and compactness of the flag space ensure
that these are all the contributions on a neighbourhood.
In particular equality of the trace distributions
on this open implies equality of the smooth functions
at these elements by testing small bumps.

Multiply (I28) by
$|\det(1-\operatorname{Ad}(g)|_{\mathfrak g/\mathfrak t})|^{1/2}$.
The tangent, Levi modulo $\mathfrak t$ and the
radical account for this determinant. The last
factor is dual to the first, and
$|\det A_y|=\Delta(m_y)^{-1}$. Hence
$$
 |\det(1-A_y)\det(1-A_y^{-1})|^{1/2}
       \frac{|\det A_y|^{1/2}}{|\det(1-A_y)|}=1 .
$$
On a linear block the remaining paired entries
$x_i/x_h,x_h/x_i$ give exactly (I25). The determinant
sign gives the marked positions of I26. We have
therefore obtained (S6) with unit weights and with
**only** the assignments from the chosen component.

For an assignment contributing at $a$, each block
has exactly $k_j/2$ negative slots and no zero slots.
Thus precisely $m/2$ reciprocal choices are negative.
By our choice of bases **every** contributing
assignment lies in the prescribed component. Use
(I23) with $P=1$. The restriction has removed none
of the summands counted in (I27). The test for
each marked list is nonzero on its own column and
zero on the others. This proves independence within
either fixed exact packet. It would be incorrect to
use the same ordered split frame for extracting
this coefficient on both components.

## I28. The other split cases, including the metaplectic input

Use a relevant plane and $m>0$ in $B,C,M$, or in $D$
with positive residual dimension. Let $R$ be the trace
of a good simple factor in [S2](../counting/mixed.md).
Use all residual test densities, first on any relatively
compact open in a coordinate chart. Choose the box in
I25 with $u_m$ sufficiently large for this support,
simultaneously for every sign. This is possible by
bounding the operator norms of the residual matrices
and their inverses on a compact neighbourhood. All
assignments of the $m$ axes to the linear blocks are
available. In the two determinant-one groups the
remaining dimension is positive. A needed determinant
correction can be made there. In odd dimension one
can use the central negative identity, including on
a line, and in even dimension the good class extends
by S2. Thus conjugation used for correction preserves
the actual good trace.

Here are the lift choices for $M$ in this application.
In the diagonal group of
[J144](../parabolic/mp-levi.md) a real matrix $A$
has a lift with scalar $\zeta^2=\operatorname{sgn}\det A$.
Its product with a residual lift represents the actual
element modulo simultaneous negation. Both actions
on that kernel are $-1$, so their product has value
one there. For each sign choose $\zeta_i=1$ at $+1$
and $\zeta_i=\mathrm i$ at $-1$ and use
$\prod_i\zeta_i$ as the scalar lift of the linear
diagonal. On a positive diagonal exponential the
lift starting at one has scalar one, by the discrete
possibilities in J144. On the $i$-th plane a compact
quarter turn inverts that positive exponential. The
conjugate lift is the lift of the inverted path from
one by uniqueness. The lift of the sign commutes
with the turn since on that compact circle the
action law is the square root of determinant with
ordinary multiplication by [J142](../parabolic/mp-phase.md).
The turn and the residual group commute also on the
cover. This follows directly from the block diagonal
law in (J177). For elements supported in separate
blocks each mixed product of the antilinear parts
is zero, so the correction factor is one in both
orders. Permuting the planes preserves the product
of the $\zeta_i$ by conjugation in the linear
preimage. Thus the all-linear readings use the
**same** factor $\prod_i\zeta_i$ for every assignment.
Divide it out at each $s$ before averaging. Changing
the residual lift changes both the lifted test and
the genuine reading by the same sign. These statements
still hold for the two-point residual group.

For the residual list take the half-neutral coordinates
of the good part. On $B,M$ the bad lengths are odd
and good lengths even. On $C,D$ the bad lengths are
even and good lengths odd. Hence the two sets of
coordinates have opposite residues modulo $\mathbf Z$
even under sign changes. The required disjointness
in I25 follows, including when $a$ has zeros.
Take the full polynomial $P$ of (S5), with value
one for a rank-zero good group. By the incidence
identity preceding (S6), any reading with an axis
in the good factor is killed by $P(\partial_i)$
for such an axis. To apply this after testing,
choose that axis first. The smaller flag conditions
for the other axes are independent of its logarithm
on the box. The determinant factors multiply by
the successive quotients. Hence the equation holds
as a distribution on the product, before pairing
with $f$. No such reading exists at good rank zero.
The others are exactly (S6) times $R$, with the
common phase just handled.

For a restriction in (S3) the local frame bump
of quotient integral one realizes (I24) on the
original group. Cover its support by finitely many
such charts and use a partition before lifting the
test. This gives a finite sum of smooth compact
densities on the group. Apply (I24) and the sign
average of I26. For each
chosen mark list the resulting value on a column
is a fixed nonzero multiple of $R(f)$ for that
list and zero otherwise. The multiplier is independent
of the good simple. The identity holds for every
compact residual test density by a partition into
charts. If a linear combination of column traces
is zero, this gives a zero combination of good
traces for **each** mark list. Good inputs for one
list are pairwise inequivalent positive simple
pairs of the same group. The finite compact
projection argument of
[PositiveTraceSeparation](../../../../sheaf/dag/nodes/PositiveTraceSeparation.json)
therefore kills all coefficients. It applies to
one-dimensional and finite groups as well, by the
full compact action. This proves independence using
only traces on the indicated positive modules.

## I29. What is sufficient for positivity

Let $\mathcal P$ be a finite set of simple admissible
pairs on one prescribed group. Suppose one has at
least $|\mathcal P|$ positive finite-length columns,
every simple factor of which belongs to $\mathcal P$.
Suppose their traces are independent, as in I27–28,
or their classes are independent. Then every member
of $\mathcal P$ has a positive invariant form.
Here a positive column means a pair with an actual
positive definite invariant form, preserving the
compact components and any prescribed covering
kernel.

Indeed a subpair of a column splits as an orthogonal
summand. On each isotype split its intersection by
ordinary finite-dimensional orthogonality and take
the algebraic sum. Real Lie letters preserve the
perpendicular by the skew identity and the compact
operators preserve it by invariance. Thus every
simple factor is a summand, and inherits the form
with the specified actions. In particular this
argument asserts positivity only for factors which
have occurred so far.

Form the matrix with rows in $\mathcal P$, columns
as above, and entries the multiplicities of the
simple summands. A column relation in that matrix
would give a trace relation, since on this finite
sum the traces add and isomorphic positive simples
have equal traces. For the last assertion the ratio
of two positive invariant forms is a scalar by
the finite isotype argument of UH4, so the unitary
actions are identified by integration. No form on
a missing row is being assumed. Independence of
classes works directly using additivity. A matrix
with independent columns has at least as many rows
as columns, and deleting a zero row cannot change
its column rank. Together with the assumed count
this excludes any missing row. The assertion for
the empty set is immediate. No bound on the sizes
of the nonzero multiplicities was needed.

For U1 take the exact packet on the Counting group
at the relevant plane. [S1](../counting/mixed.md)
gives equality of the counts and emptiness in the
non-relevant range. Use the positive normalized
sections of S2 and the membership part of S3 in
I28. At the entirely bad $D$ end use instead the
membership part [B1](../counting/bad.md) on the
specified component, and positive normalized
induction of the scalar lines. Use I27 to give
independence there. This proves the required
positivity on all four split-axis families with
$m>0$. In $C^*,D^*$ for $m>0$ use [S4](../counting/mixed.md). There
the nonempty disjoint sets of simple factors and
the same count already imply the coverage, so
no axis test is used. This supplies the input of
U3 in the Counting convention. In particular the two
computations of I27 apply separately to the two exact
restrictions needed there.

For $m=0$ there is a direct construction at each
record of [I88](good-records.md). In the two starred rows I92 proves
coverage. For the other four rows the alternating
step [I102](ordinary-descent.md) and the orthogonal step I108 give
simultaneous exhaustion by [I109](orthogonal-return.md). Thus in every
case the full good simple is a positive pair of
[I87](doubled-pairs.md), including all nontrivial sector conditions.

For the special orthogonal packet in this good
case the stable ideal is unchanged. In odd
dimension one can replace an odd matrix by its
negative for conjugation. In nonzero even
dimension at least two odd rows supply two zero
weights, hence a zero neutral coordinate, so FC1
gives a unique exact ideal. By [F1](classification.md) each special
simple occurs in a full simple for that ideal
and hence inherits the positive form. Empty $D$
has just its stated scalar line. This argument
requires only occurrence upon restriction.
