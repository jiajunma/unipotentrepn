# Full Levi factors in the isometry groups

[Normalized sections](sections.md) · [One plane](one-plane.md) · [Linear induction](linear.md) · [LA1–LA7](../ac/levi.md) · [#508](https://github.com/jiajunma/unipotentrepn/issues/508) · [#509](https://github.com/jiajunma/unipotentrepn/issues/509) · [#511](https://github.com/jiajunma/unipotentrepn/issues/511)

## Q1. The joint boundary

Fix a real isotropic flag for $B,C,M,C^*,D,D^*$. Take the
positive planes from the outside in, of successive complex
sizes $n_h$. Let $X$ be an admissible finite-length pair for
the whole Levi, including the central identifications. Bound
its good symbol by the product of the linear closures with
columns $c^h$ and the residual closure of shape $\nu$.
Use positive columns, even for quaternionic blocks. Start
with $\nu$ and apply (I) to the entries of the concatenation
of the $c^h$, **from the end**. Call the result $D$.

For a finite equivariant symbol $N$ supported on this bound
define $\Phi(N)$ to be the class obtained by the punctured
covariants of N5 and specialization in $s$. It is defined on
the integral group of symbols, without requiring a realization
of $N$ by a pair. Indeed N5 applies to any such finite module
using powers of the ideal of the bound. Compact averaging and
S2 give exactness on classes. For the symbol of $X$ this is
the class of the actual normalized induction by N6.

In the punctured image the positive primary space of size
$n_h$ carries
$s\alpha_h+Z_h/2$, the opposite carries the negative
transpose, and the residual block carries $y'$. The factor
$1/2$ is from the trace pairing in N4. Scaling by it preserves
all rank bounds, equality loci and homogeneous symbol fibres
up to the degree isomorphism. The cumulative primary spaces
give the entire prescribed complex flag of LA3. Retain this
flag on taking closure. Projectivity, applied to the closed
incidence, puts the special support inside its central image.
The central incidence is exactly the image after refining each
linear quotient by the strictly descending layers of LA2.
Thus the support is bounded by the induced closure of $D$.
If any input rank drops identically on a component of the
support, every lift of this component misses the target top
by LA3. For arbitrary support off the joint top use the
finite union of all strict product closures. This proves
boundary vanishing. In particular, (L1) gives the same bound
for the annihilator of $I(X)$ and of every subquotient.

Here is the descent to **joint** top classes. Restrict the
reduced ideal layers of two virtual symbols to the open union
of the joint tops. The simple factors of the resulting
equivariant bundles on each orbit are the simple factors of
their stabilizer representations by B3. For each subbundle
pull it back to a submodule by taking the kernel of restriction
to the quotient on the open set. Its restriction is the given
subbundle by clearing denominators on principal opens, as in
S1. Equal classes mean equal simple multiplicities after
moving the negative terms to the other side. For two matched
factors use the graph of a bundle isomorphism and pull it back
in the direct sum. Both projections have kernel and cokernel
on the strict boundary, so the difference of the two classes
is represented there. This works one orbit at a time since the
top orbits are disjoint and open in their union. Applying the
previous paragraph shows that the output class on every top
depends only on the joint input classes.

## Q2. Why the column calculation computes the original module

It suffices to treat simple joint factors by exactness of
normalized compact sections, B4–B6 and Q1. Work on the product
before the finite central quotient. LA6 gives a decomposition of
each simple joint factor into an external product of actual simple
linear pairs and an actual residual pair. For the central signs
the eigenspace splitting is invariant and simplicity selects
one choice. Triviality on the common kernel is precisely the
matching rule. The product bounds apply to each factor. Indeed
intersection and image filtrations preserve the support bound
under subquotients, all good symbols have the same support,
and a product filtration has support the Cartesian product.
For the latter assertion the associated graded is the tensor
product by splitting the filtered vector spaces, and each point
fibre is the tensor of the point fibres over $\mathbf C$.
A nonzero module has nonempty support.

Replace **each linear symbol** by the virtual sum from LA4.
Every term is the symbol of a normalized linear induction
from finite-dimensional column factors. The difference has
zero class on its top. Tensoring the identity with the other
symbols preserves equality modulo the joint boundary, by
exactness over $\mathbf C$. Equivalently filter by the
separate radical ideals in succession. B4 identifies the
resulting classes with those from powers of the joint ideal.
The residual factor has stayed an actual pair throughout.
Q1 allows these replacements before computing any output
coefficient. This justifies the use of a formula on actual
inductions at the next step, including for negative integral
multiplicities.

Apply N2 first to the finer parabolic inside each linear
block and then to the flags above the residual space. The
first evaluation of the finer induction gives the linear
inductions just constructed. The second adjoins the successive
columns, innermost first. Unused external factors pass through
the section construction since regular functions use finite
sums of coefficients, and the inner compact and Lie actions
on those factors are trivial. For the quotient use exactly
the matched central actions. The determinant character $w$
of a linear cover factors as the product of the column sheets
and has zero infinitesimal action. The normalized half traces
agree on the finer Levi by the invariant radical sequence of
N2. Thus the comparison is on the given normalized modules,
at the given parameters, including singular ones.

## Q3. The two output formulas

On the full groups test a signed orbit $F$ of shape $D$.
Invert (I') one column at a time in reverse construction
order. At a step read the two counts $W$ at length $q+2$.
Require $(e,e)$ at length $q+1$. At positive $q$ restore
the length-$q$ counts by adding $W+(e,e)$ to the current
ones. Shift the longer rows back by two, discard length zero
and keep the shorter rows. Check the required intermediate
shape, signs, signature and the forward rule. Failure gives
zero. At $q=0$ only the positive lengths are tested, with
no artificial sign bound on a length-zero row. This is a
partial function, so there is at most one residual signed
ancestor $F'$.

For the strong class on each lifted summand use the actual
linear action of the column tensor factor at zero. At every
step with diagonal subgroup $R$, take representatives $i$ for
the $R$-orbits of the roots over the tested point. With the
transporters of U5, root stabilizers $R_i$ and retraction
$\pi$, use the operator
$$
      C\longmapsto\pi^*\!
        \sum_{[i]}\operatorname{Ind}_{R_i}^{R} h_i^* C_i .
                                                               \tag{Q}
$$
Here $C_i$ is the joint coefficient at the transported Levi
point. The unused actions are carried along. This is U5
at each stage, justified by Q2. Extend by integral linearity.
Independence of the lifts follows from Q1 applied to the
difference at the original Levi, including if the entire
original coefficient is zero. Thus (Q) uses only the input
class on the specified product of orbits.

For dimensions, finite-index induction contributes the orbit
size and the pullbacks preserve dimension. All $1+e_j$ roots
at a surviving step give the same input rank. The dimensions
of the virtual lifted terms sum to the joint dimension by
LA4. Consequently
$$
 m_F(I(X))=
 \begin{cases}
  \displaystyle\prod_j(1+e_j)\,
        m_{(\mu^1,\ldots,\mu^l,F')}(X)&\text{on success},\\
  0&\text{on failure}.
 \end{cases}
$$
Here $\mu^h$ is the unique linear compact orbit of the
specified shape. This proves the product rule without
multiplying the scalar rank by the number of virtual terms.
It allows repeated exceptional steps. For no steps take the
identity and the empty product one. An empty top, strict
support, or the zero module gives zero there by Q1.
Restriction and differentiation of any given smooth model
give the very same comparison by N1 and N4.

## Q4. Which special closure

Use the actual determinant-one subgroups in orthogonal type,
with a chosen real flag orbit and a selected residual complex
orbit. For the rule on orientations use F4. An odd row keeps
the full complex orbit single. In ordinary signature type the
full compact-complex orbit also stays single by the reflection
on a nonisotropic sign vector. When all rows are even on a
positive space record the orientation of
$F(x)=\sum_j(\ker x^j\cap\operatorname{im}x^j)$.
Use one orientation in dimension zero.

A very even target forces $e=0$ at the last step. An exception
would have $q$ even in orthogonal type and create two odd
lengths. An ordinary step preserves the parity of each
pre-existing row, so all preceding stages are very even or
empty. The unique plane is $E=D_{q+1}$ by I3. In a selected
chain of length $2d$ the bottom vector is in $E$ and the next
$d-1$ vectors project to the bottom half of the quotient chain.
Unselected chains stay unchanged. Hence
$$
              F(x)=\pi_E^{-1}F(\bar x)\subset E^\perp .
$$
Here $\pi_E:E^\perp\to E^\perp/E$. This determines the
orientation over the given plane, dual plane and middle
orientation. At zero residual dimension the first maximal
plane itself determines it.

To see the bound on **all** points of the incidence, first
fix the plane, a Witt decomposition and an actual middle top
point. The affine fibre of allowed upper blocks attains the
complex top by I2. Its top is open by the lower minors and
dense by irreducibility. Every top point has the indicated
orientation, so the whole fibre lies in this special closure.
The affine coordinates can be held fixed on moving the middle
matrix to a boundary point. Taking closure now proves the
assertion over the middle closure. Transport the decompositions
by determinant-one isometries. Over a nonzero middle space
a residual reflection adjusts the determinant of the initial
frame, and thereafter only the prescribed middle orientation
is used. In zero middle dimension keep the selected plane
component. Iteration proves the assertion for the refined flag.
Linear changes of frame contribute determinant one on the
linear block and its dual. Forgetting the refinements by LA2
therefore gives the bound on the original flag too. When the
target has an odd row the full complex bound already suffices.

For the joint boundary argument, keep the selected flag
component in the closed incidence of LA3. Indeed frames over
a plane chart with a fixed complement can be chosen in the
determinant-one group by the triangular Witt formulas of G2.
The remaining transition maps belong to the special Levi.
Thus the selected middle closure defines a closed condition
in these charts. A maximal plane component is closed by F4.
The equality case for the refinements is unchanged, and
another orientation cannot occur in a selected closure on
the same shape since they are relatively open and closed.
This proves Q1 with the selected bound, once specialization
for the special pair is justified. Formula (L1) uses exactly
the required inner group in this case.

## Q5. The special pair and the branch test

For ordinary orthogonal groups in positive dimension write
$K^+,H^+$ for the determinant-one compact complexifications.
With nonzero residual dimension, extend the special residual
pair to the full residual group by finite-index induction,
leaving any other factors in place. On restriction there are
two summands, the original action and its conjugate by a
compact residual reflection. Restrict the full target sections
to $K^+$. This identifies them with sections for the restricted
input, since $K=K^+H$ and covariance extends a section uniquely.
When the residual dimension is zero, $H\subset K^+$ and the
two determinant cosets instead give the direct sum. The action
on each summand is (N1), since the cosets are open and closed
and the covariance is the given one. In both descriptions the
specified special induction is a direct summand of the
restriction of a full induction.

Finite length persists on restriction here. On a full simple
pair take a simple quotient for the special pair by finite
generation over $U$. Intersect its kernel with the reflection
translate. The intersection is full-stable and proper, hence
zero. The restriction embeds in the sum of the two simple
quotients with their respective actions. Pass to extensions.
Compact multiplicities are finite by finite-index induction
of a compact test. In $D^*$ the real and compact groups
already have determinant one. Indeed conjugate eigenvalues
pair and real generalized eigenspaces in the quaternionic
space have even dimension. Dimension zero uses evaluation.

For the special induction N4–N6 now use the actual compact
orbit of the split matrix $A$. With a residual reflection
this orbit is unchanged. Otherwise the two compact components
are distinguished by the orientation of the sum of the positive
primary spaces, recovered regularly by the projectors. They
are open and closed on the punctured family. The transporter
charts restrict, using the residual reflection to correct
the determinant when available. Thus N5 and the punctured
lift in C6 still hold. In C7 one can add the finite generators
already obtained for the actual special pair. The same
two-parameter comparison applies. Q4 gives the required support
bound and Q2 still applies since determinant one constrains
only the residual action.

Here is a way to use **the same local algebra** for the
oriented answer. Regard the special punctured module on each
reduced input layer as a module over the full family algebra
of U3. Every equation there annihilates it. If the semisimple
base has two components, extend by zero on the unused component.
Choose a finite $K^+$-equivariant lattice and enlarge it by
the same divided minors of Y6. The algebra statement Y5 is
unchanged, since the ambient algebra has been kept full. The
module modulo $s$ is locally free on each special top orbit
by translation under $K^+$, and these orbits are open and
closed on the full top. The quadratic splitting and the
Nakayama argument in Y6 therefore give freeness at every
root, allowing rank zero. In particular we can test a root
by the original paths, without proving an independent
reducedness theorem for a selected component.

Keep a root $i$ exactly when the semisimple coordinate of
$x_i(1)$ is in the chosen $K^+$-orbit of $A$. Use a transporter
$k_i\in K^+$ and read the actual oriented middle point there.
Set the coefficient equal to zero off the chosen input
support. These tests compute the generic fibre. The cocharacter
of U5 has determinant one, and nonzero scaling on the middle
preserves orientation by the same chain weights. Two choices
of transporter differ by $H^+$. A discarded root has zero
generic rank, hence zero special rank by freeness. For a
retained root the trace argument in U5 uses only its special
diagonal stabilizer. The retraction of R2 preserves determinant
by its limit. Thus (Q) holds with $R^+=R\cap K^+$ and its
orbits on the retained roots. Iterate with the integral
column lifts. The weak answer is the sum of the actual
oriented input ranks over retained roots at every step.
No inference about a special character is drawn from its
sum with a conjugate.
