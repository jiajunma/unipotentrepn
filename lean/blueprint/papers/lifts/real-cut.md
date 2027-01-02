# The real general linear upper bound on the given pairs

[A-2.1](../THEOREM21.md) · [Chapter 34](../../src/chapters/written_linearform.tex) · [#611](https://github.com/jiajunma/unipotentrepn/issues/611) · [#612](https://github.com/jiajunma/unipotentrepn/issues/612) · [#613](https://github.com/jiajunma/unipotentrepn/issues/613) · [#614](https://github.com/jiajunma/unipotentrepn/issues/614) · [#615](https://github.com/jiajunma/unipotentrepn/issues/615)

## I77. Carrying several ranks past a disconnected stabilizer

Use [I57a–60](arrow-charts.md) with a further matrix of
Weyl generators among the coefficients. Take an equivariantly
simple module, locally algebraic under the group, with the
Lie operators in the acting algebra. Use the matrix groups
of [RC1](../ac/derivative-columns.md) or the flag and frame
groups of [I62](arrow-charts.md), including determinant
covers and their stabilizers. Restrict the base positions
to a dense orbit. Assume the group preserves the polarization
of the coefficient matrices being tested, with linear changes
preserving the list of rank conditions. We can transport the
maximal ranks as in [I67](arrow-rank.md), using the **whole**
stabilizer. The same applies to conditions in the joint
positions after a separate exchange of the coefficient
variables, whenever the group still acts by changes of basis.

Here are the details. A nonzero vector has finite group
span generating the module over the acting algebra.
The maximal submodule and translates argument of
[I56](arrow-lift.md) applies. There are finitely many
components. For the stabilizers, use the triangular
splittings into general linear, orthogonal and unitriangular
factors in I79 and RC1, or the corresponding subgroups
preserving a subspace. A finite determinant cover has its
identity group mapping onto the identity group below by
the derivative test. Thus the ordinary simple summands
fall into one orbit of isomorphism classes. Each invariant
rank maximum equals that on **every** summand. For a
finite-orbit projection each ordinary support has a dense
orbit for the identity group by irreducibility and the
finite partition into locally closed orbits. These orbits
are conjugate.

Restriction to the full dense orbit detects any nonzero
ordinary summand. On an individual principal chart ignore
the summands with empty restriction. For a commuting
coefficient test, localize each surviving summand, which
injects there. Use the free normal derivatives, then
the transport isomorphism on the whole normal kernel.
It identifies the tests with those on the fibre by the
invertible changes in I67. Conversely, if a list operates
locally nilpotently on that fibre it does so on the chart,
hence on a surviving summand, and by conjugacy everywhere.
In using the other direction, localizing in the base
preserves local nilpotence because the coefficient letters
commute with all base denominators.

For a joint position test the product assertion of I67
holds on every chart of the full orbit, by its kernel
argument. The restriction is dense on every ordinary
component that it meets. Indeed the projection of an
ordinary position support has closure the corresponding
base support, by applying the local nilpotence test of
I58 to base polynomials. Thus a nonempty invariant open
rank condition on one ordinary component still meets
the inverse image of the dense base orbit. For instance,
on the mixed chart with base $D$ in RC2 the two separate
tests are on $(D,A)$ and $(D,Y|_F)$. The normal kernel
for $D$ is unchanged by exchanging $A$ alone. With
$R_D=\operatorname{im}D$, one reads the second rank
by subtracting $\dim R_D$ and projecting $Y|_F$ to
$R/R_D$. The first rank uses $A$ vanishing on $R_D$
on the support. The two readings need no common point
for $A$ and $Y|_F$.

Finally, omitting an additive shear when restricting to
a block group does not destroy equivariant simplicity
if its Lie operator is in the acting algebra. Every
ordinary submodule is already stable under its exponential
on each finite group span. This holds after a partial
exchange too, using that same operator in the changed
generators. For a shear filling translations on the
fibre use the derivative kernel. The polynomial factor
is free by the successive coefficient extraction of I59
with position and derivative interchanged. A minor using
one of the removed derivatives lowers that polynomial
degree in each term. A change of splitting adds surviving
positions to the polynomial variables, so the polynomial
span of an invariant subspace on the derivative kernel
is invariant. Dually, if certain position columns vanish
on the support, use their position kernel with free
normal derivatives. The two remaining rank tests in RC2
commute with these removed Weyl pairs. After division
by the normal determinants, the genuine matrix group
on $R/R_D$ acting through a fixed complement has the
ordinary strong differential. One may now use an ordinary
simple summand in [I68–69](arrow-rank.md), since this
general linear group is connected and both remaining
ranks are invariant under the full stabilizer.

## I78. The vector before and after eliminating the extra columns

Apply [RG2–4](../ac/symmetric-derivative.md) on the
injection chart of [RC4](../ac/derivative-columns.md).
Write $b$ for the number of independent last-block columns,
$t$ for their Gram rank and $k=b-t$. There is a choice of
the actual algebraic section used in the derivative test
with the claimed bit, and its class after the auxiliary
derivative quotient is nonzero with the **original** two
stabilizer bits.

First use an orthogonal block $M$. After removing the
normal determinant, twisting by $\det_M^\beta$ kills the
residual bit and leaves $\eta=\alpha+\beta$ on the
nondegenerate image. The radical and dual radical
determinants cancel. The Gram map $U\mapsto U^tU$
has surjective differential, since $U^t$ has a right
inverse. Thus the independent Schur equations on Gram
matrices give independent normal equations on this chart.
Use the frame matching of I62 for the image with its radical
and the chosen domain frame. The group taking one such
injection to another is obtained by matching a basis of
the nondegenerate image, dual partners of a radical basis
and a residual orthogonal frame. With the kernel and
differential calculation of I59–60 this identifies the
normal determinant with the pullback of the Gram normal
determinant and the residual line with the pullback of
the sign line of bit $\eta$.

For clarity let $r^2=\det A$ on the nonsingular Gram pivot
of RG2. In the sign frame the coefficient $r^{2z}$ changes
by $(-1)^{2z}$ under $r\mapsto-r$. Exactly when
$2z\equiv\eta\bmod 2$ this is an invariant section of
the sign **bundle**, with its frame taken into account.
The inverse of $r$ exists here. In particular RG3 gives
an algebraic vector with the stated derivative bound
before clearing any position denominators. For the
additional $W$ of RC4 take any nonzero algebraic section
of its line on a smaller principal open. Such a section
is obtained, for example, by taking a constant frame for the
connected factors. For a sign on an orthogonal part
use the same square root of a nonsingular minor after
removing the residual determinant, and restore the
normal determinant in the chosen coordinates. This
only uses the line on the product chart. On splitting the orbit basis into its $U$ and
$W$ parts the stabilizer characters are their product.
Transport first in the two factors and then by the
column and row shears. After normal division both shears
have zero scalar correction. Hence one has a product
of sections with ordinary differentiation in $V,Z$.
A general linear block uses the constant section on
injections.

In the enlarged variables of RC4 let $c$ be the number
of remaining columns, and use the section just described
times $\delta(N)$ with all $\dim M$ rows. On the pivot
chart change $(N,W)$ to $(z_0,F_0,W_0)$, where
$z_0=Z-Z_0$ and the other variables have the meanings
of RC4. In the normal equations the change has blocks
$$
 \begin{pmatrix}-U_0&0\\-U_1&1\end{pmatrix}
 \quad\text{in each of the }c\text{ columns}.
$$
The other normal equations are unchanged modulo terms
in $z_0$ and give identity diagonal blocks. The normal
generator dual to these equations therefore acquires
$\det(-U_0)^{-c}$. By I59 the enlarged module is free
in derivatives of $z_0$. The original Weyl letters at
fixed $Z$ preserve the sum of images of these derivatives,
since the derivatives at fixed original columns commute.
After quotient, a letter inducing a derivative of $z_0$
from the change of splitting contributes zero in that
direction. Indeed at fixed original columns the derivative
is just $\partial_{z_0}$, and the change $Z_0$ depends
only on those columns. Thus the order-zero coefficient
is the original local module with the displayed unit
included in the vector. The unit is the change of a
normal **basis**. No character can be freely chosen here.
In particular the resulting class is nonzero. The
stabilizer bits were read on the orbit before choosing
this local basis, and the twist by $\det_M^\beta$ can
be undone without changing any derivative.

Calculate the minors **before** this quotient as in RC5.
Only the original derivatives have to descend. On a simple
summand with nonzero projection to the chosen chart,
clear the common position denominator on the resulting
class. For a product of $n$ minor operators moved across
a polynomial of degree $e$, at most $e$ factors need
differentiate the polynomial in a nonzero term. Thus
$n>e$ suffices if each minor killed the section. Transfer
by generation and [I77](#i77-carrying-several-ranks-past-a-disconnected-stabilizer).
This also covers $c=0$, where the extra determinant is
one. At $b=0$ there is no Gram test, and at $t=0$ the
trivial bound $b$ is enough.

## I79. Reading the full orthogonal stabilizer

Take the real row of [I54](arrow-lift.md). Use I55–57
for the lift of **any** simple at the prescribed ideal,
I58–62 for its orbit fibre, and [I63–66](arrow-opens.md)
for the two open tests. These supply the hypotheses of
[RO1–3](../ac/real-flags.md). In particular, both orders
of the two parity blocks are allowed. At the position
open identify $V_j$ with $F_j$ by the composite
injection. The internal stabilizer matrices are then
forced. Use the splitting $V_{jk}$ of I62.

Preserving the flag and its perpendicular forces the
entry $(j,k)\to(j',k')$ to have $j'\ge j$, $k'\le k$.
The diagonal actions give exactly
$$
       \prod_j\mathrm O(V_{jj})\ \times\
       \prod_{j<k}\mathrm{GL}(V_{jk})
$$
with the inverse transpose on the partner. The splitting
realizes these actions. The kernel is unitriangular in
the order by $j-k$, and its logarithm is skew by the
adjoint-inverse identity. Its exponential path preserves
the two filtrations. The kernel therefore has no action
on a fibre with zero differential. This calculation
works unchanged for a coarser flag.

If there are two parity blocks, let $m$ be the last
index of the first one. By I57 there is just one
nontrivial internal bit, on $V_m$. A pair crossing
that cut would give the stabilizing torus scaling one
paired basis vector and inversely scaling its partner.
Exactly one of these vectors belongs to $F_m$. Thus
the determinant weight there is odd, contrary to
the torus test of I60. So the two parity tables have
no common entry and $F_m$ is nondegenerate. The extra
root on the stabilizer is the character
$z^2=\det(g|_{F_m})$ with values of $z$ among the fourth
roots of unity. Dividing by $z$ kills the sheet with
zero Lie correction. No such division is made with
one parity. After normal division only determinant
bits on positive diagonal slots survive. They act by
a line since they commute and the fibre is simple.
These are exactly the data (RO3). They determine the
original equivariant module by I60, then the pair by
untwisting and I56. No choice of an ordinary summand
is part of the invariant.

Deleting a cut inside one parity retains $F_m$ whenever
it is needed. On the coarser stabilizer the same $z$
can thus be removed once. If the merged slot contains
a summand of $F_m$, the character on that summand need
not be trivial. Compare both fibres **after** this
division. The identification of the remaining signs
uses
$$
 0\longrightarrow \mathcal N_{\rm vertical}
  \longrightarrow \mathcal N_{\rm total}
  \longrightarrow \mathcal N_{\rm base}\longrightarrow 0 .
$$
Indeed the position projection with variable $C$ in
RO4 is locally a product. On the orbit its derivative
surjects to the base orbit tangent by the coarser
transporter, and its kernel is the vertical orbit
tangent by the same local product. Taking quotients
gives the sequence equivariantly for the refined
stabilizer. The injection frame and the free translation
coordinates contribute zero normal spaces. This proves
that the determinant divisions multiply to precisely
the original one, including on both components.

## I79a. Tables for a single parity list

For a weakly decreasing list $c$ of positive sizes let an
admissible table be a symmetric nonnegative integer matrix
$a$ with these row sums and one bit $\sigma_i$ at each
positive diagonal entry. Require the following inequalities
for $P_{ij}=\sum_{l\ge j}a_{il}$ and $i$ with a successor.
Use zero padding outside the list.

* $P_{i+1,j}\le P_{i,j+1}$ for $j<i$ or $j>i+1$.
* $P_{i+1,i}-P_{i,i+1}\le 1$. Equality requires both
  neighbouring diagonal entries positive and
  $\sigma_i+\sigma_{i+1}\equiv1+a_{i,i+1}\bmod 2$.

At the end and beyond, the padded inequalities are automatic.
The empty list has the unique empty table.

## I80. The bound on all real competitors

Let the multiplicity of the positive dual row $b$
be $m_b$. For every finite list of pairwise nonisomorphic
simple pairs at the prescribed greatest ideal in the
real general linear row,
$$
                    \#\text{list}\ \le\ \prod_{b>0}(m_b+1).
$$
Use I79 on each pair. For consecutive indices $i,i+1$
in one parity apply [RO4–5](../ac/real-flags.md).
The complementary domain has dimension $c_{i+1}$.
On the quotient by the skipping image the two open
tests are those of [RC1](../ac/derivative-columns.md)
by I77. The quotient group has the **full** block
upper triangular action with one orthogonal block,
including both end signs. The proof of (RC) uses
[I68–69](arrow-rank.md) on the residual domain, and
RC3–5 use I78 for the opposite bound. Put
$P_{ij}=\sum_{l\ge j}a_{il}$, $u=a_{i,i+1}$,
$t_j=a_{jj}$ in the symmetric table of I79.
At the merged block the three numbers
$$
 b'=t_{i+1}+u,\qquad t=t_{i+1},\qquad
               \dim M-2b'+t=t_i
$$
are respectively its injection size, Gram rank and
residual dimension. Hence by RO6
$P_{i+1,j}\le P_{i,j+1}$ off the two middle columns.
The two equal differences
$P_{i+1,i}-P_{i,i+1}=P_{i+1,i+1}-P_{i,i+2}$
are at most one. A difference of one forces
$t_it_{i+1}>0$ and fixes
$\sigma_i+\sigma_{i+1}=1+u\bmod 2$.

Apply [RW1–4](../ac/marked-walks.md) to the two parity
tables separately. There is a direct coding into
$\prod_{b:m_b>0}\{0,\ldots,m_b\}$. Read each run of
$m$ steps with entrance height $h$. For $h\ge m$
record the number of initial down steps. For $h<m$
record that number if it is less than $h$. In the other
cases descend to zero and let $f$ be the final rise
after the unmarked pairs of steps. Record the integer
$$
                    h+\frac{m-h+w}{2},
 \qquad
     w=0\ (f=0),\qquad w=(-1)^\epsilon f\ (f>0),
$$
where $\epsilon$ is the bit of the new excursion.
The allowed signed heights are $-(m-h),-(m-h)+2,\ldots,m-h$.
Thus the code lies in $[h,m]$ and recovers $f$, its
bit when present and the number of intervening pairs.
RW4 forces the end after the last run. RW1–3 recover
the table and all bits. Each size occurs in only one
parity. This proves injectivity into exactly the box
of choices of [I51](linear-columns.md), allowing empty
parity lists and with the empty product at dimension
zero. For the sorted original list this is the product
in [BMSZ.TypeA.eq_7_8](../../../CombUnipotent/CountingProof/AGeneralLinear.lean)
with any cutoff at least the largest size. That identity
alone counts paintings.

In particular the I51 list already meets every simple
class. Otherwise adjoining a missing class contradicts
the inequality for that finite list. The argument
does not require the walk code of an individual
positive column to equal its input mark. Its pair
isomorphism suffices to transport the positive form.
