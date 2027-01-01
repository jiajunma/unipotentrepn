# Exact finite calculation of the exceptional descent collections

[Counting v4, p. 27](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=27) · [#731](https://github.com/jiajunma/unipotentrepn/issues/731) · [#732](https://github.com/jiajunma/unipotentrepn/issues/732) · [The reduction to factors](signatures.md) · [Exact verifier](exceptional.py)

The exhaustive list is B1. We compute on its five exceptional
diagrams. The calculation constructs both the ordinary characters
and the Hecke traces from the root systems. It needs no character
library, nilpotent orbit table or choice of a real group with a
sufficient number of cells. The word step uses the idea of
[Geck and Michel, good elements](https://www.cambridge.org/core/journals/proceedings-of-the-london-mathematical-society/article/abs/good-elements-of-finite-coxeter-groups-and-representations-of-iwahorihecke-algebras/9A1C65F80118E13D8132A503AF061703).
Every word identity used here is verified by simple length changes.

Run the adjacent file with Python 3.10 or later. It uses the standard
library. The following specifies the finite operations and the proof
of their sufficiency. The vertex order is part of the input. All
equalities in the checks, including those of polynomials, are exact.

## E1. Root operations and class closure

Number vertices from zero. Use the following symmetric Gram matrices.
Unspecified off-diagonal entries are zero. In simply laced type use
diagonal two and edge entry $-1$. Use the chain for $A_r$, and for
$D_r,E_r$ put the first $r-1$ vertices on a chain and attach the
last vertex to vertex 1 or 2 respectively. In $B_r$ use the chain,
diagonal $4,\ldots,4,2$ and all edge entries $-2$. For $F_4$ use
diagonal $4,4,2,2$ and consecutive edge entries $-2,-2,-1$.
For $G_2$ use diagonal $6,2$ and edge entry $-3$. These data
realize the simple directions of I3 with the indicated lengths.

Start at the unit vectors, close under the reflections
$z\mapsto z-2(z,a)a/(a,a)$ in the unit vectors $a$, retaining
distinct vectors in order of first encounter. This gives all
roots by height reduction to a simple root. Indeed a nonsimple
positive root has positive inner product with some simple
root in its support by its positive squared length, and the
simple reflection lowers height without reversing positivity.
The negative roots occur as well since each simple root can be
negated. Use the permutations of this list for group elements.
This model is faithful since the list spans. A word for the
reflection in each new root is obtained by conjugating the
old reflection by the generating letter. Use the positive
root representatives for the set of reflections.

The class list starts at the identity. For each listed $w$
and every reflection $t$ classify $wt$, appending a new
representative when necessary. Continue through the appended
entries. Here is a decision procedure for conjugacy of $u,v$.

* For each root $a$ form the list $((a,u^i a))_{0\le i\le r}$.
  The multiset of lists is invariant under conjugation.
  Only compare equal multisets.
* Assign to each simple root $a_i$ a root $b_i$ with the same
  list for $v$. On all assigned pairs require
  $(b_i,b_j)=(a_i,a_j)$ and
  $(b_i,v b_j)=(a_i,u a_j)$ in both orders. Try the unassigned
  index with least remaining choices first, exhausting the
  choices unless one succeeds.
* A full assignment is an isometry $g$ of the root space,
  since it preserves the Gram matrix of a basis. It intertwines
  $u,v$ by the second pairings, and preserves the entire root
  set by reflection closure and injectivity. To test $g\in W$,
  while $b_i$ is negative replace the entire frame by its
  reflection in $b_i$. This right multiplies $g$ by $s_i$
  and reduces by one the number of positive roots sent negative,
  since $s_i$ permutes the other positive roots. At termination
  all positive roots map to positive roots. Chamber freeness
  proves membership exactly when the final frame is the
  original simple frame.

These conditions are also necessary for a conjugator, so they
test precisely inner conjugacy, including on diagrams with
automorphisms. The class loop terminates by finiteness. Its
union of classes is stable under right multiplication by
every reflection: for a conjugate input conjugate the
multiplier back as well. It contains the identity and hence
is the entire group. Only after this proof can a unique match
by a conjugacy invariant suffice. The implementation also
uses the traces of the first $r$ powers for this lookup.

Let $a_{ij}$ count the reflections taking representative $i$
into class $j$ on the right. With $c_i$ the class sizes,
$$
                   c_0=1,\qquad c_i a_{ij}=c_j a_{ji}.
$$
Indeed multiplication by a reflection reverses the counted
pairs. The discovery order has an earlier neighbour for every
new vertex, so the equations determine all sizes. Check them
on every edge and take $|W|=\sum c_i$, $z_i=|W|/c_i$.
Powers of an element and embedded parabolic representatives
can now be assigned to the same list.

## E2. Constructing every ordinary character

For a standard parabolic use its connected components. Match
each component to the smaller diagrams of E1 by its Cartan
matrix, permitting the transpose identification of the
rank-three double-edge chain from $F_4$. In the latter
case the normalized simple directions have the same Gram
matrix, so this identifies the reflection representations
and the simple generators. Check the matching entries for
every component. The embeddings use the simple words on the
corresponding vertices. The class list for a product is the
product of its lists, and sizes, centralizer orders and
characters multiply. The empty parabolic is the unit. These
operations recurse on strictly smaller ranks.

For a virtual character $f$ of $P$ the induced character on
class $i$ is
$$
                  \sum_{j\mapsto i} (z_i/z_j^P) f(j).
$$
Use the induced space as a sum over cosets. Only fixed cosets
contribute to the trace, each with the transported value.
Counting transporters and dividing by $|P|$ gives the formula.
Each ratio is integral by inclusion of centralizers. For an
ordinary character $\chi$ the rows of its exterior powers
are given by $e_0=1$ and
$$
        k e_k(w)=\sum_{j=1}^k(-1)^{j-1}e_{k-j}(w)\chi(w^j).
$$
Differentiate the product $\prod(1+u\lambda)$ over eigenvalues
and compare coefficients. These are operations on genuine
characters, as is pointwise product by tensoring.

We also split by the scalar of the sum of all reflections.
It acts on class functions by the matrix $(a_{ij})$ of E1.
For an irreducible $\chi$ the scalar is
$$
                        r_\chi=\sum_t\chi(t)/\chi(1) .
$$
This follows from centrality and taking the trace, also
after multiplying by each $w$. It is rational by the two
possible eigenvalues of a reflection, and an algebraic
integer by the integral class matrix, hence an integer in
$[-N,N]$ for $N$ positive roots. Therefore orthogonal
projection to a given eigenspace takes a virtual character
to a virtual character, keeping exactly its constituents
with that scalar. The matrix is self-adjoint with weights
$c_i$ by E1. One can obtain orthogonal integer directions
by taking each coordinate vector, removing the directions
already taken, and, on a nonzero remainder, applying
$A-k$ in order from $k=-N$ to $N$ for $A=(a_{ij})$.
The last nonzero vector before annihilation is an
eigenvector orthogonal to the earlier ones. Add this
direction and repeat on the remainder until zero. Division
by a common integer factor merely shortens an intermediate
direction. All projections onto whole eigenspaces use the
weighted dot product with division by squared norm.

Use the exterior powers through rank of the natural
representation, then inductions of all irreducibles from
maximal proper parabolics. Further available rows are the
permutation character on roots, products of recovered
characters with the exterior powers of the natural module,
and exterior powers of the recovered characters through
rank. The precise finite order is in the function
**generate**. Split each row as above and subtract its
inner products with every previously identified irreducible
times that irreducible. Keep unused remainders and reduce
them again as new irreducibles are obtained. The character
inner product uses weights $c_i/|W|$ over the reals by I5.
Its orthogonality follows by averaging on the space of
linear maps between simples and taking trace, as in I5.

A nonzero virtual row of norm squared one is an irreducible
up to sign by its integral coordinates in the orthonormal
basis of irreducibles. Choose the positive dimension sign.
The calculation requires the number recovered to equal
the number of classes, then checks all pairings, including
the diagonal. By the center dimension in L9 this verifies
the complete ordinary character table. No unrecognized
residual row is used as an irreducible. Finally determinant
twist is entrywise multiplication by the parity of the
word for the representative. It permutes these rows.

## E3. The Hecke character on a parabolic word

Use $t=v^{-1}$, so $H_s$ has eigenvalues $t,-t^{-1}$.
For each class we compute a row of generic characters
at a chosen lift of **one** representative using H1.
Different lifts for different classes need not be
compatible. What matters is that each is a standard
element, has the prescribed specialization and has
identity coefficient zero except for the unit.

The split description (J) in U4 gives matrix realizations
over $\mathbf C(t)$ regular at one. Restriction to a
standard parabolic has the ordinary multiplicities.
Indeed apply (J) for that parabolic, also on the factors
of a product. Its primitive central idempotents are
regular at one and the traces of their actions in a
generic module are constant ranks, unchanged at one.
Dividing by the corresponding simple dimensions gives
the assertion. Thus whenever a class contains a member
of a standard maximal proper parabolic, take there the
product of the recursively chosen representatives for
the components. Its lift is the product of the lifts
by additivity of parabolic lengths in Y1. Compute its
row as the sum of the component products with the
ordinary restriction multiplicities. These multiplicities
are the scalar products with the inductions of E2 by
the coset trace formula. In particular we can take the
first such parabolic in increasing order of group size
and a fixed preimage in its fusion list. The identity
always uses the identity lift, also starting at the
empty diagram.

For the remaining classes we need the action of
$H_{p_I}^2$ for a parabolic longest element. This
element is central in the parabolic Hecke algebra:
$H_{p_I}H_s=H_{p_I s p_I} H_{p_I}$ by the two descent
rules, since the longest element interchanges the
simple directions up to sign. On a parabolic simple
$F$ the square acts by
$$
                              t^{2r_F} .                     \tag{L}
$$
Indeed the multiplicities of the two generator
eigenvalues agree with the ordinary ones by their
regular projectors at one. The determinant of the
square on $F$ is the product of the squares of
generator determinants along a reduced word for
$p_I$. The exponent contributed at a letter $s$
is $2\chi_F(s)$. Conjugate each letter by its prefix.
These reflections are exactly all the parabolic
reflections, once each, by the gallery in H1.
The total exponent is $2\dim(F)r_F$ by E2.
The central scalar divided by $t^{2r_F}$ has finite
order in the rational function field and hence is a
constant root of unity. Its value at one is one.
This proves (L) without a choice of a square root.

## E4. The remaining word certificates

For each remaining representative $g$ choose a conjugate
$x$ as follows. Give root $a$ initial value
$\sum_{i=0}^{r-1}17^i a_i$ in simple coordinates.
Repeat the update
$$
           v'(a)=3v(a)+v(ga)+v(g^{-1}a)
$$
512 times. All these arrays are values of linear
functionals. Check that none of the final entries
is zero. Reflect into the positive chamber by taking
the first negative simple value, conjugating the
element by this reflection at the same time. Each
step decreases the number of negative values on
positive roots by one. The only use of these integers
is to specify a chamber. The following verification
is required for the resulting word in every case.

Let $d$ be the order of $x$. Start with $d$ copies
of $x$. For adjacent $u,v$ move a letter by
$$
                 (u,v)\longmapsto(us,sv)
           \quad\text{if }us>u,\ sv<v .
$$
Use the first possible letter in vertex order, return
to the preceding position after each move if there
is one, and advance when none is possible. Each move
preserves the product of standard basis elements by
the ascent formula, and decreases the sum of position
times length by one. Remove trailing identities and
require the list to consist of equal consecutive
pairs $p_I,p_I$, for weakly decreasing subsets $I$
under inclusion. Here $I$ is read from the right
descents and $p_I$ is independently formed by taking
right ascents inside $I$ starting at the identity.
The comparisons use the actual root permutations.
Writing $m_I$ for the number of these pairs, we
have now verified the identity
$$
                       H_x^d=\prod_I H_{p_I}^{2m_I}.         \tag{W}
$$
The number of required certificates appears in E7.
There is no existence assumption on such words.

## E5. Reading a row from the power

Fix a simple $E$ of $W$ and its generic realization
from U4. The nested parabolic centers in (W) commute.
For each parabolic use the sums of its simple central
idempotents by the scalar $r_F$ of E3. Products along
the chain give simultaneous projectors regular at one.
By (L), on the joint part with chosen scalars $r_I$,
$H_x^d$ acts by $t^{2R}$ with $R=\sum m_I r_I$.
Group parts having the same $R$. The resulting projector
commutes with $H_x$ because over $\mathbf C(t)$ it
is the entire eigenspace projector of the power.
It still commutes after specialization.

On that part the trace of $H_x$ equals
$$
                  t^{2R/d}\operatorname{tr}(x\mid E_R),     \tag{Q}
$$
where $E_R$ is the specialized joint sum. To see this
set $t=u^d$ and divide the operator on that summand
by $u^{2R}$. It has $d$-th power one. For each $d$-th
root of unity the ordinary cyclic Fourier sum of its
powers, with the summand projector at power zero,
is a projector regular at $u=1$. Its trace is constant
and equal to the multiplicity at one. Adding with
the roots of unity as coefficients proves (Q). This
reasoning does not require distinct exponents to
stay apart at one.

Here is the finite computation of the specialized
traces. The full group contributes $m_\Pi r_E$ for
$\Pi$ the full set. On the proper part form the
integral group algebra element
$$
           cY=\sum_{I\subsetneq\Pi} m_I
                         \sum_{\text{reflections }s\in W_I}s ,
$$
where $c$ is the gcd of the coefficients, set to one
for zero. Use $B$ the sum of coefficients of $Y$.
Each eigenvalue of $Y$ is an integer between $-B$
and $B$. Indeed the commuting reflection sums give
rational eigenvalues after division by $c$, which
are algebraic integers by the integral regular matrix.
The bound follows by taking a unitary realization,
since every reflection has operator norm one.

Compute the group-algebra powers $Y^j$ from $1$ by
right multiplying by the indicated weighted reflections,
for $0\le j\le2B$. Only the largest proper parabolic
appearing is needed, and its elements can be indexed
by closing the identity under the indicated simple
generators. A parabolic root is exactly a root supported
on those vertices by the height reduction of E1.
For each power sum the coefficient at $h$ times
$\chi_E(xh)$ to obtain $\operatorname{tr}_E(xY^j)$.
For each $k=-B,\ldots,B$ use the coefficients of
$$
              \prod_{-B\le l\le B,\ l\ne k}
                        \frac{X-l}{k-l}
$$
on these moments. The result is the trace of $x$
on the $k$ eigenspace, since the polynomial is the
corresponding projector. In (Q) use
$R=m_\Pi r_E+ck$. For every nonzero result check that
the quotient giving the trace and the exponent $2R/d$
are integers and that the absolute exponent is at most
$\ell(x)$. Indeed different $k$ give distinct powers,
and (J) and the simple Hecke rule give Laurent
characters. The coefficients computed over the
rationals must be integral since the specialized
operators have finite order. The empty proper part
uses just $k=0$. Finally compare every row at one
to the original ordinary class.

## E6. Verifying the generic orders

Let $A(t)$ have the class rows of E3–E5 and columns
the ordinary irreducibles. Its specialization at one
is the transpose of the ordinary character table.
Thus $A$ is invertible over $\mathbf C(t)$ by character
orthogonality. Put $P(q)=\sum_{w\in W}q^{\ell(w)}$.
To form it one may use the largest proper standard
parabolic by order. Enumerate its shortest right-coset
representatives, starting at the identity and closing
under left simple multiplication whenever the result
has all the parabolic right ascents. This reaches
every representative: removing a first letter of
a reduced word preserves minimality, since a shorter
element in the new coset would give a shorter one
in the original coset by multiplying the letter back.
Check the cardinality times the parabolic order against
$|W|$. Multiply the length polynomial of this list by
those of the parabolic factors using Y1, starting with
one for the empty group.

If $D_E$ denotes the generic degree in U5, the trace
identity on our lifts gives
$$
          A(t)\big(|W| D_E(t^2)\big)_E
                      = |W| P(t^2)\,\mathbf e_0 .             \tag{G}
$$
For the computation, form candidate polynomials $d_E$
as follows. The method for generating candidates has
no bearing on their validity. Verify (G) with $d_E$
in the vector by ordinary **integer** polynomial
multiplication, including every Laurent coefficient.
Check $d_E(1)=|W|\dim E$. By invertibility this proves
$d_E=|W|D_E(t^2)$, including any cancellations of
denominators. Thus half the first exponent gives the
generic order $a_{\rm L}(E)$ of U5.

For reproducibility, take $L=2N$, $m=2^{61}-1$ and
use arithmetic modulo $m$ only to produce candidates.
Multiply (G) by $t^N$ and substitute $t=1+u$.
Use coefficients through degree $L$ in $u$. The
constant matrix $A(1)$ has inverse with entries
$\chi_E(w_j)/z_j$ by E1–E2. The denominators are
units by the checked gcd with $|W|$. Compute the
column at each power by subtracting the contributions
of previously obtained columns from the shifted right
side and applying this constant inverse. Substitute
$u=t-1$ and take the centered residue at every power
of $t$. This finishes candidate generation. To speed
up the subtractions one can store coefficients of the
negated positive-degree matrix in nonnegative residues
as digits in base $2^{144}$ and add their scalar multiples
to the remaining right side, dropping its lowest digit
at each step. The bound
$(1+L\#\operatorname{Irr}W)m^2<2^{144}$ is checked
before this packing. Neither a bound on the unknown
rational coefficients nor a polynomiality theorem
is needed, since the final check is the full identity
over the integers.

## E7. Exceptional separation

Calculate symmetric characters $h_j$ from
$$
      h_0=1,\qquad h_j=\sum_{i=1}^{\min(j,r)}
                             (-1)^{i-1}e_i h_{j-i}
$$
where $e_i$ are the exterior powers of the reflection
representation from E2. The generating series is the
inverse of the alternating exterior series by diagonalizing
each group element. Take character inner products in
increasing order through $N$, requiring a positive
occurrence for every irreducible. Thus we have the
actual first degrees $b_E$. Retain precisely $b_E=a_{\rm L}(E)$
by U5.

Process **all** subsets $I$ of simple vertices in
decreasing cardinality. For each $E$ form
$$
     n_I(E)=\sum_{j\ \text{class of }W_I}
             \frac{\det(w_j)\chi_E(w_j)}{z_j^{W_I}}
                         -\sum_{S\supsetneq I} n_S(E).
$$
Use the class maps of E2 and the integral sizes of E1.
The first term is the sign multiplicity by averaging.
For the full set it is simply the indicator of the sign
character. The empty parabolic has one class. Check
nonnegativity and total $\dim E$. By B1 the collection
of indices with $n_I(E)>0$ is exactly $\tau_E$.
Take the number of distinct collections among the
retained rows. The full finite evaluations of E1–E7 are

| Diagram | Order | $N$ | Classes and recovered rows | Classes using E4 | Special rows | Distinct collections |
|---|---:|---:|---:|---:|---:|---:|
| $G_2$ | 12 | 6 | 6 | 3 | 3 | 3 |
| $F_4$ | 1152 | 24 | 25 | 9 | 11 | 11 |
| $E_6$ | 51840 | 36 | 25 | 5 | 17 | 17 |
| $E_7$ | 2903040 | 63 | 60 | 12 | 35 | 35 |
| $E_8$ | 696729600 | 120 | 112 | 30 | 46 | 46 |

For each row the last two counts agree. This proves
separation on the entire exceptional list. Together
with B1 and B5 it proves C-3.37, with no restriction
on the number or arrangement of irreducible factors.

## E8. The unique dual cell

The [basis comparison](transport.md) transports the right component
characters and the two regular actions. The [label comparison](labels.md)
identifies the entire sets of right constituents by simple character
exhaustion. The [principal spans](principal.md) identify the quotient
of the resolution labels, and the [ascent sets](descents.md) give the
complementary collections in the regular model. The following argument also uses the ambient and descent
comparisons.

Identify the two integral Coxeter systems as in C-3.38.
The identification preserves length by the minimal-word
definition, the reflections by conjugacy of the simple
generators, and the order of H1 by length increase on
reflection edges. The Hecke multiplication and bar
therefore agree, as do the normalized $C$ bases by
uniqueness. Hence the specialized $T$ cells match.
The corresponding $c$ cells match too by H10–H11.
These statements use only the integral groups and work
even when the ambient groups or coset stabilizers differ.

Take the integral indices of $D$ by L9, multiply on
the left by the integral longest element $b$, and
pass across the identification. By H11 this gives
one double cell, and the right types are exactly
the sign twists of all the right types of $D$.
Extend the indices by the left coset representatives
of the other system, which is the inverse bijection
of L9. Only the set of representatives is used.
For an integral index $u$, C-3.13 gives the negative
simple set $\{s:us>u\}$. Left translation by a positive
representative leaves it unchanged. Since
$\ell(bu)=\ell(b)-\ell(u)$, the new set is its
complement. Thus the resulting double cell has exactly
the required dual collection.

If another double cell has that collection, Y6 gives
the same collection for the two special members.
By C-3.37 they agree, hence the double cells coincide
by X3. The right-type bijection just proved is on
whole families, and twisting twice gives its inverse.
This proves C-3.38 without requiring sign twist to
preserve the individual special members.

## E9. All exceptional wall stabilizers

For [corrections C01 and C02](../../../../papers/BMSZ_JEMS_correction.tex#L163)
use the same calculation before taking differences in E7.
For **each** subset $I$ let $m_i$ be the first term there for
character $i$, and put $n=\ell(p_I)$. Retain $i$ with $m_i>0$
and $a_{\rm L}(i)=n$. By Y3 these are exactly the constituents
before the final sign twist, with multiplicities $m_i$.
Select the unique retained $x$ with $b_x=n$ and form
$t$ by multiplying its character by the determinant row.
Set $M=\max m_i$ on the retained list. Flag the subset if
$M>1$ or $a_{\rm L}(t)\ne b_t$. By Y3–Y5 these are precisely
the two obstructions to using the set without weights and
using $t$ itself as special label, respectively.

Here are all the flagged subsets among the
$4+16+64+128+256$ tested. Strings list the vertices of $I$
in E1 numbering. Each number after a slash is the dimension
$k$ of the degree-two space in E10, in the same order.

| Type | Subsets and $k$ | Subsystem | $(\dim x,n)$ | $M$ | $t$ special |
|---|---|---|---|---:|---|
| $F_4$ | 12/9 | $B_2$ | $(12,4)$ | 2 | yes |
| $E_7$ | 01235/20, 01246/22, 01256/12, 02345/15, 02346/25 | $A_4+A_1$ | $(512,11)$ | 1 | no |
| $E_8$ | 012346/32, 023456/18, 023457/36 | $A_5+A_1$ | $(4480,16)$ | 2 | yes |
| $E_8$ | 01235/22, 01236/17, 01247/23, 01257/14, 01267/13, 02345/20, 02347/26, 03456/8, 12346/25, 13456/13, 23467/21, 34567/12 | $A_4+A_1$ | $(4096,11)$ | 1 | no |

More precisely, in the $F_4$ row five entries are one and
the remaining $(\dim,b)=(16,5)$ entry is two. In the first
$E_8$ row eight are one and the remaining $(7168,17)$ entry
is two. In both $A_4+A_1$ rows the retained constituents have
first degrees $11,12$, each once. After twisting $x$ one
has $(a_{\rm L},b)=(11,12)$ for $E_7$ and $(26,27)$ for $E_8$.
These checks use only the ordinary rows, exponents and columns
of E2, E6 and E7. The two repeated columns have sums of squares
$9,12$ and support sizes $6,9$ respectively.

## E10. Neutrality forces polynomial identities

Take the parameter to be half a neutral element $h$ of a triple
$(e,h,f)$ in the dual Lie algebra. The sum of the even weight
spaces for $h$ is the Cartan and the root spaces with integral
pairing at $h/2$, by the integral weights of a triple. It is
reductive. Indeed these roots are closed under negation and
addition when a sum is a root, and the root brackets and the
coroots in their span give its semisimple part. The rest of the
Cartan is their common kernel. The Weyl group is the integral
group and the triple lies in this algebra, with zero central
projection by the bracket relations. In each simple factor the
triple may be zero. Choose simple roots making $h$ dominant.
The zero vertices $I$ give the stabilizer since a positive root
vanishes just when supported on them, and a stabilizing chamber
change crosses only walls through the point.

Every nonzero simple value is 2. For if it were at least 4,
every root of weight 2 would avoid that vertex. The Cartan
part of $[e,f]$ would then lie in the span of the other
simple coroots. But a nonzero dominant vector in an irreducible
factor has strictly positive coordinates on all simple coroots.
To see this use the positive definite Gram matrix $G$ of the
simple coroots. If $Gc\ge0$, write $c=c_+-c_-$ with disjoint
nonnegative parts. The off-diagonal signs give
$0\le c_-^t Gc\le-c_-^t Gc_-$, so $c\ge0$. A zero coordinate
forces all adjacent coordinates to be zero, and use connectivity.
This proves the assertion. Thus for a given $I$ there is exactly
one candidate, with all complementary simple values 2.

Write $\mathfrak l_d$ for the weight $d$ space in this factor,
$k=\dim\mathfrak l_2$, and use an invariant nondegenerate form
$\kappa$. A necessary condition is that **every** $(k+1)$-minor of
$$
       \mathfrak l_0\longrightarrow\mathfrak l_2\oplus\mathbf C,
       \qquad A\longmapsto ([A,X],\kappa(h,A))                 \tag{M}
$$
vanish identically as a polynomial of $X\in\mathfrak l_2$.
Indeed at $X=e$ the first projection is onto by the strings of
the adjoint triple, since every weight 2 is raised from weight 0.
Also
$\kappa(h,A)=\kappa(f,[A,e])$ by invariance, so the last row
is dependent. The same statements hold at each translate of $e$
by the connected group with Lie algebra $\mathfrak l_0$.
These translates contain an open set because the orbit
differential is onto. Equivalently, order $k$ infinitesimal
directions mapping to a basis and apply their formal exponentials
to $e$. The resulting series minus $e$ has invertible linear
part and hence a composition inverse by successive homogeneous
degrees. A polynomial vanishing on this formal orbit is zero.
This proves the necessity, including $k=0$.

## E11. Nonzero minors on every flagged subset

For $E_7,E_8$ list the roots of E1 by starting with the
unit vectors in vertex order and scanning the growing list
once, adjoining each unseen simple reflection image in vertex
order. Keep those with coefficient sum one off $I$, in
that order. These are precisely the $k$ roots of weight 2.

On this list the simple lowering and raising operators at
$i\in I$ may be taken to have entries one on the moves
$\alpha\mapsto\alpha-\alpha_i$ and
$\alpha\mapsto\alpha+\alpha_i$ respectively, zero elsewhere.
Indeed the possible pairings are $0,1,-1$, since the roots
have squared length two and none of the listed roots is
$\pm\alpha_i$. The root strings give invertible maps on
the indicated edges. Two distinct lowerings possible at
the same $\alpha$ have orthogonal simple roots. If they were
adjacent the squared length of
$\alpha-\alpha_i-\alpha_j$ would be zero, contrary to its
weight 2. For orthogonal lowerings either order remains
possible and the operators commute by the root brackets.
Every lowering decreases height. Induct on height to see
that all complete lowering paths from a vertex arrive at
one bottom with identical composite. In comparing different
first steps continue both through their square and apply
the induction to its two upper neighbours. Hence the bottom
is constant along any edge. Choose a vector at each bottom
and transport by the inverse composites. All lowering
coefficients are then one and their raising inverses have
coefficient one by the rank-one bracket on weight one
for that coroot.

Number this basis from 1 to $k$. Take $X$ with coordinates
$p_j$ equal to the least nonnegative residues of $2^{j^2}$
modulo 1009, used as ordinary integers. Use the following
rows of (M), scaling its last coordinate once by a nonzero
constant.

* For every simple coroot take
  $((p_j(\alpha^{(j)},\alpha_i))_j,1_{i\notin I})$
  where $\alpha^{(j)}$ is the listed root. This is the
  toral action and the common length makes the last entry
  proportional to the simple value of $h$.
* Start a list with the simple moves for $I$. Append their
  commutators with each listed matrix, processing new entries
  as well. For each matrix $C$ kept take the row $(Cp,0)$.
  These lie in the image since one uses only brackets in
  the derived algebra of $\mathfrak l_0$, orthogonal to $h$.
  Discard a matrix if in the span so far, testing its entries
  in row order. This terminates in dimension $k^2$.

In either span test use increasing pivots. To remove the
pivot $l$ of $v$ from $u$ put $u\gets v_l u-u_l v$ and
divide any nonzero result by the gcd of its entries. Keep
a nonzero final remainder at its first nonzero coordinate.
These are rational span operations. With the $k$ listed
in E9, the counts of pivots for the augmented rows are,
in the same order,
$$
 \begin{array}{c|l}
 E_7,\ A_4+A_1&21,23,13,16,26\\
 E_8,\ A_5+A_1&33,19,37\\
 E_8,\ A_4+A_1&23,18,24,15,14,21,27,9,26,14,22,13 .
 \end{array}
$$
This is the finite row reduction in `obstruct` of the adjacent
verifier. Every count is $k+1$, contradicting E10.

For $F_4$ take the simple roots in order
$e_2-e_3,e_3-e_4,e_4,(e_1-e_2-e_3-e_4)/2$ in orthonormal
coordinates. Reversing the long and short convention only
reverses the diagram and fixes the middle pair as a set.
The candidate is $h=(6,2,0,0)$. The roots of weight 2 are
$e_2,e_2\pm e_3,e_2\pm e_4$ and the four
$(e_1-e_2\pm e_3\pm e_4)/2$, by substitution in the long,
short and half-coordinate roots. Take $X$ to have a nonzero
coordinate on $e_2$ and the two half roots with $+e_3$,
zero elsewhere. The Cartan reaches these three positions
independently by linear independence of the weights.
The root operators $-e_3\pm e_4$ reach separately the other
two half positions. The operators $\pm e_3,\pm e_4$ now
reach the other four ordinary positions modulo the half
positions. Indeed each asserted nonzero entry is on a root
string, and the other possible sums are read directly in
the list. Thus the first projection is onto. The toral
vector $(1,0,-1,0)$ kills $X$ and pairs nontrivially with
$h$. Again (M) is onto.

Consequently every exceptional factor of an integral group
arising from half a neutral element has $M=1$ and $t=s$.
This includes factors on which the triple is zero, since
then $I$ is full and was included in E9. In a product the
invariants tensor and the two degrees add by B1. Since Y3
bounds each $a_{\rm L}$ below by its factor's parabolic
length on sign induction, equality for the sum requires
equality separately. Hence this conclusion combines with
any proved classical factors without mixing degrees across
the factors.
