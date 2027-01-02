# The linear packet map and the bad Levi

[Counting v4, §§2.4, 2.7 and 9.2](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=8) · [Matching count](type-a.md) · [Fine operators](../ac/fine-types.md) · [#770](https://github.com/jiajunma/unipotentrepn/issues/770) · [#779](https://github.com/jiajunma/unipotentrepn/issues/779) · [#610](https://github.com/jiajunma/unipotentrepn/issues/610)

All inductions in this argument are normalized inductions
of pairs on the full compact groups. We use the compact
picture of N1. For the convention of left covariance
and right translation in FT1–FT4 replace $F(k)$ by
$f(k)=F(k^{-1})$. Indeed this turns compact left
translation by $g$ into evaluation at $kg$ and turns
the inverse right covariance into left covariance.
On differentiating this substitution the compact derivative
in N1 changes sign, and the parabolic multiplier still
has the positive half modulus.

## J1. Central action of normalized sections

Let the joint Levi input have exact infinitesimal character
$\nu$ in the common Cartan, using the prescribed embedding
of the Levi. For a central word $z$ take the PBW order
$\mathfrak n,\mathfrak l,\mathfrak n^-$.
The grading with strictly positive eigenvalues on
$\mathfrak n$ shows that every term outside the pure
Levi projection has a radical letter at the left.
Indeed all terms have total degree zero and the last
block has strictly negative degrees. At the identity
N1 evaluates a left parabolic letter on a section by
the inflated Levi action plus $\rho_{\mathfrak n}$.
In particular the left radical letter kills the value,
and the pure Levi projection acts by its evaluation at
$\nu+\rho_{\mathfrak n}$. The scalar shift follows by
applying the trace character to a Levi highest vector,
or by shifting just the Cartan variables in its PBW
projection. The radical acts by zero on the inflated
module.

The projection formula [PB1](../ac/mixed-pbw.md#pb1-the-central-scalar-on-a-parabolic-quotient)
for the **opposite** parabolic subtracts precisely
$\rho_{\mathfrak n}$. It applies to every central word:
the Levi projection is central by the Lie adjoint action
and the proof uses the common Cartan and a highest vector.
Changing the positive roots by a Weyl element does not
change the shifted evaluation on a given Weyl orbit,
by conjugation of the projection and invariance of the
shifted polynomial. Hence $z$ acts by $\chi_\nu(z)$
at the identity. Translate by all compact elements.
Their adjoint actions in the linear, unitary, symplectic
and special orthogonal groups used here belong to the
connected complex inner group, so fix $z$. The kernels
have trivial adjoint action. This proves the scalar
on the entire section space, including for singular
characters. In even orthogonal type the common Cartan
must be read in the component of the actual plane.
The proof also applies to direct products by applying
the projections one factor at a time. For complex
linear blocks in the unitary group the two coordinate
lists are placed on the plane and its dual, with the
contragredient list in the latter position. This follows
by differentiating the inverse adjoint on the dual.
An order reversal or a negative on a whole string
$\rho_h$ does not change its multiset.

## J2. A rank-one packet test

Suppose a nonzero finitely generated pair has the given
exact central character and its symbol is bounded by
the closure of the connected nilpotent orbit of the greatest
ideal there. Then it has finite length. Each simple
subquotient is in the corresponding packet and uses at
least one unit of the total rank over the top
compact-complex orbits. Total rank one gives simplicity.

Use [I38–41](../lifts/packet-growth.md) with the connected
complex inner action. The compact matrices of J1 act by
inner automorphisms, with trivial adjoint action on the
kernel of a cover. Thus the exact greatest ideal is stable
under the entire compact action. Write $b$ for the dimension
of its orbit. For each nonzero subquotient the central
scalar descends, and the induced filtration gives the
same bound on its own symbol. If its support has dimension
$a$, the word spaces of its annihilator quotient have
growth at most $2a$ by the commutator argument and at least
$b$ by containment of its annihilator in the greatest ideal.
The half dimensions give $2a\le b$, strictly if the top
is absent. Hence the top occurs with positive length and
I39 gives annihilation by a power of the ideal. On a simple
subquotient the image of the ideal is a subpair, hence
zero by this power assertion. This proves membership.
The rank sum and length argument of I41 gives the other
conclusions. For a product use the sum of the orbit
dimensions, including the two Lie factors in complex
linear type. At the zero orbit every nonzero symbol is
already on the top.

## J3. Scalar flags in all three linear forms

For real, quaternionic or complex general linear groups
let the flag block sizes over the complexification be
$h_i>0$ in decreasing order. Count a quaternionic block
of size $a$ as $2a$. Use arbitrary determinant signs
in the real row and the trivial characters in the other
two rows. In the complex row use the two Lie factors
on complexification. Each scalar has zero differential
and parameter $\rho_{h_i}$ on each factor. J1 gives
their multiset union on each outside factor, exactly
the half-neutral parameter for the dual list by E2.
The normalization is the one in §2.4 since restriction
of the real radical trace to the real algebra equals
the trace on its complexification.

By AI2 and [L4](../parabolic/linear.md#l4-scalar-flags-and-separation)
these admissible pairs have finite length and a single
top of rank one with columns $h_i$, bounded by the
corresponding closure. This includes the complex case
with the product of two equal transpose closures and
the diagonal compact action. The bound is exactly the
one for the greatest ideal by P10. J2 proves membership
and simplicity. The empty list gives the trivial pair
in zero dimension. For the real group the signs in the
paper are the indicators that the corresponding columns
end in $d$. For the quaternionic group these characters
exist at precisely the possible all-dot inputs of A3.

## J4. Distinguishing the real inductions

Apply FT1 to each list with the order of columns in the
paper. The only exterior test that occurs has degree
$r$ the sum of the sizes of the blocks ending in $d$,
and it occurs once. The full compact signs are essential
for this statement. If two such pairs are isomorphic,
their degrees agree. By FT2 their invariant-operator
scalars agree on that line. FT3 is an identity of
polynomials after simultaneous permutation of exponents
and bits. In particular its use is valid on these singular
lists, even when adjacent intertwiners themselves have
zeros or poles there. FT4 recovers the marked multiplicity
of every size. The suffix rule of A3 recovers the actual
painting by fixing the positions inside each run.
Conversely equal paintings prescribe the same flag and
character.

Thus J3–J4 give an injection of the paper's real painting
set, and J3 gives the quaternionic injection since there
is at most one painting. By A3 and (7.2) each injection
has cardinality equal to that of the entire packet.
This proves C-2.12 on the two stated groups. If a
quaternionic dual row is odd the painting set and packet
are both empty.

## J5. The common dots on the bad block

Write $h_i$ for the rows of $\check{\mathcal O}'_b$, obtained
by taking one row of each equal pair with multiplicities.
The following maps implement C-9.2 column by column.

* In $B,M$ a height $2a+1$ gives heights $a+1,a$.
  The right column is dotted and the left ends in $c$
  or $d$ after the same dots. On the linear column
  put $2a$ dots followed by that last letter.
* In $C,D$ a height $2a$ gives two columns of height $a$.
  By equality of the dots and column uniqueness these
  are either all dots or have terminal $d,c$ respectively.
  On the linear side put $2a$ dots in the former case
  and $2a-2$ dots followed by $c,d$ in the latter.
* In $C^*,D^*$ both columns of height $a$ are dotted
  and the sole linear choice is the all-dot column
  of height $2a$.

The prefix tests are equivalent in both directions.
Within each equal-height run a final $d$ on the left
is possible exactly on a suffix, by deleting that letter
and requiring a diagram. For $C,D$ this is also the
suffix having a final $c$ on the right. Across different
heights the loss of at most one on either side still
gives decreasing dot heights, and the intermediate
heights are decreasing by the same inequality. On the
linear side the suffix test suffices by A3. Thus the
last-$d$ test of p. 61 has the specified inverse and
includes the case $a=0$ in the odd list. The empty
lists correspond uniquely.

For $M$ use the Cartesian square (2.15). Tensor a real
linear pair, pulled back to the inverse image, by
$\chi(g,z)=z$ on $z^2=\operatorname{sgn}\det g$.
It has zero derivative and is the chosen genuine
character. Conversely cancel it on any genuine pair.
The deck group then acts trivially so the full compact
action descends, with the same Lie action. These
functors are inverse on objects and maps and preserve
the annihilator. On compact linear blocks the root of
the product determinant is the single root coordinate
of this Levi. In a product of covers it is the product
of the individual roots, trivial on the kernel of that
multiplication. Thus this is also the sheet used by FT1
under induction in stages. At size zero it gives the
prescribed character of the two-point kernel. With
J4 this proves both equalities of C-9.2 including the
quaternionic dimension $n_b/2$.
