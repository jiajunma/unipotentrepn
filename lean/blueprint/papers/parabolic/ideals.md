# The ideal label of a mixed flag

[Counting v4 §§2.3, 2.6](../../../../papers/BMSZ_counting_reduction_v4.pdf) · [Mixed diagram operation](mixed.md) · [Parabolic core](../ac/parabolic-core.md) · [Good quotient](reduction.md) · [Selected center](../ac/flag-center.md) · [#539](https://github.com/jiajunma/unipotentrepn/issues/539) · [#542](https://github.com/jiajunma/unipotentrepn/issues/542) · [#641](https://github.com/jiajunma/unipotentrepn/issues/641)

## P8. A regular inverse on the whole top

Let $J$ be the actual stable Levi ideal of PJ1. Write
$D=U(\mathfrak g)/K(J)$ for the quotient by the intersection
of the conjugates of the parabolic left ideal. Use all flags
for the full group. For a selected special flag orbit use
only that orbit and determinant-one conjugates. In the latter
case the proof of PJ1 and PJ2 is unchanged. The selected
component of a maximal orthogonal flag is open and closed
by F4. On each chart through the reference flag one can use
the opposite triangular frames of determinant one. Transport
the chart by the special group. Changes of such frames
preserve the Levi equations, by their stability. These
charts give the same projective presentation and the
same good filtration $F$ by testing every flag. In either
case the associated symbol injects in compatible functions
on the incidence, taking the unit to one by (PJ3).

Suppose the image is a prescribed orbit closure. Over its
open orbit assume each occurring Levi symbol algebra is
reduced locally, and that a unique flag is recovered by a
regular function of the matrix there. Then the ordinary
quotient PBW equations are the reduced equations near
**every** point of that orbit.

Indeed take the product $a$ of a nonvanishing maximal rank
minor for each positive-rank power at the specified point
and use $1$ for the empty product. On the closure, nonvanishing
cuts out an open subset of the top in the applications here.
In a selected special closure the other orientation is absent
at these ranks. Above this open the incidence is reduced.
Its flag charts are products of reduced opens of the flag,
the Levi symbol algebra and free upper blocks by PJ1. At all
closed points in question the latter algebra is reduced
locally. A finite type complex algebra reduced at all closed
points is reduced, since a nonzero nilpotent survives at a
maximal ideal containing its annihilator. For products this
test applies on the reduced opens since evaluations separate
the tensor product of reduced finite type complex algebras.
Expand a finite sum with independent second coefficients
and evaluate first in the other variables to see this.

The map sending a top point to itself with its recovered
flag is inverse to projection on this open. Both inverse
identities and factorization through the incidence equations
can be checked on closed points since both rings are reduced.
After localizing by $a$ the compatible functions are therefore
the ordinary reduced coordinate ring of this principal open.
Localization commutes with the kernel of the difference of
the two restrictions on overlaps of the finite affine charts.
The injection of (PJ3) is onto on this open since its image is
a module over the ambient localized polynomial ring containing
one. Thus $\operatorname{gr}_F D$ has length one at each
generic prime of the top. It is supported in the given
closure by PJ2 and meets every component there.

For clarity, passage from $F$ to the ordinary quotient
filtration preserves these lengths. For good filtrations
$F,G$ use the finite double pieces
$$
 \frac{F_i\cap G_j}
 {(F_{i-1}\cap G_j)+(F_i\cap G_{j-1})}.
$$
Every Lie letter raises both indices by one. The filtrations
by the differences $j-i$ on $\operatorname{gr}_F$ and
$i-j$ on $\operatorname{gr}_G$ are module filtrations
with these same factors after forgetting the gradings. They
are finite because the levels are within bounded shifts of
each other by finite generation. Thus supports and local
lengths agree by exact sequences. The ordinary graded ring
is cyclic. A local quotient of length one at a minimal prime
is the residue field there. Its nilradical, a finite module,
therefore misses every generic prime of this top. If its
closed invariant support met the open orbit, it would contain
that orbit and hence the generic primes, a contradiction.
This proves the assertion in the ambient coordinate ring.
It also proves the same assertion for any invariant ordinary
filtered quotient with the same support, by strictness of
the quotient filtration.

## P9. Adjoining the bad pairs

Start from the residual good stable quotient of GQ4.
Adjoin one bad pair of length $k$ by the isotropic $k$-plane
parabolic. On its Levi take the quotient given by the
residual algebra and the scalar $-\rho_{\mathfrak n}$ on
the linear factor. Its kernel is a proper stable ideal.
Its PBW symbol is exactly the residual one with the linear
symbol set equal to zero, since scalar substitution does
not increase degree and every residual word lifts without
changing degree. PB1 gives the outside invariant central
character by adjoining
$\rho_k=((k+1)/2-i)_{1\le i\le k}$.
This is the new half-neutral list up to permutation and
signs. Two identical rows provide two copies of each positive
weight and a single paired zero for odd length. This is
exactly the list of absolute values in $\rho_k$. The
invariant center reads the squares by Z4. The core quotient
therefore surjects strictly onto the new stable maximal
quotient by E1 and PB1.

By M3 and I2 the complex incidence has the required image
and every lift of a top point lies over the preceding top.
There is no exceptional step. Thus the unique plane is
$\ker x\cap\operatorname{im}x^q$ for the insertion depth
$q$ of (I), by I3. This plane is regular in $x$ by constant
ranks of the powers. For instance solve for a basis of the
image by a unit minor and take the kernel of the restriction
of $x$ there, whose rank is that of the next power. The
Levi equations are reduced over that locus by induction.
Apply P8. Containment of the new maximal variety in the
given closure follows. E3 gives the opposite dimension
inequality. Stability puts every top component in the
variety, so the whole closure occurs. P8 now gives equality
of the local graded ideals for that maximal quotient as
well. This is induction on the number of bad pairs, valid
in any order, with the empty case proved in GQ4. It proves
both assertions at every mixed parameter.

## P10. The linear transpose and products

For a linear algebra take an arbitrary positive dual row
list $c_1\ge\cdots\ge c_s$ and the scalar of PB1 on the
linear flag of those sizes. The outside shifted character
is the multiset of the strings $\rho_{c_j}$, precisely
the half-neutral character in E2. The entire Levi symbol
is the reduced point zero. LA2 and A2 identify the image
with the closure of the orbit of columns $c$. At a top
the unique flag consists of $\ker x^j$, regular by
constant ranks. Thus P8, PB1 and E3 give the transpose
variety and the local ideal equality, with the zero
algebra covered by the empty flag. Products use the tensor
of these scalar quotients and the product flag. The PBW
product basis gives the tensor of the symbols. All flags
are still recovered by the same kernel formulas and the
open product is one orbit. The lower bound E3 applies
to the full ideal of the product. This proves the assertion
in particular for two linear factors before passing to the
diagonal compact action.

## P11. Which central extension

For even orthogonal size $2n>0$ use the element $p$ of FC1
with evaluation $\prod_i\lambda_i$. A zero coordinate makes
the two extensions coincide. Otherwise the elementary
idempotents of (FC2) split the stable quotient into the two
greatest exact central quotients. For our half-neutral lists
the second case occurs exactly when every dual row is even.
In the first case the stable and exact ideals are identical.
The other isometry types also have equality of ideals.
The odd orthogonal reflection acts as a special matrix
times the central negative identity. The symplectic and
linear matrix groups are connected. Use E1 in each case.

In the nonzero very even case take the refined bad flag of
sizes $k_j$ ending in the chosen maximal plane. All $k_j$
are even. In a paired basis for this plane PB1 applies to
**every central word**, since only the special component
is used, and on the connected Levi the projected word is
central. The shifted coordinate list in this basis is
$\coprod_j \rho_{k_j}$. Its product is nonzero. Changing
the component negates the value of $p$ by FC1. The
principal antipode, if used in the flag action, preserves
the evaluation. It fixes the symmetrized even trace words
and sends $p$ to $(-1)^np=p$ since $n=\sum k_j$ is even.
Hence the chosen component gives a proper parabolic core
at the indicated **full** character. It lies in that
greatest exact ideal.

By M3–M5 and Q4 the image of its incidence is the selected
closure, the orientation being that of the last plane.
The upper bound of PJ2 therefore applies on this component.
E3 gives equality for its exact greatest quotient since the
closure of a connected orbit is irreducible. Local ideal
equality follows also by quotient from P9. The full and
selected closures agree locally along this top, since the
other special closure misses it. These two computations
attach the two extensions to the two different orientations
without choosing an independent sign convention.

## P12. The application of the ideal formula

Use the definition in Counting §2.3 with the actual neutral
element under (2.1). The strings are E2. In type $D$
the interchange of the last paired basis vectors on the
dual defining representation acts by the last coordinate
sign change on the standard Cartan and preserves the
positive system as a set. The standard dual identification
has this same action on the parameter. A reflection
exchanges the two positive very even dual orbits and
there is no zero among their half-neutral coordinates.
Their $p$ evaluations are therefore opposite. This checks
that precisely the two alternatives of P11 occur.

Consequently in all six families the unique open orbit
of the PBW variety of the greatest exact ideal has diagram
(M), selected by P11 when necessary. For the smaller good
parameter the identical assertion follows by taking no bad
pairs. The orbit on the linear factor is the transpose by
P10. Applying M5 gives (2.11) with these very orbits and
uniqueness up to the connected complex group, including
the zero plane and the zero space. This is Lemma 2.17.
The real stabilizer calculation of M5 gives Proposition
2.19(a) and (2.12). In the positive very even $D^*$ case
precisely one of the two target orientations is real and
the two dual orbits have different targets, giving (b).
Finally M6 applies to the actual bounds of these labels.
It gives the AC and all the subquotient upper bounds in
the parity reduction, including the fine constituent in
the corrected argument for 9.3. Irreducibility of that
induction requires the additional constituent argument.
