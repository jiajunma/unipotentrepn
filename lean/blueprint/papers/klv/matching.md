# The two block operators on the full list of symbols

[Counting v4, C-6.12–14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=47) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Marked blocks](../counting/blocks.md) · [Integral lines](frames.md) · [Other lines](nonintegral.md)

## C1. Keeping all the labels

Work in the feasible cases of (6.19). Let $U=W_b\times W_g$.
Use the identity as block embedding, and in the two
index cases of C-6.13 use also a fixed second embedding $z$.
In $C^*$ take a single bad sign, and in $D^*$ take one
sign of each color. Use the identity alone when the
second translate is absent. Below $z$ denotes either
of the embeddings actually used. Denote by $\Phi_z$
the gluing of (6.25) followed by the cross action of $z$.
Thus the abstract **factor** coordinates of an ambient
$q$ are $z^{-1}q$, the marking in the ambient space is
the glued marking composed with $z^{-1}$, and the
positive systems $R_f$ on the two factors are the
restrictions of $z^{-1}R$ to their roots. A generic
point of the chamber restricts to a regular point for
these roots, so they are positive systems. For an even orthogonal factor inside type $C$ this
uses both the sum and the difference families, with
one positive choice for each opposite pair.

For every $R$ identify symbols by
$$
       E_b\otimes E_g \longmapsto E_{\Phi_z(b,g)}                 \tag{K23}
$$
on the indicated copy. These copies together give a
bijection by C-6.13, including empty sets and rank-zero
factors. Use (K12) at each label. On the surjective
Cartan map of C-6.12 one has
$$
             \sigma_R-(\sigma_b+\sigma_g)=p_y-p_b-p_g              \tag{K24}
$$
in additive notation, with all terms pulled back to
the matching domain. Indeed the difference in (4.5)
replaces the two old delta terms by the one for the new
marking, and evaluates the two functions at $z^{-1}q$.
For any $R$ the imaginary roots are exactly the two lists
from the factors and their compact status agrees. This
is the proof of C-6.12 on marked lines, which uses only
the nonzero split part of each bad axis and the
real or quaternionic calculation of the difference
letter on an exchanged pair. It applies with any
choice from each opposite pair. Thus the remaining
deltas add as well. This gives (K24) with the actual
component values, including restriction to the identity
component of the covered bad Cartan in ordinary odd
unitary rank. In that case the deck value completes
the restriction uniquely by T4.

In the same coordinates $\theta$ is the direct sum of
the two Cartan involutions transported by $z$, on the
whole Cartan. Indeed the scalar comparisons of C-6.12
identify both the compact and split directions, also
on the replacement block. There are no assertions
here about a direct sum of the ambient Lie algebra
or an isomorphism of the three varieties.

## C2. The steps within one color

Forget a simple root $\alpha$ of $R$. If integral it
lies in a factor by T2, and it is simple there for
$R_f$, since a decomposition into two positive factor
roots would give one in the ambient system. The coroot
pairings agree. In particular $\tau$ is identical
because both half sums pair to one. The root type
(real, imaginary or complex), imaginary compactness
and the sign of a complex image under $\theta$ agree
by C1. These conclusions also hold for the nonintegral
long root in the good metaplectic factor when it is
ambient simple.

For a complex integral root, at the two opposite lines
the matching rule of R4 is
$$
                  \sigma_h=\sigma_l-\tau\,\xi_l\alpha .
                                                                    \tag{K25}
$$
Indeed the two evaluations of $\omega$ differ by the
root on the lifted Cartan, which descends. The change
of $p_y$ on replacing the marking $\xi_l$ by
$\xi_l s_\alpha$ at fixed $R$ is $-\xi_l\alpha$.
The positive pair containing this letter is removed
and no other pair changes. The identical change occurs
in that factor. The markings themselves match by the
opposite-line description in R3. Hence (K24) takes
(K25) exactly to the factor rule. This is valid even
for the bad short root in $B$. The image of its
zero line need not have the same real sign as the
removed line, but the comparison of the two flags
uses just the opposite marking and the full scalar
Cartan, which is independent of that sign. On compact
imaginary lines both operators are the same scalar.

## C3. Matching a rotation from its endpoint

It is useful to prove equality of all the noncompact
imaginary incidences **starting at the endpoints**.
In particular this avoids presupposing that an
unlabelled Cayley move is compatible with a parity
condition.

At a labelled endpoint use the inverse change of
Cartan of R3 in the rank-one algebra. The resulting
real marking and the group of scalar elements
centralizing that algebra correspond under (K23).
Here are the checks for all possible positions of
the letter.

* On the good block the rank-one algebra acts on the
  original good space, including its unique zero line
  for a short letter in $B$. Extend by the identity
  on the other summand. The bad factor in $B$ has
  lost its extra line already and the real determinant
  correction of C-6.11 commutes with its Cartan.
  The matrices of the two triples are therefore the
  same on the affected lines. In the linear, unitary,
  metaplectic and even orthogonal rows this argument
  uses exactly the original good summand as well.
* In the bad block where the space has the original
  form the argument is the same. In $B$ an imaginary
  letter there cannot be short by the period test.
  A two-coordinate letter does not use the removed
  zero line. In the unitary rows the bad block has
  only hyperbolic pairs, so there is no imaginary
  letter there. This follows also from the permutation
  on unitary axes, which would have to fix both
  indices of a fixed difference.
* For $C,C^*$ on the bad block an imaginary root
  is the difference on one exchanged pair, choosing
  signed lines to put that pair together in a stable
  half. Indeed no single axis is compact, and equality
  under the signed involution forces the two positions
  to be mates. On this half the triple acts by the
  two-by-two matrices and on the dual by their
  contragredient. Both choices of the symmetry of
  the cross pairing have this same action. The
  quaternionic case is compact by C-6.12. In the
  real noncompact case the change to two real lines
  lies in this same two-by-two group, so the half
  stays stable. This gives the same markings on
  reversing the form replacement. A choice of
  half on the other summands has no effect by T4.

The change in a complex group used to identify the
markings is within the rank-one subgroup in each
case. It preserves the orientation of every affected
even orthogonal factor, so the embedding $z$ stays
fixed. The compact rotation and the covering maps
agree by their Lie paths and the determinant product
in T3–T4. In the unitary case with the extra bad
cover restricted to its identity component the
rotation in question is on the good summand.
This checks the comparison also over that restricted
domain. The compact Cartan at the real line maps
onto the actual one by C-6.12. Testing the single
physical root there makes $a_\alpha$ exactly the
corresponding character of the active factor.
Consequently its kernel is covered by the product
with the active kernel. This identifies the possible
exchange of the two endpoints, including any kernel
of the Cartan map.

For the characters use R4. The extension and restriction
test between the real line and an endpoint is equality
on the common $T_+$ with the prescribed circle
differential. Indeed the correction in (K14) agrees
there. The determinant of R2 also agrees there between
these two lines by the last assertion of R4, both in
the full group and in the factor. Thus (K24) preserves
the test in both directions. In particular it preserves
the value at $r$ by using the endpoint circle. For
an index-two exchange both extensions are carried to
the two extensions, because they differ by the same
$a_\alpha$. The test at an open character having
only one extending endpoint in S2 uses precisely this
same equality with the appropriate differential.
In that case the two rotation periods and the primed
values coincide. These arguments account for every
labelled incidence. Indeed every extending open label
has an endpoint by R4 or S2, and **every** endpoint
on the full side is in one of the copies of (K23).
The inverse move just proved stays in that copy.
Hence an unmatched open label is carried to an
unmatched one as well, independently of whether
the underlying real group admits further unlabelled
partial flags.

## C4. All adjacent systems

On each copy (K23), the integral $U_\alpha$ is the
operator of the active factor tensored with the
identity. This follows term by term from C2–C3 and
R5, including the exchange sign and both extensions
at a single endpoint orbit.

For a nonintegral change from $R$ to $s_\alpha R$
there are three possibilities. A mixed letter is
outside the two root systems. A long single letter
on the converted bad part of $C,C^*$ is absent in
the even orthogonal factor. In both cases the factor
positive systems are unchanged since just one
opposite pair changes its sign. An endpoint in the
exceptional situation of S2 would require a long
real rank-one factor of the metaplectic group with
its two-period action, impossible for either of these
letters. Hence by S3 the map is the identity in the
paper labels. Finally the nonintegral long letter
of the good metaplectic group lies in that factor,
with the same simple coroot pairing. S3–S4 and C3
give exactly its factor operator. This list exhausts
the possibilities by the two coordinate residues,
including the integral status of every short root
in odd orthogonal type.

For each system $R$ take the tensor bar on each
copy of (K23), with a single inversion $v\mapsto v^{-1}$
on scalars. It is well defined on the tensor product
since both factors use this same involution. The
comparison just proved, R5 and S4 show that these
bars commute with the integral operators and
intertwine all the nonintegral changes. The ordinary
ambient bars have the same properties. Equality of
the two collections still requires a uniqueness
argument.
