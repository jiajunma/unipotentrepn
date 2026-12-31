# Matching the parity blocks on the prescribed groups

[Counting v4, pp. 40–48](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=40) · [C04](../../../../papers/BMSZ_JEMS_correction.tex#L226) · [The marked Cartan chapter](../../src/chapters/written_cartans.tex) · [The test in the source space](../cartan-6-10.md) · [#759](https://github.com/jiajunma/unipotentrepn/issues/759)

Here $M=\widetilde C$, $A$ is ordinary unitary and $\widetilde A$
is its determinant double cover. We use the full centralizers
and include empty blocks in every tensor product. The proof of
C-6.15 uses the unbased representation identity of C-4.5, so
we can prove it before identifying the normalized standard
vectors of C-6.14.

## T1. Frames, products and half spaces

Use the standard spaces of (6.1)–(6.8). Here are the normal
forms needed when recovering a factor of a marked triple.
Real and quaternionic vector spaces have bases of fixed real
vectors or pairs $u,ju$, by taking the fixed real part or
successively choosing a quaternionic pair and continuing
on the quotient. The latter lifts stay independent by
independence in the quotient. Real bilinear forms with
conjugation $j$ are the complexifications of their fixed
forms. Orthogonal diagonalization by removing nonisotropic
lines and alternating reduction by removing paired planes
give their usual bases. For a Hermitian form remove a
nonisotropic line at a time. These inductions start because
polarization would otherwise give zero. The inertia indices
are intrinsic by projection of a definite subspace to the
corresponding coordinate summand.

For an alternating form $B$ real under $j$ with $j^2=-1$,
$B(x,jy)$ is Hermitian, $j$ is antiunitary for it and
$x,jx$ are orthogonal of the same norm. Removing definite
pairs gives both even indices and the full isometry test.
For a symmetric form real under the same $j$, take $u$
with $B(u,u)\ne0$ and adjust its phase to make this number
$a>0$. In $(u,ju)$ the matrix is
$\left(\begin{smallmatrix}a&ib\\ib&a\end{smallmatrix}\right)$
with $b$ real. Indeed conjugating the off-diagonal entry
negates it. Replace $u$ by $\cos(t)u+i\sin(t)ju$. The new
diagonal and off-diagonal coefficients in the same convention
are $a\cos(2t)-b\sin(2t)$ and $a\sin(2t)+b\cos(2t)$.
Make the second zero and the first positive, then scale
by a positive real. The orthogonal complement is again
$j$-stable. This gives an orthonormal quaternionic frame
in every even complex dimension.

Use the reversed top pairing of C04. In a frame of $n$
quaternionic pairs as just constructed the wedge multiplied
by $i^n$ has square norm one for this bilinear pairing,
since reversing $2n$ entries contributes $(-1)^n$.
A change commuting with $j$ has positive real determinant
by conjugate generalized eigenspaces, real eigenspaces of
the generalized decomposition having even complex dimension.
Thus (6.5) specifies exactly this orientation. A real orthogonal
space of positive dimension instead admits a real reflection
of determinant minus one. In dimension zero take $1$.
For a maximal isotropic frame in a complex symmetric space
of dimension $2n$, take a dual frame in reverse order. Given
initial dual lifts in ordinary order, subtract from each the
linear combination of the first frame with coefficients
half its Gram column. This kills the second Gram matrix.
The determinant of the final antidiagonal Gram matrix is
$(-1)^n$, so the top wedge in the reversed pairing has
square norm one. Changing the basis on the first half
changes the second determinant reciprocally, and changing
dual lifts by the first half has determinant one on the
total frame. Thus the compatibility of the first half is
unambiguous. On a sum the additional top pairing sign
is $(-1)^{m_1m_2}$ in dimensions $m_1,m_2$. It is one
for the products in (6.10), (6.13) and (6.23) with
orientations.

A real or Hermitian null space projects injectively to both
definite signs, and the diagonal of equally many positive
and negative coordinates attains the smaller index. For
quaternionic Hermitian spaces take diagonal quaternionic
pairs. A $j$-stable space is null for $B$ exactly when
it is null for $B(-,j-)$ in the alternating quaternionic
case. In the symmetric quaternionic case any stable null
space has even dimension at most half the ambient dimension.
For each two orthonormal pairs $u,ju,v,jv$ take
$u+iv,ju-i jv$. These span a stable null plane. This
realizes all allowed dimensions. In particular the split
condition there is divisibility by four. If a stable half
exists, its ordered basis of quaternionic pairs has a
dual basis of quaternionic pairs, made null by the same
Gram correction, which commutes with $j$. The wedge with
the duals reversed is the orientation in (6.5). In fact
the ordinary dual order has to be multiplied by
$(-1)^{n(n-1)/2}=i^n$ since $n$ is even, and the result
already has square norm one. Thus in $D^*$ every stable
maximal null plane lies in the compatible component.

These tests give uniqueness up to isomorphism of the split
spaces of C-6.7 at fixed dimension, including C-6.8. For
the linear rows and $C,M$ use the unrestricted normal forms.
For the other rows use equal indices or the quaternionic
orthogonal test above, with the just proved orientation
conventions. In particular, once the relevance conditions
below hold, the split replacement has dimension as in
C-6.9, and its sum with $V_g$ is the original space.
In $A,\widetilde A$ it removes $n_b/2$ of either index,
in $B,C^*,D$ it removes $n_b$ of either index in complex
dimensions. In $B$ this uses the split complement after
removing the negative trivial line. In $C,C^*$ the split
form on the replaced symmetric block is alternating.
The remaining cases follow by adding dimensions in the
unrestricted forms and in $D^*$, where $n_b$ is even.
The ordered products of top wedges agree by the sign
calculation above.

## T2. Dominance and the three Weyl groups

The dual standard representation decomposes into the
isotypic spaces of the triple. The description
needed here is just the string of a highest weight $l-1$
for each Jordan row of length $l$. Complete reducibility
follows by the Casimir splitting in W2 of
[highest weights](../joseph/weights.md), and lowering gives
the string and the single block. Each simple string is
self-dual, with a pairing on successive opposite weights
determined by the raising and lowering identities. Hence
different isotypic spaces are orthogonal for the invariant
bilinear form by Schur's lemma, and each restriction is
nondegenerate. On even and odd lengths the splitting gives
(6.12). A restricted length occurs with even multiplicity,
since its multiplicity space has alternating form by
[P1](../sommers/split.md). Thus in $B,M$ the bad odd rows
come in pairs. In $C,C^*,D,D^*$ the bad even rows come
in pairs, so $n_b$ there is even. In $C,C^*$ the good
space has odd dimension. In linear and unitary type take
the sums of the row lengths in each block. For
$A^{\mathbf H}$ the even good rows have even total, so
the other total is even too. This checks the ranks used
in (6.12) and C-6.5.

By [N8](../casian/counts.md#n8-the-parameter-in-72)
the two marked residues are opposite. They are computed
at the original rank. In particular for $\widetilde A$
of odd rank $n_b$ is odd, since the good rows are even.
The unitary relevance test then fails. In the feasible
unitary cases $n_b$ is even and the block groups are
exactly (6.19). In ordinary odd unitary rank the bad group
is the determinant cover of the split unitary group, and
in feasible covering unitary rank both factors are covered.
For $C,C^*$ the bad group is split real even orthogonal
or quaternionic orthogonal, respectively. For $B$ use
$\operatorname{SO}(n_b,n_b+1)$. For $M$ use the two
metaplectic groups. For $D,D^*$ and the two linear rows
take the respective groups of the same kind at the block
sizes of (6.19).

The half-neutral coordinates of the factors concatenate
to a representative in the ambient Weyl orbit. Indeed take
adapted diagonalizations in the two dual spaces before
ordering each, respecting (6.13) by T1. The ordered first
halves concatenate, and moving the first block of duals
to the end crosses twice the other half size in even
orthogonal type. In odd orthogonal dimension the central
unpaired line may absorb a determinant change. In the
remaining types there is no orthogonal frame restriction.
Ordering by the two factor Weyl groups uses elements of
the ambient group. For $M$ take all good coordinates
nonnegative, as in C04. A pair root involving the two
residues cannot have integral pairing. A single-coordinate
root with integral pairing belongs to the corresponding
factor. The induced positive roots keep their signs
under concatenation. Hence dominance in the two factors
implies dominance for the integral system, proving C-6.6
including either permitted full orientation.

The full stabilizer $W_\Lambda$ permutes only within each
residue and allows every coordinate sign available in the
ambient group. This follows by testing the residues of
individual coordinates. In even orthogonal type the parity
condition on signs is on the **whole** list. Write
$U=W_b\times W_g$. For $C,C^*$ it imposes even signs
on the bad factor, and for $D,D^*$ even signs on both
factors separately. Thus in $C,C^*$ it has index two if
$n_b>0$, and in $D,D^*$ if $n_bn_g>0$. Otherwise in
these rows the index is one. In every other row $U=W_\Lambda$.
Finally $W(\Lambda)=W_b\times W'_g$ by N8, with $W'_g=W_g$
except in $M$, where it is the even sign subgroup. This
last subgroup can be trivial in rank one. All formulas
use a trivial factor at rank zero.

## T3. Periods, covers and the empty test

Use the [line calculation](../../src/chapters/written_cartans.tex#L76)
with the dual and real spaces distinguished as above. We record
details about the centralizers and the implications of that test.
A stable Cartan algebra exists in every real conjugacy class by
F3. For the linear and unitary matrix groups its complexification
is a full diagonal algebra. For the skew matrices the independent
axis scalars and their opposites form the whole diagonal algebra
allowed by skewness. In both cases omitting one of the independent
diagonal directions would contradict maximality. Thus no
additional finite permutation lies in a centralizer. Different
positive choices, coordinate placements or signs of axes belong
to the marking and to the normalizer calculation, not to this
centralizer.

The ordinary Cartans are products of real nonzero scalars, complex
nonzero scalars and circle factors. They are abelian, also in the
two inverse images used here. The determinant cover is a subgroup
of a product with a circle. For the metaplectic cover use the
[compact determinant calculation](../../../../sheaf/dag/nodes/ACC8m.json)
and F4. The split logarithms lift uniquely by exponentiation.
Their commutators with one another and with the compact preimage
are continuous in the split variables and lie in the two-point
kernel, so are trivial. On an exchanged pair the compact rotation
is in the real two-plane linear block with determinant one, so
its loop lifts closed. On a single compact axis the determinant
winds once up to sign, so its lift changes sheet. On split signs
the preimage uses the square root of the product of the signs.
In particular a lifted inversion of one real line can have
order four and must be kept in calculations of genuine values.

The [period calculation](../../src/chapters/written_cartans.tex#L120)
then makes every two-line unit a unit of one residue, and all
single compact axes good. In particular the null planes in that
calculation are stable under the **given group**, as in
[C-6.10](../cartan-6-10.md). By T1, (6.17)–(6.18) are necessary
and sufficient for an appropriate flag for some orientation.
For the two linear groups take a subspace over the defining
division algebra, using the even sizes in the quaternionic case.
In ordinary unitary rank the bad size is always even. Indeed if
$n$ is odd the bad rows are even, and if $n$ is even the good
rows are even and the total is even. In the covered unitary row
$n_b$ must be even. In both unitary rows use $p,q\ge n_b/2$.
In the six isometry rows use [M5](../parabolic/mixed.md)
and [C-2.19](../../../../sheaf/dag/nodes/CountingProposition219.json).
For an even orthogonal maximal plane the two available choices
of dual orbit of a positive very even diagram give the two
complex components by C-2.17. Thus a plane produced by the
period test always gives one of the allowed choices. In this
step failure of one orientation alone does not eliminate
the diagram.

If no orientation satisfies the conditions, C-6.3 makes
the primed parameter set empty. C-4.5 then gives zero coherent
space on that summand and C-4.1 gives zero block by projecting
onto the central character, also at a singular
parameter. Indeed the finite central projector commutes with
all prescribed tensors, so projecting each value of an
evaluating family yields the required family in the summand.
Every simple in the packet would give a nonzero
basis vector there. This proves the claimed empty case before
defining the factors in (6.19).

## T4. Recovery in the two covers and the oriented cases

For the replacement and gluing use
[the corrected construction](../../src/chapters/written_cartans.tex#L198)
and [its inverse](../../src/chapters/written_cartans.tex#L283).
Here are further checks on the inverse. The bad block in
ordinary odd unitary rank is covered. The restriction of a
genuine character to the identity component of that hyperbolic
Cartan determines the extension because the deck sign is prescribed
and the two components are precisely that component and its
translate, by the continuous determinant root. On the two
product covers the two genuine signs give a trivial product on
the kernel and a negative value on the residual generator.
This holds also at an empty factor where the entire covering
group of that factor is the specified two points. In every
case translating only the other block leaves the restricted
character unchanged since the integral coordinate character
of that block is trivial on the first one. Thus this procedure
really recovers two functions on the two cosets.

In $C,C^*$ the changed form is imposed only on a pair of stable
halves. Such a half for a relevant Cartan is a sum of weight
lines. For the inverse, on a split real axis one may choose
either line. On an exchanged pair one must take a line and
its conjugate. In either case the opposite choice negates
the symmetric pairing on this summand after undoing the
change to the alternating form. Scaling one half by minus
one corrects the pairing and commutes with the scalar action
and $j$. In the quaternionic case this scales two lines at
once and preserves the component of any marked half-frame.
In the real case use a comparison by either real determinant
as in the marked chapter. More explicitly, the marked
half-frame is a complex maximal null half in the recovered
symmetric form. For any initial real identification with
the model, it lies in one of the two components. Postcompose
with a real reflection if needed to put it in the prescribed
one. Any two such identifications differ by a special
isometry, since they send the same marked half to compatible
halves by T1. This comparison is made on the recovered
symmetric space, where the determinant is tested.

In $B$ the omitted line has negative sign in the bad group,
regardless of the sign of the single zero-weight line of the
ambient Cartan. That latter line stays in the good block.
Thus the determinant adjustment on the good odd space
commutes with the whole good Cartan. The uniqueness needed
for gluing is independent of the orientation on the
auxiliary even space. The two failures of a literal
uniqueness assertion and the corrections are detailed in
[the opening section](../../src/chapters/written_cartans.tex#L16).
These checks give the same inverse on every allowed choice
of auxiliary halves, lifts and representatives.

## T5. The representation identity before the based comparison

By C-6.13 the primed parameter sets identify under the block
group $U$, either with the full set or with one of two disjoint
translates. Use [W7](../casian/cross.md#w7-the-sign-on-an-orbit)
on the two factors and on the ambient group. In particular one
may apply it to $U$ on restriction even if the ambient group
has additional sign changes. On a glued orbit, a block element
stabilizes the parameter exactly when both components stabilize
theirs, by the injectivity and equivariance of the gluing.
The sign on this stabilizer is the product sign. Indeed the
positive imaginary systems are disjoint and exhaust the full
imaginary system by C-6.12, and the block actions preserve the
separation. The number of reversals adds. This uses the actual
character descent, since the stabilizers refer to characters
as well as markings.

Thus for the single image the tensor of two orbit modules
maps isomorphically to the orbit module in the ambient
restriction. Send $(u_b\otimes1)\otimes(u_g\otimes1)$ to
$(u_b,u_g)\otimes1$. The stabilizer relations agree by
the sign comparison and the coset bases agree by C-6.13.
Sum over the two lists of orbits. In the two index cases
no element outside $U$ can stabilize a point of the image
because it sends it into the disjoint complement. Each
full orbit meets the image in exactly one $U$-orbit.
Inducing the preceding isomorphism to $W_\Lambda$ therefore
gives the full orbit module by multiplication of the coset
representatives. This also works when there are no parameters.
For $C^*,D^*$ of index one the induction is the identity.
We have proved C-6.15 for the full range of (6.19).
The proof uses no comparison of the separate standard and
simple bases in C-6.14.
