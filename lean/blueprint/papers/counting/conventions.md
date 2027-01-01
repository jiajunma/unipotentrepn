# The comparisons in Counting §§2, 3 and 6

[Counting v4](../../../../papers/BMSZ_counting_reduction_v4.pdf) · [Orientation correction](../../../../papers/BMSZ_JEMS_correction.tex#L233) · [#821](https://github.com/jiajunma/unipotentrepn/issues/821)

## F1. The order of the colors

In C-2.9 order the letters $\bullet,s,r,c,d$. A Young
diagram in positive coordinates is a finite lower set for
the componentwise order. The four deletion tests of C-2.8
are precisely the four proper nonempty letter prefixes.
All the prefixes are lower sets if and only if the letter
at any predecessor is no later than the letter at the
given box. In the forward direction take the shortest
prefix containing the box. In the reverse direction use
the inequality for every predecessor. It suffices to
compare immediate neighbours in rows and columns, since
a path to a predecessor by these steps stays inside the
diagram.

This is also equivalent to the existence of an order of
placing the individual boxes with the indicated letter
order and a diagram at every stage. Within a single
letter use increasing sum of coordinates, breaking ties
arbitrarily. Every strict predecessor of the same letter
has smaller sum. Conversely take the stages just after
each block of equal letters. Absent letters just repeat
a diagram. The remaining conditions say precisely that
each $s,r$ step is a vertical strip and each $c,d$ step
a horizontal strip. Thus the successive sign and trivial
inductions in the [strip calculation](paintings.md#u1-ordered-strip-counts)
use exactly these choices. A choice of order *within* a
letter contributes no factor to a multiplicity.

## F2. What the Weyl group explanation counts

For C-2.25 write $B_m=\{\pm1\}^m\rtimes\mathfrak S_m$
and $D_m$ for its even sign subgroup. On restriction to
the diagonal signs the weight spaces are indexed by
subsets of the coordinates. In a simple module they form
a single permutation orbit since each orbit sum is stable.
Taking the space at one subset identifies that sector with
representations of its permutation stabilizer. Indeed the
inverse is induction after extending by the specified
diagonal character. The different translates have distinct
diagonal characters, and projection onto one of them followed
by translation recovers every summand. Consequently the
irreducible labels for $B_m$ are ordered pairs of partitions
of total size $m$ by the two Specht factors of the stabilizer,
including $m=0$, as in [B3](../joseph/signatures.md).

Take the actual marked Cartan terms of
[R6–R7](cartans.md#r6-the-bad-factor). An unmarked Cartan
can support several character choices. Use one term per
stabilizer orbit of such choices. On the paired block
the quadratic character of $H_t$ gives the common dot
shape by [I4](labels.md#i4-which-diagonal-half). On each
remaining signed block the trivial character adds a row on
the left and the determinant adds a column on the right.
On a pure permutation block one first induces to the
signed block. A trivial character then gives all divisions
of a row and a sign character all divisions of a column
between the two sides, once each, by restriction to the two
permutation stabilizers. Apply induction in stages and the
two independent strip rules of [U1](paintings.md#u1-ordered-strip-counts).
Together with F1 this gives the ordered colors. The block
sizes and signature conditions select exactly the chains
of [U2–U3](paintings.md#u2-the-bad-coefficient). This proves
the multiplicity explanation with the actual ranges of §8.

There are two qualifications when passing to an even sign
group. For an induction followed by restriction one must
restrict the entire term. Distinct ordered endpoints related
by exchange have the same restriction and their coefficients
add. An equal endpoint gives both halves in positive rank.
For direct even induction one instead uses the paired
embedding and the selected half of I4, as in U2–U3.
Thus the informal sign and trivial rule applies to the
letters in the ordered calculation, with the indicated
sector operations at the end. In rank zero there is just the
trivial character and no splitting.

## F3. Change of basis from the Coxeter system

For C-3.7 let $H,H'$ be the two integral groups, and
$\eta$ an isomorphism preserving the simple sets. Use the
simple generators of the equal-parameter algebra of
[H1](../joseph/hecke.md). Their quadratic and braid
relations agree under $\eta$ since the orders of products
of two generators agree. The induced isomorphism takes
reduced expressions to reduced expressions by applying
the same argument to the inverse. It preserves the
subword order, standard basis and bar involution (computed
on the generators and the parameter). Thus the bar-fixed
basis with its specified lower congruence is carried
to the corresponding basis. For uniqueness subtract two
candidates and take a maximal nonzero coefficient of the
difference. It must be bar-fixed, impossible for a
polynomial supported in just the strictly positive or
just the strictly negative powers.

Here are the comparison steps for just the block of
the dominant point. This order of proof avoids invoking
C-3.6. For every simple integral $s$ the longest integral
element $b$ has $b\alpha_s<0$. At a wall with stabilizer
$\langle s\rangle$ the surviving Verma column at $b$
therefore gives $d(x,b)=d(xs,b)$ by the root-sign test
[T5](../joseph/tests.md#t5-specialization-and-the-absent-wall).
One can extend the translation lattice separately for
each such wall without changing this regular block. Hence
$d(x,b)=d(b,b)=1$. This supplies both testing projectives
of [K1](../joseph/deformation.md#k1-two-columns-and-a-wall).
Use the lifted projective calculation K2–K7 in this one
root coset. For a reduced word for $y$ the unique
indecomposable carrying graph $y$ after completion has
graph ranks $d(x,y)$. The graded summand constructed
in H5–H9 has the same graph with multiplicity one,
scalar degree-zero endomorphisms and no endomorphisms
in negative degrees. It stays indecomposable by K7.
Its graph ranks from the graded flags are $h_{x,y}(1)$.
This proves (M) of [H10](../joseph/lefschetz.md#h10-the-multiplicities-in-a-highest-weight-block)
in this block. Fixed directions extend both sides of
the bimodules by the same polynomial variables, with
positive degrees. They preserve the ranks and the
endomorphism test. Thus the columns $T_y$ are exactly the
specialized bar-fixed basis for this Coxeter system. The group-basis coefficient pairing
is preserved by the bijection $\eta$. Take the dual bases
in (M). By C-3.5 the integral part can be inverted by
itself, so this gives
$$
              a_\Lambda(u,v)=
              a_{\Lambda'}(\eta(u),\eta(v)),\qquad u,v\in H .
$$
This proves the assertion for two different ambient
algebras, including products and the trivial group.

For (3.9) take a regular dominant $\lambda\in\Lambda$
and $d\in D(\Lambda)$ as in (3.8). Use **$d\Lambda$**
as the target coset. Its integral roots are $d\Delta(\Lambda)$
by transport of coroot pairings. Since $d$ takes the
positive integral roots into positive roots, it takes them
onto the positive integral roots of that target. Hence
$d\lambda$ is regular dominant there and $u\mapsto dud^{-1}$
is an isomorphism of the two integral Coxeter systems.
It need not normalize the original one. In the target
block the shifted highest weights are
$(dud^{-1})d\lambda=du\lambda$ and $dv\lambda$.
The simple and Verma expansion for these actual weights
is the same as the expansion at those indices in the
original ambient block, by C-3.5 and regular evaluation.
This gives (3.9) as claimed.

## F4. The Goldie rank representation

In C-3.25 take $\nu$ dominant and $I$ primitive with
infinitesimal character $\nu$. Let $L_{\nu,I}$ be the
unique surviving left cell assigned to $I$ by C-3.17,
$D_{\nu,I}$ the double cell containing it. Define
$\sigma_{\nu,I}$ to be $\sigma_{D_{\nu,I}}$, the unique
special type in that double-cell quotient of C-3.22.
The group of this type is the integral group. Use
truncated induction only afterwards, when going to the
ambient Springer type of C-3.26.

## F5. Standard spaces and the preferred top wedge

For C-6.1 take the complex spaces in §6.1 with the given
form and antilinear operator $j$ when specified.
The alternating reduction of [T1](blocks.md#t1-frames-products-and-half-spaces)
gives pairs of dual lines in $C,\widetilde C$.
If $j^2=-1$, each nonzero $u$ and $ju$ are independent,
since $ju=zu$ would give $-1=|z|^2$. Continue on the
quotient, lifting partners in pairs. This proves the
even dimension statements also in $A_{\mathbb H},C^*,D^*$.

Use the [corrected top pairing](../../../../papers/BMSZ_JEMS_correction.tex#L233)
in dimension $m$ throughout,
$$
   B_{\rm top}\left(\bigwedge_i u_i,\bigwedge_i v_i\right)
             =\det[B(u_i,v_{m+1-j})]_{i,j=1}^m .               \tag{F5}
$$
The printed pairing would give $(-1)^n$ on the
antidiagonal frame of (6.7) for $m=2n$, contradicting
(6.4) for odd $n$. The corrected pairing gives one for
every such frame and changes by $(-1)^{ab}$ relative
to multiplication of the two corrected pairings on an
orthogonal sum of dimensions $a,b$, by interchanging
the two blocks in the second list.

The top line has nondegenerate symmetric pairing,
so its two unit vectors are negatives. A real
nonisotropic reflection exchanges them in positive
real orthogonal dimension, and (6.6) picks one in
dimension zero. For $D^*$ use the orthonormal frame
of quaternionic pairs in T1. Multiplying its ordered
wedge by $i^n$ gives pairing one in (F5). Any other
nonzero list of the form (6.5) differs by the determinant
of a complex linear map commuting with $j$. This
determinant is positive by conjugate generalized
eigenspaces and even dimension at every real eigenvalue.
Normalization forces the ratio to be one.

For completeness the $D^*$ isometry group is connected.
In this frame $B$ has matrix one and $j$ is a real
orthogonal matrix times conjugation. Hence the group
is closed under $g\mapsto g^*$ by transpose and
conjugation. For $P=g^*g$, its positive powers commute
with $j$ by spectral decomposition, and
$(P^t)^{\mathsf T}=(P^{\mathsf T})^t=P^{-t}$.
Thus $gP^{-t/2}$ joins $g$ to a unitary member.
A unitary orthogonal matrix is real, and commuting with
the real complex structure identifies this compact
subgroup with $\mathrm U(n)$. It is connected by
diagonalization and rotation of eigenvalues. This also
explains why a reversal of the preferred sign cannot
come from an isometry. At zero the group is trivial.
Consequently the prescribed orientations in the statement
are unique up to conjugacy. Their use in the Cartan
identification is given next.

## F6. Flags, components and Cartan coordinates

In type $D,D^*$ let $P$ be a maximal null $n$-plane
in dimension $2n$. Choose a basis and extend by a
dual null basis in reverse order as in T1. Its total
wedge is independent of the choices, since changing
the first basis acts by the inverse determinant on
the dual and changing dual lifts is triangular with
diagonal one. Sending such frames into each other gives
transitivity under the full isometry group. The special
group identifies exactly the planes with equal wedge.
If $n>0$ exchanging one dual pair reverses that wedge.
This gives exactly two special orbits of planes, only
one of which is compatible with the prescribed wedge.
In dimension zero there is one plane.

For $D^*$ and $n$ even take a $j$-stable $P$.
Use a basis of quaternionic pairs in it. Take ordinary
direct-order dual lifts in pairs. Indeed a vector dual
to the first vector of one pair and pairing to zero
with all the others has $j$-image dual to the partner,
by (6.3) and $j^2=-1$. Making the lifts null by
subtracting half the Gram columns preserves this
property. In intrinsic terms the correction map from
the lift space into $P$ is characterized by pairing it
with the lifts to give half their form. Applying $j$
to this characterization gives the same map by
uniqueness. Reversing the order of the $n$ dual lifts
contributes $(-1)^{n(n-1)/2}=i^n$. The resulting
wedge has exactly form (6.5) and pairing one by F5.
Thus **every** such stable plane is compatible.

Here are details for the Borel assertion of C-6.2.
In linear type take any complete flag. In alternating
and symmetric type take a complete flag of subspaces
in a maximal isotropic space with the stated convention
in even orthogonal dimension. These exist by splitting
off hyperbolic planes over $\mathbf C$. To do so take
an isotropic line, lift its dual and make it isotropic
by the half-Gram correction in the symmetric case.
An isotropic line exists in a nondegenerate symmetric
space of dimension at least two by combining two
orthogonal unit vectors with coefficients $1,i$.
The adapted paired bases show transitivity in the
connected group. In odd orthogonal dimension change
the sign of the middle unit vector if needed. In even
dimension use the wedge condition, and in alternating
type every symplectic basis change preserves the top
power of the form.

The stabilizer is triangular on the frame completed
by the perpendicular flag. Its diagonal entries are
arbitrary nonzero scalars on the successive flag lines,
their reciprocals on the dual lines and one on the
middle orthogonal line. It is connected and solvable.
Indeed the diagonal section is a torus and the unit
upper triangular kernel is connected by the finite
logarithm and exponential. For an isometry in the
kernel the polynomial curve $\exp(t\log u)$ preserves
the form for integral $t$, hence for all $t$. Its
differentiation gives the required skew condition.
The Lie algebra consists of a Cartan and the positive
root spaces since the upper entries have weights
$e_i-e_j$ for $i<j$, also $e_i+e_j$ in the paired
cases, $2e_i$ in the alternating one and $e_i$ in
the odd symmetric one. This is a maximal solvable
algebra. Any larger algebra stable under the Cartan
contains an opposite root line by diagonal projection,
hence contains the corresponding simple three-dimensional
algebra. Thus the stabilizer is a Borel.

Conversely a connected solvable group in the defining
representation has an invariant line by triangularization.
In the alternating case this suffices to begin the
isotropic flag. In the symmetric case, if the line is
nonisotropic it is fixed pointwise and the perpendicular
is stable. Take an invariant line there. Either it is
isotropic or the fixed two-plane contains an isotropic
line. Continue on line perpendicular modulo line.
At the final even symmetric plane the connected group
preserves both null lines, so one can take the compatible
extension. In linear type continue on the quotient by
the line. Hence every Borel is the stabilizer of such
a flag by maximality.

For uniqueness consider the diagonal torus of one
such stabilizer. Its invariant lines in the defining
representation are coordinate lines, since the
weights listed on the axes are distinct. Except at the
last even symmetric plane the only possible first
invariant line of a full allowed flag is the first
axis. Indeed the upper difference entries move later
positive axes, and the upper sum entries move each
dual axis when at least two pairs remain. For one
pair the $2e_1$ or $e_1$ entry moves the dual in
alternating or odd symmetric type. The middle line is
nonisotropic. At the final even symmetric plane only
one of the two choices has the required wedge.
The same argument applies in the perpendicular quotient,
where all remaining upper root groups still act.
The linear case uses just the differences. This proves
uniqueness, including ranks zero and one. The diagonal
quotient acts on the successive flag lines, giving
(6.8). Two identifications by transport differ by a
stabilizer, which acts trivially on this abelian
quotient. This proves the required choice independence.

## F7. The orientation exception in C-6.4

Use the dual groups of §2 for the rows of (6.1). The Jordan strings
of [P3](parity.md#p3-the-matrix-principal-values) give a
single orbit at every allowed shape under the full linear
or isometry group, by the primitive form classification
[G1](../ac/eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces).
In the linear sign quotient the adjoint action is unchanged.
For a symmetric form a primitive multiplicity isometry
of determinant minus one on an odd length string induces
determinant minus one on the whole space, so can adjust
the determinant of a conjugating isometry. If all lengths
are even, each isometry in the centralizer has determinant
one. On the string filtration it contributes one
determinant of the primitive action per string level and
the remaining triangular factor has determinant one.
The product over even string lengths is one. Hence in
positive dimension there are exactly two connected
orbits in that case, and at zero just one. Odd total
dimension forces an odd length. In C-6.3 the orbit
chosen by the marked Cartan is therefore the prescribed
orbit except possibly for a nonempty very even diagram
in $D,D^*$. No uniqueness of a relevant orientation
is inferred from the diagram alone.

## F8. The operator on the split half space

In C-6.7–8 use the given $j$ on $V_0$ for the stability
condition. A complex subspace is the complexification of
a real subspace when stable under the given conjugation,
by taking real and imaginary parts. For $j^2=-1$ a
stable subspace has the paired basis of F5. In particular
a split stable plane in that case has even complex
dimension. Choosing a different operator just on the
plane would not check the required condition.

For fixed dimension there is at most one split space up
to structure-preserving isomorphism. The unconstrained
linear and alternating real cases use real bases,
quaternionic bases or real symplectic bases as appropriate.
For a Hermitian form or a real symmetric form a null half
forces equal indices by injective projection to both
signs. Conversely pair positive and negative axes and take
their diagonal. For the alternating quaternionic case
use the Hermitian form $B(x,jy)$ of T1. On a stable
plane the two null conditions agree because $j$ maps the
plane onto itself. The diagonal construction is then by
whole quaternionic pairs, so the equal indices must also
be even. For symmetric quaternionic spaces T1 gives a
single structure in each even dimension before imposing
the split condition. A stable half exists precisely
in dimensions divisible by four, using one null pair
per two quaternionic pairs as there. The orientations
match by F5 and the stable plane has the required
component by F6. In real orthogonal type, if the
orientation is initially wrong, compose with a real
reflection in positive dimension. At zero use the
prescribed unit. This proves the uniqueness assertion
following C-6.8, including both cover labels.
