# Mixed columns, flags and the entire bad group

[Counting v4 §§2.4, 2.6, 6.4 and 9.2](../../../../papers/BMSZ_counting_reduction_v4.pdf) · [C07](../../../../papers/BMSZ_correction.tex#L112) · [Flag chapter](../../src/chapters/levi.tex) · [F1–F6](../ac/blocks.md) · [#378](https://github.com/jiajunma/unipotentrepn/issues/378) · [#539](https://github.com/jiajunma/unipotentrepn/issues/539)

## M1. One rule for the rank corrections

Use $o=1$ for $B,D,D^*$ and $o=0$ for $C,C^*,M$. A
nilpotent of the target kind has even ranks of powers with
index $j\equiv o\bmod 2$. This is equivalent to the usual
condition on restricted lengths. Indeed for power ranks $r$
the multiplicity at length $i$ is
$r_{i-1}-2r_i+r_{i+1}$. Even multiplicity for $i$ of the
opposite parity says that the two neighbouring ranks have
the same parity. Start with the eventual zero ranks and
descend. This includes $j=0$ for alternating spaces.

Let $\lambda_1\ge\cdots\ge\lambda_l>0$ be any column list,
padded with zeros, $t_j=\sum_{i>j}\lambda_i$, and
$u_j=t_j+q$ with $q=0$ or $1$. At every constrained index
set $\delta_j=u_j\bmod 2$. At an unconstrained $j>0$ set
$\delta_j=1$ exactly if
$$
        \lambda_j=\lambda_{j+1},\qquad
        \delta_{j-1}=\delta_{j+1}=1 .
$$
Set all other losses to zero, including at zero if unconstrained.
Then $s_j=u_j-\delta_j$ are the **greatest** admissible ranks
under these bounds with size $s_0$.

For the proof they are nonnegative and eventually zero. If
$u_j=0$ then $q=0$ and there is no forced loss to its right.
On the eventual constant tail all losses equal $q$.
Check convexity at $j>0$. The surplus is
$$
 \lambda_j-\lambda_{j+1}
        +2\delta_j-\delta_{j-1}-\delta_{j+1}.
$$
A loss at $j$ suffices. At a constrained position without
loss neither neighbour can have a loss. At an unconstrained
position a gap of at least two suffices. A gap of one makes
the two neighbouring bounds of opposite parity. At gap zero
their parities agree, so absence of a middle loss forces
both neighbours to have no loss. This proves convexity.
Eventual vanishing gives monotonicity, and the successive
differences of $s$ now give an allowed column list. Every
competitor loses at least the forced units by parity and
must lose the middle unit by convexity between equal slopes.
This proves maximality. At $q=0$ and admissible total size
this proves the usual collapse formula by the equivalence of
power ranks and dominance. It needs no choice of a sequence
of local corrections.

## M2. The two collapse stages

Now use the **rows** of the dual diagram for $\lambda$, so
the initial partition is $T=\lambda^t$. Put $q=1$ for $B,M$,
zero otherwise. The sum $R$ is odd exactly in $C,C^*$.
Lengths congruent to $q$ are bad and have even multiplicity.
Retaining the other lengths gives $g$. Halving each bad
multiplicity gives $b$. These sorted lists are uniquely
determined by counting each length. Removing pairs preserves
the total parity. In $C,D$ and their starred forms $b$
consists of even lengths. Set $n_b=|b|$, the sum of its
entries. The target size is $R+q-(1-o)$ and decreases by
$2n_b$ on removing the pairs. The ranks $s$ in M1 have
this size, including the empty admissible inputs.

Write $D$ for orthogonal collapse also in odd dimension,
$C$ for symplectic collapse, $+$ for adding one box to
the first row, and $-$ for removing one from the last
nonempty row. Define the diagram operation by
$$
 \begin{array}{c|cccc}
 &B&C,C^*&D,D^*&M\\ \hline
 &D(C(T)^+)&C(D(T)^-)&D(T)&C((D(T)^+)^-).
 \end{array}                                                    \tag{M}
$$
It gives precisely the ranks $s$ above. We verify both
inclusions of competitor sets. For $D,D^*$ this is M1.
In the other cases first collapse at the complementary
parity. If $j$ is constrained in this first collapse and
$t_j$ is odd, then $j>0$ and the cut is inside a pair
of equal bad lengths. For $q=1$ the odd tail counts an
odd number of bad lengths. For $q=0$ the parity of the
total number of good lengths is $1-o$, the parity of $j$.
Hence the odd tail of good lengths means an odd number of
bad lengths on the left. In both cases the assertion follows
because every bad multiplicity is even. The bounds
$t_{j-1}+q,t_{j+1}+q$ are both odd since the cut length has
parity $q$. Both are constrained in the **target**. Thus
every target competitor already loses one at $j$ by
convexity. The other losses of the first collapse, if any,
are forced between such neighbouring positions. This proves
that replacing $t$ by the first collapsed ranks in $t+q$
changes no target competitor.

For any partition of width $w$, extending the first row
increases its ranks by one exactly for $0\le j\le w$.
A competitor bounded by the old ranks plus one has rank
at most one at $w$, hence zero beyond $w$ since a positive
rank must strictly decrease. This proves the extension test
also at $w=0$. Shortening the last nonempty row of length
$a$ decreases the ranks just for $j<a$. The old ranks on
$[0,a]$ lie on a straight line. A competitor of the smaller
size is below this line at zero by one and no higher at
$a$. Convexity makes it strictly below at every integer
$j<a$, hence at least one below. The reverse inequalities
for both operations follow from the described ranks.
All required shortenings have positive input size. Apply
M1 with $q=0$ to the final ordinary collapse. This proves
(M) for the complete list. Identification of this diagram
operation with the annihilator definition of the dual
requires the maximal-ideal argument separately.

## M3. A pair of bad rows inserts without correction

Insert $k,k$ with $k>0$, $k\equiv q\bmod 2$, just after
the $i$ original rows strictly larger than $k$. The two
new bounds at indices $i,i+2$ are $u_i+2k,u_i$, with
$u_i+k$ between them. Earlier bounds increase by $2k$,
later ones are shifted by two positions. Away from these
three indices the losses of M1 are unchanged under that
shift, since adjacent constrained losses keep their parity.

If $i$ is constrained, the outer two losses equal
$\delta_i$ and the middle loss equals them by the equal
slopes. Otherwise $\delta_i=0$, by the strict cut or the
rule at zero. The tail $t_i$ is even by the cut argument
in M2, since the cut is outside any bad pair. The new
middle bound is therefore even, giving zero loss there
and at both adjacent unconstrained places. This includes
ties on the right. In either case all three losses equal
the old one. Taking successive differences inserts exactly
$k,k$ in the output columns. In particular the two inserted
columns are already in decreasing order. The new diagram is
admissible, so an exception in (I) is impossible. Such an
exception would leave an odd multiplicity in the restricted
length at the cut before correction.

This proves the mixed column identity for every sublist
of $b$, in every order. In type $D$ a positive very even
output occurs exactly when $g$ is empty. If $g$ has a row
it has an even positive number of odd rows. On $g$ the
loss at one is one and that at zero is zero. Thus the
multiplicity of length one is at least one by the convexity
calculation of M1. Inserting the bad pairs adds two to
selected row lengths and preserves an odd row. Starting
at zero gives only even rows. In $B$ an odd row persists
by total size.

## M4. Good deletions

The good column rule used in a one-step reduction follows
from M1 as well. In $B,D,D^*$ start with the first row
increased by one and then pair rows. In $C,C^*,M$ pair
from the start. Keep an equal pair, and replace a strict
pair $(u,v)$ by $(u-1,v+1)$. An unpaired last even row
$u$ gives $u-1,1$, an unpaired last odd row $u$ gives
$u-1$. Suppress zeros. For the empty list use a single
column of height one in $B$ and no columns in the other
allowed cases. Indeed in the positive part the constrained
losses are one, by the total parity and the common row
parity. At a paired position the intermediate loss is
one precisely for equality. The last constrained loss
at or beyond the end is $q$ and the eventual corrections
are constant there. Subtract consecutive corrected ranks
to get the stated rule, including the single-row cases.

For descent use $B\leftrightarrow M$ and $D\leftrightarrow C$
with the same complex data for the starred forms. Delete the
first dual row $x$. Let $N,n$ be the two target dimensions,
$p$ the first output column, $d=n-N+p$, and $y$ the next dual
row or zero. For an orthogonal target $p=x+1,d=0$ and the
remaining columns are exactly the smaller ones. For an
alternating target with $x>y$, $p=x-1,d=0$ and the next
column, if there is a next row, is $y+1$. When $y=0$ the
remaining column is one for $M$ and absent for $C,C^*$.
For $x=y>0$ in an alternating target the first columns
are $x,x$ and $d=1$. The smaller first column is $x+1$.
Thus deleting $p$ and adding $d$ to the next column gives
the smaller columns in all cases. In terms of power ranks
$r'_j=r_{j+1}$ for $j\ge1$, $n-r_1=d\in\{0,1\}$, and
$d=1$ implies $N+r_2=2r_1$. This computation is on complex
spaces even when a signed realization is empty.

## M5. The plane and its real forms

Use the target and residual shapes of (M). For a positive
very even shape select a complex orientation. The linear
factor on a plane of size $n_b$ has columns $b$. By LA2–LA3
and M3 the induced complex closure has precisely the target
shape. Every top lift has these exact Levi shapes. Over an
odd row a complex orthogonal plane has a nonzero residual
space here, by total size in $B$ and M3 in $D$. Its Witt
frames can be adjusted to determinant one by a middle
reflection. Symplectic frames already have determinant one.
Thus there is only one complex plane orbit in these cases.
For a positive very even shape the plane is maximal and
there are two special classes. Each refined insertion has
$e=0$, and Q4 shows inductively that the orientation of
$F(x)$ on the top is the orientation of the initial maximal
plane, by successive inverse images starting at zero.
Exactly one class gives the specified target. Dimension
zero has one plane.

Here and in the real comparison, the determinant-one
complex isometry group is the identity component in
orthogonal type. For example two orthogonal reflections
are connected to the identity as a product by moving one
nonisotropic vector to the other on a complex line avoiding
the finitely many zeros of its norm. Reflections generate by
sending a unit vector $u$ to another $v$ using $u-v$ if
nonisotropic, or $u+v$ followed by the reflection on $v$
otherwise, then inducting on the complement. In the
alternating case transvections $x\mapsto x+tB(x,w)w$
connect any two nonzero vectors when their pairing is
nonzero by using their difference. Otherwise use an
intermediate vector outside the two orthogonal hyperplanes.
After fixing one vector, to match its mates of pairing one
use the same construction within their affine hyperplane.
The differences are perpendicular to the fixed vector,
and the bad intermediate mates lie in two proper affine
hyperplanes. Continue on the perpendicular complement.
Each transvection lies on a line through the identity.

A complex plane stabilizer occurring here determines its
positive-dimensional plane even at the Lie algebra level.
In the splitting $E,V_0,E^\vee$ its grading element
separates the three subspaces. A stable subspace of size
$\dim E$ meeting $E$ contains it by the full general linear
action. Any nonzero vector of $V_0$ can be sent into $E$
nontrivially by a radical block, and a vector of $E^\vee$
can first be sent into $V_0$ if this is nonzero. Indeed
one may choose the map $V_0\to E$ arbitrarily together
with its forced opposite adjoint. At zero middle the direct
block $E^\vee\to E$ is symmetric in the alternating group
and alternating in the orthogonal group. It does not kill
a prescribed nonzero vector for a suitable choice, except
for a one-dimensional orthogonal plane. That exception is
impossible here since $n_b$ is even in type $D$. Hence a
real parabolic of this complexified type gives a $J$-stable
plane by conjugation. Conversely its real stabilizer is
the real parabolic of C1, with the given preimage for a
cover. With the real parabolic convention of the paper
the group is the normalizer of the real parabolic Lie
algebra. The normalizer must preserve this plane by uniqueness,
and the plane stabilizer normalizes that Lie algebra.
For $n_b=0$ use the whole group.

C1 proves compact transitivity over the real form and gives
the stabilizer blocks and residual signature. Here are explicit
existence tests. If $\eta=1$, both signed projections of a
$J$-stable isotropic plane are injective by definiteness on each
sign. Thus $p,q_{\rm sig}\ge n_b$ in complex dimensions.
Conversely take isometric subspaces for the positive metric,
commuting with the real or quaternionic structures, and form
their diagonal. The signs of $B(-,J-)$ cancel there. For
$J^2=-1$ the required size is even. If $\eta=-1$, take unit
vectors $u_j$ of $V_i$ forming an orthonormal basis. The
$Ju_j$ are a dual basis up to a common scalar in $V_{-i}$.
For the real symplectic case the vectors $u_j+Ju_j$ span
a real form of a maximal isotropic plane. Take as many as
needed. For the quaternionic orthogonal case take the pairs
$$
     u_{2j-1}+Ju_{2j},\qquad Ju_{2j-1}-u_{2j}.
$$
Each is isotropic by the disjoint indices and the cross terms
cancel by symmetry. Use $n_b/2$ such pairs. This works since
$n_b\le\dim V_i$ and $n_b$ is even.

For ordinary orthogonal groups a real middle reflection
adjusts determinant when the complement is nonzero. In
maximal split signature a compact reflection interchanges
the two orientations and the flag stabilizer has determinant
one. Thus each prescribed complex orientation has exactly
one real special orbit. In $D^*$ the full real group already
has determinant one and the compact transitivity of C1 puts
all real planes in one orientation. Hence precisely one of
the two possible complex target orientations is realized in
the positive very even case. This gives the real relevance
test for the indicated target. In the Levi, the linear
action and its inverse transpose together have determinant
one. The entire special condition is on the residual factor.
The product and sheet description is the one in (2.13)–(2.15).

## M6. Ranks on the actual normalized modules

Write $b=(k_1,\ldots,k_l)$ in decreasing order. Use the
ordinary trivial and determinant-sign characters of Counting
§2.4, the trivial character on quaternionic blocks, and the
common genuine factor of (2.15) in type $M$. On the real
linear cover this is $w$ with $w^2=\operatorname{sgn}\det$.
Its pullback to the block product is the product of the block
sheets. On the linear group L4 gives a single top line for
the shape with columns $b$. Let the residual admissible
finite-length pair be bounded by the good shape, with the
matching central sign on the cover.

Induce the external product of these two actual factors on
the relevant group. By N2 this is precisely the normalized
induction from the refined character flag starting with
$k_l$, then $k_{l-1}$ and ending with $k_1$. Thus the
strong class is Q3 or Q5. At each step M3 gives $e=0$.
On the full groups take every feasible output of (I')
with that column. Each has the ancestral rank and different
ancestors cannot merge. This proves the assertion also
for an upper bound with a missing top. The output bound
holds on every subquotient by Q1 and Q4–Q5, including
any constituent singled out by a compact type.

In the ordinary determinant-one cases with an odd row the
preceding top has an odd row too. The positive semisimple
base is unchanged by a residual reflection and neither
signed orbit splits. Thus the unique root in Q5 is kept
and gives the same rank. For positive very even output all
columns come from $b$, in pairs. At every stage the new
height is at least the preceding first height, so the unique
plane is the full kernel. Q4 makes the output orientation
the lifted one. Conversely a top with this orientation has
that prescribed predecessor orientation. Indeed a transporter
between the middle maximal planes has the same determinant as
its extension to the original space by the identity on the
outer hyperbolic pair. At the first maximal step the positive
primary plane of the path has the orientation of the kernel.
In fact at this step every chain has length two and this
primary plane is the image of $X(s)+s$ for nonzero $s$.
The image has constant rank down to zero with limit
$\operatorname{im}x=\ker x$. Hence Q5 keeps the unique root
exactly on the chosen orientation. For $D^*$ there is no
compact restriction. In the very even case every signed top
has the real orientation. A real maximal plane is transverse
to $V_i$ since it is disjoint from its $L$-translate. At
length $2d$ the intersection of $F(x)$ with $V_i$ has
dimension $\lceil d/2\rceil A_{2d}^++\lfloor d/2\rfloor
A_{2d}^-$, even since both counts are even. The relative
determinant formula in F4 therefore gives the same orientation
as for the real plane. This proves the full rank rule with
the actual components retained.
