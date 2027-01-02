# The full groups in JAMS 2.1, 2.3 and 12.1

[JAMS, Table 2.1 and §§2,12](https://doi.org/10.1090/jams/1082) ·
[Counting v4](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=11) ·
[Mixed pairs](../counting/mixed.md) ·
[The two compact cosets](classification.md#f1-the-two-compact-cosets) ·
[#704](https://github.com/jiajunma/unipotentrepn/issues/704) ·
[#706](https://github.com/jiajunma/unipotentrepn/issues/706) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## U1. Positive summands suffice

Use the six isometry groups of **Counting** first. Take
a simple admissible pair in the specified packet. In good
parity use [the records of I88](good-records.md). In
positive orthogonal dimension each special simple occurs
on restriction from a positive full good pair by the
last argument of [I29](paired-tests.md). In the mixed case
use [S1–S4](../counting/mixed.md). Existence of the pair
forces relevance by S1. In the two starred rows S4 supplies
an induction containing the pair. In positive entirely
bad $D$ use C-9.3 for its orientation. Its plane has
the full half-dimension and the good input is the
prescribed scalar. In all other ordinary cases the
independence proof through (S6) and the two counts of
S1 give a square matrix with every row nonzero. Thus
some column contains the given simple. This includes a
residual group on a line in $B$, a zero residual in $C,M$
and either covering kernel as appropriate.

Every column has the actual positive form of S2. A
submodule splits on each finite compact isotypic space
by orthogonal complement. For a real Lie letter $X$,
$\langle Xv,w\rangle=-\langle v,Xw\rangle$ keeps the
algebraic orthogonal complement stable, and the compact
action preserves it. Applying this to consecutive terms
of a composition series realizes the chosen factor with
a positive invariant form. This proves positivity before
the common-constituent test.

## U2. The invariant ideal and the real group

We use the half-neutral parameter of the given dual orbit
throughout. The ideal in (2.2) is taken for the full matrix
action in the indicated row. In odd orthogonal dimension
the extra component is a product of a special matrix and
the central negative identity. In symplectic, metaplectic,
linear and unitary type the complex adjoint action is
already the connected one. In even orthogonal type of
positive dimension use [P11](../parabolic/ideals.md).
If any dual row is odd, there are at least two such rows,
so the parameter has a zero coordinate. The greatest exact
ideal equals the stable one. These assertions include an
abelian orthogonal plane with its invariant quadratic
central condition in the definition of the stable ideal.

Otherwise every row is even. The orthogonal orbit condition
requires them in pairs. Split the exact central characters
by a normalized central Pfaffian $p$ with values $a,-a$,
$a\ne0$. In the stable quotient $p^2=a^2$ and
$$
                 e_\pm=(1\pm p/a)/2
$$
give the two exact quotients by FC1. Therefore every module
for this stable quotient is the vector space direct sum of
the two images, including when one vanishes. On each image
the corresponding exact greatest ideal acts by zero. The
signs correspond to the two orientations of P11–P12. At
dimension zero the trivial group and its only module
class of simples are used directly.

For the real form $D^*$ the quaternionic isometry group has
compact group $\mathrm U(n)$, connected, and the polar
contraction meets every component. Thus the real group
is connected. It acts through determinant one on the
complex space, so the two images are subpairs. Exactly
one can be nonzero on a simple pair, and exactly one
orientation can be relevant by C-2.19. The other packet
is empty by C-8.7. Hence the JAMS set with its stable
ideal equals the relevant Counting set. The zero coordinate
case also has that equality, with a single exact ideal.

For the real forms $B,D$ restrict the compact action to
$K^+=\mathrm S(\mathrm O(p)\times\mathrm O(q))$. By F1 a
simple restricts to a simple or to the sum of two conjugate
simples and retains finite compact multiplicities. Its
factors obey the exact ideal conditions just described. In
the two-idempotent case a compact reflection $c$ interchanges
the images, both therefore nonzero. A proper nonzero
special submodule in one would give, by adding its reflected
copy, a proper nonzero full submodule. Thus the images are
simple, with distinct exact central characters, exchanged
by $c$. Conversely every special simple at one of these
characters induces across the compact index two with its
conjugate. Their inequivalence and F1 give a full simple
pair, killed by the stable ideal. Each full simple is
obtained once from either fixed branch. In particular
if neither real plane is possible no full simple exists.

## U3. Positive forms for the ten pairs

For the six isometry rows take the full groups throughout,
with the prescribed sector and the greatest stable ideal.
Use [I92](good-records.md) and [I109](orthogonal-return.md) at good parity. If a bad pair occurs,
I115 forces the residual signature and a nonempty good
packet. With one jump pull the norm back by [I117](mixed-operators.md).
For several jumps [I131](mixed-plane.md) bounds any finite separated list
by $bh$, and I132 constructs $bh$ nonzero positive columns
of finite length at the actual ideal. [I145](full-axes.md) proves their
independence. The ordinary test keeps all flags in full
$D$ and the common root in $M$. The starred test projects
the quaternionic unit factors to the constant function
before separating the even leading exponent. By I133
each simple occurs and inherits a positive invariant
form. No passage to an exact orthogonal restriction
is required.

Use [I49–51](linear-columns.md) on the two general linear
rows. In the quaternionic case [I42–48](open-fibre.md)
give the upper bound and exclude an odd dual row. In
the real case [I77–80](real-cut.md) give the matching
upper bound on the same pairs by the two open tests,
the adjacent inequalities and the finite walk code.
For the unitary group and its determinant cover use
[I33–37](unitary-columns.md) with the necessary signature
and pairing tests of [I52–53](signature-obstruction.md).
The [upper bound I76](unitary-upper.md) is an injection
from actual simple pairs. All nonempty cases keep the given ordinary
or genuine action, even on a zero space. The form on
each classified representative transfers to the specified
pair by its pair isomorphism.

For any row integrate the positive pair by UH1–UH4 on the
specified group, keeping the actual compact action. The
compact-finite vectors of the completion are precisely
the original vectors. A proper invariant closed subspace
would have a nonzero proper compact-finite subpair, by
compact projection on that subspace and its orthogonal
complement. Thus the completion is irreducible.

### Alternative through the two compact cosets

The following separate argument explains the connection
with U1–2. It is optional in the full-group proof above.
In U1 use the direct
[finite test and coverage argument I25–29](paired-tests.md).
At the entirely bad $D$ end it uses only membership of
the constituents in the selected exact packet and
separate split frames. U1 also records the proof via
the stronger classification on that end.

In $C,C^*,M$ use U1 unchanged, and in $D^*$ use U2 first.
For a simple full orthogonal pair of positive dimension,
the special restriction in U2 is a finite direct sum of
pairs covered by U1. Use the sum of their positive forms
$B$. Let $c$ be the fixed compact reflection of order two.
Then
$$
                     B(v,w)+B(cv,cw)
$$
is positive definite and invariant under the full compact
group. In fact $c$ normalizes the special compact subgroup
and interchanges the two terms. Invariance for a real Lie
letter on the second term uses that $\operatorname{Ad}(c)$
preserves the real Lie algebra. Therefore this is a positive
pair form without choosing either extension sign. At zero
dimension take the scalar form.

## U4. The action in (2.2)

[The original test and resulting form](theorem21-input.md) ·
[#810](https://github.com/jiajunma/unipotentrepn/issues/810)

Take the given action on $F$ in (2.2). Keep the full
compact preimage of the positive defining frame. By [M0–8](trace-finiteness.md)
its compact-finite space $M$ is dense, simple and admissible.
In particular M4 uses the invariant trace words on a
cyclic subpair and local Casimir uniqueness before
assuming any finite multiplicities on $M$. By [I21–23](theorem21-input.md)
the ideal and sector on this very pair are the ones
of U3, including the case in which only the square of
the Pfaffian is fixed. Hence the pair has a positive
invariant form by U3. Integrate on the specified group
by [I5](polar.md).

Use I24 in the form [I146–152](one-coordinate.md). Fix one unit vector in
one compact isotype of the completion, and use only
the corresponding coefficient for the growth exponent.
The translated identity on $M$ follows by a second use
of local Casimir uniqueness. The polynomial estimate and
the finite compact resolvent bound give continuity into
the completion. The translates of that coefficient
separate the completion, proving equivariance there.
The resulting map from $F$ has dense image and proper
closed invariant kernel, hence zero kernel. Pullback
gives the required continuous positive definite
Hermitian form on $F$ and its irreducible unitary
completion. Every component and both covering kernels
act as prescribed. An empty packet requires no choice
of a pair.

## U5. A nonzero orthogonal remainder

Use $B$ or $D$ with positive remainder of real dimension
$d-2m$. This always includes $B$, even with no good dual
rows. Assume first the two signature inequalities. Choose
a paired real frame for the plane as in S1. A reflection
in the residual orthogonal group can be chosen compact,
since at least one signature space of the remainder is
nonzero. Its extension by the identity on the paired
blocks has determinant minus one and lies in the compact
flag stabilizer. Therefore $K=K^+ K_Q$, with $K_Q$ the
full compact stabilizer and $Q$ the real parabolic.

Restriction of compact sections to $K^+$ now identifies
the restriction of the full induction with the special
induction of the restricted input. In fact for $k\in K^+$
and $h\in K_Q$ the inverse sends a section $f$ to
$$
                       kh\longmapsto \tau(h)^{-1}f(k).
$$
Independence of the factorization is exactly covariance
for $K^+\cap K_Q$. One may use the two fixed coset
representatives, so regularity on each component and
compact finiteness hold in both directions. The Lie
letters agree by the same local decomposition at each
special compact frame, with identical half modulus and
differential. The residual determinant is the full one
on $Q$, since on the two outer blocks the determinants
cancel. This identifies the special Levi with the
unchanged linear factor times the special residual.

By A-5.2 the residual good restriction is simple and
every good special input has exactly two full extensions.
Their inductions therefore restrict to the same simple
special output by C-2.20, making both full inductions
simple. They lie in the required packet by U2, since the
ideal in this case is unchanged. The two inductions differ
by determinant. Indeed twisting a full section by the
function $k\mapsto\det k$ changes the covariance by the
determinant on $K_Q$ and intertwines the twisted action.
It adds no Lie derivative. The two extensions are
inequivalent by F1 since their special restriction is
simple.

Conversely every target special class occurs by C-2.20,
so the preceding construction extends it. It is therefore
fixed by reflection. Any simple full target restricts to
classes in that packet by U2. Since all special classes
are fixed, F1 gives exactly the two constructed extensions
above each and no other full simple. This proves the
bijection on full pairs and recovers both the inducing
pair downstairs and its last bit. If either inequality
fails, C-2.20 excludes all special classes and U2 excludes
every full class.

## U6. A maximal orthogonal flag

Take $D$ of positive dimension with no good row. The
plane is maximal and $p,q\ge m$ forces $p=q=m$.
If this fails neither special plane is real and U2
excludes the packet. In the split case choose either
maximal plane of one prescribed orientation. The
full group is transitive on both orientations together
by extending paired bases. Its stabilizer $Q$ has
determinant one, since the unipotent radical and
the two paired diagonal actions do. The compact flag
model on $K$ therefore restricts to the direct sum of
the spaces of sections supported on the two cosets of
$K^+$. Both are stable under the Lie action by locality,
and compact reflection swaps them.

The identity coset contributes exactly the C-2.20
induction with the chosen plane and scalar remainder.
The other is its reflected module. By P11 the two
outputs have opposite nonzero Pfaffian values. Thus
U2 identifies the sum with one full simple. C-2.20
gives each special simple of the fixed orientation
once, so U2 proves full exhaustion with no repetitions.
Choosing the other plane amounts to transporting the
paired frame by a reflection, which identifies the two
constructions and interchanges the special summands.
There is no residual determinant label. At dimension
zero induction is the identity on the one trivial pair.

## U7. The determinant test

Let $D$ be the full even real orthogonal group and
take any packet member. If a dual row is odd, the
remainder is positive. By U5 the member restricts
simply and is inequivalent to its determinant twist,
since the two choices of the action of a reflection
are opposite on an irreducible special pair. If all
dual rows are even and the dimension is positive,
$p/a$ from U2 is an involution on the module. Its
centrality gives Lie equivariance. Its conjugation law
is $\operatorname{Ad}(k)p=(\det k)p$, giving an
invertible intertwiner to the determinant twist. This
also explains the two special summands of U6. In
dimension zero the condition on all rows is vacuous
and the determinant is trivial.

For an actual action in (2.2) the compact-finite
space is simple by U4. Thus a forbidden twist is
still excluded. In the allowed positive-dimensional
case the operator $d\pi(p)/a$ is continuous,
has square one, and obeys the conjugation law for all
group elements since the matrix adjoint action on
the central word does. Equivalently extend the
square identity from the dense finite vectors.
On the unitary realization the intertwiner is
unitary, acting by opposite signs on the orthogonal
summands of different special type. They are
orthogonal because the projection to one commutes
with the special pair action by the invariant form,
and a nonzero projection of the other would give
an isomorphism between the different central
characters. This proves
both directions of A-12.1.

## U8. The eight rows of A-2.3

In the two unitary rows put $\delta=0,1$ for the
ordinary and genuine sectors respectively. The
good row parity is $d+\delta$ modulo two. By A4 a
nonempty packet requires the other row lengths
to occur in pairs and their half-list to have
size $m\le\min(p,q)$. These are (2.4) and (2.7).
Conversely under these conditions the residual
signature is $(p-m,q-m)$ and the same sector is
used. The one-parity complex linear input is H7.
The phase
$z=z_0\det(h)/|\det(h)|$ of H8 on the determinant
cover identifies the product Levi with the actual
one, also at zero residual rank. Thus C-2.16 is
precisely the required bijection.

On the other six rows pairing of the bad heights
is automatic by the dual orbit conditions. Use the
same $m$ in the units of S1. In $C,M$ a plane of
that size always exists and C-2.20 applies directly
with the same ideal by U2. The two kernels on the
metaplectic Levi are identified diagonally, including
when one of the two spaces is zero. In $C^*$ the
heights are even and both signature inequalities are
required. Use the actual quaternionic dimensions
$m/2,(p-m)/2,(q-m)/2$ in S4. In $D^*$ with an
odd row the same argument uses that the available
quaternionic Witt index is at least $m/2$ by
C-2.19. With all rows even and positive size use
the unique real component and U2. There is only
one real parabolic class. At size zero use the one
trivial pair. In $B,D$ use U5 and U6 with the two
inequalities. Thus failure of the conditions always
excludes the target. Under the conditions, an empty
good packet gives the empty bijection.

For all eight rows the inducing linear and good
pairs are the actual classes in the two source
packets. The order and characters on finer flags
were used to prove the result on this maximal
induction via induction in stages. The normalized
action has the indicated compact-finite pair and
is irreducible also on the smooth flag realization
by S7. Applying a pair isomorphism or completing
with the invariant form preserves the classification.
Indeed the ratio of two invariant positive forms
on a simple pair is scalar by the finite compact
isotype argument of F1. After rescaling, a pair
isomorphism extends by density to a unitary
intertwiner by UH4. The reverse implication follows
by restriction to compact-finite vectors. This proves
A-2.3 with the full compact action retained.
